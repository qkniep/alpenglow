// Copyright (c) Anza Technology, Inc.
// SPDX-License-Identifier: Apache-2.0

//! Coded one-time signatures, for a hash that all correct signers agree on.
//!
//! Validators that attest to the same hash need not each sign all of it.
//! Here, the hash is encoded with a Reed-Solomon code, and each validator signs only
//! the symbols of the codeword at its positions, see [`Positions`].
//! This is how notarization approvals are signed, see [`crate::crypto::ax`]:
//! at most one block per slot is notarized, so all correct ones are for the same block.
//!
//! The codewords of two different hashes agree in at most [`MAX_AGREEMENT`] positions.
//! Positions are assigned by stake such that the validators whose positions all lie
//! within any that many positions hold at most 10% of the stake. So for any two hashes,
//! the validators whose signature of one is also valid for the other hold at most that.
//!
//! The symbols to sign are dictated by the codeword. The signer thus cannot search
//! for randomness that makes chain positions sum up to a target, as it does in
//! [`super::wots`]. Instead, a fixed one-to-one map takes the symbols to one height
//! per hash chain, such that the heights have a constant sum.
//! Heights of two different words then never dominate each other either.
//! A height is a position within a chain, named differently here to tell it from the
//! positions of a codeword. Chains and their secrets are those of [`super::wots`].
//!
//! # Caveats
//!
//! A signature is valid for every hash whose codeword has the signed symbols at the
//! signer's positions. It only identifies the hash together with the signatures of
//! validators with enough stake. Counting those is up to the caller.
//!
//! Like [`super::wots`], this is unreviewed.

use std::cmp::Reverse;
use std::iter;
use std::mem::MaybeUninit;
use std::ops::Range;
use std::sync::LazyLock;

use wincode::config::Config;
use wincode::{SchemaRead, SchemaWrite};

use super::wots::{self, CHAIN_LENGTH, HASH_BYTES, HashValue, KeyId, Seed};
use crate::{Stake, ValidatorIndex};

/// Number of elements of the field the code is over, the largest prime below `2^10`.
const FIELD_SIZE: u16 = 1021;
/// Number of bits of a symbol of the code.
const SYMBOL_BITS: usize = 10;
const _: () = assert!(FIELD_SIZE as usize <= 1 << SYMBOL_BITS);
/// Number of symbols that determine a hash, the dimension of the code.
pub const DIMENSION: usize = 26;
/// Largest number of positions in which the codewords of two different hashes agree.
pub const MAX_AGREEMENT: usize = DIMENSION - 1;
/// Inverse of the share of the stake that the validators whose positions all lie
/// within [`MAX_AGREEMENT`] positions hold at most, which is 10%.
const CAPTURE_BUDGET_INVERSE: u128 = 10;

/// The Reed-Solomon codeword of a hash.
///
/// The hash, read as a little-endian integer, is written as [`DIMENSION`] digits in
/// base [`FIELD_SIZE`]. These are the coefficients of a polynomial over the integers
/// modulo [`FIELD_SIZE`], least significant digit first. The symbol at a position is
/// the value of the polynomial there. Two different polynomials of degree below
/// [`DIMENSION`] agree in at most [`MAX_AGREEMENT`] positions, and so do the codewords.
struct Codeword {
    coefficients: [u16; DIMENSION],
}

impl Codeword {
    fn new(hash: &[u8; 32]) -> Self {
        let (limbs, _) = hash.as_chunks::<4>();
        let mut limbs: [u32; 8] = std::array::from_fn(|i| u32::from_le_bytes(limbs[i]));
        // divide by the field size over and over, the remainders are the digits
        let coefficients = std::array::from_fn(|_| {
            let mut remainder = 0;
            for limb in limbs.iter_mut().rev() {
                let dividend = remainder << 32 | u64::from(*limb);
                *limb = (dividend / u64::from(FIELD_SIZE)) as u32;
                remainder = dividend % u64::from(FIELD_SIZE);
            }
            remainder as u16
        });
        debug_assert!(limbs == [0; 8], "the digits hold all of the hash");
        Self { coefficients }
    }

    fn symbol(&self, position: u16) -> u16 {
        let (position, modulus) = (u32::from(position), u32::from(FIELD_SIZE));
        let coefficients = self.coefficients.iter().rev();
        let value = coefficients.fold(0, |value, coefficient| {
            (value * position + u32::from(*coefficient)) % modulus
        });
        value as u16
    }
}

/// The positions of a codeword whose symbols one validator signs.
///
/// These are consecutive, at least one and at most [`DIMENSION`] of them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PositionRange(Range<u16>);

impl PositionRange {
    /// Returns the number of symbols the validator signs.
    #[must_use]
    pub fn num_symbols(&self) -> usize {
        self.0.len()
    }
}

/// The positions of all validators of an epoch.
///
/// Positions follow from the stakes alone, so that all validators derive the same ones.
/// A position stands for 0.4% of the stake:
/// - A validator with more stake than that gets one position per started 0.4%,
///   which no other validator has. If these would be [`DIMENSION`] or more, it gets
///   the first [`DIMENSION`] positions instead, and with that signs the whole hash.
/// - All other validators get one position each, which they share. In order of
///   decreasing stake, each joins the first shared position whose validators
///   then still hold at most 0.4% together, or else it opens a new one.
///
/// Take any [`MAX_AGREEMENT`] positions. Validators whose positions all lie within them
/// hold at most 0.4% of the stake per position, so at most 10% in total.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Positions(Vec<PositionRange>);

impl Positions {
    /// Assigns positions to the validators with the given stakes.
    ///
    /// `stakes` holds the stake of each validator, in order of validator index.
    ///
    /// # Panics
    ///
    /// Panics if the total stake is zero.
    #[must_use]
    pub fn new(stakes: &[Stake]) -> Self {
        let total: u128 = stakes.iter().map(|stake| u128::from(stake.inner())).sum();
        assert!(total > 0, "no stake");
        // a stake of `stake` is at most what a position stands for
        // if `stake * per_total <= total`
        let per_total = CAPTURE_BUDGET_INVERSE * MAX_AGREEMENT as u128;

        let mut order: Vec<usize> = (0..stakes.len()).collect();
        order.sort_by_key(|validator| (Reverse(stakes[*validator]), *validator));
        let mut positions = vec![PositionRange(0..0); stakes.len()];
        // shared positions, each with the stake of its validators
        let mut shared: Vec<(u16, u128)> = Vec::new();
        let mut next = 0;
        for validator in order {
            let stake = u128::from(stakes[validator].inner());
            let own = (stake * per_total).div_ceil(total);
            let range = if own >= DIMENSION as u128 {
                0..DIMENSION as u16
            } else if own > 1 {
                next += own as u16;
                next - own as u16..next
            } else if let Some((position, load)) = shared
                .iter_mut()
                .find(|(_, load)| (*load + stake) * per_total <= total)
            {
                *load += stake;
                *position..*position + 1
            } else {
                shared.push((next, stake));
                next += 1;
                next - 1..next
            };
            positions[validator] = PositionRange(range);
        }
        // NOTE: Validators with positions of their own use less than two per 0.4% of
        // their stake. Of the shared positions, all but one are more than half full.
        // So there are fewer than `2 * 250 + 1` positions in use, whatever the stakes.
        assert!(next <= FIELD_SIZE, "codeword has enough positions");
        Self(positions)
    }

    /// Returns the positions of the validator, if it is one of the validators of the epoch.
    #[must_use]
    pub fn of(&self, validator: ValidatorIndex) -> Option<&PositionRange> {
        self.0.get(validator.as_usize())
    }

    /// Returns the number of validators that have positions.
    #[must_use]
    pub const fn num_validators(&self) -> usize {
        self.0.len()
    }
}

/// Largest number of symbols that are mapped to heights together.
///
/// Longer words are split into blocks of that many symbols; the last block may be shorter.
/// A block has at most 90 bits, so that [`heights`] gets by with numbers of 128 bits.
const BLOCK_SYMBOLS: usize = 9;

/// How a block of symbols is signed.
#[derive(Clone, Copy, Debug)]
struct BlockShape {
    /// Number of chains of the block.
    chains: usize,
    /// Number of steps the verifier walks on all chains of the block together.
    distance: usize,
}

impl BlockShape {
    /// Returns the number of steps of each chain of the block.
    ///
    /// The verifier never walks more than `distance` steps on a chain, nor does the signer.
    const fn steps(self) -> usize {
        if self.distance < CHAIN_LENGTH - 1 {
            self.distance
        } else {
            CHAIN_LENGTH - 1
        }
    }
}

/// Shapes of blocks of one to [`BLOCK_SYMBOLS`] symbols.
///
/// A block needs as many ways to split its distance among its chains as it has words.
/// Among the shapes that have, these are the cheapest, where one more chain, and with it
/// one more hash value in every signature, costs as much as 100 steps of verification.
const BLOCK_SHAPES: [BlockShape; BLOCK_SYMBOLS] = {
    const fn shape(chains: usize, distance: usize) -> BlockShape {
        BlockShape { chains, distance }
    }
    [
        shape(4, 17),
        shape(6, 39),
        shape(8, 63),
        shape(10, 88),
        shape(12, 114),
        shape(14, 141),
        shape(16, 167),
        shape(18, 195),
        shape(20, 222),
    ]
};

/// Largest number of chains of a key, that of a key which signs the whole hash.
pub const MAX_CHAINS: usize = {
    assert!(!DIMENSION.is_multiple_of(BLOCK_SYMBOLS));
    let full_blocks = DIMENSION / BLOCK_SYMBOLS;
    let last_block = BLOCK_SHAPES[DIMENSION % BLOCK_SYMBOLS - 1];
    full_blocks * BLOCK_SHAPES[BLOCK_SYMBOLS - 1].chains + last_block.chains
};
// chains are identified by a single byte
const _: () = assert!(MAX_CHAINS == 58 && MAX_CHAINS <= u8::MAX as usize);

/// For every block shape, the number of ways to split `t` steps among `k` of its chains.
///
/// Indexed by the number of symbols of the block less one, then by `k`, then by `t`.
static WALK_COUNTS: LazyLock<[Vec<Vec<u128>>; BLOCK_SYMBOLS]> =
    LazyLock::new(|| BLOCK_SHAPES.map(walk_counts));

/// Counts the ways to split `t` steps among `k` chains of a block of the given shape.
///
/// That is for every `k` below the number of chains of the block, and every `t` up to
/// its distance. No chain takes more steps than it has.
fn walk_counts(shape: BlockShape) -> Vec<Vec<u128>> {
    let mut counts = vec![vec![0; shape.distance + 1]];
    counts[0][0] = 1;
    for k in 1..shape.chains {
        // the first of `k` chains takes up to `shape.steps()` steps, the others the rest
        let fewer = &counts[k - 1];
        let mut sum = 0;
        let more = (0..=shape.distance).map(|t| {
            sum += fewer[t];
            if t > shape.steps() {
                sum -= fewer[t - shape.steps() - 1];
            }
            sum
        });
        counts.push(more.collect());
    }
    counts
}

/// Returns the number of steps of each chain of a key that signs `num_symbols` symbols.
fn chain_steps(num_symbols: usize) -> impl Iterator<Item = usize> {
    let full_blocks = (num_symbols - 1) / BLOCK_SYMBOLS;
    let last_block = BLOCK_SHAPES[num_symbols - full_blocks * BLOCK_SYMBOLS - 1];
    iter::repeat_n(BLOCK_SHAPES[BLOCK_SYMBOLS - 1], full_blocks)
        .chain(iter::once(last_block))
        .flat_map(|shape| iter::repeat_n(shape.steps(), shape.chains))
}

/// Maps a word to the height at which each chain is revealed.
///
/// Returns the height together with the number of steps of the chain, for every chain.
///
/// The symbols of a block are read as one number, the first symbol being the most
/// significant. That number selects one of the ways to split the distance of the block
/// among its chains, in lexicographic order of the steps the verifier walks per chain.
/// A chain is revealed that many steps before its end. Different words thus get
/// different heights, and all words of a block the same sum of heights.
fn heights(word: &[u16]) -> Vec<(usize, usize)> {
    let mut heights = Vec::with_capacity(MAX_CHAINS);
    for symbols in word.chunks(BLOCK_SYMBOLS) {
        let shape = BLOCK_SHAPES[symbols.len() - 1];
        let counts = &WALK_COUNTS[symbols.len() - 1];
        let steps = shape.steps();
        let mut rank = symbols
            .iter()
            .fold(0, |rank, symbol| rank << SYMBOL_BITS | u128::from(*symbol));
        // steps left for this chain and the `k` chains after it
        let mut rest = shape.distance;
        for k in (1..shape.chains).rev() {
            // skip the ways in which this chain takes fewer steps
            let mut walked = 0;
            while walked < rest.min(steps) && rank >= counts[k][rest - walked] {
                rank -= counts[k][rest - walked];
                walked += 1;
            }
            heights.push((steps - walked, steps));
            rest -= walked;
        }
        debug_assert!(
            rank == 0 && rest <= steps,
            "block shape has room for all words"
        );
        heights.push((steps - rest, steps));
    }
    heights
}

/// Returns the symbols of the codeword of `hash` at the given positions.
fn word(hash: &[u8; 32], positions: &PositionRange) -> Vec<u16> {
    let codeword = Codeword::new(hash);
    let positions = positions.0.clone();
    positions
        .map(|position| codeword.symbol(position))
        .collect()
}

/// A coded one-time signature of a hash.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    /// One element per chain, at the height the signed symbols select.
    ///
    /// These are at least one and at most [`MAX_CHAINS`].
    chains: Vec<HashValue>,
}

// NOTE: Serialized as the number of chains in a single byte, followed by the chain elements.

// SAFETY: `TYPE_META` is the default `Dynamic`, which carries no obligation.
// `size_of` returns exactly the bytes `write` produces:
// one for the number of chains, then every chain element.
unsafe impl<C: Config> SchemaWrite<C> for Signature {
    type Src = Self;

    fn size_of(src: &Self::Src) -> wincode::WriteResult<usize> {
        Ok(1 + src.chains.len() * HASH_BYTES)
    }

    fn write(mut writer: impl wincode::io::Writer, src: &Self::Src) -> wincode::WriteResult<()> {
        writer.write(&[src.chains.len() as u8])?;
        for element in &src.chains {
            writer.write(element)?;
        }
        Ok(())
    }
}

// SAFETY: `TYPE_META` is the default `Dynamic`, which carries no obligation.
// `read` writes `dst` only via the single `dst.write(...)` on its `Ok` path;
// every `?` and the early return give `Err` before `dst` is touched.
unsafe impl<'de, C: Config> SchemaRead<'de, C> for Signature {
    type Dst = Self;

    fn read(
        mut reader: impl wincode::io::Reader<'de>,
        dst: &mut MaybeUninit<Self::Dst>,
    ) -> wincode::ReadResult<()> {
        let num_chains = usize::from(reader.take_byte()?);
        if num_chains == 0 || num_chains > MAX_CHAINS {
            return Err(wincode::ReadError::Custom(
                "number of chains of a coded signature out of range",
            ));
        }
        let mut chains = Vec::with_capacity(num_chains);
        for _ in 0..num_chains {
            chains.push(reader.take_array()?);
        }
        dst.write(Self { chains });
        Ok(())
    }
}

/// Derives the public key of the one-time key with the given identifier.
///
/// The key is that of a signer with the given positions, as how many symbols
/// the key signs decides how many chains it has.
#[must_use]
pub fn public_key(seed: &Seed, key: KeyId, positions: &PositionRange) -> HashValue {
    let ends: Vec<HashValue> = chain_steps(positions.num_symbols())
        .enumerate()
        .map(|(chain, steps)| {
            let start = wots::chain_start(seed, key, chain);
            wots::walk(key, chain, start, 0, steps)
        })
        .collect();
    wots::compress(key, &ends)
}

/// Signs the symbols of the codeword of `hash` at the given positions.
///
/// Signing is deterministic. The signature is that of every hash with these symbols.
/// Signing two hashes that differ in these symbols breaks the security of the key.
#[must_use]
pub fn sign(seed: &Seed, key: KeyId, hash: &[u8; 32], positions: &PositionRange) -> Signature {
    let chains = heights(&word(hash, positions))
        .into_iter()
        .enumerate()
        .map(|(chain, (height, _))| {
            let start = wots::chain_start(seed, key, chain);
            wots::walk(key, chain, start, 0, height)
        })
        .collect();
    Signature { chains }
}

/// Verifies a signature of the symbols of the codeword of `hash` at the given positions.
///
/// These have to be the positions the public key was derived for.
#[must_use]
pub fn verify(
    public_key: &HashValue,
    key: KeyId,
    hash: &[u8; 32],
    positions: &PositionRange,
    signature: &Signature,
) -> bool {
    let heights = heights(&word(hash, positions));
    if signature.chains.len() != heights.len() {
        return false;
    }
    let ends: Vec<HashValue> = heights
        .into_iter()
        .zip(&signature.chains)
        .enumerate()
        .map(|(chain, ((height, steps), element))| wots::walk(key, chain, *element, height, steps))
        .collect();
    &wots::compress(key, &ends) == public_key
}

#[cfg(test)]
mod tests {
    use sha2::{Digest, Sha256};

    use super::wots::KEY_ID_BYTES;
    use super::*;

    const SEED: Seed = Seed([42; 32]);

    fn key(id: u8) -> KeyId {
        KeyId([id; KEY_ID_BYTES])
    }

    fn hash(id: u32) -> [u8; 32] {
        Sha256::digest(id.to_le_bytes()).into()
    }

    fn stakes(stakes: &[u64]) -> Vec<Stake> {
        stakes.iter().copied().map(Stake::new).collect()
    }

    // number of ways to split `distance` steps among `chains` chains of at most 31 steps
    fn num_heights(chains: usize, distance: usize) -> u128 {
        let counts = walk_counts(BlockShape {
            chains: chains + 1,
            distance,
        });
        counts[chains][distance]
    }

    // what a block shape costs, a chain being worth 100 steps of verification
    fn cost(shape: BlockShape) -> usize {
        100 * shape.chains + shape.distance
    }

    #[test]
    fn codeword_of_a_hash() {
        // reference values are those of the draft implementation of the scheme
        let hash: [u8; 32] = std::array::from_fn(|i| (7 * i + 1) as u8);
        let codeword = Codeword::new(&hash);
        let coefficients = [
            197, 1001, 146, 712, 205, 249, 316, 168, 156, 879, 473, 216, 504, 956, 668, 1008, 995,
            230, 386, 428, 975, 3, 944, 688, 888, 58,
        ];
        assert_eq!(codeword.coefficients, coefficients);
        let positions = [0, 1, 2, 25, 26, 291, 1020];
        let symbols = [197, 176, 242, 653, 892, 770, 257];
        assert_eq!(positions.map(|position| codeword.symbol(position)), symbols);

        // also the largest hash fits the digits
        let coefficients = [
            747, 288, 167, 543, 126, 651, 953, 558, 698, 932, 999, 527, 334, 325, 986, 860, 280,
            460, 917, 640, 848, 263, 353, 123, 889, 68,
        ];
        assert_eq!(Codeword::new(&[0xff; 32]).coefficients, coefficients);
    }

    #[test]
    fn codewords_agree_in_few_positions() {
        let codeword = Codeword::new(&hash(0));
        for other in 1..50 {
            let other = Codeword::new(&hash(other));
            let agree = (0..FIELD_SIZE).filter(|x| codeword.symbol(*x) == other.symbol(*x));
            assert!(agree.count() <= MAX_AGREEMENT);
        }

        // the bound is tight: here the polynomials differ by one with 25 roots
        let positions = 1..=MAX_AGREEMENT as u16;
        let mut difference = vec![1u32];
        for root in positions.clone() {
            // multiply by `x - root`
            let modulus = u32::from(FIELD_SIZE);
            let mut product = vec![0; difference.len() + 1];
            for (i, coefficient) in difference.iter().enumerate() {
                product[i + 1] = (product[i + 1] + coefficient) % modulus;
                product[i] = (product[i] + coefficient * (modulus - u32::from(root))) % modulus;
            }
            difference = product;
        }
        let codeword = Codeword {
            coefficients: [0; DIMENSION],
        };
        let other = Codeword {
            coefficients: std::array::from_fn(|i| difference[i] as u16),
        };
        let agree = (0..FIELD_SIZE).filter(|x| codeword.symbol(*x) == other.symbol(*x));
        assert_eq!(agree.collect::<Vec<_>>(), positions.collect::<Vec<_>>());
    }

    #[test]
    fn positions_by_stake() {
        // reference values are those of the draft implementation of the scheme
        let positions = Positions::new(&stakes(&[500, 300, 100, 50, 20, 10, 9, 5, 3, 2, 1]));
        let expected = [
            0..26,
            0..26,
            0..25,
            25..38,
            38..43,
            43..46,
            46..49,
            49..51,
            51..52,
            52..53,
            51..52,
        ];
        assert_eq!(positions.0, expected.map(PositionRange));

        let positions = Positions::new(&stakes(&[
            3, 1000, 3, 40, 3, 5, 1, 1, 1, 4, 4, 4, 100, 2, 2,
        ]));
        let expected = [
            36..37,
            0..26,
            37..38,
            22..31,
            38..39,
            31..33,
            36..37,
            37..38,
            38..39,
            33..34,
            34..35,
            35..36,
            0..22,
            39..40,
            39..40,
        ];
        assert_eq!(positions.0, expected.map(PositionRange));

        assert_eq!(positions.num_validators(), 15);
        let range = positions.of(ValidatorIndex::new(3)).unwrap();
        assert_eq!(range.num_symbols(), 9);
        assert_eq!(positions.of(ValidatorIndex::new(15)), None);
    }

    #[test]
    fn no_position_stands_for_too_much_stake() {
        // a validator stands behind each of its positions with an equal part of its stake,
        // unless it signs the whole hash; lcm(1, ..., 25) keeps these parts integers
        const LCM: u128 = 26_771_144_400;
        let tables: [Vec<u64>; 5] = [
            vec![1],
            vec![7; 40],
            vec![1; 2000],
            (0..300).map(|i| 1 + (i % 7) * (i % 5) * (i % 3)).collect(),
            (1..=60).map(|i| i * i * i).chain([0, 0]).collect(),
        ];
        for table in tables {
            let total: u128 = table.iter().map(|stake| u128::from(*stake)).sum();
            let positions = Positions::new(&stakes(&table));
            let mut loads = vec![0; usize::from(FIELD_SIZE)];
            for (stake, range) in table.iter().zip(&positions.0) {
                assert!((1..=DIMENSION).contains(&range.num_symbols()));
                if range.num_symbols() == DIMENSION {
                    continue;
                }
                for position in range.0.clone() {
                    loads[usize::from(position)] +=
                        u128::from(*stake) * LCM / range.num_symbols() as u128;
                }
            }
            let per_total = CAPTURE_BUDGET_INVERSE * MAX_AGREEMENT as u128;
            assert!(loads.iter().all(|load| load * per_total <= total * LCM));
        }
    }

    #[test]
    fn block_shapes_are_the_cheapest() {
        for (symbols, shape) in (1..).zip(BLOCK_SHAPES) {
            let words = 1 << (symbols * SYMBOL_BITS);
            assert!(num_heights(shape.chains, shape.distance) >= words);
            // no cheaper shape has room for all words
            for chains in 2..shape.chains + 3 {
                let longest = chains * (CHAIN_LENGTH - 1);
                for distance in (0..=longest).filter(|d| 100 * chains + d < cost(shape)) {
                    assert!(num_heights(chains, distance) < words);
                }
            }
        }
        // per symbol, full blocks are cheaper than shorter ones
        let full = BLOCK_SHAPES[BLOCK_SYMBOLS - 1];
        for (symbols, shape) in (1..BLOCK_SYMBOLS).zip(BLOCK_SHAPES) {
            assert!(cost(shape) * BLOCK_SYMBOLS > cost(full) * symbols);
        }
    }

    #[test]
    fn heights_of_words() {
        // reference values are those of the draft implementation of the scheme
        let only_heights = |word: &[u16]| -> Vec<usize> {
            let heights = heights(word);
            heights.into_iter().map(|(height, _)| height).collect()
        };
        assert_eq!(only_heights(&[0]), [17, 17, 17, 0]);
        assert_eq!(only_heights(&[1]), [17, 17, 16, 1]);
        assert_eq!(only_heights(&[513]), [14, 14, 6, 17]);
        assert_eq!(only_heights(&[1020]), [7, 17, 17, 10]);
        assert_eq!(only_heights(&[7, 300]), [31, 31, 18, 31, 29, 7]);
        assert_eq!(only_heights(&[1020, 1020]), [11, 26, 30, 28, 29, 23]);
        assert_eq!(
            only_heights(&[1, 2, 3, 4, 5, 6, 7, 8, 9]),
            [
                31, 31, 26, 11, 25, 25, 25, 14, 23, 0, 23, 6, 30, 7, 29, 18, 5, 29, 29, 11
            ]
        );
        assert_eq!(
            only_heights(&[1020; 9]),
            [
                2, 28, 28, 26, 20, 11, 16, 27, 31, 12, 24, 7, 31, 27, 30, 17, 26, 9, 4, 22
            ]
        );
        // a full block and one of a single symbol
        let word: Vec<u16> = (0..10).map(|i| 100 * i + 3).collect();
        assert_eq!(
            only_heights(&word),
            [
                31, 31, 8, 21, 11, 20, 30, 31, 29, 11, 10, 26, 2, 23, 17, 10, 28, 26, 29, 4, 10,
                12, 13, 16
            ]
        );
        // the whole hash: two full blocks and one of eight symbols
        let word: Vec<u16> = (0..26).map(|i| (37 * i + 11) % 1021).collect();
        assert_eq!(
            only_heights(&word),
            [
                31, 28, 29, 17, 19, 19, 28, 22, 19, 26, 14, 26, 21, 5, 27, 3, 8, 9, 28, 19, 26, 6,
                29, 31, 24, 27, 25, 25, 16, 28, 9, 22, 29, 2, 19, 0, 22, 27, 23, 8, 18, 31, 31, 25,
                27, 13, 31, 0, 9, 30, 17, 11, 4, 22, 5, 30, 28, 31
            ]
        );
    }

    #[test]
    fn heights_cannot_be_advanced() {
        // walking revealed chain elements forward gives valid elements at greater heights,
        // but any other word needs a smaller height in some chain of every block it differs in
        let all: Vec<_> = (0..FIELD_SIZE).map(|symbol| heights(&[symbol])).collect();
        let shape = BLOCK_SHAPES[0];
        for (symbol, heights) in all.iter().enumerate() {
            assert_eq!(heights.len(), shape.chains);
            assert!(heights.iter().all(|(height, steps)| height <= steps));
            let walked: usize = heights.iter().map(|(height, steps)| steps - height).sum();
            assert_eq!(walked, shape.distance);
            assert!(all[..symbol].iter().all(|other| other != heights));
        }

        for num_symbols in 1..=DIMENSION {
            let word = |id| word(&hash(id), &PositionRange(0..num_symbols as u16));
            let (signed, wanted) = (heights(&word(1)), heights(&word(2)));
            let steps: Vec<usize> = signed.iter().map(|(_, steps)| *steps).collect();
            assert_eq!(steps, chain_steps(num_symbols).collect::<Vec<_>>());
            assert!(signed.iter().zip(&wanted).any(|(s, w)| w.0 < s.0));
            let walked = |heights: &[(usize, usize)]| -> usize {
                heights.iter().map(|(height, steps)| steps - height).sum()
            };
            assert_eq!(walked(&signed), walked(&wanted));
        }
    }

    #[test]
    fn sign_and_verify() {
        for num_symbols in 1..=DIMENSION as u16 {
            let positions = PositionRange(300..300 + num_symbols);
            let pk = public_key(&SEED, key(1), &positions);
            let signature = sign(&SEED, key(1), &hash(1), &positions);
            assert!(verify(&pk, key(1), &hash(1), &positions, &signature));
            assert_eq!(sign(&SEED, key(1), &hash(1), &positions), signature);

            // other hash, positions, key identifier or public key
            let other_hash = (2..)
                .map(hash)
                .find(|other| word(other, &positions) != word(&hash(1), &positions))
                .unwrap();
            assert!(!verify(&pk, key(1), &other_hash, &positions, &signature));
            let shifted = PositionRange(301..301 + num_symbols);
            assert_ne!(word(&hash(1), &shifted), word(&hash(1), &positions));
            assert!(!verify(&pk, key(1), &hash(1), &shifted, &signature));
            assert!(!verify(&pk, key(2), &hash(1), &positions, &signature));
            let other_pk = public_key(&Seed([43; 32]), key(1), &positions);
            assert!(!verify(&other_pk, key(1), &hash(1), &positions, &signature));

            // any change to the signature
            for chain in 0..signature.chains.len() {
                let mut tampered = signature.clone();
                tampered.chains[chain][0] ^= 1;
                assert!(!verify(&pk, key(1), &hash(1), &positions, &tampered));
            }
            let mut longer = signature.clone();
            longer.chains.push([0; HASH_BYTES]);
            assert!(!verify(&pk, key(1), &hash(1), &positions, &longer));
            let mut shorter = signature;
            shorter.chains.pop();
            assert!(!verify(&pk, key(1), &hash(1), &positions, &shorter));
        }
    }

    #[test]
    fn keys_differ_by_number_of_symbols() {
        let public_keys = (1..=DIMENSION as u16).map(|n| {
            let positions = PositionRange(0..n);
            (public_key(&SEED, key(1), &positions), positions)
        });
        let public_keys: Vec<_> = public_keys.collect();
        for (i, (pk, positions)) in public_keys.iter().enumerate() {
            let signature = sign(&SEED, key(1), &hash(1), positions);
            for (j, (other_pk, other_positions)) in public_keys.iter().enumerate() {
                let valid = verify(other_pk, key(1), &hash(1), other_positions, &signature);
                assert_eq!(valid, i == j);
                assert_eq!(pk == other_pk, i == j);
            }
        }
    }

    #[test]
    fn signature_is_that_of_all_hashes_with_the_same_symbols() {
        // a signer with a single position signs one symbol, which many hashes share
        let positions = PositionRange(5..6);
        let pk = public_key(&SEED, key(1), &positions);
        let signature = sign(&SEED, key(1), &hash(1), &positions);
        let same_symbol = (2..)
            .map(hash)
            .find(|other| word(other, &positions) == word(&hash(1), &positions))
            .unwrap();
        assert!(verify(&pk, key(1), &same_symbol, &positions, &signature));
        assert_eq!(sign(&SEED, key(1), &same_symbol, &positions), signature);

        // not so for a signer with enough positions
        let positions = PositionRange(0..DIMENSION as u16);
        assert_ne!(word(&same_symbol, &positions), word(&hash(1), &positions));
    }

    #[test]
    fn signature_serialization() {
        for num_symbols in [1, 2, 9, 10, DIMENSION as u16] {
            let positions = PositionRange(0..num_symbols);
            let signature = sign(&SEED, key(1), &hash(1), &positions);
            let num_chains = chain_steps(usize::from(num_symbols)).count();
            assert_eq!(signature.chains.len(), num_chains);
            let bytes = crate::serialize(&signature);
            assert_eq!(bytes.len(), 1 + num_chains * HASH_BYTES);
            assert_eq!(
                wincode::deserialize::<Signature>(&bytes).unwrap(),
                signature
            );
        }
        assert_eq!(chain_steps(DIMENSION).count(), MAX_CHAINS);

        // the number of chains has to be one a key can have, and all of them have to follow
        let signature = sign(&SEED, key(1), &hash(1), &PositionRange(0..1));
        let mut bytes = crate::serialize(&signature);
        for num_chains in [0, MAX_CHAINS as u8 + 1, u8::MAX, 5] {
            bytes[0] = num_chains;
            wincode::deserialize::<Signature>(&bytes).unwrap_err();
        }
    }
}
