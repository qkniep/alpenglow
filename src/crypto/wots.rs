// Copyright (c) Anza Technology, Inc.
// SPDX-License-Identifier: Apache-2.0

//! Hash-based one-time signatures.
//!
//! This implements WOTS-TS, a Winternitz one-time signature with target-sum encoding,
//! with the parameters recommended for Ax in the Alpenglow white paper:
//! chains of length `w = 32`, target sum `T = 781`, and 192 bits of security,
//! giving 24 byte public keys and 952 byte signatures.
//!
//! A secret key is the start of [`CHAINS`] hash chains, the public key is the hash of their ends.
//! The message, together with some randomness, is hashed to one position per chain.
//! The signer searches for randomness that makes the positions sum up to [`TARGET_SUM`]
//! and reveals each chain at its position; the verifier walks the chains to their ends.
//! Positions of two different messages can never dominate each other, as their sums are equal,
//! so a signature cannot be turned into a signature of another message by walking chains.
//!
//! Also provided is the degenerate one-time signature of the empty message,
//! where the public key is a commitment and the signature reveals its preimage.
//!
//! Each key must only ever sign a single message.
//! Keeping track of that is up to the caller, see [`crate::crypto::ax`].
//!
//! # Caveats
//!
//! The white paper fixes the parameters, but not how hashes are instantiated.
//! The tweaks, the message hash and the derivation of secrets below are choices of this
//! implementation. They are unreviewed, and signing is not constant-time.

use sha2::{Digest, Sha256};
use wincode::{SchemaRead, SchemaWrite};

/// Classical security level in bits.
pub const SECURITY_BITS: usize = 192;
/// Number of bytes of a hash value, for the targeted security level.
pub const HASH_BYTES: usize = SECURITY_BITS / 8;
/// A hash value: chain element, public key or commitment.
pub type HashValue = [u8; HASH_BYTES];

/// Number of positions of a chain, the Winternitz parameter `w`.
pub const CHAIN_LENGTH: usize = 32;
/// Number of bits of the message digest that select the position in one chain.
const BITS_PER_CHAIN: usize = CHAIN_LENGTH.ilog2() as usize;
/// Number of chains, enough to cover 192 bits of the message digest.
pub const CHAINS: usize = SECURITY_BITS.div_ceil(BITS_PER_CHAIN);
const _: () = assert!(CHAINS * BITS_PER_CHAIN >= 8 * HASH_BYTES);
const _: () = assert!(CHAINS * BITS_PER_CHAIN <= 256);
/// Sum of chain positions every valid signature has.
///
/// The average sum is `CHAINS * (CHAIN_LENGTH - 1) / 2 = 604`.
/// Raising the target makes verification cheaper, as the verifier walks
/// `CHAINS * (CHAIN_LENGTH - 1) - TARGET_SUM = 428` chain steps,
/// and signing more expensive, as fewer message digests hit the target
/// (one in about `2^14`).
pub const TARGET_SUM: usize = 781;
const _: () = assert!(TARGET_SUM <= CHAINS * (CHAIN_LENGTH - 1));
/// Number of bytes of randomness in a signature.
///
/// The randomness is hashed before the message, and derived from the secret seed.
/// It has to be unpredictable to whoever chooses the message. Otherwise, they could
/// search ahead of time for two messages that get the same chain positions, and have
/// one of them signed. That takes about `2^105` hashes. As it is, the search only pays
/// off if it was made for the randomness the signer is going to use, which is a guess
/// that is right with probability `2^-104`.
const RANDOMNESS_BYTES: usize = 13;
// domain, key and randomness have to fit the first block of a message digest
const _: () = assert!(1 + KEY_ID_BYTES + RANDOMNESS_BYTES <= BLOCK_BYTES);
/// Number of bytes of the counter in a signature.
///
/// The signer counts up until the message hits the target sum, which takes about `2^14` attempts.
/// Not getting there with a counter this long has probability `e^-1024`.
const COUNTER_BYTES: usize = 3;

/// Number of bytes of a serialized [`Signature`].
pub const SIGNATURE_BYTES: usize = RANDOMNESS_BYTES + COUNTER_BYTES + CHAINS * HASH_BYTES;
const _: () = assert!(SIGNATURE_BYTES == 952);

/// Domain separation for the different uses of the hash function.
#[repr(u8)]
enum Domain {
    /// Derivation of secret values from the seed.
    Secret = 0,
    /// One step of a hash chain.
    Chain = 1,
    /// Compression of the chain ends into the public key.
    PublicKey = 2,
    /// Hash of message and randomness to chain positions.
    Message = 3,
    /// Derivation of the signer's randomness.
    Randomness = 4,
    /// Commitment to the preimage that signs the empty message.
    Commitment = 5,
}

/// Number of bytes of a [`KeyId`].
///
/// This is the most that leaves one step of a chain a single SHA-256 block to hash.
pub const KEY_ID_BYTES: usize = 28;

/// Identifies a one-time key among all keys of all signers.
///
/// It is mixed into every hash, so that work spent attacking one key does not carry over to
/// any other key. Callers need to make sure that no two keys share an identifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyId(pub [u8; KEY_ID_BYTES]);

/// Secret seed all secret values of a signer are derived from.
#[derive(Clone)]
pub struct Seed(pub [u8; 32]);

/// A one-time signature of a message.
#[derive(Clone, Debug, PartialEq, Eq, SchemaRead, SchemaWrite)]
pub struct Signature {
    /// Randomness hashed before the message.
    randomness: [u8; RANDOMNESS_BYTES],
    /// Counter hashed after the message, the one that makes it hit the target sum.
    counter: [u8; COUNTER_BYTES],
    /// One element per chain, at the position the message digest selects.
    chains: [HashValue; CHAINS],
}

/// Initial state of SHA-256.
const SHA256_IV: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];
/// Number of bytes of a SHA-256 block.
const BLOCK_BYTES: usize = 64;
/// Longest input for which input and padding fit a single SHA-256 block.
const MAX_SINGLE_BLOCK_INPUT: usize = BLOCK_BYTES - 9;

/// Writes the SHA-256 padding into the last block of an input of `total_len` bytes.
///
/// `used` is the number of bytes of the input that are in this last block.
/// The rest of the block has to be zero.
const fn pad(block: &mut [u8; BLOCK_BYTES], used: usize, total_len: usize) {
    assert!(used <= MAX_SINGLE_BLOCK_INPUT);
    block[used] = 0x80;
    let bit_len = (total_len as u64 * 8).to_be_bytes();
    let mut i = 0;
    while i < 8 {
        block[BLOCK_BYTES - 8 + i] = bit_len[i];
        i += 1;
    }
}

/// Finishes SHA-256 with a padded last block, truncating the digest to a [`HashValue`].
///
/// This spares the buffering of the general purpose hasher, which is as expensive as the
/// compression itself for the short inputs all of the hot loops here hash.
fn finish(mut state: [u32; 8], last_block: &[u8; BLOCK_BYTES]) -> [u32; 8] {
    sha2::block_api::compress256(&mut state, std::slice::from_ref(last_block));
    state
}

/// Truncates a SHA-256 state to a [`HashValue`].
fn truncate(state: &[u32; 8]) -> HashValue {
    let mut value = [0; HASH_BYTES];
    for (bytes, word) in value.as_chunks_mut::<4>().0.iter_mut().zip(state) {
        bytes.copy_from_slice(&word.to_be_bytes());
    }
    value
}

/// Hashes fixed-length parts under the given domain and key, truncated to a [`HashValue`].
fn hash_parts(domain: Domain, key: KeyId, parts: &[&[u8]]) -> HashValue {
    let mut hasher = Sha256::new();
    hasher.update([domain as u8]);
    hasher.update(key.0);
    for part in parts {
        hasher.update(part);
    }
    let digest = hasher.finalize();
    digest[..HASH_BYTES]
        .try_into()
        .expect("SHA-256 digest is longer than a hash value")
}

/// Derives the start of a chain, its secret value at position 0.
pub(super) fn chain_start(seed: &Seed, key: KeyId, chain: usize) -> HashValue {
    secret(seed, key, Domain::Chain, chain as u8)
}

/// Derives a secret value from the seed.
fn secret(seed: &Seed, key: KeyId, domain: Domain, index: u8) -> HashValue {
    // the seed has a fixed length and comes first, so this is a PRF like prefix-MAC
    let mut hasher = Sha256::new();
    hasher.update(seed.0);
    hasher.update([Domain::Secret as u8, domain as u8, index]);
    hasher.update(key.0);
    let digest = hasher.finalize();
    digest[..HASH_BYTES]
        .try_into()
        .expect("SHA-256 digest is longer than a hash value")
}

/// Number of bytes hashed in one step of a chain: domain, key, chain, position and value.
const CHAIN_INPUT_BYTES: usize = 1 + KEY_ID_BYTES + 2 + HASH_BYTES;
const _: () = assert!(CHAIN_INPUT_BYTES == MAX_SINGLE_BLOCK_INPUT);

/// Walks a chain from position `from` to position `to`.
///
/// Each step hashes `domain || key || chain || position || value`, a single SHA-256 block.
pub(super) fn walk(
    key: KeyId,
    chain: usize,
    mut value: HashValue,
    from: usize,
    to: usize,
) -> HashValue {
    debug_assert!(from <= to && to < CHAIN_LENGTH);
    let mut block = [0; BLOCK_BYTES];
    block[0] = Domain::Chain as u8;
    block[1..1 + KEY_ID_BYTES].copy_from_slice(&key.0);
    block[1 + KEY_ID_BYTES] = chain as u8;
    pad(&mut block, CHAIN_INPUT_BYTES, CHAIN_INPUT_BYTES);
    for position in from..to {
        block[2 + KEY_ID_BYTES] = position as u8 + 1;
        block[3 + KEY_ID_BYTES..CHAIN_INPUT_BYTES].copy_from_slice(&value);
        value = truncate(&finish(SHA256_IV, &block));
    }
    value
}

/// Compresses the chain ends into the public key.
pub(super) fn compress(key: KeyId, ends: &[HashValue]) -> HashValue {
    hash_parts(Domain::PublicKey, key, &[ends.as_flattened()])
}

/// SHA-256 state after the first block of a message digest.
///
/// That block is `domain || key || randomness || 0`, where the zero bytes fill it up.
/// Message and counter make up the second and last block, see [`message_block`],
/// so that each attempt at finding a counter that hits the target sum costs a single
/// compression.
fn message_prefix(key: KeyId, randomness: &[u8; RANDOMNESS_BYTES]) -> [u32; 8] {
    let mut block = [0; BLOCK_BYTES];
    block[0] = Domain::Message as u8;
    block[1..1 + KEY_ID_BYTES].copy_from_slice(&key.0);
    block[1 + KEY_ID_BYTES..][..RANDOMNESS_BYTES].copy_from_slice(randomness);
    let mut state = SHA256_IV;
    sha2::block_api::compress256(&mut state, &[block]);
    state
}

/// Number of bytes of input in the last block of a message digest: message and counter.
const MESSAGE_INPUT_BYTES: usize = 32 + COUNTER_BYTES;

/// Returns the last block of a message digest, `message || counter`, with a counter of zero.
fn message_block(message: &[u8; 32]) -> [u8; BLOCK_BYTES] {
    let mut block = [0; BLOCK_BYTES];
    block[..32].copy_from_slice(message);
    pad(
        &mut block,
        MESSAGE_INPUT_BYTES,
        BLOCK_BYTES + MESSAGE_INPUT_BYTES,
    );
    block
}

/// Maps a message digest to one position per chain.
///
/// The digest is given as the state after its first block, see [`message_prefix`],
/// and its last block, see [`message_block`], which the counter is written into.
///
/// Returns `None` if the positions do not sum up to [`TARGET_SUM`].
fn positions(
    prefix: &[u32; 8],
    block: &mut [u8; BLOCK_BYTES],
    counter: &[u8; COUNTER_BYTES],
) -> Option<[u8; CHAINS]> {
    block[32..MESSAGE_INPUT_BYTES].copy_from_slice(counter);
    let state = finish(*prefix, block);

    // consume the digest `BITS_PER_CHAIN` bits at a time
    let mut positions = [0; CHAINS];
    let mut sum = 0;
    let (mut bits, mut num_bits) = (0u64, 0);
    let mut words = state.iter();
    for position in &mut positions {
        if num_bits < BITS_PER_CHAIN {
            let word = words.next().expect("digest covers all chains");
            bits |= u64::from(*word) << num_bits;
            num_bits += 32;
        }
        *position = (bits as usize % CHAIN_LENGTH) as u8;
        sum += usize::from(*position);
        bits >>= BITS_PER_CHAIN;
        num_bits -= BITS_PER_CHAIN;
    }
    (sum == TARGET_SUM).then_some(positions)
}

/// Derives the public key of the one-time key with the given identifier.
#[must_use]
pub fn public_key(seed: &Seed, key: KeyId) -> HashValue {
    let mut ends = [[0; HASH_BYTES]; CHAINS];
    for (chain, end) in ends.iter_mut().enumerate() {
        let start = chain_start(seed, key, chain);
        *end = walk(key, chain, start, 0, CHAIN_LENGTH - 1);
    }
    compress(key, &ends)
}

/// Signs the message with the one-time key with the given identifier.
///
/// Signing is deterministic, so signing the same message again gives the same signature.
/// Signing two different messages with the same key breaks the security of that key.
#[must_use]
pub fn sign(seed: &Seed, key: KeyId, message: &[u8; 32]) -> Signature {
    let randomness = secret_randomness(seed, key, message);
    let prefix = message_prefix(key, &randomness);
    let mut block = message_block(message);

    // search for the counter that makes the message hit the target sum
    let (counter, positions) = (0u32..1 << (8 * COUNTER_BYTES))
        .find_map(|counter| {
            let [counter @ .., _] = counter.to_le_bytes();
            positions(&prefix, &mut block, &counter).map(|positions| (counter, positions))
        })
        .expect("some counter hits the target sum");

    let mut chains = [[0; HASH_BYTES]; CHAINS];
    for (chain, (element, position)) in chains.iter_mut().zip(positions).enumerate() {
        let start = chain_start(seed, key, chain);
        *element = walk(key, chain, start, 0, usize::from(position));
    }
    Signature {
        randomness,
        counter,
        chains,
    }
}

/// Derives the signer's randomness for a message.
///
/// It only depends on the key and the message, so that signing a message again
/// cannot reveal the chains at other positions.
fn secret_randomness(seed: &Seed, key: KeyId, message: &[u8; 32]) -> [u8; RANDOMNESS_BYTES] {
    let mut hasher = Sha256::new();
    hasher.update(seed.0);
    hasher.update([Domain::Secret as u8, Domain::Randomness as u8]);
    hasher.update(key.0);
    hasher.update(message);
    let digest = hasher.finalize();
    digest[..RANDOMNESS_BYTES]
        .try_into()
        .expect("SHA-256 digest is longer than the randomness")
}

/// Verifies a signature of the message under the public key with the given identifier.
#[must_use]
pub fn verify(
    public_key: &HashValue,
    key: KeyId,
    message: &[u8; 32],
    signature: &Signature,
) -> bool {
    let prefix = message_prefix(key, &signature.randomness);
    let mut block = message_block(message);
    let Some(positions) = positions(&prefix, &mut block, &signature.counter) else {
        return false;
    };
    let mut ends = [[0; HASH_BYTES]; CHAINS];
    for (chain, end) in ends.iter_mut().enumerate() {
        let position = usize::from(positions[chain]);
        *end = walk(
            key,
            chain,
            signature.chains[chain],
            position,
            CHAIN_LENGTH - 1,
        );
    }
    compress(key, &ends) == *public_key
}

/// Derives the preimage that signs the empty message for the key with the given identifier.
#[must_use]
pub fn preimage(seed: &Seed, key: KeyId) -> HashValue {
    secret(seed, key, Domain::Commitment, 0)
}

/// Computes the commitment to a preimage, the public key for signing the empty message.
#[must_use]
pub fn commitment(key: KeyId, preimage: &HashValue) -> HashValue {
    hash_parts(Domain::Commitment, key, &[preimage])
}

#[cfg(test)]
mod tests {
    use rand::Rng;

    use super::*;

    fn random_seed() -> Seed {
        let mut seed = [0; 32];
        rand::rng().fill_bytes(&mut seed);
        Seed(seed)
    }

    fn key(id: u8) -> KeyId {
        KeyId([id; KEY_ID_BYTES])
    }

    #[test]
    fn sign_and_verify() {
        let seed = random_seed();
        let pk = public_key(&seed, key(1));
        let message = [7; 32];
        let signature = sign(&seed, key(1), &message);
        assert!(verify(&pk, key(1), &message, &signature));

        // deterministic, so signing again cannot reveal anything new
        assert_eq!(sign(&seed, key(1), &message), signature);
        assert_eq!(crate::serialize(&signature).len(), SIGNATURE_BYTES);
    }

    #[test]
    fn all_of_the_randomness_is_secret() {
        // a byte that is the same in every signature would be known in advance
        // to whoever chooses the message
        let seed = random_seed();
        let signatures: Vec<_> = (0..8).map(|i| sign(&seed, key(i), &[i; 32])).collect();
        for byte in 0..RANDOMNESS_BYTES {
            let first = signatures[0].randomness[byte];
            assert!(signatures.iter().any(|sig| sig.randomness[byte] != first));
        }
    }

    #[test]
    fn rejects_everything_else() {
        let seed = random_seed();
        let pk = public_key(&seed, key(1));
        let message = [7; 32];
        let signature = sign(&seed, key(1), &message);

        // other message, key identifier or public key
        assert!(!verify(&pk, key(1), &[8; 32], &signature));
        assert!(!verify(&pk, key(2), &message, &signature));
        let other_pk = public_key(&seed, key(2));
        assert!(!verify(&other_pk, key(1), &message, &signature));
        let other_seed_pk = public_key(&random_seed(), key(1));
        assert!(!verify(&other_seed_pk, key(1), &message, &signature));

        // any change to the signature
        for byte in 0..RANDOMNESS_BYTES {
            let mut tampered = signature.clone();
            tampered.randomness[byte] ^= 1;
            assert!(!verify(&pk, key(1), &message, &tampered));
        }
        for byte in 0..COUNTER_BYTES {
            let mut tampered = signature.clone();
            tampered.counter[byte] ^= 1;
            assert!(!verify(&pk, key(1), &message, &tampered));
        }
        for chain in 0..CHAINS {
            let mut tampered = signature.clone();
            tampered.chains[chain][0] ^= 1;
            assert!(!verify(&pk, key(1), &message, &tampered));
        }
    }

    #[test]
    fn signature_cannot_be_advanced() {
        // walking a revealed chain element forward gives valid elements for higher positions,
        // but any other message hitting the target sum needs a lower position in some chain
        let seed = random_seed();
        let signature = sign(&seed, key(1), &[7; 32]);
        let other = sign(&seed, key(1), &[8; 32]);
        let positions_of = |message, signature: &Signature| {
            let prefix = message_prefix(key(1), &signature.randomness);
            positions(&prefix, &mut message_block(message), &signature.counter).unwrap()
        };
        let signed = positions_of(&[7; 32], &signature);
        let wanted = positions_of(&[8; 32], &other);
        assert_ne!(signed, wanted);
        assert!(signed.iter().zip(wanted).any(|(s, w)| w < *s));
    }

    #[test]
    fn empty_message_signature() {
        let seed = random_seed();
        let preimage1 = preimage(&seed, key(1));
        let commitment1 = commitment(key(1), &preimage1);
        // bound to the key identifier and the preimage
        assert_ne!(commitment(key(2), &preimage1), commitment1);
        assert_ne!(commitment(key(1), &preimage(&seed, key(2))), commitment1);
        // not mixed up with the keys for signing messages
        assert_ne!(public_key(&seed, key(1)), commitment1);
    }

    #[test]
    fn single_block_hashing_is_sha256() {
        // a chain step is plain SHA-256 of its input
        let value = [3; HASH_BYTES];
        let mut input = vec![Domain::Chain as u8];
        input.extend(key(1).0);
        input.extend([5, 10]);
        input.extend(value);
        let expected = Sha256::digest(&input);
        assert_eq!(walk(key(1), 5, value, 9, 10), expected[..HASH_BYTES]);

        // and so is the message digest the chain positions are taken from
        let (randomness, message, counter) = ([9; RANDOMNESS_BYTES], [7; 32], [1, 2, 3]);
        let mut input = vec![Domain::Message as u8];
        input.extend(key(1).0);
        input.extend(randomness);
        input.resize(BLOCK_BYTES, 0);
        input.extend(message);
        input.extend(counter);
        let expected = Sha256::digest(&input);
        let mut block = message_block(&message);
        block[32..MESSAGE_INPUT_BYTES].copy_from_slice(&counter);
        let state = finish(message_prefix(key(1), &randomness), &block);
        let digest: Vec<u8> = state.iter().flat_map(|word| word.to_be_bytes()).collect();
        assert_eq!(digest, expected.as_slice());
    }
}
