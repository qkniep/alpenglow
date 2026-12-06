// Copyright (c) Anza Technology, Inc.
// SPDX-License-Identifier: Apache-2.0

//! Implementation of an aggregate signature scheme.
//!
//! This uses the [`blst`] implementation of BLS signatures.
//! Specifically, it uses the BLS12-381 G1 (min sig) signature scheme.
//!
//! # Examples
//!
//! ```
//! use alpenglow::crypto::aggsig::{AggregateSignature, SecretKey};
//! use alpenglow::ValidatorIndex;
//!
//! let msg = b"hello world";
//!
//! let sk1 = SecretKey::new(&mut rand::rng());
//! let pk1 = sk1.to_pk();
//! let sig1 = sk1.sign_bytes(msg);
//!
//! let sk2 = SecretKey::new(&mut rand::rng());
//! let pk2 = sk2.to_pk();
//! let sig2 = sk2.sign_bytes(msg);
//!
//! let mut aggsig = AggregateSignature::new(&[sig1, sig2], [ValidatorIndex::new(0), ValidatorIndex::new(1)], 2);
//! assert!(aggsig.verify_bytes(msg, &[pk1, pk2]));
//! ```

use std::mem::MaybeUninit;

use blst::BLST_ERROR;
use blst::min_sig::{
    AggregateSignature as BlstAggSig, PublicKey as BlstPublicKey, SecretKey as BlstSecretKey,
    Signature as BlstSignature,
};
use log::warn;
use rand::prelude::*;
use serde::{Deserialize, Deserializer, Serialize};
use thiserror::Error;
use wincode::config::Config;
use wincode::{SchemaRead, SchemaWrite};

use crate::ValidatorIndex;
use crate::crypto::Signable;

/// Domain separator corresponding to the G1 (min sig), RO (random oracle) variant.
const DST: &[u8] = b"BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_NUL_";

/// Size of an uncompressed BLS signature (in the `min_sig` scheme).
///
/// We deal with uncompressed signatures everywhere.
/// This way signatures are twice as big as if we used compressed signatures.
/// However, we save the time of uncompressing the signature before verifying.
const UNCOMPRESSED_SIG_SIZE: usize = 96;
const _: () = assert!(UNCOMPRESSED_SIG_SIZE == std::mem::size_of::<blst::blst_p1_affine>());

/// Maximum number of signers that can be aggregated into an aggregate signature.
const MAX_SIGNERS: usize = 2048;

/// Number of bits in each word of a [`Bitmask`].
const WORD_BITS: usize = usize::BITS as usize;

/// A secret key for the aggregate signature scheme.
///
/// This is a wrapper around [`blst::min_sig::SecretKey`].
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SecretKey(BlstSecretKey);

/// A public key for the aggregate signature scheme.
///
/// This is a wrapper around [`blst::min_sig::PublicKey`].
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct PublicKey(BlstPublicKey);

impl PublicKey {
    /// Tries to convert a byte array into a public key.
    ///
    /// Returns a `BLST_ERROR` if the provided bytes are not a valid BLS public key.
    pub fn try_from_bytes(pk_in: &[u8]) -> Result<Self, BLST_ERROR> {
        Ok(Self(BlstPublicKey::from_bytes(pk_in)?))
    }

    /// Tries to deserialize a `Vec<u8>` into a public key.
    ///
    /// This is for use with `serde(deserialize_with)`.
    pub fn from_array_of_bytes<'de, D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let buf: Vec<u8> = Deserialize::deserialize(deserializer)?;

        Self::try_from_bytes(&buf)
            .map_err(|e| serde::de::Error::custom(format!("BLST error {e:?}")))
    }
}

/// An individual signature as part of the aggregate signature scheme.
///
/// This is a wrapper around [`blst::min_sig::Signature`].
///
/// # Invariant
///
/// Always in the prime-order subgroup (and not the identity).
/// [`AggregateSignature::new`] relies on this to skip subgroup checks.
#[derive(Clone, Copy, Debug)]
// NOTE: Deriving `PartialEq` and `Eq` to support testing.
// It only makes sense because the underlying signature scheme happens to be deterministic and unique.
// Reevaluate if we change the signature scheme.
#[cfg_attr(test, derive(PartialEq, Eq))]
pub struct IndividualSignature(BlstSignature);

// SAFETY: `TYPE_META` is the default `Dynamic`, which carries no obligation.
// `read` writes `dst` only via the single `dst.write(...)` on its `Ok` path;
// every `?` returns `Err` before `dst` is touched.
unsafe impl<'de, C: Config> SchemaRead<'de, C> for IndividualSignature {
    type Dst = IndividualSignature;

    fn read(
        mut reader: impl wincode::io::Reader<'de>,
        dst: &mut MaybeUninit<Self::Dst>,
    ) -> wincode::ReadResult<()> {
        let sig_bytes = reader.take_borrowed(UNCOMPRESSED_SIG_SIZE)?;
        // perform subgroup check, and identity check (`true`)
        let sig = BlstSignature::sig_validate(sig_bytes, true).map_err(|e| {
            warn!("encountered invalid BLS sig: {e:?}");
            wincode::ReadError::Custom("invalid BLS signature")
        })?;
        dst.write(IndividualSignature(sig));
        wincode::ReadResult::Ok(())
    }
}

// SAFETY: `TYPE_META` is the default `Dynamic`, which carries no obligation.
// `size_of` returns exactly the bytes `write` produces (`UNCOMPRESSED_SIG_SIZE`).
unsafe impl<C: Config> SchemaWrite<C> for IndividualSignature {
    type Src = IndividualSignature;

    fn size_of(_src: &Self::Src) -> wincode::WriteResult<usize> {
        Ok(UNCOMPRESSED_SIG_SIZE)
    }

    fn write(mut writer: impl wincode::io::Writer, src: &Self::Src) -> wincode::WriteResult<()> {
        Ok(writer.write(&src.0.serialize())?)
    }
}

/// An aggregated signature that contains a bitmask of signers.
///
/// This is a wrapper around [`blst::min_sig::Signature`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggregateSignature {
    sig: BlstSignature,
    bitmask: Bitmask,
}

// SAFETY: `TYPE_META` is the default `Dynamic`, which carries no obligation.
// `read` writes `dst` only via the single `dst.write(...)` on its `Ok` path;
// every `?` returns `Err` before `dst` is touched.
unsafe impl<'de, C: Config> SchemaRead<'de, C> for AggregateSignature {
    type Dst = AggregateSignature;

    fn read(
        mut reader: impl wincode::io::Reader<'de>,
        dst: &mut MaybeUninit<Self::Dst>,
    ) -> wincode::ReadResult<()> {
        let sig_bytes = reader.take_borrowed(UNCOMPRESSED_SIG_SIZE)?;
        let sig = BlstSignature::from_bytes(sig_bytes).map_err(|e| {
            warn!("encountered invalid BLS sig: {e:?}");
            wincode::ReadError::Custom("invalid BLS encoding")
        })?;
        let bitmask = read_bitmask::<C>(&mut reader, MAX_SIGNERS)?;
        dst.write(AggregateSignature { sig, bitmask });
        wincode::ReadResult::Ok(())
    }
}

// SAFETY: `TYPE_META` is the default `Dynamic`, which carries no obligation.
// `size_of` returns exactly the bytes `write` produces: `UNCOMPRESSED_SIG_SIZE`
// for `serialize()` plus `bitmask_size`, matching `write_bitmask`.
unsafe impl<C: Config> SchemaWrite<C> for AggregateSignature {
    type Src = AggregateSignature;

    fn size_of(src: &Self::Src) -> wincode::WriteResult<usize> {
        Ok(UNCOMPRESSED_SIG_SIZE + bitmask_size(&src.bitmask))
    }

    fn write(mut writer: impl wincode::io::Writer, src: &Self::Src) -> wincode::WriteResult<()> {
        writer.write(&src.sig.serialize())?;
        write_bitmask::<C>(&mut writer, &src.bitmask)
    }
}

/// A fixed-length sequence of bits, marking the signers of an [`AggregateSignature`].
///
/// Bit `i` is stored in word `i / WORD_BITS`, at position `i % WORD_BITS`
/// counted from the least significant bit.
/// There are always exactly as many words as needed to hold all bits,
/// and the unused bits of the last word are always zero.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Bitmask {
    /// Number of bits in the bitmask.
    len: usize,
    /// Words holding the bits.
    words: Vec<usize>,
}

impl Bitmask {
    /// Creates a new bitmask of `len` bits, all of them unset.
    fn new(len: usize) -> Self {
        Self {
            len,
            words: vec![0; len.div_ceil(WORD_BITS)],
        }
    }

    /// Creates a bitmask from the first `len` bits stored in `words`.
    ///
    /// Any further words and bits are dropped.
    /// Returns [`None`] if `words` holds fewer than `len` bits.
    fn from_words(mut words: Vec<usize>, len: usize) -> Option<Self> {
        let num_words = len.div_ceil(WORD_BITS);
        if num_words > words.len() {
            return None;
        }
        words.truncate(num_words);
        let used_bits_in_last_word = len % WORD_BITS;
        if used_bits_in_last_word != 0
            && let Some(last) = words.last_mut()
        {
            *last &= (1 << used_bits_in_last_word) - 1;
        }
        Some(Self { len, words })
    }

    /// Returns the number of bits in the bitmask.
    fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` iff the bit at `idx` is set.
    ///
    /// Bits beyond the length of the bitmask are never set.
    fn get(&self, idx: usize) -> bool {
        idx < self.len && self.words[idx / WORD_BITS] & (1 << (idx % WORD_BITS)) != 0
    }

    /// Sets the bit at `idx` to `value`.
    ///
    /// # Panics
    ///
    /// Panics if `idx` is not less than the length of the bitmask.
    fn set(&mut self, idx: usize, value: bool) {
        assert!(
            idx < self.len,
            "bit index {idx} >= bitmask length {}",
            self.len,
        );
        let bit = 1 << (idx % WORD_BITS);
        if value {
            self.words[idx / WORD_BITS] |= bit;
        } else {
            self.words[idx / WORD_BITS] &= !bit;
        }
    }

    /// Returns the number of set bits.
    fn count_ones(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    /// Iterates over the indices of all set bits, in increasing order.
    fn iter_ones(&self) -> impl Iterator<Item = usize> {
        self.words.iter().enumerate().flat_map(|(i, &word)| {
            let mut remaining = word;
            std::iter::from_fn(move || {
                (remaining != 0).then(|| {
                    let bit = remaining.trailing_zeros() as usize;
                    // clears the lowest set bit
                    remaining &= remaining - 1;
                    i * WORD_BITS + bit
                })
            })
        })
    }
}

/// Returns the serialized byte size of a [`Bitmask`].
fn bitmask_size(bitmask: &Bitmask) -> usize {
    // num_bits (usize) + num_usizes (usize) + usize_data
    8 + 8 + 8 * bitmask.words.len()
}

/// Deserializes a [`Bitmask`] from a wincode reader, rejecting inputs exceeding `max_bits`.
fn read_bitmask<'de, C: Config>(
    reader: &mut impl wincode::io::Reader<'de>,
    max_bits: usize,
) -> wincode::ReadResult<Bitmask> {
    let num_bits = <usize as SchemaRead<'de, C>>::get(&mut *reader)?;
    let bitmask_raw_vec = <Vec<usize> as SchemaRead<'de, C>>::get(&mut *reader)?;

    if bitmask_raw_vec.len() > max_bits.div_ceil(WORD_BITS) {
        warn!(
            "bitmask too long: {} bits > {} max signers",
            bitmask_raw_vec.len() * WORD_BITS,
            max_bits
        );
        return Err(wincode::ReadError::Custom("bitmask too long"));
    }

    // we only want to use the first `num_bits` bits, as this is the intended length
    // any other bits we were sent are dropped by `Bitmask::from_words`
    let bits_allocated = bitmask_raw_vec.len() * WORD_BITS;
    Bitmask::from_words(bitmask_raw_vec, num_bits).ok_or_else(|| {
        warn!("want to use too many bits: {num_bits} bits > {bits_allocated} bits allocated");
        wincode::ReadError::Custom("want to use too many bits")
    })
}

/// Serializes a [`Bitmask`] into a wincode writer.
fn write_bitmask<C: Config>(
    writer: &mut impl wincode::io::Writer,
    bitmask: &Bitmask,
) -> wincode::WriteResult<()> {
    <usize as SchemaWrite<C>>::write(&mut *writer, &bitmask.len())?;
    <[usize] as SchemaWrite<C>>::write(&mut *writer, &bitmask.words)?;
    Ok(())
}

impl SecretKey {
    /// Generates a new secret key.
    ///
    /// The required entropy is derived from the provided `rng`.
    pub fn new(rng: &mut impl CryptoRng) -> Self {
        let mut ikm = [0u8; 32];
        rng.fill_bytes(&mut ikm);

        let sk = blst::min_sig::SecretKey::key_gen(&ikm, &[])
            .expect("key_gen only fails for wrong sized ikm");
        Self(sk)
    }

    /// Tries to convert a byte string into a secret key.
    ///
    /// Returns a `BLST_ERROR` if the provided bytes are not a valid BLS secret key.
    pub fn try_from_bytes(sk_in: &[u8]) -> Result<Self, BLST_ERROR> {
        Ok(Self(blst::min_sig::SecretKey::from_bytes(sk_in)?))
    }

    /// Tries to deserialize a `Vec<u8>` into a secret key.
    ///
    /// This is for use with `serde(deserialize_with)`.
    pub fn from_array_of_bytes<'de, D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let buf: Vec<u8> = Deserialize::deserialize(deserializer)?;

        Self::try_from_bytes(&buf)
            .map_err(|e| serde::de::Error::custom(format!("BLST error {e:?}")))
    }

    /// Converts this secret key into the corresponding public key.
    #[must_use]
    pub fn to_pk(&self) -> PublicKey {
        let pk = self.0.sk_to_pk();
        PublicKey(pk)
    }

    /// Signs `msg` using this secret key.
    #[must_use]
    pub fn sign(&self, msg: &impl Signable) -> IndividualSignature {
        self.sign_bytes(&msg.bytes_to_sign())
    }

    /// Signs the raw byte string `msg` using this secret key.
    ///
    /// Prefer [`sign`](Self::sign) if possible.
    #[must_use]
    pub fn sign_bytes(&self, msg: &[u8]) -> IndividualSignature {
        let sig = self.0.sign(msg, DST, &[]);
        IndividualSignature(sig)
    }
}

impl IndividualSignature {
    /// Verifies that this is a valid signature of `msg` under `pk`.
    #[must_use]
    pub fn verify(&self, msg: &impl Signable, pk: &PublicKey) -> bool {
        self.verify_bytes(&msg.bytes_to_sign(), pk)
    }

    /// Verifies that this is a valid signature of the raw byte string `msg` under `pk`.
    ///
    ///  Prefer [`verify`](Self::verify) if possible.
    #[must_use]
    pub fn verify_bytes(&self, msg: &[u8], pk: &PublicKey) -> bool {
        // Skip the signature subgroup check (`sig_groupcheck=false`): the type
        // invariant already guarantees prime-order subgroup membership, as it is
        // established when signing and re-checked on deserialization (see `read`).
        // Re-checking here would be redundant.
        self.0.verify(false, msg, DST, &[], &pk.0, true) == blst::BLST_ERROR::BLST_SUCCESS
    }
}

/// Errors that can occur when aggregating signatures.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum AggregationError {
    /// There are no signatures to aggregate.
    #[error("no signatures to aggregate")]
    NoSignatures,
    /// A validator index does not fit into the bitmask.
    #[error("validator index is out of bounds for the bitmask")]
    IndexOutOfBounds,
    /// A validator index appears more than once.
    #[error("validator index appears more than once")]
    DuplicateIndex,
}

impl AggregateSignature {
    /// Tries to aggregate the signatures of `sigs` into a single BLS signature.
    ///
    /// Augments the aggregate signature with a bitmask of length `num_bits`,
    /// where the bits in `indices` are set to 1.
    ///
    /// The `i`-th signature must belong to the `i`-th validator index.
    ///
    /// # Errors
    ///
    /// - [`AggregationError::NoSignatures`] if `sigs` is empty.
    /// - [`AggregationError::IndexOutOfBounds`] if any validator index is `>= num_bits`.
    /// - [`AggregationError::DuplicateIndex`] if `indices` contains a duplicate.
    ///
    /// # Panics
    ///
    /// Panics if `sigs` and `indices` have different lengths.
    pub fn try_new<'a>(
        sigs: impl IntoIterator<Item = &'a IndividualSignature>,
        indices: impl IntoIterator<Item = ValidatorIndex>,
        num_bits: usize,
    ) -> Result<Self, AggregationError> {
        let mut sigs = sigs.into_iter();
        let mut indices = indices.into_iter();
        let next_pair = || match (sigs.next(), indices.next()) {
            (Some(s), Some(i)) => Some((s, i)),
            (None, None) => None,
            _ => panic!("sigs and indices length mismatch"),
        };
        let mut pairs = std::iter::from_fn(next_pair);

        let mut bitmask = Bitmask::new(num_bits);
        let Some((first_sig, first_idx)) = pairs.next() else {
            return Err(AggregationError::NoSignatures);
        };
        let first_bit_idx = first_idx.as_usize();
        if first_bit_idx >= num_bits {
            return Err(AggregationError::IndexOutOfBounds);
        }
        // does not check subgroup membership
        let mut agg_sig = BlstAggSig::from_signature(&first_sig.0);
        bitmask.set(first_bit_idx, true);

        for (sig, idx) in pairs {
            let bit_idx = idx.as_usize();
            if bit_idx >= num_bits {
                return Err(AggregationError::IndexOutOfBounds);
            }
            if bitmask.get(bit_idx) {
                return Err(AggregationError::DuplicateIndex);
            }
            // does not check subgroup membership (`sig_groupcheck=false`)
            agg_sig
                .add_signature(&sig.0, false)
                .expect("add_signature is infallible when sig_groupcheck is false");
            bitmask.set(bit_idx, true);
        }

        Ok(Self {
            sig: agg_sig.to_signature(),
            bitmask,
        })
    }

    /// Aggregates the signatures of `sigs` into a single BLS signature.
    ///
    /// # Panics
    ///
    /// Panics if [`Self::try_new`] returns an error or panics.
    #[must_use]
    pub fn new<'a>(
        sigs: impl IntoIterator<Item = &'a IndividualSignature>,
        indices: impl IntoIterator<Item = ValidatorIndex>,
        num_bits: usize,
    ) -> Self {
        Self::try_new(sigs, indices, num_bits).expect("signatures should be aggregatable")
    }

    /// Verifies the aggregate signature against `msg` and `pks`.
    #[must_use]
    pub fn verify(&self, msg: &impl Signable, pks: &[PublicKey]) -> bool {
        self.verify_bytes(&msg.bytes_to_sign(), pks)
    }

    /// Verifies the aggregate signature against the raw byte string `msg` and `pks`.
    ///
    /// Prefer [`verify`](Self::verify) if possible.
    #[must_use]
    pub fn verify_bytes(&self, msg: &[u8], pks: &[PublicKey]) -> bool {
        if self.bitmask.len() != pks.len() {
            return false;
        }
        let pks: Vec<_> = self.signers().map(|v| &pks[v.as_usize()].0).collect();
        let err = self.sig.fast_aggregate_verify(true, msg, DST, &pks);
        err == blst::BLST_ERROR::BLST_SUCCESS
    }

    /// Verifies the aggregate signature against `msg` and `pks`.
    #[must_use]
    pub fn verify_without_bitmask(&self, msg: &[u8], pks: &[PublicKey]) -> bool {
        if self.bitmask.count_ones() != pks.len() {
            return false;
        }
        let pks: Vec<_> = pks.iter().map(|p| &p.0).collect();
        let err = self.sig.fast_aggregate_verify(true, msg, DST, &pks);
        err == blst::BLST_ERROR::BLST_SUCCESS
    }

    /// Returns `true` iff this validator's signature is part of the aggregate.
    #[must_use]
    pub fn is_signer(&self, validator_index: ValidatorIndex) -> bool {
        self.bitmask.get(validator_index.as_usize())
    }

    /// Iterates over all signers of this aggregate signature.
    pub fn signers(&self) -> impl Iterator<Item = ValidatorIndex> {
        self.bitmask
            .iter_ones()
            .map(|i| ValidatorIndex::new(i as u64))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn basic() {
        let sk = SecretKey::new(&mut rand::rng());
        let pk = sk.to_pk();
        let msg = b"blst is such a blast";
        let sig = sk.sign_bytes(msg);
        assert!(sig.verify_bytes(msg, &pk));
    }

    #[test]
    fn aggregate() {
        let msg = b"blst is such a blast";

        let sk1 = SecretKey::new(&mut rand::rng());
        let pk1 = sk1.to_pk();
        let sig1 = sk1.sign_bytes(msg);

        let sk2 = SecretKey::new(&mut rand::rng());
        let pk2 = sk2.to_pk();
        let sig2 = sk2.sign_bytes(msg);

        // check individual signatures
        assert!(sig1.verify_bytes(msg, &pk1));
        assert!(sig2.verify_bytes(msg, &pk2));

        let mut aggsig = AggregateSignature::new(
            &[sig1, sig2],
            [ValidatorIndex::new(0), ValidatorIndex::new(1)],
            2,
        );

        // check aggregate signature
        assert!(aggsig.verify_bytes(msg, &[pk1, pk2]));
        assert!(aggsig.verify_without_bitmask(msg, &[pk1, pk2]));
        assert!(aggsig.verify_without_bitmask(msg, &[pk2, pk1]));

        // check failure cases
        assert!(!aggsig.verify_bytes(msg, &[pk1, pk2, pk1]));
        assert!(!aggsig.verify_bytes(msg, &[pk1, pk1]));
        assert!(!aggsig.verify_bytes(msg, &[pk1]));
        assert!(!aggsig.verify_bytes(msg, &[]));
        assert!(!aggsig.verify_bytes(b"not the original message", &[pk1]));
        assert!(!aggsig.verify_without_bitmask(msg, &[pk1, pk2, pk1]));
        assert!(!aggsig.verify_without_bitmask(msg, &[pk1, pk1]));
        assert!(!aggsig.verify_without_bitmask(msg, &[pk1]));
        assert!(!aggsig.verify_without_bitmask(msg, &[]));
        assert!(!aggsig.verify_without_bitmask(b"not the original message", &[pk1]));

        // modifying bitmask makes signature invalid
        aggsig.bitmask.set(0, false);
        assert!(!aggsig.verify_bytes(msg, &[pk1, pk2]));
        assert!(!aggsig.verify_bytes(msg, &[pk2]));
        assert!(!aggsig.verify_without_bitmask(msg, &[pk1, pk2]));
        assert!(!aggsig.verify_without_bitmask(msg, &[pk2]));
        aggsig.bitmask.set(1, false);
        assert!(!aggsig.verify_bytes(msg, &[pk1, pk2]));
        assert!(!aggsig.verify_bytes(msg, &[]));
        assert!(!aggsig.verify_without_bitmask(msg, &[pk1, pk2]));
        assert!(!aggsig.verify_without_bitmask(msg, &[]));
    }

    #[test]
    fn signers() {
        let msg = b"blst is such a blast";

        let sk1 = SecretKey::new(&mut rand::rng());
        let pk1 = sk1.to_pk();
        let sig1 = sk1.sign_bytes(msg);

        let sk2 = SecretKey::new(&mut rand::rng());
        let pk2 = sk2.to_pk();
        let sig2 = sk2.sign_bytes(msg);

        let sk3 = SecretKey::new(&mut rand::rng());
        let pk3 = sk3.to_pk();
        let sig3 = sk3.sign_bytes(msg);

        assert!(sig1.verify_bytes(msg, &pk1));
        assert!(sig2.verify_bytes(msg, &pk2));
        assert!(sig3.verify_bytes(msg, &pk3));

        // only aggregate over 2/3 signatures
        let aggsig = AggregateSignature::new(
            &[sig1, sig3],
            [ValidatorIndex::new(0), ValidatorIndex::new(2)],
            3,
        );

        // check signers bitmask
        let signers: Vec<_> = aggsig.signers().collect();
        assert_eq!(signers.len(), 2);
        assert!(signers.contains(&ValidatorIndex::new(0)));
        assert!(!signers.contains(&ValidatorIndex::new(1)));
        assert!(signers.contains(&ValidatorIndex::new(2)));

        // check aggregate signature
        assert!(aggsig.verify_without_bitmask(msg, &[pk1, pk3]));
        assert!(aggsig.verify_bytes(msg, &[pk1, pk2, pk3]));

        // order for set of PKs matters
        assert!(!aggsig.verify_bytes(msg, &[pk2, pk1, pk3]));
        assert!(!aggsig.verify_bytes(msg, &[pk1, pk3, pk2]));
        assert!(!aggsig.verify_bytes(msg, &[pk2, pk3, pk1]));
        assert!(!aggsig.verify_bytes(msg, &[pk3, pk1, pk2]));
    }

    #[test]
    fn no_signatures_rejected() {
        let res = AggregateSignature::try_new(&[], [], 2);
        assert_eq!(res.err(), Some(AggregationError::NoSignatures));
    }

    #[test]
    fn duplicate_signer_rejected() {
        let sk1 = SecretKey::new(&mut rand::rng());
        let sig1 = sk1.sign_bytes(b"msg");
        let sk2 = SecretKey::new(&mut rand::rng());
        let sig2 = sk2.sign_bytes(b"msg");

        // [v0, v1, v0] — the duplicate is reached only after a non-duplicate
        // has already been added, exercising the in-loop check.
        let res = AggregateSignature::try_new(
            &[sig1, sig2, sig1],
            [
                ValidatorIndex::new(0),
                ValidatorIndex::new(1),
                ValidatorIndex::new(0),
            ],
            2,
        );
        assert_eq!(res.err(), Some(AggregationError::DuplicateIndex));
    }

    #[test]
    #[should_panic(expected = "length mismatch")]
    fn length_mismatch_fewer_sigs_panics() {
        let sk1 = SecretKey::new(&mut rand::rng());
        let sig1 = sk1.sign_bytes(b"msg");
        let _ =
            AggregateSignature::new(&[sig1], [ValidatorIndex::new(0), ValidatorIndex::new(1)], 2);
    }

    #[test]
    #[should_panic(expected = "length mismatch")]
    fn length_mismatch_fewer_indices_panics() {
        let sk1 = SecretKey::new(&mut rand::rng());
        let sig1 = sk1.sign_bytes(b"msg");
        let sk2 = SecretKey::new(&mut rand::rng());
        let sig2 = sk2.sign_bytes(b"msg");
        let _ = AggregateSignature::new(&[sig1, sig2], [ValidatorIndex::new(0)], 2);
    }

    #[test]
    fn out_of_bounds_first_index_rejected() {
        let sk1 = SecretKey::new(&mut rand::rng());
        let sig1 = sk1.sign_bytes(b"msg");
        // num_bits=2, but the only validator index is 2 (>= num_bits)
        let res = AggregateSignature::try_new(&[sig1], [ValidatorIndex::new(2)], 2);
        assert_eq!(res.err(), Some(AggregationError::IndexOutOfBounds));
    }

    #[test]
    fn out_of_bounds_later_index_rejected() {
        let sk1 = SecretKey::new(&mut rand::rng());
        let sig1 = sk1.sign_bytes(b"msg");
        let sk2 = SecretKey::new(&mut rand::rng());
        let sig2 = sk2.sign_bytes(b"msg");
        // num_bits=2, first index ok, second index 2 (>= num_bits)
        let res = AggregateSignature::try_new(
            &[sig1, sig2],
            [ValidatorIndex::new(0), ValidatorIndex::new(2)],
            2,
        );
        assert_eq!(res.err(), Some(AggregationError::IndexOutOfBounds));
    }

    #[test]
    fn identity_signature_rejected() {
        // BLS12-381 G1 uncompressed encoding of the identity point: only the
        // infinity flag (bit 6 of byte 0) is set.
        let mut identity = [0u8; UNCOMPRESSED_SIG_SIZE];
        identity[0] = 0b_0100_0000;

        let result: wincode::ReadResult<IndividualSignature> = wincode::deserialize(&identity);
        assert!(result.is_err(), "identity signature must be rejected");
    }

    fn aggsig_with_signers(signers: &[u64], num_bits: usize) -> AggregateSignature {
        let sigs: Vec<_> = signers
            .iter()
            .map(|_| SecretKey::new(&mut rand::rng()).sign_bytes(b"msg"))
            .collect();
        let indices = signers.iter().map(|&v| ValidatorIndex::new(v));
        AggregateSignature::new(&sigs, indices, num_bits)
    }

    #[test]
    fn bitmask_basic() {
        let mut bitmask = Bitmask::new(130);
        assert_eq!(bitmask.len(), 130);
        assert_eq!(bitmask.count_ones(), 0);
        assert_eq!(bitmask.iter_ones().count(), 0);

        // set bits on both sides of each word boundary, out of order
        for idx in [129, 0, 64, 63, 128] {
            assert!(!bitmask.get(idx));
            bitmask.set(idx, true);
            assert!(bitmask.get(idx));
        }
        assert_eq!(bitmask.count_ones(), 5);
        let ones: Vec<_> = bitmask.iter_ones().collect();
        assert_eq!(ones, [0, 63, 64, 128, 129]);

        // bits beyond the end are never set
        assert!(!bitmask.get(130));
        assert!(!bitmask.get(usize::MAX));

        bitmask.set(64, false);
        assert!(!bitmask.get(64));
        let ones: Vec<_> = bitmask.iter_ones().collect();
        assert_eq!(ones, [0, 63, 128, 129]);
    }

    #[test]
    #[should_panic(expected = "bitmask length")]
    fn bitmask_set_out_of_bounds_panics() {
        Bitmask::new(64).set(64, true);
    }

    #[test]
    fn bitmask_from_words() {
        // all words and bits beyond the length are dropped
        let bitmask = Bitmask::from_words(vec![usize::MAX; 3], 67).unwrap();
        let mut expected = Bitmask::new(67);
        for idx in 0..67 {
            expected.set(idx, true);
        }
        assert_eq!(bitmask, expected);
        assert_eq!(bitmask.count_ones(), 67);

        // lengths that end exactly on a word boundary
        let bitmask = Bitmask::from_words(vec![usize::MAX], 64).unwrap();
        assert_eq!(bitmask.count_ones(), 64);
        assert_eq!(Bitmask::from_words(vec![], 0), Some(Bitmask::new(0)));

        // too few words for the length
        assert_eq!(Bitmask::from_words(vec![0], 65), None);
        assert_eq!(Bitmask::from_words(vec![], 1), None);
    }

    #[test]
    fn serialize_bitmask() {
        let aggsig = aggsig_with_signers(&[0, 66], 67);
        let bytes = wincode::serialize(&aggsig).unwrap();

        // the signature is followed by the number of bits, the number of words
        // and the words themselves, with the first signer in the lowest bit
        let mut expected = bytes[..UNCOMPRESSED_SIG_SIZE].to_vec();
        for word in [67_u64, 2, 1 << 0, 1 << (66 - 64)] {
            expected.extend_from_slice(&word.to_le_bytes());
        }
        assert_eq!(bytes, expected);

        let deserialized: AggregateSignature = wincode::deserialize(&bytes).unwrap();
        assert_eq!(deserialized, aggsig);
    }

    #[test]
    fn deserialize_drops_unused_bitmask_bits() {
        let aggsig = aggsig_with_signers(&[0, 2], 3);
        let bytes = wincode::serialize(&aggsig).unwrap();

        // set all unused bits of the only word and append a second, unused word
        let mut padded = bytes[..UNCOMPRESSED_SIG_SIZE].to_vec();
        for word in [3, 2, 0b101 | !0b111, u64::MAX] {
            padded.extend_from_slice(&word.to_le_bytes());
        }

        let deserialized: AggregateSignature = wincode::deserialize(&padded).unwrap();
        assert_eq!(deserialized, aggsig);
        assert_eq!(deserialized.signers().count(), 2);
        assert_eq!(wincode::serialize(&deserialized).unwrap(), bytes);
    }

    #[test]
    fn deserialize_rejects_oversized_bitmask() {
        let aggsig = aggsig_with_signers(&[0, 2], 3);
        let bytes = wincode::serialize(&aggsig).unwrap();
        let sig_bytes = &bytes[..UNCOMPRESSED_SIG_SIZE];

        // more bits than the words can hold
        let mut too_many_bits = sig_bytes.to_vec();
        for word in [65_u64, 1, 0b101] {
            too_many_bits.extend_from_slice(&word.to_le_bytes());
        }
        let result: wincode::ReadResult<AggregateSignature> = wincode::deserialize(&too_many_bits);
        assert!(result.is_err());

        // more words than needed for the maximum number of signers
        let num_words = MAX_SIGNERS as u64 / 64 + 1;
        let mut too_many_words = sig_bytes.to_vec();
        for word in [3, num_words, 0b101] {
            too_many_words.extend_from_slice(&word.to_le_bytes());
        }
        too_many_words.resize(bytes.len() + 8 * (num_words as usize - 1), 0);
        let result: wincode::ReadResult<AggregateSignature> = wincode::deserialize(&too_many_words);
        assert!(result.is_err());

        // one word less is accepted
        let mut max_words = sig_bytes.to_vec();
        for word in [3, num_words - 1, 0b101] {
            max_words.extend_from_slice(&word.to_le_bytes());
        }
        max_words.resize(bytes.len() + 8 * (num_words as usize - 2), 0);
        let deserialized: AggregateSignature = wincode::deserialize(&max_words).unwrap();
        assert_eq!(deserialized, aggsig);
    }

    #[test]
    fn serialize_toml() {
        #[derive(Serialize, Deserialize)]
        struct KeyPair {
            #[serde(deserialize_with = "SecretKey::from_array_of_bytes")]
            sk: SecretKey,
            #[serde(deserialize_with = "PublicKey::from_array_of_bytes")]
            pk: PublicKey,
        }

        let sk = SecretKey::new(&mut rand::rng());
        let pk = sk.to_pk();

        // serialize and deserialize to/from TOML
        let kp = KeyPair { sk, pk };
        let serialized = toml::to_string(&kp).unwrap();
        let deserialized: KeyPair = toml::from_str(&serialized).unwrap();
        assert_eq!(kp.sk.0.to_bytes(), deserialized.sk.0.to_bytes());
        assert_eq!(kp.pk.0.to_bytes(), deserialized.pk.0.to_bytes());

        // wrong type for secret key
        let wrong_sk_str = format!("sk = \"hello\"\npk = {:?}", kp.pk.0.to_bytes());
        let deserialized: Result<KeyPair, toml::de::Error> = toml::from_str(&wrong_sk_str);
        assert!(deserialized.is_err());

        // invalid bytes for secret key
        let wrong_sk_str = format!("sk = [0, 0, 0, 0]\npk = {:?}", kp.pk.0.to_bytes());
        let deserialized: Result<KeyPair, toml::de::Error> = toml::from_str(&wrong_sk_str);
        assert!(deserialized.is_err());

        // wrong type for public key
        let wrong_pk_str = format!("sk = {:?}\npk = \"hello\"", kp.sk.0.to_bytes());
        let deserialized: Result<KeyPair, toml::de::Error> = toml::from_str(&wrong_pk_str);
        assert!(deserialized.is_err());

        // invalid bytes for public key
        let wrong_pk_str = format!("sk = {:?}\npk = [0, 0, 0, 0]", kp.sk.0.to_bytes());
        let deserialized: Result<KeyPair, toml::de::Error> = toml::from_str(&wrong_pk_str);
        assert!(deserialized.is_err());
    }
}
