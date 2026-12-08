// Copyright (c) Anza Technology, Inc.
// SPDX-License-Identifier: Apache-2.0

//! Ax ("Alpenglow XMSS"), the hash-based signature scheme of Quantumglow.
//!
//! Ax integrates one-time signatures (see [`super::wots`]) with the consensus protocol:
//! - Every validator has [`KEYS_PER_SLOT`] one-time keys for each slot of an epoch,
//!   one for every message a correct validator may sign in that slot.
//!   Which key signs a message follows from the message, see [`AxMessage`].
//!   Never signing two messages with one key thus comes down to never equivocating.
//! - Messages that carry nothing but their type and slot are signed by revealing
//!   the preimage of a commitment, which takes 24 bytes instead of a full signature.
//! - Notarization approvals are signed with a coded signature (see [`super::coded`]),
//!   as all correct ones of a slot are for the same block. Each validator signs only
//!   a few symbols of an encoding of the block hash, the more the more stake it has.
//! - Validators hold the one-time public keys of all validators for the epoch,
//!   see [`AxEpochKeys`], so signatures carry no Merkle path to a long-term public key.
//! - All keys are bound to their cluster, see [`AxClusterTag`],
//!   so nothing signed or attacked in one cluster carries over to another.
//!
//! Before an epoch, every validator derives its public keys for that epoch, commits to
//! their root on chain, and sends them to all validators, who check them against the root.
//! These steps are [`AxSigner::epoch_public_keys`], [`AxEpochRoots`] and
//! [`AxEpochKeys::insert`].
//!
//! # Caveats
//!
//! Committing to roots on chain and sending public keys over the network are not
//! implemented. It is up to the caller to pass both from one validator to the others.
//! So is telling clusters apart, as nothing else here identifies a cluster yet.
//!
//! [`AxSigner`] keeps track of used keys in memory only. A validator that restarts
//! forgets what it signed, and could then sign a second message with a used key.
//!
//! The signature of a notarization approval is also valid for every other block hash
//! whose encoding has the same symbols at the signer's positions. For any other hash,
//! that holds for validators with at most 10% of the stake. Whoever counts
//! notarization approvals has to allow for that; consensus does not use Ax yet.

use std::collections::BTreeMap;
use std::mem::MaybeUninit;
use std::sync::{Arc, OnceLock};

use parking_lot::Mutex;
use thiserror::Error;
use wincode::config::Config;
use wincode::{SchemaRead, SchemaWrite};

use super::Hash;
use super::coded::{self, PositionRange, Positions};
use super::merkle::MerkleTree;
use super::wots::{self, HashValue, KEY_ID_BYTES, KeyId, Seed};
use crate::{Slot, ValidatorIndex};

/// Number of one-time keys every validator has per slot.
pub const KEYS_PER_SLOT: usize = 14;

/// The messages of a slot that validators sign with Ax.
///
/// Every kind of message has as many one-time keys per slot
/// as a correct validator sends different messages of that kind in one slot.
/// Messages about a block hold the hash of that block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AxMessage {
    /// The notarization vote, which also is the block commitment of the leader.
    NotarVote([u8; 32]),
    /// One of up to three notar-fallback votes.
    NotarFallbackVote([u8; 32]),
    /// The notarization approval, the only message with a coded signature.
    NotarApproval([u8; 32]),
    /// One of up to four notar-fallback approvals.
    NotarFallbackApproval([u8; 32]),
    /// The skip vote.
    SkipVote,
    /// The skip-fallback vote.
    SkipFallbackVote,
    /// The skip approval.
    SkipApproval,
    /// The finalization vote.
    FinalVote,
    /// The finalization approval, sent after finalizing a block of the slot.
    ///
    /// Consensus does not depend on it, it only serves proofs of finality.
    FinalApproval,
}

impl AxMessage {
    /// Returns the indices of the slot's keys that may sign this kind of message.
    const fn key_indices(&self) -> std::ops::Range<u8> {
        match self {
            Self::NotarVote(_) => 0..1,
            Self::NotarFallbackVote(_) => 1..4,
            Self::NotarApproval(_) => 4..5,
            Self::NotarFallbackApproval(_) => 5..9,
            Self::SkipVote => 9..10,
            Self::SkipFallbackVote => 10..11,
            Self::SkipApproval => 11..12,
            Self::FinalVote => 12..13,
            Self::FinalApproval => 13..14,
        }
    }

    /// Returns the hash of the block this message is about, if it is about one.
    ///
    /// Such messages are signed with a full one-time signature of the block hash,
    /// or a coded one in case of the notarization approval.
    /// All others are fully determined by their key, and signed by revealing a preimage.
    const fn block_hash(&self) -> Option<&[u8; 32]> {
        match self {
            Self::NotarVote(block_hash)
            | Self::NotarFallbackVote(block_hash)
            | Self::NotarApproval(block_hash)
            | Self::NotarFallbackApproval(block_hash) => Some(block_hash),
            Self::SkipVote
            | Self::SkipFallbackVote
            | Self::SkipApproval
            | Self::FinalVote
            | Self::FinalApproval => None,
        }
    }
}

/// Number of keys per slot that sign a block hash, the first ones of the slot.
const BLOCK_KEYS_PER_SLOT: u8 = 9;
/// Index of the one key among them with coded signatures, that of the notarization approval.
const NOTAR_APPROVAL_KEY: u8 = 4;
const _: () = {
    let notar_approval = AxMessage::NotarApproval([0; 32]).key_indices();
    assert!(notar_approval.start == NOTAR_APPROVAL_KEY);
    assert!(notar_approval.end == NOTAR_APPROVAL_KEY + 1);
    let last_block_message = AxMessage::NotarFallbackApproval([0; 32]);
    assert!(last_block_message.key_indices().end == BLOCK_KEYS_PER_SLOT);
    assert!(AxMessage::FinalApproval.key_indices().end as usize == KEYS_PER_SLOT);
};

/// Number of bytes of an [`AxClusterTag`].
const CLUSTER_TAG_BYTES: usize = 11;
// the tag is what validator, slot and key index leave of a key identifier
const _: () = assert!(CLUSTER_TAG_BYTES + 8 + 8 + 1 == KEY_ID_BYTES);

/// Tells the one-time keys of one cluster apart from those of all other clusters.
///
/// It is part of the identifier of every key, and thereby of everything that is hashed.
/// A validator with the same seed in two clusters thus has unrelated keys in the two,
/// and signing in both never makes one key sign two messages.
/// Nor does work spent attacking the keys of one cluster carry over to another.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AxClusterTag([u8; CLUSTER_TAG_BYTES]);

impl AxClusterTag {
    /// Creates the tag of the cluster with the given identifier.
    ///
    /// The tag is the first 11 bytes of the identifier. So the identifier has to be
    /// a hash, such as that of the cluster's genesis block, for clusters to differ there.
    #[must_use]
    pub const fn new(cluster_id: &[u8; 32]) -> Self {
        let tag = cluster_id.first_chunk();
        Self(*tag.expect("identifier is longer than the tag"))
    }
}

/// Identifies one of a validator's one-time keys among all keys of all validators
/// of all clusters.
///
/// It holds validator, slot and key index in full, so no two keys of a cluster share
/// an identifier.
fn key_id(cluster: AxClusterTag, validator: ValidatorIndex, slot: Slot, key_index: u8) -> KeyId {
    let mut id = [0; KEY_ID_BYTES];
    let (tag, rest) = id.split_at_mut(CLUSTER_TAG_BYTES);
    tag.copy_from_slice(&cluster.0);
    rest[..8].copy_from_slice(&validator.inner().to_le_bytes());
    rest[8..16].copy_from_slice(&slot.inner().to_le_bytes());
    rest[16] = key_index;
    KeyId(id)
}

/// Derives the public key of one of a validator's one-time keys.
///
/// `positions` are those of the validator, which decide how many symbols
/// its key for the notarization approval signs.
fn public_key(
    seed: &Seed,
    cluster: AxClusterTag,
    validator: ValidatorIndex,
    slot: Slot,
    key_index: u8,
    positions: &PositionRange,
) -> HashValue {
    let key = key_id(cluster, validator, slot, key_index);
    if key_index == NOTAR_APPROVAL_KEY {
        coded::public_key(seed, key, positions)
    } else if key_index < BLOCK_KEYS_PER_SLOT {
        wots::public_key(seed, key)
    } else {
        wots::commitment(key, &wots::preimage(seed, key))
    }
}

/// An Ax signature of a vote or approval.
///
/// The signed message is not part of the signature. It consists of the signer, the slot,
/// the kind of message, and for messages about a block, the block hash.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AxSignature {
    /// Which of the signer's keys of the slot signed.
    key_index: u8,
    body: AxSignatureBody,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum AxSignatureBody {
    /// One-time signature of a block hash.
    Block(Box<wots::Signature>),
    /// Coded one-time signature of a block hash.
    Coded(coded::Signature),
    /// Preimage of the public key, for messages that are determined by their key.
    Preimage(HashValue),
}

// NOTE: Serialized as the key index followed by the body, without a tag for the kind
// of body, as that follows from the key index.

// SAFETY: `TYPE_META` is the default `Dynamic`, which carries no obligation.
// `size_of` returns exactly the bytes `write` produces:
// one for the key index, then the one-time signature, the coded one or the preimage.
unsafe impl<C: Config> SchemaWrite<C> for AxSignature {
    type Src = Self;

    fn size_of(src: &Self::Src) -> wincode::WriteResult<usize> {
        let body = match &src.body {
            AxSignatureBody::Block(signature) => {
                <wots::Signature as SchemaWrite<C>>::size_of(signature)?
            }
            AxSignatureBody::Coded(signature) => {
                <coded::Signature as SchemaWrite<C>>::size_of(signature)?
            }
            AxSignatureBody::Preimage(preimage) => preimage.len(),
        };
        Ok(1 + body)
    }

    fn write(mut writer: impl wincode::io::Writer, src: &Self::Src) -> wincode::WriteResult<()> {
        writer.write(&[src.key_index])?;
        match &src.body {
            AxSignatureBody::Block(signature) => {
                <wots::Signature as SchemaWrite<C>>::write(writer, signature)
            }
            AxSignatureBody::Coded(signature) => {
                <coded::Signature as SchemaWrite<C>>::write(writer, signature)
            }
            AxSignatureBody::Preimage(preimage) => Ok(writer.write(preimage)?),
        }
    }
}

// SAFETY: `TYPE_META` is the default `Dynamic`, which carries no obligation.
// `read` writes `dst` only via the single `dst.write(...)` on its `Ok` path;
// every `?` and the early return give `Err` before `dst` is touched.
unsafe impl<'de, C: Config> SchemaRead<'de, C> for AxSignature {
    type Dst = Self;

    fn read(
        mut reader: impl wincode::io::Reader<'de>,
        dst: &mut MaybeUninit<Self::Dst>,
    ) -> wincode::ReadResult<()> {
        let key_index = reader.take_byte()?;
        let body = if key_index == NOTAR_APPROVAL_KEY {
            AxSignatureBody::Coded(<coded::Signature as SchemaRead<'de, C>>::get(&mut reader)?)
        } else if key_index < BLOCK_KEYS_PER_SLOT {
            let signature = <wots::Signature as SchemaRead<'de, C>>::get(&mut reader)?;
            AxSignatureBody::Block(Box::new(signature))
        } else if usize::from(key_index) < KEYS_PER_SLOT {
            AxSignatureBody::Preimage(reader.take_array()?)
        } else {
            return Err(wincode::ReadError::Custom("Ax key index out of range"));
        };
        dst.write(Self { key_index, body });
        Ok(())
    }
}

/// Different errors returned from [`AxSignature::verify`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum AxSignatureError {
    /// The public keys of the signer for the slot are not known.
    #[error("public keys of the signer for the slot are not known")]
    UnknownPublicKeys,
    /// The signature is not the signer's signature of the message for the slot.
    #[error("invalid signature on the message")]
    InvalidSignature,
}

impl AxSignature {
    /// Verifies that this is the signer's signature of the message for the slot.
    ///
    /// # Errors
    ///
    /// - [`AxSignatureError::UnknownPublicKeys`] if `keys` does not hold the signer's
    ///   public keys for `slot`, be it that they were not received, that the signer is
    ///   not a validator of the epoch, or that `slot` is not in the epoch of `keys`.
    /// - [`AxSignatureError::InvalidSignature`] if the signature is not valid.
    pub fn verify(
        &self,
        keys: &AxEpochKeys,
        signer: ValidatorIndex,
        slot: Slot,
        message: AxMessage,
    ) -> Result<(), AxSignatureError> {
        if !message.key_indices().contains(&self.key_index) {
            return Err(AxSignatureError::InvalidSignature);
        }
        let public_key = keys
            .public_key(signer, slot, self.key_index)
            .ok_or(AxSignatureError::UnknownPublicKeys)?;
        let key = key_id(keys.roots.cluster, signer, slot, self.key_index);
        let valid = match (&self.body, message.block_hash()) {
            (AxSignatureBody::Block(signature), Some(block_hash)) => {
                wots::verify(&public_key, key, block_hash, signature)
            }
            (AxSignatureBody::Coded(signature), Some(block_hash)) => {
                let positions = keys.positions().of(signer);
                let positions = positions.ok_or(AxSignatureError::UnknownPublicKeys)?;
                coded::verify(&public_key, key, block_hash, positions, signature)
            }
            (AxSignatureBody::Preimage(preimage), None) => {
                wots::commitment(key, preimage) == public_key
            }
            _ => false,
        };
        if valid {
            Ok(())
        } else {
            Err(AxSignatureError::InvalidSignature)
        }
    }
}

/// One-time public keys of one validator for all slots of one epoch.
///
/// This is what a validator sends to all others before the epoch.
pub struct EpochPublicKeys {
    /// Public keys by slot within the epoch, of at least one slot.
    slots: Vec<[HashValue; KEYS_PER_SLOT]>,
}

impl EpochPublicKeys {
    /// Derives the public keys of a validator from its secret seed,
    /// for the epoch of `num_slots` slots starting at `first_slot`.
    fn generate(
        seed: &Seed,
        cluster: AxClusterTag,
        validator: ValidatorIndex,
        first_slot: Slot,
        num_slots: u64,
        positions: &PositionRange,
    ) -> Self {
        assert!(num_slots > 0);
        let slot_keys = |offset: u64| {
            let slot = Slot::new(first_slot.inner() + offset);
            std::array::from_fn(|key_index| {
                public_key(seed, cluster, validator, slot, key_index as u8, positions)
            })
        };
        let threads = std::thread::available_parallelism().map_or(1, usize::from) as u64;
        let per_thread = num_slots.div_ceil(threads).max(1);
        let slots = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..num_slots)
                .step_by(per_thread as usize)
                .map(|start| {
                    let end = (start + per_thread).min(num_slots);
                    scope.spawn(move || (start..end).map(slot_keys).collect::<Vec<_>>())
                })
                .collect();
            let chunks = handles.into_iter().map(|handle| {
                handle
                    .join()
                    .expect("key generation does not panic, it only hashes")
            });
            chunks.flatten().collect()
        });
        Self { slots }
    }

    /// Returns the root of the Merkle tree over all public keys, with one leaf per slot.
    ///
    /// This is what a validator commits to on chain before the epoch,
    /// so that others can check the public keys they received from it.
    ///
    /// NOTE: This is a full-length hash, unlike the hash values of the one-time signatures.
    /// Those only have to withstand the search for a preimage. Here, the validator choosing
    /// the public keys must not find two sets of them with the same root, a collision,
    /// or it could have different validators hold different public keys for it.
    #[must_use]
    pub fn root(&self) -> Hash {
        let leaves: Vec<&[u8]> = self.slots.iter().map(|keys| keys.as_flattened()).collect();
        MerkleTree::<&[u8], Hash, Vec<Hash>>::new(&leaves).get_root()
    }
}

/// Roots of the one-time public keys of all validators for one epoch.
///
/// This is what the validators committed to on chain before the epoch,
/// so it is the same for all validators, like the validator set of the epoch.
/// With it come the positions of the validators, which follow from their stakes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AxEpochRoots {
    /// The cluster the epoch is of.
    cluster: AxClusterTag,
    /// First slot of the epoch.
    first_slot: Slot,
    /// Number of slots of the epoch.
    num_slots: u64,
    /// Root of each validator's public keys, see [`EpochPublicKeys::root`].
    roots: Vec<Hash>,
    /// Which symbols each validator signs in a notarization approval.
    positions: Positions,
}

impl AxEpochRoots {
    /// Creates the roots for the epoch of `num_slots` slots starting at `first_slot`
    /// in the given cluster.
    ///
    /// `roots` holds the root of each validator's public keys, in order of validator index.
    /// `positions` are the positions of the same validators.
    ///
    /// # Panics
    ///
    /// Panics if there is not exactly one root per validator that has positions.
    #[must_use]
    pub const fn new(
        cluster: AxClusterTag,
        first_slot: Slot,
        num_slots: u64,
        roots: Vec<Hash>,
        positions: Positions,
    ) -> Self {
        assert!(roots.len() == positions.num_validators());
        Self {
            cluster,
            first_slot,
            num_slots,
            roots,
            positions,
        }
    }

    /// Returns the number of validators there is a root for.
    #[must_use]
    pub const fn num_validators(&self) -> usize {
        self.roots.len()
    }

    /// Returns the positions of the validators of the epoch.
    #[must_use]
    pub const fn positions(&self) -> &Positions {
        &self.positions
    }
}

/// Different errors returned from [`AxEpochKeys::insert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum AxKeysError {
    /// The validator has no root for the epoch.
    #[error("validator has no root for the epoch")]
    UnknownValidator,
    /// The public keys are not for exactly the slots of the epoch.
    #[error("public keys do not cover the slots of the epoch")]
    WrongNumberOfSlots,
    /// The public keys do not hash to the root the validator committed to.
    #[error("public keys do not match the root of the validator")]
    RootMismatch,
}

/// The one-time public keys of all validators for one epoch, as held by one validator.
///
/// It starts out without any public keys. Those are added as the validator receives them,
/// see [`AxEpochKeys::insert`]. Until then, signatures of their owner do not verify.
#[derive(Clone)]
pub struct AxEpochKeys {
    /// What the public keys are checked against.
    roots: Arc<AxEpochRoots>,
    /// Public keys received so far, by validator.
    keys: Vec<OnceLock<Arc<EpochPublicKeys>>>,
}

impl AxEpochKeys {
    /// Creates an empty set of public keys for the epoch with the given roots.
    #[must_use]
    pub fn new(roots: Arc<AxEpochRoots>) -> Self {
        let keys = roots.roots.iter().map(|_| OnceLock::new()).collect();
        Self { roots, keys }
    }

    /// Stores the public keys received from a validator.
    ///
    /// If public keys of that validator are stored already, those are kept.
    ///
    /// # Errors
    ///
    /// - [`AxKeysError::UnknownValidator`] if there is no root for the validator.
    /// - [`AxKeysError::WrongNumberOfSlots`] if `keys` are not for exactly the slots of
    ///   the epoch.
    /// - [`AxKeysError::RootMismatch`] if `keys` do not hash to the root of the validator.
    pub fn insert(
        &self,
        validator: ValidatorIndex,
        keys: Arc<EpochPublicKeys>,
    ) -> Result<(), AxKeysError> {
        let index = validator.as_usize();
        let (Some(root), Some(stored)) = (self.roots.roots.get(index), self.keys.get(index)) else {
            return Err(AxKeysError::UnknownValidator);
        };
        // cheap to tell, unlike a mismatch of the root
        if keys.slots.len() as u64 != self.roots.num_slots {
            return Err(AxKeysError::WrongNumberOfSlots);
        }
        if &keys.root() != root {
            return Err(AxKeysError::RootMismatch);
        }
        stored.get_or_init(|| keys);
        Ok(())
    }

    /// Returns the positions of the validators of the epoch.
    ///
    /// A signer needs them to sign a notarization approval, see [`AxSigner::sign`].
    #[must_use]
    pub fn positions(&self) -> &Positions {
        &self.roots.positions
    }

    /// Looks up one of a validator's one-time public keys.
    fn public_key(
        &self,
        validator: ValidatorIndex,
        slot: Slot,
        key_index: u8,
    ) -> Option<HashValue> {
        let keys = self.keys.get(validator.as_usize())?.get()?;
        let offset = slot.inner().checked_sub(self.roots.first_slot.inner())?;
        let slot_keys = keys.slots.get(offset as usize)?;
        slot_keys.get(usize::from(key_index)).copied()
    }
}

impl std::fmt::Debug for AxEpochKeys {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let received = self.keys.iter().filter(|keys| keys.get().is_some());
        f.debug_struct("AxEpochKeys")
            .field("first_slot", &self.roots.first_slot)
            .field("num_slots", &self.roots.num_slots)
            .field("validators", &self.keys.len())
            .field("received", &received.count())
            .finish()
    }
}

/// Signs votes and approvals of one validator with Ax.
///
/// All one-time keys are derived from a secret seed.
/// The signer remembers which message each key signed, and never has
/// a key sign a second message, see [`AxSigner::sign`].
pub struct AxSigner {
    /// Secret all one-time keys are derived from.
    seed: Seed,
    /// The cluster this signs in.
    cluster: AxClusterTag,
    /// The validator this signs for.
    validator: ValidatorIndex,
    state: Mutex<SignerState>,
}

#[derive(Default)]
struct SignerState {
    /// The block hash every used key signed, all zero for keys that sign no block.
    ///
    /// Only covers slots from [`Self::first_signable_slot`] on.
    used: BTreeMap<(Slot, u8), [u8; 32]>,
    /// First slot that can still be signed for, never decreases.
    ///
    /// Which keys of earlier slots were used is forgotten, so nothing is signed for them.
    first_signable_slot: Slot,
}

/// Number of slots for which used keys are remembered.
///
/// Older slots are long decided. [`AxSigner::sign`] refuses to sign for them.
pub const USED_KEYS_RETENTION_SLOTS: u64 = 4096;

impl AxSigner {
    /// Creates a signer for the validator in the given cluster,
    /// deriving all its keys from `seed`.
    #[must_use]
    pub fn new(seed: [u8; 32], cluster: AxClusterTag, validator: ValidatorIndex) -> Self {
        Self {
            seed: Seed(seed),
            cluster,
            validator,
            state: Mutex::new(SignerState::default()),
        }
    }

    /// Derives the public keys for the epoch of `num_slots` slots starting at `first_slot`.
    ///
    /// Others need them to verify what this signer signs for the slots of that epoch.
    /// `positions` are the positions of the validators of that epoch.
    ///
    /// This is expensive, about 0.4 ms per slot on a single core.
    /// The work is spread over all available cores.
    ///
    /// # Panics
    ///
    /// Panics if `num_slots` is zero, or if `positions` holds none for this validator.
    #[must_use]
    pub fn epoch_public_keys(
        &self,
        first_slot: Slot,
        num_slots: u64,
        positions: &Positions,
    ) -> EpochPublicKeys {
        let Self {
            seed,
            cluster,
            validator,
            ..
        } = self;
        let positions = positions
            .of(*validator)
            .expect("signer is a validator of the epoch");
        EpochPublicKeys::generate(seed, *cluster, *validator, first_slot, num_slots, positions)
    }

    /// Signs a message for the given slot.
    ///
    /// `positions` are the positions of the validators of the epoch of that slot,
    /// the ones the public keys of that epoch were derived with.
    ///
    /// Signing the same message again gives the same signature.
    ///
    /// Returns `None` if all keys for this kind of message already signed other messages
    /// in this slot. A correct validator never gets there, as it never sends that many
    /// different messages of one kind in a slot.
    ///
    /// Also returns `None` for slots more than [`USED_KEYS_RETENTION_SLOTS`] before the
    /// highest slot signed for so far, as it is no longer known which of their keys were used.
    /// And it returns `None` if `positions` holds none for this validator.
    #[must_use]
    pub fn sign(
        &self,
        slot: Slot,
        message: AxMessage,
        positions: &Positions,
    ) -> Option<AxSignature> {
        let positions = positions.of(self.validator)?;
        // pick the key that already signed this message, or else the first unused one
        let signed_hash = message.block_hash().copied().unwrap_or_default();
        let key_index = {
            let mut state = self.state.lock();
            if slot < state.first_signable_slot {
                return None;
            }
            let mut indices = message.key_indices();
            let key_index = indices.find(|index| {
                let signed = state.used.get(&(slot, *index));
                signed.is_none_or(|signed| *signed == signed_hash)
            })?;
            state.used.insert((slot, key_index), signed_hash);
            // forget old slots, and with that give up signing for them for good
            let oldest = Slot::new(slot.inner().saturating_sub(USED_KEYS_RETENTION_SLOTS));
            if oldest > state.first_signable_slot {
                state.first_signable_slot = oldest;
                state.used = state.used.split_off(&(oldest, 0));
            }
            key_index
        };

        let key = key_id(self.cluster, self.validator, slot, key_index);
        let body = match message.block_hash() {
            Some(block_hash) if key_index == NOTAR_APPROVAL_KEY => {
                AxSignatureBody::Coded(coded::sign(&self.seed, key, block_hash, positions))
            }
            Some(block_hash) => {
                AxSignatureBody::Block(Box::new(wots::sign(&self.seed, key, block_hash)))
            }
            None => AxSignatureBody::Preimage(wots::preimage(&self.seed, key)),
        };
        Some(AxSignature { key_index, body })
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::wots::HASH_BYTES;
    use super::*;
    use crate::Stake;

    const SLOTS_PER_EPOCH: u64 = 4;
    const CLUSTER: AxClusterTag = AxClusterTag::new(&[42; 32]);

    fn signer(validator: u64) -> AxSigner {
        let seed = [validator as u8 + 1; 32];
        AxSigner::new(seed, CLUSTER, ValidatorIndex::new(validator))
    }

    // positions of validators with the given stakes
    fn positions(stakes: &[u64]) -> Positions {
        let stakes: Vec<Stake> = stakes.iter().copied().map(Stake::new).collect();
        Positions::new(&stakes)
    }

    fn public_keys(
        signer: &AxSigner,
        first_slot: Slot,
        positions: &Positions,
    ) -> Arc<EpochPublicKeys> {
        Arc::new(signer.epoch_public_keys(first_slot, SLOTS_PER_EPOCH, positions))
    }

    // what happens before an epoch: all signers, in order of validator index and with the
    // given stakes, derive their public keys and commit to the roots,
    // then a validator receives all of the public keys
    fn exchange_with_stakes(
        signers: &[&AxSigner],
        stakes: &[u64],
        first_slot: Slot,
    ) -> AxEpochKeys {
        let positions = positions(stakes);
        let public_keys = signers
            .iter()
            .map(|s| public_keys(s, first_slot, &positions));
        let public_keys: Vec<_> = public_keys.collect();
        let roots = public_keys.iter().map(|keys| keys.root()).collect();
        let roots = AxEpochRoots::new(CLUSTER, first_slot, SLOTS_PER_EPOCH, roots, positions);
        let keys = AxEpochKeys::new(Arc::new(roots));
        for (validator, public_keys) in public_keys.into_iter().enumerate() {
            let validator = ValidatorIndex::new(validator as u64);
            keys.insert(validator, public_keys).unwrap();
        }
        keys
    }

    // the same for signers of equal stake
    fn exchange(signers: &[&AxSigner], first_slot: Slot) -> AxEpochKeys {
        exchange_with_stakes(signers, &vec![1; signers.len()], first_slot)
    }

    fn setup() -> (AxEpochKeys, AxSigner) {
        let signer = signer(0);
        let keys = exchange(&[&signer], Slot::new(0));
        (keys, signer)
    }

    // one message of every kind, those about a block being about the one with the given hash
    fn all_messages(block_hash: [u8; 32]) -> [AxMessage; 9] {
        [
            AxMessage::NotarVote(block_hash),
            AxMessage::NotarFallbackVote(block_hash),
            AxMessage::NotarApproval(block_hash),
            AxMessage::NotarFallbackApproval(block_hash),
            AxMessage::SkipVote,
            AxMessage::SkipFallbackVote,
            AxMessage::SkipApproval,
            AxMessage::FinalVote,
            AxMessage::FinalApproval,
        ]
    }

    const INVALID: Result<(), AxSignatureError> = Err(AxSignatureError::InvalidSignature);
    const UNKNOWN: Result<(), AxSignatureError> = Err(AxSignatureError::UnknownPublicKeys);

    #[test]
    fn key_indices_partition_slot_keys() {
        let messages = all_messages([7; 32]);
        let indices = messages.iter().flat_map(AxMessage::key_indices);
        let expected: Vec<u8> = (0..KEYS_PER_SLOT as u8).collect();
        assert_eq!(indices.collect::<Vec<_>>(), expected);
        for message in messages {
            let block_keys = message.key_indices().end <= BLOCK_KEYS_PER_SLOT;
            assert_eq!(message.block_hash().is_some(), block_keys);
        }
    }

    #[test]
    fn sign_and_verify_all_messages() {
        let (keys, signer) = setup();
        let positions = keys.positions();
        let v = ValidatorIndex::new(0);
        let slot = Slot::new(1);
        for message in all_messages([7; 32]) {
            let sig = signer.sign(slot, message, positions).unwrap();
            assert_eq!(sig.verify(&keys, v, slot, message), Ok(()));

            // as another kind of message or about another block, for another slot or signer
            let others = all_messages([7; 32])
                .into_iter()
                .chain(all_messages([8; 32]));
            for other in others.filter(|other| *other != message) {
                assert_eq!(sig.verify(&keys, v, slot, other), INVALID);
            }
            assert_eq!(sig.verify(&keys, v, slot.next(), message), INVALID);
            let other = ValidatorIndex::new(1);
            assert_eq!(sig.verify(&keys, other, slot, message), UNKNOWN);
        }
    }

    #[test]
    fn signature_serialization() {
        let (keys, signer) = setup();
        let positions = keys.positions();
        let v = ValidatorIndex::new(0);
        let slot = Slot::new(1);
        for message in all_messages([7; 32]) {
            let sig = signer.sign(slot, message, positions).unwrap();
            let bytes = crate::serialize(&sig);
            // nothing but the key index on top of the one-time signature or the preimage;
            // the coded signature of the whole hash comes with its number of chains
            let body = match message {
                AxMessage::NotarApproval(_) => 1 + coded::MAX_CHAINS * HASH_BYTES,
                _ if message.block_hash().is_some() => wots::SIGNATURE_BYTES,
                _ => HASH_BYTES,
            };
            assert_eq!(bytes.len(), 1 + body);
            assert_eq!(wincode::deserialize::<AxSignature>(&bytes).unwrap(), sig);

            // the key index tells which kind of signature follows, if it is one of a slot's keys
            for key_index in 0..=u8::MAX {
                let mut bytes = bytes.clone();
                bytes[0] = key_index;
                let parsed = wincode::deserialize::<AxSignature>(&bytes);
                if usize::from(key_index) >= KEYS_PER_SLOT {
                    parsed.unwrap_err();
                } else if let Ok(other) = parsed {
                    let valid = other.verify(&keys, v, slot, message).is_ok();
                    assert_eq!(valid, key_index == sig.key_index);
                }
            }
        }
    }

    #[test]
    fn keys_are_never_reused() {
        let (keys, signer) = setup();
        let positions = keys.positions();
        let v = ValidatorIndex::new(0);
        let slot = Slot::new(1);

        // one notar vote per slot, signing it again is fine
        let first = signer
            .sign(slot, AxMessage::NotarVote([1; 32]), positions)
            .unwrap();
        let again = signer.sign(slot, AxMessage::NotarVote([1; 32]), positions);
        assert_eq!(again, Some(first));
        assert_eq!(
            signer.sign(slot, AxMessage::NotarVote([2; 32]), positions),
            None
        );
        // other slots have their own key
        let next_slot = signer.sign(slot.next(), AxMessage::NotarVote([2; 32]), positions);
        assert!(next_slot.is_some());

        // three notar-fallback votes per slot, each with its own key
        let mut sigs = Vec::new();
        for block in 1..=3 {
            let message = AxMessage::NotarFallbackVote([block; 32]);
            let sig = signer.sign(slot, message, positions).unwrap();
            assert_eq!(sig.verify(&keys, v, slot, message), Ok(()));
            sigs.push(sig);
        }
        let key_indices: BTreeSet<u8> = sigs.iter().map(|sig| sig.key_index).collect();
        assert_eq!(key_indices.len(), 3);
        let fourth = signer.sign(slot, AxMessage::NotarFallbackVote([4; 32]), positions);
        assert_eq!(fourth, None);
        // signing one of them again uses the same key as before
        let again = signer.sign(slot, AxMessage::NotarFallbackVote([2; 32]), positions);
        assert_eq!(again.as_ref(), Some(&sigs[1]));

        // four notar-fallback approvals
        for block in 1..=4 {
            let sig = signer.sign(
                slot,
                AxMessage::NotarFallbackApproval([block; 32]),
                positions,
            );
            assert!(sig.is_some());
        }
        let fifth = signer.sign(slot, AxMessage::NotarFallbackApproval([5; 32]), positions);
        assert_eq!(fifth, None);
    }

    #[test]
    fn validators_have_different_keys() {
        let (signer0, signer1) = (signer(0), signer(1));
        let keys = exchange(&[&signer0, &signer1], Slot::new(0));
        let positions = keys.positions();
        let (v0, v1) = (ValidatorIndex::new(0), ValidatorIndex::new(1));
        let slot = Slot::new(1);
        let sig0 = signer0.sign(slot, AxMessage::FinalVote, positions).unwrap();
        let sig1 = signer1.sign(slot, AxMessage::FinalVote, positions).unwrap();
        assert_eq!(sig0.verify(&keys, v0, slot, AxMessage::FinalVote), Ok(()));
        assert_eq!(sig1.verify(&keys, v1, slot, AxMessage::FinalVote), Ok(()));
        assert_eq!(sig0.verify(&keys, v1, slot, AxMessage::FinalVote), INVALID);
        assert_ne!(keys.roots.roots[0], keys.roots.roots[1]);
    }

    #[test]
    fn clusters_have_different_keys() {
        // the same seed and validator index in two clusters
        let (seed, v, first_slot) = ([1; 32], ValidatorIndex::new(0), Slot::new(0));
        let other_cluster = AxClusterTag::new(&[43; 32]);
        let signer = AxSigner::new(seed, CLUSTER, v);
        let other_signer = AxSigner::new(seed, other_cluster, v);
        let keys = exchange(&[&signer], first_slot);
        let positions = keys.positions();
        let in_other_cluster = |public_keys: Arc<EpochPublicKeys>| {
            let roots = vec![public_keys.root()];
            let positions = positions.clone();
            let roots =
                AxEpochRoots::new(other_cluster, first_slot, SLOTS_PER_EPOCH, roots, positions);
            let keys = AxEpochKeys::new(Arc::new(roots));
            keys.insert(v, public_keys).unwrap();
            keys
        };
        let other_keys = in_other_cluster(public_keys(&other_signer, first_slot, positions));
        // a validator that commits to its public keys of one cluster in the other one
        let same_keys = in_other_cluster(public_keys(&signer, first_slot, positions));

        let slot = Slot::new(1);
        for message in all_messages([7; 32]) {
            let sig = signer.sign(slot, message, positions).unwrap();
            assert_eq!(sig.verify(&keys, v, slot, message), Ok(()));
            assert_eq!(sig.verify(&other_keys, v, slot, message), INVALID);
            assert_eq!(sig.verify(&same_keys, v, slot, message), INVALID);

            // signing in both clusters reveals nothing of one key twice
            let other_sig = other_signer.sign(slot, message, positions).unwrap();
            assert_eq!(other_sig.verify(&other_keys, v, slot, message), Ok(()));
            assert_ne!(other_sig, sig);
        }
    }

    #[test]
    fn cluster_tag_is_the_start_of_the_identifier() {
        let mut cluster_id = [42; 32];
        cluster_id[CLUSTER_TAG_BYTES] = 0;
        assert_eq!(AxClusterTag::new(&cluster_id), CLUSTER);
        cluster_id[CLUSTER_TAG_BYTES - 1] = 0;
        assert_ne!(AxClusterTag::new(&cluster_id), CLUSTER);
    }

    #[test]
    fn notar_approvals_sign_more_with_more_stake() {
        // 97% of the stake, 2%, and two validators that share a position with 0.4% together
        let stakes = [485, 10, 1, 1, 1, 1, 1];
        let signers: Vec<AxSigner> = (0..stakes.len() as u64).map(signer).collect();
        let keys = exchange_with_stakes(&signers.iter().collect::<Vec<_>>(), &stakes, Slot::new(0));
        let positions = keys.positions();
        let symbols = |v: u64| positions.of(ValidatorIndex::new(v)).unwrap().num_symbols();
        assert_eq!([0, 1, 2, 3].map(symbols), [coded::DIMENSION, 5, 1, 1]);
        assert_eq!(
            positions.of(ValidatorIndex::new(2)),
            positions.of(ValidatorIndex::new(3))
        );

        let slot = Slot::new(1);
        let message = AxMessage::NotarApproval([7; 32]);
        let mut sizes = Vec::new();
        for (v, signer) in (0..).map(ValidatorIndex::new).zip(&signers) {
            let sig = signer.sign(slot, message, positions).unwrap();
            assert_eq!(sig.verify(&keys, v, slot, message), Ok(()));
            let bytes = crate::serialize(&sig);
            assert_eq!(wincode::deserialize::<AxSignature>(&bytes).unwrap(), sig);
            sizes.push(bytes.len());

            // not as that of another validator, not even one that signs the same symbol
            for other in (0..stakes.len() as u64).map(ValidatorIndex::new) {
                let expected = if other == v { Ok(()) } else { INVALID };
                assert_eq!(sig.verify(&keys, other, slot, message), expected);
            }
            // a key that signed for one block does not sign for another one
            assert_eq!(
                signer.sign(slot, AxMessage::NotarApproval([8; 32]), positions),
                None
            );
        }
        // key index and number of chains, then one hash value per chain
        let size = |chains: usize| 2 + chains * HASH_BYTES;
        assert_eq!(
            sizes[..4],
            [size(coded::MAX_CHAINS), size(12), size(4), size(4)]
        );
    }

    #[test]
    fn signing_needs_positions() {
        let (keys, signer) = setup();
        let stranger = AxSigner::new([9; 32], CLUSTER, ValidatorIndex::new(1));
        let slot = Slot::new(1);
        for message in all_messages([7; 32]) {
            assert!(signer.sign(slot, message, keys.positions()).is_some());
            assert_eq!(stranger.sign(slot, message, keys.positions()), None);
        }
    }

    #[test]
    fn epochs_have_different_keys() {
        let (keys, signer) = setup();
        let positions = keys.positions();
        let v = ValidatorIndex::new(0);
        let far_slot = Slot::new(5 * SLOTS_PER_EPOCH + 1);
        let sig = signer
            .sign(far_slot, AxMessage::SkipVote, positions)
            .unwrap();
        // the public keys of the first epoch are of no use for the slots of a later one
        assert_eq!(sig.verify(&keys, v, far_slot, AxMessage::SkipVote), UNKNOWN);

        let far_keys = exchange(&[&signer], Slot::new(5 * SLOTS_PER_EPOCH));
        assert_eq!(
            sig.verify(&far_keys, v, far_slot, AxMessage::SkipVote),
            Ok(())
        );
        assert_ne!(far_keys.roots.roots, keys.roots.roots);
        // nor are those of the later epoch for the slots before and after it
        for slot in [Slot::new(1), Slot::new(6 * SLOTS_PER_EPOCH)] {
            let sig = signer.sign(slot, AxMessage::SkipVote, positions).unwrap();
            assert_eq!(sig.verify(&far_keys, v, slot, AxMessage::SkipVote), UNKNOWN);
        }
    }

    #[test]
    fn unknown_keys_do_not_verify() {
        let (signer0, signer1) = (signer(0), signer(1));
        let first_slot = Slot::new(0);
        let positions = &positions(&[1, 1]);
        let (keys0, keys1) = (
            public_keys(&signer0, first_slot, positions),
            public_keys(&signer1, first_slot, positions),
        );
        let roots = vec![keys0.root(), keys1.root()];
        let roots = AxEpochRoots::new(
            CLUSTER,
            first_slot,
            SLOTS_PER_EPOCH,
            roots,
            positions.clone(),
        );
        let keys = AxEpochKeys::new(Arc::new(roots));
        let (v0, v1) = (ValidatorIndex::new(0), ValidatorIndex::new(1));
        let slot = Slot::new(1);
        let sig = signer0.sign(slot, AxMessage::SkipVote, positions).unwrap();

        // not until the public keys of the signer were received, whoever else's were
        assert_eq!(sig.verify(&keys, v0, slot, AxMessage::SkipVote), UNKNOWN);
        keys.insert(v1, keys1).unwrap();
        assert_eq!(sig.verify(&keys, v0, slot, AxMessage::SkipVote), UNKNOWN);
        keys.insert(v0, keys0).unwrap();
        assert_eq!(sig.verify(&keys, v0, slot, AxMessage::SkipVote), Ok(()));
        // and never for a validator that is not part of the epoch
        let stranger = ValidatorIndex::new(9);
        assert_eq!(
            sig.verify(&keys, stranger, slot, AxMessage::SkipVote),
            UNKNOWN
        );
    }

    #[test]
    fn public_keys_are_checked_against_root() {
        let (signer0, signer1) = (signer(0), signer(1));
        let first_slot = Slot::new(0);
        let positions = &positions(&[1, 1]);
        let (keys0, keys1) = (
            public_keys(&signer0, first_slot, positions),
            public_keys(&signer1, first_slot, positions),
        );
        let roots = vec![keys0.root(), keys1.root()];
        let roots = AxEpochRoots::new(
            CLUSTER,
            first_slot,
            SLOTS_PER_EPOCH,
            roots,
            positions.clone(),
        );
        let keys = AxEpochKeys::new(Arc::new(roots));
        let (v0, v1) = (ValidatorIndex::new(0), ValidatorIndex::new(1));

        // public keys of another validator, of another epoch, or for a validator without root
        let mismatch = Err(AxKeysError::RootMismatch);
        assert_eq!(keys.insert(v0, Arc::clone(&keys1)), mismatch);
        let next_epoch = public_keys(&signer0, Slot::new(SLOTS_PER_EPOCH), positions);
        assert_eq!(keys.insert(v0, next_epoch), mismatch);
        let stranger = ValidatorIndex::new(2);
        let unknown = Err(AxKeysError::UnknownValidator);
        assert_eq!(keys.insert(stranger, Arc::clone(&keys0)), unknown);

        // the right ones, also when they are received again
        assert_eq!(keys.insert(v0, Arc::clone(&keys0)), Ok(()));
        assert_eq!(keys.insert(v0, keys0), Ok(()));
        assert_eq!(keys.insert(v1, keys1), Ok(()));
    }

    #[test]
    fn public_keys_have_to_cover_the_epoch() {
        // neither a slot too few nor one too many, not even a copy of the last one,
        // which a Merkle tree that pairs an odd node out with itself would not notice
        let signer = signer(0);
        let positions = positions(&[1]);
        let odd = signer.epoch_public_keys(Slot::new(0), 3, &positions);
        let mut slots = odd.slots.clone();
        slots.push(odd.slots[2]);
        let padded = EpochPublicKeys { slots };
        assert_ne!(padded.root(), odd.root());
        let short = signer.epoch_public_keys(Slot::new(0), 2, &positions);
        assert_ne!(short.root(), odd.root());

        let roots = AxEpochRoots::new(CLUSTER, Slot::new(0), 3, vec![odd.root()], positions);
        let keys = AxEpochKeys::new(Arc::new(roots));
        let v = ValidatorIndex::new(0);
        let wrong = Err(AxKeysError::WrongNumberOfSlots);
        assert_eq!(keys.insert(v, Arc::new(padded)), wrong);
        assert_eq!(keys.insert(v, Arc::new(short)), wrong);
        assert_eq!(keys.insert(v, Arc::new(odd)), Ok(()));
    }

    #[test]
    fn forgotten_slots_are_never_signed_for() {
        let (keys, signer) = setup();
        let positions = keys.positions();
        let (old, recent) = (Slot::new(1), Slot::new(10));
        let far = Slot::new(recent.inner() + USED_KEYS_RETENTION_SLOTS);
        let first = signer.sign(old, AxMessage::NotarVote([1; 32]), positions);
        assert!(first.is_some());

        // signing far ahead forgets which keys of the old slot were used,
        // so not even the same message is signed for it again
        assert!(signer.sign(far, AxMessage::SkipVote, positions).is_some());
        assert_eq!(
            signer.sign(old, AxMessage::NotarVote([2; 32]), positions),
            None
        );
        assert_eq!(
            signer.sign(old, AxMessage::NotarVote([1; 32]), positions),
            None
        );
        assert_eq!(signer.sign(old, AxMessage::SkipVote, positions), None);

        // slots within the retention window are unaffected, and so are later ones
        let first = signer.sign(recent, AxMessage::NotarVote([1; 32]), positions);
        assert!(first.is_some());
        assert_eq!(
            signer.sign(recent, AxMessage::NotarVote([2; 32]), positions),
            None
        );
        // going back to an earlier slot does not bring forgotten slots back
        assert_eq!(signer.sign(old, AxMessage::FinalVote, positions), None);
    }
}
