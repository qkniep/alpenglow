// Copyright (c) Anza Technology, Inc.
// SPDX-License-Identifier: Apache-2.0

//! Ax ("Alpenglow XMSS"), the hash-based signature scheme of Quantumglow.
//!
//! Ax integrates one-time signatures (see [`super::wots`]) with the consensus protocol:
//! - Every validator has [`KEYS_PER_SLOT`] one-time keys for each slot of an epoch,
//!   one for every message a correct validator may sign in that slot.
//!   Which key signs a message follows from the message, see [`KeyUse`].
//!   Never signing two messages with one key thus comes down to never equivocating.
//! - Messages that carry nothing but their type and slot are signed by revealing
//!   the preimage of a commitment, which takes 24 bytes instead of a full signature.
//! - Validators hold the one-time public keys of all validators for the epoch,
//!   see [`AxKeyBook`], so signatures carry no Merkle path to a long-term public key.
//!
//! # Caveats
//!
//! How validators come to hold each other's public keys is not implemented.
//! The white paper has them exchanged all-to-all before the epoch and checked against a
//! root committed on chain. Here, [`AxKeyBook`] is an in-process bulletin board that signers
//! publish to, standing in for both, and only [`EpochPublicKeys::root`] exists of the check.
//!
//! [`AxSigner`] keeps track of used keys in memory only. A validator that restarts
//! forgets what it signed, and could then sign a second message with a used key.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use parking_lot::{Mutex, RwLock};
use sha2::{Digest, Sha256};
use wincode::{SchemaRead, SchemaWrite};

use super::wots::{self, HASH_BYTES, HashValue, KeyId, Seed};
use crate::{Slot, ValidatorIndex};

/// Number of one-time keys every validator has per slot.
pub const KEYS_PER_SLOT: usize = 13;

/// The messages of a slot that have one-time keys.
///
/// The number of keys per use is the maximum number of such messages
/// a correct validator sends in one slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyUse {
    /// The notarization vote, which also is the block commitment of the leader.
    NotarVote,
    /// One of up to three notar-fallback votes.
    NotarFallbackVote,
    /// The notarization approval.
    NotarApproval,
    /// One of up to four notar-fallback approvals.
    NotarFallbackApproval,
    /// The skip vote.
    SkipVote,
    /// The skip-fallback vote.
    SkipFallbackVote,
    /// The finalization vote.
    FinalVote,
    /// The skip approval.
    SkipApproval,
}

impl KeyUse {
    /// Returns the indices of the slot's keys that may sign this kind of message.
    const fn key_indices(self) -> std::ops::Range<u8> {
        match self {
            Self::NotarVote => 0..1,
            Self::NotarFallbackVote => 1..4,
            Self::NotarApproval => 4..5,
            Self::NotarFallbackApproval => 5..9,
            Self::SkipVote => 9..10,
            Self::SkipFallbackVote => 10..11,
            Self::FinalVote => 11..12,
            Self::SkipApproval => 12..13,
        }
    }

    /// Returns `true` iff this kind of message is about a block.
    ///
    /// Such messages are signed with a full one-time signature of the block hash.
    /// All others are fully determined by their key, and signed by revealing a preimage.
    const fn signs_block(self) -> bool {
        match self {
            Self::NotarVote
            | Self::NotarFallbackVote
            | Self::NotarApproval
            | Self::NotarFallbackApproval => true,
            Self::SkipVote | Self::SkipFallbackVote | Self::FinalVote | Self::SkipApproval => false,
        }
    }
}

/// Number of keys per slot that sign a block hash, the first ones of the slot.
const BLOCK_KEYS_PER_SLOT: u8 = 9;
const _: () = assert!(KeyUse::NotarFallbackApproval.key_indices().end == BLOCK_KEYS_PER_SLOT);
const _: () = assert!(KeyUse::SkipApproval.key_indices().end as usize == KEYS_PER_SLOT);

/// Identifies one of a validator's one-time keys among all keys of all validators.
fn key_id(validator: ValidatorIndex, slot: Slot, key_index: u8) -> KeyId {
    let mut id = [0; 16];
    id[..4].copy_from_slice(&(validator.inner() as u32).to_le_bytes());
    id[4..12].copy_from_slice(&slot.inner().to_le_bytes());
    id[12] = key_index;
    KeyId(id)
}

/// Derives the public key of one of a validator's one-time keys.
fn public_key(seed: &Seed, validator: ValidatorIndex, slot: Slot, key_index: u8) -> HashValue {
    let key = key_id(validator, slot, key_index);
    if key_index < BLOCK_KEYS_PER_SLOT {
        wots::public_key(seed, key)
    } else {
        wots::commitment(key, &wots::preimage(seed, key))
    }
}

/// An Ax signature of a vote or approval.
///
/// The signed message is not part of the signature. It consists of the signer, the slot,
/// the kind of message, and for messages about a block, the block hash.
#[derive(Clone, Debug, PartialEq, Eq, SchemaRead, SchemaWrite)]
pub struct AxSignature {
    /// Which of the signer's keys of the slot signed.
    key_index: u8,
    body: AxSignatureBody,
}

#[derive(Clone, Debug, PartialEq, Eq, SchemaRead, SchemaWrite)]
enum AxSignatureBody {
    /// One-time signature of a block hash.
    Block(Box<wots::Signature>),
    /// Preimage of the public key, for messages that are determined by their key.
    Preimage(HashValue),
}

impl AxSignature {
    /// Verifies this signature of a message of the given kind.
    ///
    /// `block_hash` has to be given iff the message is about a block.
    /// Fails if `key_book` does not hold the signer's public keys for the epoch of `slot`.
    #[must_use]
    pub fn verify(
        &self,
        key_book: &AxKeyBook,
        signer: ValidatorIndex,
        slot: Slot,
        key_use: KeyUse,
        block_hash: Option<&[u8; 32]>,
    ) -> bool {
        if !key_use.key_indices().contains(&self.key_index) {
            return false;
        }
        let Some(public_key) = key_book.public_key(signer, slot, self.key_index) else {
            return false;
        };
        let key = key_id(signer, slot, self.key_index);
        match (&self.body, block_hash) {
            (AxSignatureBody::Block(signature), Some(block_hash)) => {
                wots::verify(&public_key, key, block_hash, signature)
            }
            (AxSignatureBody::Preimage(preimage), None) => {
                wots::commitment(key, preimage) == public_key
            }
            _ => false,
        }
    }
}

/// One-time public keys of one validator for all slots of one epoch.
pub struct EpochPublicKeys {
    /// Public keys by slot within the epoch.
    slots: Vec<[HashValue; KEYS_PER_SLOT]>,
}

impl EpochPublicKeys {
    /// Derives the public keys of a validator for the given epoch from its secret seed.
    ///
    /// This is expensive, about 0.4 ms per slot on a single core.
    /// The work is spread over all available cores.
    fn generate(seed: &Seed, validator: ValidatorIndex, epoch: u64, slots_per_epoch: u64) -> Self {
        let first_slot = epoch * slots_per_epoch;
        let slot_keys = |offset: u64| {
            let slot = Slot::new(first_slot + offset);
            std::array::from_fn(|key_index| public_key(seed, validator, slot, key_index as u8))
        };
        let threads = std::thread::available_parallelism().map_or(1, usize::from) as u64;
        let per_thread = slots_per_epoch.div_ceil(threads).max(1);
        let slots = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..slots_per_epoch)
                .step_by(per_thread as usize)
                .map(|start| {
                    let end = (start + per_thread).min(slots_per_epoch);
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

    /// Returns the root of the Merkle tree over all public keys.
    ///
    /// This is what a validator commits to on chain before the epoch,
    /// so that others can check the public keys they received from it.
    #[must_use]
    pub fn root(&self) -> HashValue {
        let node = |tag: u8, left: &[u8], right: &[u8]| -> HashValue {
            let mut hasher = Sha256::new();
            hasher.update([tag]);
            hasher.update(left);
            hasher.update(right);
            let digest = hasher.finalize();
            digest[..HASH_BYTES]
                .try_into()
                .expect("SHA-256 digest is longer than a hash value")
        };
        // an odd node out is paired with itself
        let merkle_root = |mut level: Vec<HashValue>, tag: u8| {
            while level.len() > 1 {
                let pairs = level.chunks(2);
                level = pairs
                    .map(|pair| node(tag, &pair[0], pair.last().expect("chunks are not empty")))
                    .collect();
            }
            level.first().copied().unwrap_or([0; HASH_BYTES])
        };
        let slot_roots = self.slots.iter().map(|keys| merkle_root(keys.to_vec(), 0));
        merkle_root(slot_roots.collect(), 1)
    }
}

/// The one-time public keys of all validators, by epoch.
///
/// This is an in-process stand-in for the exchange of public keys before each epoch.
/// All validators of a cluster share one instance, which [`AxSigner`]s publish their keys to.
pub struct AxKeyBook {
    /// Number of slots the keys of one epoch cover.
    slots_per_epoch: u64,
    /// Public keys by validator and epoch.
    epochs: RwLock<BTreeMap<(ValidatorIndex, u64), Arc<EpochPublicKeys>>>,
}

impl AxKeyBook {
    /// Creates an empty key book for epochs of the given length.
    ///
    /// # Panics
    ///
    /// Panics if `slots_per_epoch` is zero.
    #[must_use]
    pub fn new(slots_per_epoch: u64) -> Self {
        assert!(slots_per_epoch > 0);
        Self {
            slots_per_epoch,
            epochs: RwLock::new(BTreeMap::new()),
        }
    }

    /// Returns the epoch the given slot is in.
    const fn epoch(&self, slot: Slot) -> u64 {
        slot.inner() / self.slots_per_epoch
    }

    /// Returns `true` iff the public keys of the validator for the epoch are known.
    fn has_epoch(&self, validator: ValidatorIndex, epoch: u64) -> bool {
        self.epochs.read().contains_key(&(validator, epoch))
    }

    /// Makes the public keys of the validator for the epoch known.
    fn publish(&self, validator: ValidatorIndex, epoch: u64, keys: EpochPublicKeys) {
        debug_assert_eq!(keys.slots.len() as u64, self.slots_per_epoch);
        let mut epochs = self.epochs.write();
        epochs
            .entry((validator, epoch))
            .or_insert_with(|| Arc::new(keys));
    }

    /// Returns the root of the validator's public keys for the epoch of the given slot.
    #[must_use]
    pub fn root(&self, validator: ValidatorIndex, slot: Slot) -> Option<HashValue> {
        let keys = self.epoch_keys(validator, self.epoch(slot))?;
        Some(keys.root())
    }

    fn epoch_keys(&self, validator: ValidatorIndex, epoch: u64) -> Option<Arc<EpochPublicKeys>> {
        self.epochs.read().get(&(validator, epoch)).cloned()
    }

    /// Looks up one of a validator's one-time public keys.
    fn public_key(
        &self,
        validator: ValidatorIndex,
        slot: Slot,
        key_index: u8,
    ) -> Option<HashValue> {
        let keys = self.epoch_keys(validator, self.epoch(slot))?;
        let offset = slot.inner() % self.slots_per_epoch;
        let slot_keys = keys.slots.get(offset as usize)?;
        slot_keys.get(usize::from(key_index)).copied()
    }
}

impl std::fmt::Debug for AxKeyBook {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("AxKeyBook")
            .field("slots_per_epoch", &self.slots_per_epoch)
            .field("epochs", &self.epochs.read().len())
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
    /// The validator this signs for.
    validator: ValidatorIndex,
    /// Where the public keys are published.
    key_book: Arc<AxKeyBook>,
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
    /// Epochs for which the public keys were generated, or are being generated.
    epochs: BTreeSet<u64>,
}

/// Number of slots for which used keys are remembered.
///
/// Older slots are long decided. [`AxSigner::sign`] refuses to sign for them.
pub const USED_KEYS_RETENTION_SLOTS: u64 = 4096;

impl AxSigner {
    /// Creates a signer for the validator, deriving all its keys from `seed`.
    ///
    /// Generates the public keys for the first epoch and publishes them in `key_book`.
    /// This takes a while, see [`EpochPublicKeys`]. Later epochs are generated in the
    /// background, once the signer is first used in the epoch before.
    #[must_use]
    pub fn new(seed: [u8; 32], validator: ValidatorIndex, key_book: Arc<AxKeyBook>) -> Self {
        let signer = Self {
            seed: Seed(seed),
            validator,
            key_book,
            state: Mutex::new(SignerState::default()),
        };
        signer.state.lock().epochs.insert(0);
        signer.generate_epoch(0);
        signer
    }

    /// Generates and publishes the public keys for the given epoch.
    fn generate_epoch(&self, epoch: u64) {
        let slots_per_epoch = self.key_book.slots_per_epoch;
        let keys = EpochPublicKeys::generate(&self.seed, self.validator, epoch, slots_per_epoch);
        self.key_book.publish(self.validator, epoch, keys);
    }

    /// Makes sure the public keys for the epoch of `slot` are published,
    /// and starts generating those of the next epoch in the background.
    fn prepare_epochs(&self, slot: Slot) {
        let epoch = self.key_book.epoch(slot);
        let (generate_now, generate_next) = {
            let mut state = self.state.lock();
            (state.epochs.insert(epoch), state.epochs.insert(epoch + 1))
        };
        if generate_now || !self.key_book.has_epoch(self.validator, epoch) {
            // we are late, either the first to need this epoch or ahead of the background thread
            self.generate_epoch(epoch);
        }
        if generate_next {
            let (seed, validator) = (self.seed.clone(), self.validator);
            let key_book = Arc::clone(&self.key_book);
            std::thread::spawn(move || {
                let slots_per_epoch = key_book.slots_per_epoch;
                let keys = EpochPublicKeys::generate(&seed, validator, epoch + 1, slots_per_epoch);
                key_book.publish(validator, epoch + 1, keys);
            });
        }
    }

    /// Signs a message of the given kind for the given slot.
    ///
    /// `block_hash` has to be given iff the message is about a block.
    /// Signing the same message again gives the same signature.
    ///
    /// Returns `None` if all keys for this kind of message already signed other messages
    /// in this slot. A correct validator never gets there, as it never sends that many
    /// different messages of one kind in a slot.
    ///
    /// Also returns `None` for slots more than [`USED_KEYS_RETENTION_SLOTS`] before the
    /// highest slot signed for so far, as it is no longer known which of their keys were used.
    ///
    /// # Panics
    ///
    /// Panics if `block_hash` is given for a message that is not about a block, or vice versa.
    #[must_use]
    pub fn sign(
        &self,
        slot: Slot,
        key_use: KeyUse,
        block_hash: Option<&[u8; 32]>,
    ) -> Option<AxSignature> {
        assert_eq!(block_hash.is_some(), key_use.signs_block());
        if slot < self.state.lock().first_signable_slot {
            return None;
        }
        self.prepare_epochs(slot);

        // pick the key that already signed this message, or else the first unused one
        let message = block_hash.copied().unwrap_or_default();
        let key_index = {
            let mut state = self.state.lock();
            // checked again under the lock, another thread may have moved on in between
            if slot < state.first_signable_slot {
                return None;
            }
            let mut indices = key_use.key_indices();
            let key_index = indices.find(|index| {
                let signed = state.used.get(&(slot, *index));
                signed.is_none_or(|signed| *signed == message)
            })?;
            state.used.insert((slot, key_index), message);
            // forget old slots, and with that give up signing for them for good
            let oldest = Slot::new(slot.inner().saturating_sub(USED_KEYS_RETENTION_SLOTS));
            if oldest > state.first_signable_slot {
                state.first_signable_slot = oldest;
                state.used = state.used.split_off(&(oldest, 0));
            }
            key_index
        };

        let key = key_id(self.validator, slot, key_index);
        let body = match block_hash {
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
    use super::*;

    const SLOTS_PER_EPOCH: u64 = 4;

    fn signer(validator: u64, key_book: &Arc<AxKeyBook>) -> AxSigner {
        let seed = [validator as u8 + 1; 32];
        AxSigner::new(seed, ValidatorIndex::new(validator), Arc::clone(key_book))
    }

    fn setup() -> (Arc<AxKeyBook>, AxSigner) {
        let key_book = Arc::new(AxKeyBook::new(SLOTS_PER_EPOCH));
        let signer = signer(0, &key_book);
        (key_book, signer)
    }

    const ALL_USES: [KeyUse; 8] = [
        KeyUse::NotarVote,
        KeyUse::NotarFallbackVote,
        KeyUse::NotarApproval,
        KeyUse::NotarFallbackApproval,
        KeyUse::SkipVote,
        KeyUse::SkipFallbackVote,
        KeyUse::FinalVote,
        KeyUse::SkipApproval,
    ];

    #[test]
    fn key_indices_partition_slot_keys() {
        let indices = ALL_USES.iter().flat_map(|key_use| key_use.key_indices());
        let expected: Vec<u8> = (0..KEYS_PER_SLOT as u8).collect();
        assert_eq!(indices.collect::<Vec<_>>(), expected);
        for key_use in ALL_USES {
            let block_keys = key_use.key_indices().end <= BLOCK_KEYS_PER_SLOT;
            assert_eq!(key_use.signs_block(), block_keys);
        }
    }

    #[test]
    fn sign_and_verify_all_uses() {
        let (key_book, signer) = setup();
        let v = ValidatorIndex::new(0);
        let slot = Slot::new(1);
        let hash = [7; 32];
        for key_use in ALL_USES {
            let block_hash = key_use.signs_block().then_some(&hash);
            let sig = signer.sign(slot, key_use, block_hash).unwrap();
            assert!(sig.verify(&key_book, v, slot, key_use, block_hash));

            // as a different kind of message, for another slot, signer or block
            for other_use in ALL_USES.into_iter().filter(|other| *other != key_use) {
                let other_hash = other_use.signs_block().then_some(&hash);
                assert!(!sig.verify(&key_book, v, slot, other_use, other_hash));
            }
            assert!(!sig.verify(&key_book, v, slot.next(), key_use, block_hash));
            let other = ValidatorIndex::new(1);
            assert!(!sig.verify(&key_book, other, slot, key_use, block_hash));
            if key_use.signs_block() {
                assert!(!sig.verify(&key_book, v, slot, key_use, Some(&[8; 32])));
                assert!(!sig.verify(&key_book, v, slot, key_use, None));
            } else {
                assert!(!sig.verify(&key_book, v, slot, key_use, Some(&hash)));
            }
        }
    }

    #[test]
    fn signature_sizes() {
        let (_, signer) = setup();
        let slot = Slot::new(1);
        let sig = signer.sign(slot, KeyUse::NotarVote, Some(&[7; 32]));
        let overhead = crate::serialize(&sig.unwrap()).len() - wots::SIGNATURE_BYTES;
        let sig = signer.sign(slot, KeyUse::SkipVote, None);
        assert_eq!(crate::serialize(&sig.unwrap()).len(), HASH_BYTES + overhead);
        // key index and the tag telling the two kinds of signature apart
        assert_eq!(overhead, 5);
    }

    #[test]
    fn keys_are_never_reused() {
        let (key_book, signer) = setup();
        let v = ValidatorIndex::new(0);
        let slot = Slot::new(1);

        // one notar vote per slot, signing it again is fine
        let first = signer
            .sign(slot, KeyUse::NotarVote, Some(&[1; 32]))
            .unwrap();
        assert_eq!(
            signer.sign(slot, KeyUse::NotarVote, Some(&[1; 32])),
            Some(first)
        );
        assert_eq!(signer.sign(slot, KeyUse::NotarVote, Some(&[2; 32])), None);
        // other slots have their own key
        assert!(
            signer
                .sign(slot.next(), KeyUse::NotarVote, Some(&[2; 32]))
                .is_some()
        );

        // three notar-fallback votes per slot, each with its own key
        let mut sigs = Vec::new();
        for block in 1..=3 {
            let hash = [block; 32];
            let sig = signer
                .sign(slot, KeyUse::NotarFallbackVote, Some(&hash))
                .unwrap();
            assert!(sig.verify(&key_book, v, slot, KeyUse::NotarFallbackVote, Some(&hash)));
            sigs.push(sig);
        }
        let key_indices: BTreeSet<u8> = sigs.iter().map(|sig| sig.key_index).collect();
        assert_eq!(key_indices.len(), 3);
        assert_eq!(
            signer.sign(slot, KeyUse::NotarFallbackVote, Some(&[4; 32])),
            None
        );
        // signing one of them again uses the same key as before
        let again = signer.sign(slot, KeyUse::NotarFallbackVote, Some(&[2; 32]));
        assert_eq!(again.as_ref(), Some(&sigs[1]));

        // four notar-fallback approvals
        for block in 1..=4 {
            let sig = signer.sign(slot, KeyUse::NotarFallbackApproval, Some(&[block; 32]));
            assert!(sig.is_some());
        }
        assert_eq!(
            signer.sign(slot, KeyUse::NotarFallbackApproval, Some(&[5; 32])),
            None
        );
    }

    #[test]
    fn validators_have_different_keys() {
        let key_book = Arc::new(AxKeyBook::new(SLOTS_PER_EPOCH));
        let (signer0, signer1) = (signer(0, &key_book), signer(1, &key_book));
        let (v0, v1) = (ValidatorIndex::new(0), ValidatorIndex::new(1));
        let slot = Slot::new(1);
        let sig0 = signer0.sign(slot, KeyUse::FinalVote, None).unwrap();
        let sig1 = signer1.sign(slot, KeyUse::FinalVote, None).unwrap();
        assert!(sig0.verify(&key_book, v0, slot, KeyUse::FinalVote, None));
        assert!(sig1.verify(&key_book, v1, slot, KeyUse::FinalVote, None));
        assert!(!sig0.verify(&key_book, v1, slot, KeyUse::FinalVote, None));
        assert_ne!(key_book.root(v0, slot), key_book.root(v1, slot));
    }

    #[test]
    fn later_epochs() {
        let (key_book, signer) = setup();
        let v = ValidatorIndex::new(0);
        // only the first epoch is there from the start
        assert!(key_book.has_epoch(v, 0));
        let far_slot = Slot::new(5 * SLOTS_PER_EPOCH + 1);
        assert!(key_book.root(v, far_slot).is_none());

        // signing generates the keys of the epoch if need be, and those of the next one
        let sig = signer.sign(far_slot, KeyUse::SkipVote, None).unwrap();
        assert!(sig.verify(&key_book, v, far_slot, KeyUse::SkipVote, None));
        assert_ne!(key_book.root(v, far_slot), key_book.root(v, Slot::new(1)));
        let next_epoch = Slot::new(6 * SLOTS_PER_EPOCH);
        for _ in 0..1000 {
            if key_book.has_epoch(v, 6) {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        assert!(key_book.root(v, next_epoch).is_some());
    }

    #[test]
    fn unknown_keys_do_not_verify() {
        let (key_book, signer) = setup();
        let slot = Slot::new(1);
        let sig = signer.sign(slot, KeyUse::SkipVote, None).unwrap();
        // a validator that never published keys, and a key book without any keys
        let stranger = ValidatorIndex::new(9);
        assert!(!sig.verify(&key_book, stranger, slot, KeyUse::SkipVote, None));
        let empty = AxKeyBook::new(SLOTS_PER_EPOCH);
        let v = ValidatorIndex::new(0);
        assert!(!sig.verify(&empty, v, slot, KeyUse::SkipVote, None));
    }

    #[test]
    fn forgotten_slots_are_never_signed_for() {
        let (_, signer) = setup();
        let (old, recent) = (Slot::new(1), Slot::new(10));
        let far = Slot::new(recent.inner() + USED_KEYS_RETENTION_SLOTS);
        assert!(
            signer
                .sign(old, KeyUse::NotarVote, Some(&[1; 32]))
                .is_some()
        );

        // signing far ahead forgets which keys of the old slot were used,
        // so not even the same message is signed for it again
        assert!(signer.sign(far, KeyUse::SkipVote, None).is_some());
        assert_eq!(signer.sign(old, KeyUse::NotarVote, Some(&[2; 32])), None);
        assert_eq!(signer.sign(old, KeyUse::NotarVote, Some(&[1; 32])), None);
        assert_eq!(signer.sign(old, KeyUse::SkipVote, None), None);

        // slots within the retention window are unaffected, and so are later ones
        assert!(
            signer
                .sign(recent, KeyUse::NotarVote, Some(&[1; 32]))
                .is_some()
        );
        assert_eq!(signer.sign(recent, KeyUse::NotarVote, Some(&[2; 32])), None);
        // going back to an earlier slot does not bring forgotten slots back
        assert_eq!(signer.sign(old, KeyUse::FinalVote, None), None);
    }
}
