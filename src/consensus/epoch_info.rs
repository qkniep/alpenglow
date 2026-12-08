// Copyright (c) Anza Technology, Inc.
// SPDX-License-Identifier: Apache-2.0

use std::sync::Arc;

use crate::consensus::{
    QUORUM_THRESHOLD, STRONG_QUORUM_THRESHOLD, WEAK_QUORUM_THRESHOLD, WEAKEST_QUORUM_THRESHOLD,
};
use crate::crypto::ax::{AxEpochKeys, AxEpochRoots};
use crate::crypto::coded::Positions;
use crate::types::SLOTS_PER_WINDOW;
use crate::{Slot, Stake, ValidatorIndex, ValidatorInfo};

/// Shared epoch information, identical across all validators.
///
/// Contains the validator set and derived data for one epoch.
/// Constructed once per epoch and shared via [`std::sync::Arc`].
#[derive(Clone, Debug)]
pub struct EpochInfo {
    validators: Vec<ValidatorInfo>,
    total_stake: Stake,
    /// Roots of the validators' Ax public keys for this epoch, if they committed to any.
    ax_roots: Option<Arc<AxEpochRoots>>,
}

/// Per-validator epoch information, wrapping shared [`EpochInfo`].
///
/// Adds the node's own identity on top of the shared epoch data,
/// and the Ax public keys the node received from the validators of the epoch.
#[derive(Clone, Debug)]
pub struct ValidatorEpochInfo {
    own_id: ValidatorIndex,
    epoch: Arc<EpochInfo>,
    /// Ax public keys received so far, if the validators committed to any.
    ax_keys: Option<AxEpochKeys>,
}

impl EpochInfo {
    /// Creates a new `EpochInfo` from the given validator set.
    ///
    /// # Panics
    ///
    /// Panics if any validator's `id` does not match its index in the vector.
    pub fn new(validators: Vec<ValidatorInfo>) -> Self {
        for (i, v) in validators.iter().enumerate() {
            assert!(
                v.id.as_usize() == i,
                "validator at index {i} has id {}, expected {i}",
                v.id
            );
        }
        let total_stake = validators.iter().map(|v| v.stake).sum();
        Self {
            validators,
            total_stake,
            ax_roots: None,
        }
    }

    /// Returns the positions of the validators of this epoch, which follow from their stakes.
    ///
    /// Validators need them to derive their Ax public keys for this epoch,
    /// see [`crate::crypto::ax::AxSigner::epoch_public_keys`].
    ///
    /// # Panics
    ///
    /// Panics if the total stake is zero.
    #[must_use]
    pub fn ax_positions(&self) -> Positions {
        let stakes: Vec<Stake> = self.validators.iter().map(|v| v.stake).collect();
        Positions::new(&stakes)
    }

    /// Adds the roots of the validators' Ax public keys for this epoch.
    ///
    /// # Panics
    ///
    /// Panics if there is not exactly one root per validator,
    /// or if the roots do not come with the positions of this epoch's validators.
    #[must_use]
    pub fn with_ax_roots(mut self, ax_roots: AxEpochRoots) -> Self {
        assert!(
            ax_roots.num_validators() == self.validators.len(),
            "{} Ax roots for {} validators",
            ax_roots.num_validators(),
            self.validators.len()
        );
        assert!(
            ax_roots.positions() == &self.ax_positions(),
            "Ax roots come with positions for other stakes"
        );
        self.ax_roots = Some(Arc::new(ax_roots));
        self
    }

    /// Returns all validators in this epoch.
    #[must_use]
    pub fn validators(&self) -> &[ValidatorInfo] {
        &self.validators
    }

    /// Gives the validator info for the given validator index.
    ///
    /// # Panics
    ///
    /// Panics if the validator index is out of range.
    #[must_use]
    pub fn validator(&self, id: ValidatorIndex) -> &ValidatorInfo {
        &self.validators[id.as_usize()]
    }

    /// Gives the validator info for the leader for the given slot.
    #[must_use]
    pub fn leader(&self, slot: Slot) -> &ValidatorInfo {
        let window = slot.inner() / SLOTS_PER_WINDOW;
        let leader_id = window % (self.validators.len() as u64);
        self.validator(ValidatorIndex::new(leader_id))
    }

    /// Gives the total stake over all validators.
    #[must_use]
    pub fn total_stake(&self) -> Stake {
        self.total_stake
    }

    /// Returns `true` if `stake` meets the weakest quorum threshold (20%).
    #[must_use]
    pub fn is_weakest_quorum(&self, stake: Stake) -> bool {
        WEAKEST_QUORUM_THRESHOLD.is_met(stake.inner(), self.total_stake().inner())
    }

    /// Returns `true` if `stake` meets the weak quorum threshold (40%).
    #[must_use]
    pub fn is_weak_quorum(&self, stake: Stake) -> bool {
        WEAK_QUORUM_THRESHOLD.is_met(stake.inner(), self.total_stake().inner())
    }

    /// Returns `true` if `stake` meets the standard quorum threshold (60%).
    #[must_use]
    pub fn is_quorum(&self, stake: Stake) -> bool {
        QUORUM_THRESHOLD.is_met(stake.inner(), self.total_stake().inner())
    }

    /// Returns `true` if `stake` meets the strong quorum threshold (80%).
    #[must_use]
    pub fn is_strong_quorum(&self, stake: Stake) -> bool {
        STRONG_QUORUM_THRESHOLD.is_met(stake.inner(), self.total_stake().inner())
    }
}

impl ValidatorEpochInfo {
    /// Creates a per-validator view of the given epoch info.
    ///
    /// # Panics
    ///
    /// Panics if `own_id` is not a valid validator index.
    pub fn new(own_id: ValidatorIndex, epoch: Arc<EpochInfo>) -> Self {
        assert!(
            own_id.as_usize() < epoch.validators.len(),
            "own_id {own_id} is out of range for {} validators",
            epoch.validators.len()
        );
        let ax_keys = epoch.ax_roots.clone().map(AxEpochKeys::new);
        Self {
            own_id,
            epoch,
            ax_keys,
        }
    }

    /// Returns our own validator index.
    #[must_use]
    pub fn own_id(&self) -> ValidatorIndex {
        self.own_id
    }

    /// Returns the shared epoch information.
    #[must_use]
    pub fn epoch_info(&self) -> &EpochInfo {
        &self.epoch
    }

    /// Returns the Ax public keys received from the validators of the epoch so far.
    ///
    /// Returns `None` if the validators did not commit to any, see
    /// [`EpochInfo::with_ax_roots`]. Public keys are added as they are received,
    /// see [`AxEpochKeys::insert`].
    #[must_use]
    pub fn ax_keys(&self) -> Option<&AxEpochKeys> {
        self.ax_keys.as_ref()
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::ValidatorEpochInfo;
    use crate::crypto::Hash;
    use crate::crypto::ax::{AxClusterTag, AxEpochRoots, AxMessage, AxSignatureError, AxSigner};
    use crate::test_utils::generate_validators;
    use crate::{Slot, Stake, ValidatorIndex};

    #[test]
    fn quorums() {
        let (_, epoch_info) = generate_validators(6);
        assert!(epoch_info.is_weak_quorum(Stake::new(3)));
        assert!(!epoch_info.is_quorum(Stake::new(3)));
        assert!(epoch_info.is_quorum(Stake::new(4)));
        assert!(!epoch_info.is_strong_quorum(Stake::new(4)));
        assert!(epoch_info.is_strong_quorum(Stake::new(5)));

        let (_, epoch_info) = generate_validators(11);
        assert!(epoch_info.is_weak_quorum(Stake::new(5)));
        assert!(!epoch_info.is_quorum(Stake::new(5)));
        assert!(epoch_info.is_quorum(Stake::new(7)));
        assert!(!epoch_info.is_strong_quorum(Stake::new(7)));
        assert!(epoch_info.is_strong_quorum(Stake::new(9)));
    }
    #[test]
    fn ax_keys_are_received_per_node() {
        let (_, epoch_info) = generate_validators(2);
        let (v0, v1) = (ValidatorIndex::new(0), ValidatorIndex::new(1));
        // there are no public keys to receive unless the validators committed to roots
        let without_roots = ValidatorEpochInfo::new(v0, Arc::new(epoch_info.clone()));
        assert!(without_roots.ax_keys().is_none());

        let (first_slot, num_slots) = (Slot::new(0), 2);
        let cluster = AxClusterTag::new(&[42; 32]);
        let signer = AxSigner::new([1; 32], cluster, v1);
        let positions = epoch_info.ax_positions();
        let public_keys = signer.epoch_public_keys(first_slot, num_slots, &positions);
        let public_keys = Arc::new(public_keys);
        let roots = vec![Hash::random_for_test(), public_keys.root()];
        let roots = AxEpochRoots::new(cluster, first_slot, num_slots, roots, positions);
        let epoch_info = Arc::new(epoch_info.with_ax_roots(roots));

        // the epoch info is shared, but what one node received is of no use to another
        let node0 = ValidatorEpochInfo::new(v0, Arc::clone(&epoch_info));
        let node1 = ValidatorEpochInfo::new(v1, epoch_info);
        let (keys0, keys1) = (node0.ax_keys().unwrap(), node1.ax_keys().unwrap());
        keys0.insert(v1, public_keys).unwrap();
        let sig = signer.sign(first_slot, AxMessage::SkipVote, keys0.positions());
        let sig = sig.unwrap();
        let verify = |keys| sig.verify(keys, v1, first_slot, AxMessage::SkipVote);
        assert_eq!(verify(keys0), Ok(()));
        assert_eq!(verify(keys1), Err(AxSignatureError::UnknownPublicKeys));
    }
}
