// Copyright (c) Anza Technology, Inc.
// SPDX-License-Identifier: Apache-2.0

//! Votes of a single slot, along with the running stake totals over them.
//!
//! The stake totals decide when a quorum is reached,
//! while the certificate for that quorum is built from the stored votes.
//! [`SlotVotes`] therefore only changes through its `insert_*` methods,
//! each of which stores a vote and counts its stake in one step.

use std::collections::BTreeMap;

use super::sorted_vec::SortedVecMap;
use crate::consensus::vote::SignedVote;
use crate::consensus::{FinalVote, NotarFallbackVote, NotarVote, SkipFallbackVote, SkipVote};
use crate::crypto::merkle::BlockHash;
use crate::{Stake, ValidatorIndex};

/// Votes of all validators for a single slot, along with their stake totals.
///
/// Every stored vote is counted exactly once in the stake totals,
/// with the stake that was passed to its `insert_*` method.
/// To uphold this, the fields are private and the `insert_*` methods
/// are the only way to add a vote or to change a stake total.
/// Passing the signer's actual stake is up to the caller.
pub(super) struct SlotVotes {
    /// Notarization votes for all validators (indexed by `ValidatorIndex`).
    notar: Vec<Option<NotarVote>>,
    /// Notar-fallback votes for all validators (indexed by `ValidatorIndex`).
    notar_fallback: Vec<BTreeMap<BlockHash, NotarFallbackVote>>,
    /// Skip votes for all validators (indexed by `ValidatorIndex`).
    skip: Vec<Option<SkipVote>>,
    /// Skip-fallback votes for all validators (indexed by `ValidatorIndex`).
    skip_fallback: Vec<Option<SkipFallbackVote>>,
    /// Finalization votes for all validators (indexed by `ValidatorIndex`).
    finalize: Vec<Option<FinalVote>>,
    /// Running stake totals over the votes above.
    stakes: SlotVotedStake,
}

/// Running stake totals over the votes in a [`SlotVotes`].
///
/// Read-only outside of this module, see [`SlotVotes::stakes`].
#[derive(Default)]
pub(super) struct SlotVotedStake {
    /// Amount of stake for each block hash for which we have a notarization vote.
    pub(super) notar: SortedVecMap<BlockHash, Stake>,
    /// Amount of stake for each block hash for which we have a notar-fallback vote.
    pub(super) notar_fallback: SortedVecMap<BlockHash, Stake>,
    /// Amount of stake for which we have a skip vote.
    pub(super) skip: Stake,
    /// Amount of stake for which we have a skip-fallback vote.
    pub(super) skip_fallback: Stake,
    /// Amount of stake for which we have a finalization vote.
    pub(super) finalize: Stake,
    /// Amount of stake for which we have either notar or skip vote.
    pub(super) notar_or_skip: Stake,
    /// Maximum amount of stake that voted notar on the same block.
    pub(super) top_notar: Stake,
}

impl SlotVotes {
    /// Creates a new container for votes for the given number of validators.
    ///
    /// Initially, it contains no votes.
    pub(super) fn new(num_validators: usize) -> Self {
        Self {
            notar: vec![None; num_validators],
            notar_fallback: vec![BTreeMap::new(); num_validators],
            skip: vec![None; num_validators],
            skip_fallback: vec![None; num_validators],
            finalize: vec![None; num_validators],
            stakes: SlotVotedStake::default(),
        }
    }

    /// Stores a notarization vote and counts its signer's `stake`.
    ///
    /// # Panics
    ///
    /// Panics if the signer already has a notarization vote in this slot.
    pub(super) fn insert_notar(&mut self, vote: NotarVote, stake: Stake) {
        let notar_stake = self
            .stakes
            .notar
            .get_or_insert_with(vote.block_hash(), Stake::default);
        *notar_stake += stake;
        self.stakes.top_notar = self.stakes.top_notar.max(*notar_stake);
        self.stakes.notar_or_skip += stake;
        store(&mut self.notar, vote);
    }

    /// Stores a notar-fallback vote and counts its signer's `stake`.
    ///
    /// # Panics
    ///
    /// Panics if the signer already has a notar-fallback vote for the same block.
    pub(super) fn insert_notar_fallback(&mut self, vote: NotarFallbackVote, stake: Stake) {
        *self
            .stakes
            .notar_fallback
            .get_or_insert_with(vote.block_hash(), Stake::default) += stake;
        let votes = &mut self.notar_fallback[vote.signer().as_usize()];
        let previous = votes.insert(vote.block_hash().clone(), vote);
        assert!(previous.is_none(), "vote should not be counted twice");
    }

    /// Stores a skip vote and counts its signer's `stake`.
    ///
    /// # Panics
    ///
    /// Panics if the signer already has a skip vote in this slot.
    pub(super) fn insert_skip(&mut self, vote: SkipVote, stake: Stake) {
        self.stakes.skip += stake;
        self.stakes.notar_or_skip += stake;
        store(&mut self.skip, vote);
    }

    /// Stores a skip-fallback vote and counts its signer's `stake`.
    ///
    /// # Panics
    ///
    /// Panics if the signer already has a skip-fallback vote in this slot.
    pub(super) fn insert_skip_fallback(&mut self, vote: SkipFallbackVote, stake: Stake) {
        self.stakes.skip_fallback += stake;
        store(&mut self.skip_fallback, vote);
    }

    /// Stores a finalization vote and counts its signer's `stake`.
    ///
    /// # Panics
    ///
    /// Panics if the signer already has a finalization vote in this slot.
    pub(super) fn insert_final(&mut self, vote: FinalVote, stake: Stake) {
        self.stakes.finalize += stake;
        store(&mut self.finalize, vote);
    }

    /// Returns the running stake totals over the stored votes.
    pub(super) fn stakes(&self) -> &SlotVotedStake {
        &self.stakes
    }

    /// Returns the notarization vote of the given validator, if any.
    pub(super) fn notar_of(&self, validator: ValidatorIndex) -> Option<&NotarVote> {
        self.notar[validator.as_usize()].as_ref()
    }

    /// Returns the notar-fallback votes of the given validator, by block hash.
    pub(super) fn notar_fallback_of(
        &self,
        validator: ValidatorIndex,
    ) -> &BTreeMap<BlockHash, NotarFallbackVote> {
        &self.notar_fallback[validator.as_usize()]
    }

    /// Returns the skip vote of the given validator, if any.
    pub(super) fn skip_of(&self, validator: ValidatorIndex) -> Option<&SkipVote> {
        self.skip[validator.as_usize()].as_ref()
    }

    /// Returns the skip-fallback vote of the given validator, if any.
    pub(super) fn skip_fallback_of(&self, validator: ValidatorIndex) -> Option<&SkipFallbackVote> {
        self.skip_fallback[validator.as_usize()].as_ref()
    }

    /// Returns the finalization vote of the given validator, if any.
    pub(super) fn final_of(&self, validator: ValidatorIndex) -> Option<&FinalVote> {
        self.finalize[validator.as_usize()].as_ref()
    }

    // NOTE: `Vec` not `impl Iterator` — cert constructors need a multi-pass slice.
    /// Returns all notarization votes for the given block hash.
    pub(super) fn notar_votes(&self, block_hash: &BlockHash) -> Vec<NotarVote> {
        self.notar
            .iter()
            .filter_map(|vote| {
                vote.as_ref()
                    .and_then(|vote| (vote.block_hash() == block_hash).then_some(vote))
            })
            .cloned()
            .collect()
    }

    /// Returns all notar-fallback votes for the given block hash.
    pub(super) fn notar_fallback_votes(&self, block_hash: &BlockHash) -> Vec<NotarFallbackVote> {
        self.notar_fallback
            .iter()
            .filter_map(|m| m.get(block_hash).cloned())
            .collect()
    }

    /// Returns all skip votes for this slot.
    pub(super) fn skip_votes(&self) -> Vec<SkipVote> {
        self.skip.iter().filter_map(Clone::clone).collect()
    }

    /// Returns all skip-fallback votes for this slot.
    pub(super) fn skip_fallback_votes(&self) -> Vec<SkipFallbackVote> {
        self.skip_fallback.iter().filter_map(Clone::clone).collect()
    }

    /// Returns all finalization votes for this slot.
    pub(super) fn final_votes(&self) -> Vec<FinalVote> {
        self.finalize.iter().filter_map(Clone::clone).collect()
    }
}

/// Stores `vote` as its signer's entry in `votes`.
///
/// # Panics
///
/// Panics if the signer already has an entry in `votes`.
fn store<V: SignedVote>(votes: &mut [Option<V>], vote: V) {
    let previous = votes[vote.signer().as_usize()].replace(vote);
    assert!(previous.is_none(), "vote should not be counted twice");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Slot;
    use crate::crypto::Hash;
    use crate::test_utils::generate_validators;

    #[test]
    fn stakes_count_stored_votes() {
        let (sks, _) = generate_validators(7);
        let slot = Slot::new(1);
        let hash_a: BlockHash = Hash::random_for_test().into();
        let hash_b: BlockHash = Hash::random_for_test().into();
        let v = |i: usize| ValidatorIndex::new(i as u64);
        let mut votes = SlotVotes::new(sks.len());

        // distinct stakes, so that every total identifies the votes it counts
        let notar = |i: usize, hash: &BlockHash| NotarVote::new(slot, hash.clone(), &sks[i], v(i));
        votes.insert_notar(notar(0, &hash_a), Stake::new(1));
        votes.insert_notar(notar(1, &hash_a), Stake::new(2));
        votes.insert_notar(notar(2, &hash_b), Stake::new(4));
        let nf_vote = NotarFallbackVote::new(slot, hash_a.clone(), &sks[3], v(3));
        votes.insert_notar_fallback(nf_vote, Stake::new(8));
        votes.insert_skip(SkipVote::new(slot, &sks[4], v(4)), Stake::new(16));
        votes.insert_skip_fallback(SkipFallbackVote::new(slot, &sks[5], v(5)), Stake::new(32));
        votes.insert_final(FinalVote::new(slot, &sks[6], v(6)), Stake::new(64));

        let stakes = votes.stakes();
        assert_eq!(stakes.notar.get(&hash_a), Some(&Stake::new(3)));
        assert_eq!(stakes.notar.get(&hash_b), Some(&Stake::new(4)));
        assert_eq!(stakes.top_notar, Stake::new(4));
        assert_eq!(stakes.notar_fallback.get(&hash_a), Some(&Stake::new(8)));
        assert_eq!(stakes.notar_fallback.get(&hash_b), None);
        assert_eq!(stakes.skip, Stake::new(16));
        assert_eq!(stakes.skip_fallback, Stake::new(32));
        assert_eq!(stakes.finalize, Stake::new(64));
        // skip-fallback votes are not counted here
        assert_eq!(stakes.notar_or_skip, Stake::new(1 + 2 + 4 + 16));

        // every counted vote is also stored
        assert_eq!(votes.notar_votes(&hash_a).len(), 2);
        assert_eq!(votes.notar_votes(&hash_b).len(), 1);
        assert_eq!(votes.notar_fallback_votes(&hash_a).len(), 1);
        assert_eq!(votes.notar_fallback_votes(&hash_b).len(), 0);
        assert_eq!(votes.skip_votes().len(), 1);
        assert_eq!(votes.skip_fallback_votes().len(), 1);
        assert_eq!(votes.final_votes().len(), 1);
    }

    #[test]
    #[should_panic(expected = "vote should not be counted twice")]
    fn inserting_vote_twice_panics() {
        let (sks, _) = generate_validators(2);
        let mut votes = SlotVotes::new(sks.len());
        let vote = SkipVote::new(Slot::new(1), &sks[0], ValidatorIndex::new(0));
        votes.insert_skip(vote.clone(), Stake::new(1));
        votes.insert_skip(vote, Stake::new(1));
    }

    #[test]
    #[should_panic(expected = "vote should not be counted twice")]
    fn inserting_notar_fallback_vote_twice_panics() {
        let (sks, _) = generate_validators(2);
        let mut votes = SlotVotes::new(sks.len());
        let hash: BlockHash = Hash::random_for_test().into();
        let vote = NotarFallbackVote::new(Slot::new(1), hash, &sks[0], ValidatorIndex::new(0));
        votes.insert_notar_fallback(vote.clone(), Stake::new(1));
        votes.insert_notar_fallback(vote, Stake::new(1));
    }
}
