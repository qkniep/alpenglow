// Copyright (c) Anza Technology, Inc.
// SPDX-License-Identifier: Apache-2.0

#![expect(clippy::unwrap_used, reason = "benchmarks panic on setup failure")]

use alpenglow::crypto::merkle::{SliceMerkleTree, SliceProof};
use alpenglow::crypto::{IndividualSignature, Signature, aggsig, coded, hash, signature, wots};
use alpenglow::shredder::{MAX_DATA_PER_SHRED, MAX_DATA_PER_SLICE};
use alpenglow::{Stake, ValidatorIndex};
use divan::counter::{BytesCount, ItemsCount};
use rand::prelude::*;

fn main() {
    // run registered benchmarks.
    divan::main();
}

#[divan::bench(name = "hash", consts = [16, 32, MAX_DATA_PER_SHRED, MAX_DATA_PER_SLICE])]
fn hash_bytes<const N: usize>(bencher: divan::Bencher) {
    bencher
        .counter(BytesCount::new(N))
        .with_inputs(|| (0..N).map(|_| rand::random::<u8>()).collect())
        .bench_values(|s: Vec<u8>| hash(&s));
}

#[divan::bench(consts = [64, 512, 1024])]
fn merkle_tree<const N: usize>(bencher: divan::Bencher) {
    bencher
        .counter(ItemsCount::new(1_usize))
        .with_inputs(|| {
            let mut rng = rand::rng();
            let mut leaves = vec![Vec::new(); N];
            for leaf in &mut leaves {
                rng.fill_bytes(leaf);
            }
            leaves
        })
        .bench_values(|leaves: Vec<Vec<u8>>| {
            let _ = SliceMerkleTree::new(&leaves);
        });
}

#[divan::bench(consts = [64, 512, 1024])]
fn merkle_proof<const N: usize>(bencher: divan::Bencher) {
    bencher
        .counter(ItemsCount::new(1_usize))
        .with_inputs(|| {
            let mut rng = rand::rng();
            let mut leaves = vec![Vec::new(); N];
            for leaf in &mut leaves {
                rng.fill_bytes(leaf);
            }
            SliceMerkleTree::new(&leaves)
        })
        .bench_values(|tree: SliceMerkleTree| tree.create_proof(0));
}

#[divan::bench(consts = [64, 512, 1024])]
fn merkle_verify<const N: usize>(bencher: divan::Bencher) {
    bencher
        .counter(ItemsCount::new(1_usize))
        .with_inputs(|| {
            let mut rng = rand::rng();
            let mut leaves = vec![Vec::new(); N];
            for leaf in &mut leaves {
                rng.fill_bytes(leaf);
            }
            let tree = SliceMerkleTree::new(&leaves);
            let proof = tree.create_proof(0);
            (tree, leaves[0].clone(), 0, proof)
        })
        .bench_values(
            |(tree, data, index, proof): (SliceMerkleTree, Vec<u8>, usize, SliceProof)| {
                SliceMerkleTree::check_proof(&data, index, &tree.get_root(), &proof)
            },
        );
}

#[divan::bench]
fn sign_ed25519(bencher: divan::Bencher) {
    bencher
        .counter(ItemsCount::new(1_usize))
        .with_inputs(|| {
            let mut rng = rand::rng();
            let mut bytes = [0; 128];
            rng.fill_bytes(&mut bytes);
            let sk = signature::SecretKey::new(&mut rng);
            (sk, bytes)
        })
        .bench_values(|(sk, bytes): (signature::SecretKey, [u8; 128])| {
            let _ = sk.sign_bytes(&bytes);
        });
}

#[divan::bench]
fn verify_ed25519(bencher: divan::Bencher) {
    bencher
        .counter(ItemsCount::new(1_usize))
        .with_inputs(|| {
            let mut rng = rand::rng();
            let mut bytes = [0; 128];
            rng.fill_bytes(&mut bytes);
            let sk = signature::SecretKey::new(&mut rng);
            (sk.sign_bytes(&bytes), bytes, sk.to_pk())
        })
        .bench_values(
            |(sig, bytes, pk): (Signature, [u8; 128], signature::PublicKey)| {
                sig.verify_bytes(&bytes, &pk)
            },
        );
}

#[divan::bench(consts = [100, 1000, 10_000])]
fn aggregate_bls<const N: usize>(bencher: divan::Bencher) {
    bencher
        .counter(ItemsCount::new(1_usize))
        .with_inputs(|| {
            let mut rng = rand::rng();
            let mut bytes = [0; 128];
            let mut pks = Vec::new();
            for _ in 0..N {
                rng.fill_bytes(&mut bytes);
                let sk = blst::min_pk::SecretKey::key_gen(&bytes, &[]).unwrap();
                pks.push(sk.sk_to_pk());
            }
            pks
        })
        .bench_values(|pks: Vec<blst::min_pk::PublicKey>| {
            let pk_refs: Vec<_> = pks.iter().collect();
            blst::min_pk::AggregatePublicKey::aggregate(&pk_refs, false)
        });
}

#[divan::bench]
fn compress_bls(bencher: divan::Bencher) {
    bencher
        .counter(ItemsCount::new(1_usize))
        .with_inputs(|| {
            let mut rng = rand::rng();
            let mut ikm = [0; 32];
            let mut msg = [0; 32];
            rng.fill_bytes(&mut ikm);
            rng.fill_bytes(&mut msg);
            let sk = blst::min_sig::SecretKey::key_gen(&ikm, &[]).unwrap();
            sk.sign(&msg, &[], &[])
        })
        .bench_values(|sig: blst::min_sig::Signature| sig.compress());
}

#[divan::bench]
fn uncompress_bls(bencher: divan::Bencher) {
    bencher
        .counter(ItemsCount::new(1_usize))
        .with_inputs(|| {
            let mut rng = rand::rng();
            let mut ikm = [0; 32];
            let mut msg = [0; 32];
            rng.fill_bytes(&mut ikm);
            rng.fill_bytes(&mut msg);
            let sk = blst::min_sig::SecretKey::key_gen(&ikm, &[]).unwrap();
            let sig = sk.sign(&msg, &[], &[]);
            sig.compress()
        })
        .bench_values(|comp: [u8; 48]| blst::min_sig::Signature::uncompress(&comp));
}

#[divan::bench]
fn sign_bls(bencher: divan::Bencher) {
    bencher
        .counter(ItemsCount::new(1_usize))
        .with_inputs(|| {
            let mut rng = rand::rng();
            let mut bytes = [0; 128];
            rng.fill_bytes(&mut bytes);
            let sk = aggsig::SecretKey::new(&mut rng);
            (sk, bytes)
        })
        .bench_values(|(sk, bytes): (aggsig::SecretKey, [u8; 128])| {
            let _ = sk.sign_bytes(&bytes);
        });
}

#[divan::bench]
fn verify_bls(bencher: divan::Bencher) {
    bencher
        .counter(ItemsCount::new(1_usize))
        .with_inputs(|| {
            let mut rng = rand::rng();
            let mut bytes = [0; 128];
            rng.fill_bytes(&mut bytes);
            let sk = aggsig::SecretKey::new(&mut rng);
            (sk.sign_bytes(&bytes), bytes, sk.to_pk())
        })
        .bench_values(
            |(sig, bytes, pk): (IndividualSignature, [u8; 128], aggsig::PublicKey)| {
                sig.verify_bytes(&bytes, &pk)
            },
        );
}

/// Arbitrary seed, key identifier and message for the WOTS-TS benchmarks.
fn wots_inputs() -> (wots::Seed, wots::KeyId, [u8; 32]) {
    let mut rng = rand::rng();
    let (mut seed, mut key, mut message) = ([0; 32], [0; wots::KEY_ID_BYTES], [0; 32]);
    rng.fill_bytes(&mut seed);
    rng.fill_bytes(&mut key);
    rng.fill_bytes(&mut message);
    (wots::Seed(seed), wots::KeyId(key), message)
}

#[divan::bench]
fn keygen_wots(bencher: divan::Bencher) {
    bencher
        .with_inputs(wots_inputs)
        .bench_values(|(seed, key, _)| wots::public_key(&seed, key));
}

#[divan::bench]
fn sign_wots(bencher: divan::Bencher) {
    bencher
        .with_inputs(wots_inputs)
        .bench_values(|(seed, key, message)| wots::sign(&seed, key, &message));
}

#[divan::bench]
fn verify_wots(bencher: divan::Bencher) {
    bencher
        .with_inputs(|| {
            let (seed, key, message) = wots_inputs();
            let public_key = wots::public_key(&seed, key);
            let signature = wots::sign(&seed, key, &message);
            (public_key, key, message, signature)
        })
        .bench_values(|(public_key, key, message, signature)| {
            wots::verify(&public_key, key, &message, &signature)
        });
}

/// Arbitrary seed, key identifier and hash for the benchmarks of coded signatures,
/// and the positions of a validator that signs `N` symbols.
fn coded_inputs<const N: usize>() -> (wots::Seed, wots::KeyId, [u8; 32], coded::PositionRange) {
    let (seed, key, hash) = wots_inputs();
    // a position stands for one in 250 parts of the stake
    let stakes = [Stake::new(N as u64), Stake::new(250 - N as u64)];
    let positions = coded::Positions::new(&stakes);
    let positions = positions
        .of(ValidatorIndex::new(0))
        .expect("first of two validators has positions");
    assert_eq!(positions.num_symbols(), N);
    (seed, key, hash, positions.clone())
}

#[divan::bench(consts = [1, 5, 26])]
fn keygen_coded<const N: usize>(bencher: divan::Bencher) {
    bencher
        .with_inputs(coded_inputs::<N>)
        .bench_values(|(seed, key, _, positions)| coded::public_key(&seed, key, &positions));
}

#[divan::bench(consts = [1, 5, 26])]
fn sign_coded<const N: usize>(bencher: divan::Bencher) {
    bencher
        .with_inputs(coded_inputs::<N>)
        .bench_values(|(seed, key, hash, positions)| coded::sign(&seed, key, &hash, &positions));
}

#[divan::bench(consts = [1, 5, 26])]
fn verify_coded<const N: usize>(bencher: divan::Bencher) {
    bencher
        .with_inputs(|| {
            let (seed, key, hash, positions) = coded_inputs::<N>();
            let public_key = coded::public_key(&seed, key, &positions);
            let signature = coded::sign(&seed, key, &hash, &positions);
            (public_key, key, hash, positions, signature)
        })
        .bench_values(|(public_key, key, hash, positions, signature)| {
            coded::verify(&public_key, key, &hash, &positions, &signature)
        });
}
