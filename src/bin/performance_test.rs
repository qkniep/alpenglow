// Copyright (c) Anza Technology, Inc.
// SPDX-License-Identifier: Apache-2.0

//! Latency and bandwidth measurements of a cluster on a simulated network.
//!
//! Runs full nodes in one process, connected by a [`SimulatedNetworkCore`].
//! Everything a node sends goes through a [`Metered`] network, which counts it.
//! The report is printed to stdout, logs go to stderr.
//!
//! All nodes share the cores of one machine and the tokio runtime.
//! Latencies therefore include the cost of all nodes' cryptography,
//! and grow once the nodes together need more than the available cores.

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;
use std::io::Write as _;
use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use alpenglow::all2all::TrivialAll2All;
use alpenglow::consensus::{ConsensusMessage, EpochInfo, SharedPool, ValidatorEpochInfo, Vote};
use alpenglow::crypto::aggsig;
use alpenglow::crypto::signature::SecretKey;
use alpenglow::disseminator::Rotor;
use alpenglow::disseminator::rotor::{IidQuorumSampler, StakeWeightedSampler};
use alpenglow::network::simulated::SimulatedNetworkCore;
use alpenglow::network::{Network, SimulatedNetwork, UdpNetwork, localhost_ip_sockaddr};
use alpenglow::repair::{RepairRequest, RepairResponse};
use alpenglow::shredder::Shred;
use alpenglow::types::Slot;
use alpenglow::{Alpenglow, Stake, Transaction, ValidatorIndex, ValidatorInfo, logging};
use anyhow::{Context, Result};
use clap::Parser;
use parking_lot::Mutex;
use tokio::sync::mpsc;
use tokio_util::sync::CancellationToken;
use wincode::SchemaWrite;
use wincode::config::DefaultConfig;

/// Channels of a node, each of which is a separate participant of the simulated network.
const ALL2ALL: u64 = 0;
const DISSEMINATOR: u64 = 1;
const REPAIR_REQUESTER: u64 = 2;
const REPAIR_RESPONDER: u64 = 3;

/// How long nodes keep running after the measurement, for the last blocks to be finalized.
const DRAIN: Duration = Duration::from_secs(2);

/// Performance test with simulated network.
#[derive(Debug, Parser)]
#[command(version, about)]
struct Args {
    /// Number of nodes, all with the same stake.
    #[arg(long, default_value_t = 11)]
    nodes: u64,
    /// Duration of the measurement in seconds.
    #[arg(long, default_value_t = 60)]
    duration_secs: u64,
    /// Time in seconds the nodes run before the measurement starts.
    #[arg(long, default_value_t = 5)]
    warmup_secs: u64,
    /// One-way latency between any two nodes in milliseconds.
    ///
    /// By default, nodes are in three clusters with 6/11, 4/11 and 1/11 of the nodes.
    /// Latency is 20 ms within the first, 60 ms within the second, and 100 ms otherwise.
    /// Either way, every packet takes up to 5 ms longer, chosen at random.
    #[arg(long)]
    latency_ms: Option<u64>,
    /// Uplink bandwidth of each node in Mbit/s, unlimited by default.
    ///
    /// Whatever a node sends queues up for its uplink, and is sent at this rate.
    #[arg(long)]
    uplink_mbit: Option<f64>,
    /// Number of nodes that are offline for the whole run, spread evenly over the node indices.
    ///
    /// With more than 20% of the nodes offline no block is fast-finalized.
    #[arg(long, default_value_t = 0)]
    offline: u64,
    /// Appends the results as one row to this CSV file, with a header if the file is new.
    #[arg(long)]
    csv: Option<PathBuf>,
}

impl Args {
    /// Returns whether the node with the given index is offline.
    const fn is_offline(&self, node: u64) -> bool {
        (node + 1) * self.offline / self.nodes > node * self.offline / self.nodes
    }
}

#[tokio::main]
#[hotpath::main]
async fn main() -> Result<()> {
    let args = Args::parse();
    anyhow::ensure!(
        args.offline < args.nodes,
        "at least one node has to be online"
    );
    anyhow::ensure!(
        args.uplink_mbit.is_none_or(|mbit| mbit > 0.0),
        "uplink bandwidth has to be positive"
    );
    logging::enable_logforth();

    let report = run(&args).await;
    print!("{}", report.render());
    if let Some(path) = &args.csv {
        report
            .append_csv(path)
            .with_context(|| format!("failed to write {}", path.display()))?;
    }

    Ok(())
}

type TestNode = Alpenglow<
    TrivialAll2All<Metered<SimulatedNetwork<ConsensusMessage, ConsensusMessage>>>,
    Rotor<Metered<SimulatedNetwork<Shred, Shred>>, IidQuorumSampler<StakeWeightedSampler>>,
    UdpNetwork<Transaction, Transaction>,
>;

/// Kinds of messages the measurement tells apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// Notarization and notar-fallback votes, which are about a block.
    BlockVote,
    /// Skip, skip-fallback and finalization votes, which are about a slot only.
    SlotVote,
    Cert,
    Shred,
    /// Repair requests and responses.
    Repair,
}

impl Kind {
    const ALL: [Self; 5] = [
        Self::BlockVote,
        Self::SlotVote,
        Self::Cert,
        Self::Shred,
        Self::Repair,
    ];

    const fn name(self) -> &'static str {
        match self {
            Self::BlockVote => "block_vote",
            Self::SlotVote => "slot_vote",
            Self::Cert => "cert",
            Self::Shred => "shred",
            Self::Repair => "repair",
        }
    }
}

/// Messages the measurement knows how to classify.
trait Measured {
    /// Returns which kind of message this is.
    fn kind(&self) -> Kind;

    /// Returns slot and signer, if this is a notarization vote.
    fn notar_vote(&self) -> Option<(Slot, ValidatorIndex)> {
        None
    }
}

impl Measured for ConsensusMessage {
    fn kind(&self) -> Kind {
        match self {
            Self::Vote(Vote::Notar(_) | Vote::NotarFallback(_)) => Kind::BlockVote,
            Self::Vote(Vote::Skip(_) | Vote::SkipFallback(_) | Vote::Final(_)) => Kind::SlotVote,
            Self::Cert(_) => Kind::Cert,
        }
    }

    fn notar_vote(&self) -> Option<(Slot, ValidatorIndex)> {
        match self {
            Self::Vote(vote @ Vote::Notar(_)) => Some((vote.slot(), vote.signer())),
            Self::Vote(_) | Self::Cert(_) => None,
        }
    }
}

impl Measured for Shred {
    fn kind(&self) -> Kind {
        Kind::Shred
    }
}

impl Measured for RepairRequest {
    fn kind(&self) -> Kind {
        Kind::Repair
    }
}

impl Measured for RepairResponse {
    fn kind(&self) -> Kind {
        Kind::Repair
    }
}

/// Bytes and packets sent.
#[derive(Default)]
struct Counter {
    bytes: AtomicU64,
    packets: AtomicU64,
}

/// Everything the [`Metered`] networks of all nodes observe.
struct Stats {
    epoch_info: EpochInfo,
    /// Nodes by the addresses of their channels.
    nodes_by_addr: HashMap<SocketAddr, usize>,
    /// What each node sent to other nodes, by kind of message.
    sent: Vec<[Counter; Kind::ALL.len()]>,
    /// Number of bytes other nodes sent to each node.
    received: Vec<AtomicU64>,
    /// When the leader of each slot first broadcast its notarization vote.
    ///
    /// A leader votes for its own block once it has produced all of it.
    block_times: Mutex<BTreeMap<Slot, Instant>>,
}

impl Stats {
    fn new(epoch_info: EpochInfo) -> Self {
        let validators = epoch_info.validators();
        let mut nodes_by_addr = HashMap::new();
        for v in validators {
            for addr in [
                v.all2all_address,
                v.disseminator_address,
                v.repair_requester_address,
                v.repair_responder_address,
            ] {
                nodes_by_addr.insert(addr, v.id.as_usize());
            }
        }
        Self {
            sent: validators.iter().map(|_| Default::default()).collect(),
            received: validators.iter().map(|_| AtomicU64::new(0)).collect(),
            nodes_by_addr,
            epoch_info,
            block_times: Mutex::new(BTreeMap::new()),
        }
    }

    /// Returns whether the address is one of the given node's own.
    fn is_address_of(&self, node: usize, addr: &SocketAddr) -> bool {
        self.nodes_by_addr.get(addr) == Some(&node)
    }

    /// Records that `node` sends one copy of the message to each of the addresses.
    ///
    /// Counts the serialized message, without the headers of lower layers.
    /// Copies a node sends to itself never leave the node, and are not counted.
    /// Returns the size of one copy in bytes.
    fn record<M>(&self, node: usize, msg: &M, to: &[SocketAddr]) -> u64
    where
        M: Measured + SchemaWrite<DefaultConfig, Src = M>,
    {
        let size = wincode::serialized_size(msg).expect("in-memory messages have a size");
        let counter = &self.sent[node][msg.kind() as usize];
        for addr in to {
            let receiver = self.nodes_by_addr.get(addr).copied();
            if receiver == Some(node) {
                continue;
            }
            counter.bytes.fetch_add(size, Ordering::Relaxed);
            counter.packets.fetch_add(1, Ordering::Relaxed);
            if let Some(receiver) = receiver {
                self.received[receiver].fetch_add(size, Ordering::Relaxed);
            }
        }

        if let Some((slot, signer)) = msg.notar_vote()
            && signer.as_usize() == node
            && self.epoch_info.leader(slot).id == signer
        {
            let mut block_times = self.block_times.lock();
            block_times.entry(slot).or_insert_with(Instant::now);
        }
        size
    }

    /// Returns the counters as they are right now.
    fn snapshot(&self) -> Snapshot {
        let load = |counter: &Counter| {
            let bytes = counter.bytes.load(Ordering::Relaxed);
            (bytes, counter.packets.load(Ordering::Relaxed))
        };
        Snapshot {
            taken_at: Instant::now(),
            sent: self
                .sent
                .iter()
                .map(|node| node.each_ref().map(load))
                .collect(),
            received: self
                .received
                .iter()
                .map(|bytes| bytes.load(Ordering::Relaxed))
                .collect(),
        }
    }
}

/// Values of the counters of [`Stats`] at some point in time.
struct Snapshot {
    taken_at: Instant,
    /// Bytes and packets by node and kind.
    sent: Vec<[(u64, u64); Kind::ALL.len()]>,
    /// Bytes by node.
    received: Vec<u64>,
}

/// Uplink of a node, which all of its channels share.
///
/// Sends one packet after the other at a fixed rate, so that packets queue up.
/// The queue has no limit, so a node that keeps sending faster than its uplink
/// allows sees its packets arrive later and later, instead of losing any.
struct Uplink {
    bytes_per_sec: f64,
    /// When the uplink is done sending everything handed to it so far.
    busy_until: Mutex<Instant>,
}

impl Uplink {
    /// How much earlier than scheduled packets may leave.
    // NOTE: Timers have millisecond resolution, while most packets take less to send.
    // Waiting for each of them separately would make the uplink slower than its rate.
    const BURST: Duration = Duration::from_millis(2);

    fn new(mbit_per_sec: f64) -> Self {
        Self {
            bytes_per_sec: mbit_per_sec * 1e6 / 8.0,
            busy_until: Mutex::new(Instant::now()),
        }
    }

    /// Queues a packet of the given size.
    ///
    /// Returns when the uplink is done sending it.
    fn schedule(&self, bytes: u64) -> Instant {
        let mut busy_until = self.busy_until.lock();
        let start = (*busy_until).max(Instant::now());
        *busy_until = start + Duration::from_secs_f64(bytes as f64 / self.bytes_per_sec);
        *busy_until
    }
}

/// What the [`Metered`] networks of one node have in common.
#[derive(Clone)]
struct Meter {
    /// Index of the node.
    node: usize,
    stats: Arc<Stats>,
    /// Rate limit for everything the node sends to other nodes, if any.
    uplink: Option<Arc<Uplink>>,
}

/// Copies of a message that wait for the [`Uplink`] of their sender.
struct Queued<M> {
    message: M,
    /// Who the copies are for, and when the uplink is done sending each of them.
    copies: Vec<(SocketAddr, Instant)>,
}

/// A [`Network`] that reports everything sent over it to [`Stats`].
///
/// Also delays what is sent to other nodes by as long as the node's [`Uplink`] needs.
/// Sending still returns right away, like writing to a socket does.
struct Metered<N: Network> {
    inner: Arc<N>,
    meter: Meter,
    /// Where messages wait for the uplink, if the node has one.
    queue: Option<mpsc::UnboundedSender<Queued<N::Send>>>,
}

impl<N> Metered<N>
where
    N: Network + 'static,
    N::Send: Send,
{
    fn new(inner: N, meter: Meter) -> Self {
        let inner = Arc::new(inner);
        let queue = meter.uplink.is_some().then(|| {
            let (sender, receiver) = mpsc::unbounded_channel();
            tokio::spawn(Self::send_queued(Arc::clone(&inner), receiver));
            sender
        });
        Self {
            inner,
            meter,
            queue,
        }
    }

    /// Sends the queued copies of messages once the uplink is done with them.
    async fn send_queued(inner: Arc<N>, mut queue: mpsc::UnboundedReceiver<Queued<N::Send>>) {
        while let Some(Queued { message, copies }) = queue.recv().await {
            for (addr, done) in copies {
                let wait = done.saturating_duration_since(Instant::now() + Uplink::BURST);
                if !wait.is_zero() {
                    tokio::time::sleep(wait).await;
                }
                // the sender was told its message is on the way, there is nobody left to tell
                let _ = inner.send(&message, addr).await;
            }
        }
    }
}

impl<N> Network for Metered<N>
where
    N: Network,
    N::Send: Measured + SchemaWrite<DefaultConfig, Src = N::Send> + Clone + Send + Sync,
{
    type Send = N::Send;
    type Recv = N::Recv;

    async fn send(&self, message: &Self::Send, addr: SocketAddr) -> std::io::Result<()> {
        self.send_to_many(message, [addr]).await
    }

    async fn send_to_many(
        &self,
        message: &Self::Send,
        addrs: impl IntoIterator<Item = SocketAddr> + Send,
    ) -> std::io::Result<()> {
        let Meter {
            node,
            stats,
            uplink,
        } = &self.meter;
        let addrs: Vec<SocketAddr> = addrs.into_iter().collect();
        let size = stats.record(*node, message, &addrs);
        let (Some(uplink), Some(queue)) = (uplink, &self.queue) else {
            return self.inner.send_to_many(message, addrs).await;
        };

        // what a node sends to itself does not need the uplink
        let (own, others): (Vec<_>, Vec<_>) =
            (addrs.into_iter()).partition(|addr| stats.is_address_of(*node, addr));
        let copies = (others.into_iter())
            .map(|addr| (addr, uplink.schedule(size)))
            .collect();
        // fails only once the nodes shut down
        let _ = queue.send(Queued {
            message: message.clone(),
            copies,
        });
        self.inner.send_to_many(message, own).await
    }

    async fn receive(&self) -> std::io::Result<Self::Recv> {
        self.inner.receive().await
    }
}

/// Returns the one-way latency between nodes `a` and `b` out of `count` nodes.
fn link_latency(a: u64, b: u64, count: u64, uniform_ms: Option<u64>) -> Duration {
    if let Some(latency_ms) = uniform_ms {
        return Duration::from_millis(latency_ms);
    }
    let cluster = |v: u64| match v * 11 / count {
        0..6 => 0,
        6..10 => 1,
        _ => 2,
    };
    let latency_ms = match (cluster(a), cluster(b)) {
        (0, 0) => 20,
        (1, 1) => 60,
        _ => 100,
    };
    Duration::from_millis(latency_ms)
}

/// Joins the simulated network as `id`, which is one of the channels of the meter's node.
async fn join<S, R>(
    core: &Arc<SimulatedNetworkCore>,
    id: ValidatorIndex,
    meter: &Meter,
) -> Metered<SimulatedNetwork<S, R>>
where
    SimulatedNetwork<S, R>: Network<Send = S> + 'static,
    S: Send,
{
    Metered::new(core.join_unlimited(id).await, meter.clone())
}

/// Joins the simulated network as `id`, only to discard everything that arrives there.
// NOTE: The simulated network stops delivering packets once too many of them
// wait to be received by one of its participants, even to all the others.
async fn join_offline<M>(core: &Arc<SimulatedNetworkCore>, id: ValidatorIndex)
where
    SimulatedNetwork<M, M>: Network + 'static,
{
    let network: SimulatedNetwork<M, M> = core.join_unlimited(id).await;
    tokio::spawn(async move { while network.receive().await.is_ok() {} });
}

/// Creates the nodes that are online.
async fn create_test_nodes(args: &Args) -> (Vec<TestNode>, Arc<Stats>) {
    let count = args.nodes;

    // every channel of a node has its own identity in the simulated network
    let channel_id = |node: u64, channel: u64| ValidatorIndex::new(node + channel * count);
    let channel_address = |node: u64, channel: u64| {
        let port = (node + channel * count).try_into();
        localhost_ip_sockaddr(port.expect("node count fits in u16 port range"))
    };

    let core = Arc::new(SimulatedNetworkCore::default().with_packet_loss(0.0));
    for a in 0..count {
        for b in 0..count {
            let latency = link_latency(a, b, count, args.latency_ms);
            // repair requesters only ever talk to repair responders
            for (channel_a, channel_b) in [
                (ALL2ALL, ALL2ALL),
                (DISSEMINATOR, DISSEMINATOR),
                (REPAIR_REQUESTER, REPAIR_RESPONDER),
            ] {
                let (id_a, id_b) = (channel_id(a, channel_a), channel_id(b, channel_b));
                core.set_latency(id_a, id_b, latency).await;
            }
        }
    }

    // prepare validator info for all nodes
    let mut rng = rand::rng();
    let mut sks = Vec::new();
    let mut voting_sks = Vec::new();
    let mut validators = Vec::new();
    for id in 0..count {
        sks.push(SecretKey::new(&mut rng));
        voting_sks.push(aggsig::SecretKey::new(&mut rng));
        validators.push(ValidatorInfo {
            id: ValidatorIndex::new(id),
            stake: Stake::new(1),
            pubkey: sks[id as usize].to_pk(),
            voting_pubkey: voting_sks[id as usize].to_pk(),
            all2all_address: channel_address(id, ALL2ALL),
            disseminator_address: channel_address(id, DISSEMINATOR),
            repair_requester_address: channel_address(id, REPAIR_REQUESTER),
            repair_responder_address: channel_address(id, REPAIR_RESPONDER),
        });
    }

    // turn validator info into actual nodes
    let shared_epoch = EpochInfo::new(validators.clone());
    let stats = Arc::new(Stats::new(shared_epoch.clone()));
    let mut nodes = Vec::with_capacity(validators.len());
    for v in &validators {
        let (id, node) = (v.id.inner(), v.id.as_usize());
        if args.is_offline(id) {
            join_offline::<ConsensusMessage>(&core, channel_id(id, ALL2ALL)).await;
            join_offline::<Shred>(&core, channel_id(id, DISSEMINATOR)).await;
            join_offline::<RepairResponse>(&core, channel_id(id, REPAIR_REQUESTER)).await;
            join_offline::<RepairRequest>(&core, channel_id(id, REPAIR_RESPONDER)).await;
            continue;
        }
        let meter = Meter {
            node,
            stats: Arc::clone(&stats),
            uplink: args.uplink_mbit.map(|mbit| Arc::new(Uplink::new(mbit))),
        };
        let all2all = join(&core, channel_id(id, ALL2ALL), &meter).await;
        let disseminator = join(&core, channel_id(id, DISSEMINATOR), &meter).await;
        let repair_requester = join(&core, channel_id(id, REPAIR_REQUESTER), &meter).await;
        let repair_responder = join(&core, channel_id(id, REPAIR_RESPONDER), &meter).await;

        let epoch_info = Arc::new(ValidatorEpochInfo::new(v.id, shared_epoch.clone()));
        let all2all = TrivialAll2All::new(validators.clone(), all2all);
        let disseminator = Rotor::new(disseminator, epoch_info.clone());
        nodes.push(Alpenglow::new(
            sks[node].clone(),
            voting_sks[node].clone(),
            all2all,
            disseminator,
            repair_requester,
            repair_responder,
            epoch_info,
            UdpNetwork::new_with_any_port(),
        ));
    }
    (nodes, stats)
}

/// Records when each node finalizes each slot, until `stop` is cancelled.
///
/// Returns the finalization times by online node.
/// A slot counts as finalized once the node's highest finalized slot reaches it.
// NOTE: This also holds for slots that end up skipped below a finalized slot.
// Those are no blocks though, so they have no entry in `Stats::block_times`.
async fn track_finalization(
    pools: Vec<SharedPool>,
    stop: CancellationToken,
) -> Vec<BTreeMap<Slot, Instant>> {
    let mut finalized = vec![Slot::genesis(); pools.len()];
    let mut times = vec![BTreeMap::new(); pools.len()];
    while !stop.is_cancelled() {
        tokio::time::sleep(Duration::from_millis(1)).await;
        for (i, pool) in pools.iter().enumerate() {
            let new_finalized = pool.read().await.finalized_slot();
            let now = Instant::now();
            while finalized[i] < new_finalized {
                finalized[i] = finalized[i].next();
                times[i].insert(finalized[i], now);
            }
        }
    }
    times
}

/// Runs the cluster and measures it.
async fn run(args: &Args) -> Report {
    let (nodes, stats) = create_test_nodes(args).await;
    let mut node_cancel_tokens = Vec::new();
    let mut pools = Vec::new();
    for node in nodes {
        pools.push(node.get_pool());
        node_cancel_tokens.push(node.get_cancel_token());
        tokio::spawn(node.run());
    }
    let stop_tracking = CancellationToken::new();
    let tracker = tokio::spawn(track_finalization(pools, stop_tracking.clone()));

    tokio::time::sleep(Duration::from_secs(args.warmup_secs)).await;
    let start = stats.snapshot();
    tokio::time::sleep(Duration::from_secs(args.duration_secs)).await;
    let end = stats.snapshot();
    tokio::time::sleep(DRAIN).await;

    stop_tracking.cancel();
    let finalization_times = tracker.await.expect("finalization tracker does not panic");
    for token in node_cancel_tokens {
        token.cancel();
    }

    let block_times = stats.block_times.lock().clone();
    Report::new(args, &start, &end, &block_times, &finalization_times)
}

/// Distribution of a set of durations, in milliseconds.
#[derive(Clone, Copy, Debug)]
struct Distribution {
    mean: f64,
    p50: f64,
    p90: f64,
    p99: f64,
    max: f64,
}

impl Distribution {
    /// Summarizes the given durations, as NaN if there are none.
    fn new(mut values_ms: Vec<f64>) -> Self {
        values_ms.sort_by(f64::total_cmp);
        let quantile = |q: f64| {
            let rank = (q * values_ms.len() as f64).ceil() as usize;
            let index = rank.clamp(1, values_ms.len().max(1)) - 1;
            values_ms.get(index).copied().unwrap_or(f64::NAN)
        };
        Self {
            mean: mean(&values_ms),
            p50: quantile(0.5),
            p90: quantile(0.9),
            p99: quantile(0.99),
            max: quantile(1.0),
        }
    }
}

/// Returns the mean of the values, which is NaN if there are none.
fn mean(values: &[f64]) -> f64 {
    values.iter().sum::<f64>() / values.len() as f64
}

/// What one kind of message costs.
#[derive(Clone, Copy, Debug)]
struct KindUsage {
    kind: Kind,
    /// Average upload rate of a node in kbit/s.
    kbit_per_node: f64,
    /// Average number of packets a node sends per block.
    packets_per_node_per_block: f64,
    /// Average size of a message in bytes.
    message_bytes: f64,
}

/// Results of one measurement.
#[derive(Debug)]
struct Report {
    nodes: u64,
    offline: u64,
    latency_ms: Option<u64>,
    uplink_mbit: Option<f64>,
    /// Actual duration of the measurement in seconds.
    duration_secs: f64,
    /// Number of blocks leaders completed during the measurement.
    blocks: usize,
    /// Number of slots between the first and last block for which no block was completed.
    missed_slots: u64,
    /// Number of the blocks that not all online nodes finalized until the end of the run.
    unfinalized_blocks: usize,
    /// Time from a leader completing its block until a node finalizes it,
    /// over all blocks and nodes.
    finalization: Distribution,
    /// The same, for the first, the median, and the last node to finalize a block.
    finalization_first_node_ms: f64,
    finalization_median_node_ms: f64,
    finalization_last_node_ms: f64,
    /// Time between the completion of consecutive blocks of the same leader window.
    block_interval_in_window_ms: f64,
    /// Time between the completion of consecutive blocks of different leader windows.
    block_interval_handover_ms: f64,
    usage: Vec<KindUsage>,
    upload_kbit_per_node: f64,
    upload_kbit_max_node: f64,
    download_kbit_per_node: f64,
    download_kbit_max_node: f64,
}

impl Report {
    fn new(
        args: &Args,
        start: &Snapshot,
        end: &Snapshot,
        block_times: &BTreeMap<Slot, Instant>,
        finalization_times: &[BTreeMap<Slot, Instant>],
    ) -> Self {
        let duration = end.taken_at.saturating_duration_since(start.taken_at);
        let duration_secs = duration.as_secs_f64();
        let ms =
            |from: Instant, to: Instant| to.saturating_duration_since(from).as_secs_f64() * 1e3;

        // blocks that were completed during the measurement
        let blocks: Vec<(Slot, Instant)> = block_times
            .iter()
            .filter(|&(_, time)| (start.taken_at..end.taken_at).contains(time))
            .map(|(slot, time)| (*slot, *time))
            .collect();
        let missed_slots = match (blocks.first(), blocks.last()) {
            (Some((first, _)), Some((last, _))) => {
                last.inner() - first.inner() + 1 - blocks.len() as u64
            }
            _ => 0,
        };

        let mut latencies = Vec::new();
        let (mut first_node, mut median_node, mut last_node) = (Vec::new(), Vec::new(), Vec::new());
        let mut unfinalized_blocks = 0;
        for (slot, completed) in &blocks {
            let finalized = finalization_times.iter().map(|times| times.get(slot));
            let Some(finalized) = finalized.collect::<Option<Vec<_>>>() else {
                unfinalized_blocks += 1;
                continue;
            };
            let mut block_latencies: Vec<f64> =
                finalized.into_iter().map(|t| ms(*completed, *t)).collect();
            block_latencies.sort_by(f64::total_cmp);
            first_node.push(block_latencies[0]);
            median_node.push(block_latencies[(block_latencies.len() - 1) / 2]);
            last_node.push(block_latencies[block_latencies.len() - 1]);
            latencies.extend(block_latencies);
        }

        let (mut in_window, mut handover) = (Vec::new(), Vec::new());
        for pair in blocks.windows(2) {
            let ((prev_slot, prev_time), (slot, time)) = (pair[0], pair[1]);
            if prev_slot.next() != slot {
                continue;
            }
            let intervals = if slot.is_start_of_window() {
                &mut handover
            } else {
                &mut in_window
            };
            intervals.push(ms(prev_time, time));
        }

        // offline nodes neither send anything, nor do they count as receivers
        let online: Vec<usize> = (0..args.nodes)
            .filter(|node| !args.is_offline(*node))
            .map(|node| node as usize)
            .collect();
        let nodes = online.len() as f64;
        let kbit = |bytes: u64| bytes as f64 * 8.0 / 1e3 / duration_secs;
        let usage = Kind::ALL
            .into_iter()
            .map(|kind| {
                let sent = |snapshot: &Snapshot| {
                    let per_node = snapshot.sent.iter().map(|node| node[kind as usize]);
                    per_node.fold((0, 0), |sum, node| (sum.0 + node.0, sum.1 + node.1))
                };
                let (bytes, packets) = (sent(end).0 - sent(start).0, sent(end).1 - sent(start).1);
                KindUsage {
                    kind,
                    kbit_per_node: kbit(bytes) / nodes,
                    packets_per_node_per_block: packets as f64 / nodes / blocks.len().max(1) as f64,
                    message_bytes: bytes as f64 / packets.max(1) as f64,
                }
            })
            .collect();
        let upload: Vec<f64> = (online.iter())
            .map(|&node| {
                let bytes = |snapshot: &Snapshot| {
                    let kinds = snapshot.sent[node].iter();
                    kinds.map(|(bytes, _)| bytes).sum::<u64>()
                };
                kbit(bytes(end) - bytes(start))
            })
            .collect();
        let download: Vec<f64> = (online.iter())
            .map(|&node| kbit(end.received[node] - start.received[node]))
            .collect();

        Self {
            nodes: args.nodes,
            offline: args.offline,
            latency_ms: args.latency_ms,
            uplink_mbit: args.uplink_mbit,
            duration_secs,
            blocks: blocks.len(),
            missed_slots,
            unfinalized_blocks,
            finalization: Distribution::new(latencies),
            finalization_first_node_ms: mean(&first_node),
            finalization_median_node_ms: mean(&median_node),
            finalization_last_node_ms: mean(&last_node),
            block_interval_in_window_ms: mean(&in_window),
            block_interval_handover_ms: mean(&handover),
            usage,
            upload_kbit_per_node: mean(&upload),
            upload_kbit_max_node: upload.iter().copied().fold(0.0, f64::max),
            download_kbit_per_node: mean(&download),
            download_kbit_max_node: download.iter().copied().fold(0.0, f64::max),
        }
    }

    /// Describes the latencies between nodes.
    fn topology(&self) -> String {
        match self.latency_ms {
            Some(latency_ms) => format!("{latency_ms} ms"),
            None => "clusters".to_owned(),
        }
    }

    /// Formats the report for humans.
    fn render(&self) -> String {
        let mut out = String::new();
        let uplink = match self.uplink_mbit {
            Some(mbit) => format!("{mbit} Mbit/s"),
            None => "unlimited".to_owned(),
        };
        let _ = writeln!(
            out,
            "{} nodes ({} offline), latency {}, uplink {uplink}, measured for {:.1} s",
            self.nodes,
            self.offline,
            self.topology(),
            self.duration_secs,
        );

        let _ = writeln!(
            out,
            "\nblocks: {} completed ({:.2}/s), {} slots missed, {} not finalized by all online nodes",
            self.blocks,
            self.blocks as f64 / self.duration_secs,
            self.missed_slots,
            self.unfinalized_blocks,
        );
        let _ = writeln!(
            out,
            "  interval within a leader window: {:8.1} ms",
            self.block_interval_in_window_ms
        );
        let _ = writeln!(
            out,
            "  interval across leader windows:  {:8.1} ms",
            self.block_interval_handover_ms
        );

        let f = &self.finalization;
        let _ = writeln!(out, "\nfinalization, after the leader completed its block:");
        let _ = writeln!(
            out,
            "  all nodes:   mean {:.1}, p50 {:.1}, p90 {:.1}, p99 {:.1}, max {:.1} ms",
            f.mean, f.p50, f.p90, f.p99, f.max
        );
        let _ = writeln!(
            out,
            "  per block:   first node {:.1}, median node {:.1}, last node {:.1} ms",
            self.finalization_first_node_ms,
            self.finalization_median_node_ms,
            self.finalization_last_node_ms,
        );

        let _ = writeln!(out, "\nupload of an average node, by kind of message:");
        let _ = writeln!(
            out,
            "  {:<12}{:>10}{:>16}{:>16}",
            "", "kbit/s", "packets/block", "bytes/message"
        );
        for usage in &self.usage {
            let _ = writeln!(
                out,
                "  {:<12}{:>10.1}{:>16.1}{:>16.1}",
                usage.kind.name(),
                usage.kbit_per_node,
                usage.packets_per_node_per_block,
                usage.message_bytes,
            );
        }
        let _ = writeln!(
            out,
            "  {:<12}{:>10.1}  (busiest node {:.1})",
            "total", self.upload_kbit_per_node, self.upload_kbit_max_node
        );
        let _ = writeln!(
            out,
            "download of an average node: {:.1} kbit/s (busiest node {:.1})",
            self.download_kbit_per_node, self.download_kbit_max_node
        );
        out
    }

    /// Appends the report as one row to the CSV file at `path`.
    ///
    /// Writes the header first, if the file does not exist yet.
    fn append_csv(&self, path: &PathBuf) -> std::io::Result<()> {
        let mut columns: Vec<(String, String)> = vec![
            ("nodes".into(), self.nodes.to_string()),
            ("offline".into(), self.offline.to_string()),
            ("latency".into(), self.topology()),
            (
                "uplink_mbit".into(),
                self.uplink_mbit.map_or(String::new(), |m| m.to_string()),
            ),
            ("duration_secs".into(), format!("{:.1}", self.duration_secs)),
            ("blocks".into(), self.blocks.to_string()),
            ("missed_slots".into(), self.missed_slots.to_string()),
            (
                "unfinalized_blocks".into(),
                self.unfinalized_blocks.to_string(),
            ),
        ];
        let mut number =
            |name: &str, value: f64| columns.push((name.into(), format!("{value:.1}")));
        number("interval_in_window_ms", self.block_interval_in_window_ms);
        number("interval_handover_ms", self.block_interval_handover_ms);
        number("finalization_mean_ms", self.finalization.mean);
        number("finalization_p50_ms", self.finalization.p50);
        number("finalization_p90_ms", self.finalization.p90);
        number("finalization_p99_ms", self.finalization.p99);
        number("finalization_max_ms", self.finalization.max);
        number(
            "finalization_first_node_ms",
            self.finalization_first_node_ms,
        );
        number(
            "finalization_median_node_ms",
            self.finalization_median_node_ms,
        );
        number("finalization_last_node_ms", self.finalization_last_node_ms);
        number("upload_kbit", self.upload_kbit_per_node);
        number("upload_kbit_max_node", self.upload_kbit_max_node);
        number("download_kbit", self.download_kbit_per_node);
        number("download_kbit_max_node", self.download_kbit_max_node);
        for usage in &self.usage {
            let name = usage.kind.name();
            number(&format!("{name}_kbit"), usage.kbit_per_node);
            number(&format!("{name}_bytes"), usage.message_bytes);
        }

        let is_new = !path.exists();
        let mut file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)?;
        let row = |pick: fn(&(String, String)) -> &str| {
            let cells: Vec<&str> = columns.iter().map(pick).collect();
            cells.join(",")
        };
        if is_new {
            writeln!(file, "{}", row(|column| &column.0))?;
        }
        writeln!(file, "{}", row(|column| &column.1))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn offline_nodes_are_spread_evenly() {
        let mut args = Args::parse_from(["performance_test", "--offline", "3"]);
        let offline = |args: &Args| -> Vec<u64> {
            let nodes = 0..args.nodes;
            nodes.filter(|node| args.is_offline(*node)).collect()
        };
        assert_eq!(offline(&args), [3, 7, 10]);

        for count in 0..args.nodes {
            args.offline = count;
            assert_eq!(offline(&args).len() as u64, count);
        }
    }

    #[test]
    fn default_latencies_follow_clusters() {
        let latency_ms = |a, b, count| link_latency(a, b, count, None).as_millis();
        assert_eq!(latency_ms(0, 5, 11), 20);
        assert_eq!(latency_ms(6, 9, 11), 60);
        assert_eq!(latency_ms(5, 6, 11), 100);
        assert_eq!(latency_ms(10, 10, 11), 100);
        // clusters keep their share of the nodes
        assert_eq!(latency_ms(0, 11, 22), 20);
        assert_eq!(latency_ms(12, 19, 22), 60);
        assert_eq!(latency_ms(20, 21, 22), 100);

        assert_eq!(link_latency(0, 10, 11, Some(50)).as_millis(), 50);
    }

    #[test]
    fn distribution_uses_nearest_rank_quantiles() {
        let distribution = Distribution::new((1..=100).rev().map(f64::from).collect());
        assert_eq!(distribution.mean, 50.5);
        assert_eq!(distribution.p50, 50.0);
        assert_eq!(distribution.p90, 90.0);
        assert_eq!(distribution.p99, 99.0);
        assert_eq!(distribution.max, 100.0);

        let single = Distribution::new(vec![7.0]);
        assert_eq!((single.p50, single.p99, single.max), (7.0, 7.0, 7.0));
        assert!(Distribution::new(Vec::new()).p50.is_nan());
        assert!(mean(&[]).is_nan());
    }

    #[test]
    fn uplink_schedules_packets_at_its_rate() {
        // 8 Mbit/s are 1 MB/s, so 1000 packets of 1 kB take a second
        let uplink = Uplink::new(8.0);
        let before = Instant::now();
        let done = (0..1000).map(|_| uplink.schedule(1000)).last().unwrap();
        let after = Instant::now();
        assert!(done >= before + Duration::from_secs(1));
        assert!(done <= after + Duration::from_secs(1));
    }
}
