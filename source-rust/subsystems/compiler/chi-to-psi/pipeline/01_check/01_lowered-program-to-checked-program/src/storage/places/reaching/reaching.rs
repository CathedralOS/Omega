// Reaching-definition solver and query state for storage place observations:
// we model every backward walk as a system of monotone equations (`ReachingEquation`)
// over the `Reached` supply lattice and solve copy/block-argument cycles with a
// worklist fixpoint (`Reaching::solve`).
//
// Each equation starts with a direct `seed` (from stores, entry snapshots, or
// case edges) and a `BoundaryDepth` tracking how many enclosing path segments
// arrived established from another machine. Transfers between equations live in
// one flat intrusive linked list (`transfer_nodes`, threaded by `first_transfer`
// / `NO_TRANSFER`) so resetting a `Reaching` state between queries via
// `ReachingPool` is O(dirty) without per-equation `Vec` allocations.
//
// Two open-addressed power-of-two hash tables support the walk:
// - `ReachingKeyTable` deduplicates equations within one query by borrowed
//   `(point, place, query, window)` without cloning `Lineage` on hits;
// - `SolvedInitialization` caches context-independent initialization results
//   across `Storage::uses` touches along with a conservative depth bound so
//   shared `BlockParameter` chains resolve in O(1) without changing budget or
//   cycle outcomes.
// `BlockObservations` stores per-block entry snapshots and a flat `ReadCell`
// CSR of recorded reads so dominating-read lookups stay contiguous.

// Scope boundary: `reaching` answers value, case, initialization, and
// invariant-window queries over an immutable `StoragePlan` without mutating it.
// Queries that depend on dynamic context (referent crossings, runtime indices,
// cleanup points, or non-empty observations) mark `context_dependent` and stay
// out of `SolvedInitialization` so cached answers never leak across contexts.

use super::bitset::{CrossedEntries, InlineBitset};
use super::{Backing, Lineage, Logged, Storage, Stored, reads};
use semantic_vocabulary::{
    BlockId, OperationId, PlaceId, ScalarTerm, ScalarType, StructuralCaseId, StructuralTypeId,
    ValueId,
};
use terminal_check_tables::bindings::Segment;
use terminal_check_tables::{Construct, ExactPlaceId, ProgramPoint};
use terminal_psi::StructuralCaseDeclaration;
use terminal_semantics::descriptor_results::DescriptorCallOrigin;

mod provenance;
mod supply;
mod walk;

/// What one scalar leaf holds on every path to a point.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Reached {
    /// The complete inline value supplied by this invocation parameter.
    Input(PlaceId),
    /// The structural value of this exact projection of an input, preserved
    /// through transfers into a callee's by-value argument.
    InputProjection(ExactPlaceId),
    /// No real arrival supplies this equation yet. A cycle of copies has
    /// no contents of its own.
    Cycle,
    /// The one value every path supplies.
    Value(ValueId),
    /// An erased scalar field term from `MachineTables::erased_field_terms`.
    ErasedTerm(usize),
    /// An authenticated zero establishment supplies this scalar's zero,
    /// without inventing a scalar identity or structural availability.
    Zero(ScalarType),
    /// An extent defined by this exact reaching descriptor producer.
    Extent(OperationId),
    /// A fixed lane defined by this exact reaching packed SIMD producer.
    PackedLane { producer: OperationId, lane: u64 },
    /// The observed byte predicate has this value on every incoming path.
    BytePredicate(bool),
    /// Asked of a sum: the one case every path establishes it as.
    Case(StructuralCaseId),
    /// Every path rules out the case asked about.
    ExcludedCase,
    /// Every path supplies part of an established value without naming one
    /// scalar identity. The depth counts ancestors the leaf still shares
    /// with that value. A transfer can retain the field's own type evidence
    /// without lending it to a record that now encloses it.
    Established(usize),
    /// Asked of a sum: every path keeps the case it held at one storage
    /// boundary, which is named there per case (`ValueOrigin::StorageCase`):
    /// at entry (`after: None`) or at the normal return of `after`.
    NamedCase {
        place: ExactPlaceId,
        after: Option<OperationId>,
    },
    /// Every path supplies contents, but not one same named value or case.
    Unknown,
    /// Some path supplies nothing: no store reaches the use along it and the
    /// place held nothing at entry.
    Unestablished,
    /// Asked of a window: every arriving path comes from the write that opened it
    /// with nothing since that closed it.
    Open,
    /// The window is open on a possible arrival and closed or unknown on another.
    PossiblyOpen,
    /// Asked of a window: every path closed it, or never passed its opening
    /// write.
    Closed,
}

impl Reached {
    pub(super) fn within(self, depth: usize) -> Self {
        match self {
            Self::Established(established) => Self::Established(established.min(depth)),
            reached @ Self::Input(_)
            | reached @ Self::InputProjection(_)
            | reached @ Self::Cycle
            | reached @ Self::Value(_)
            | reached @ Self::ErasedTerm(_)
            | reached @ Self::Zero(_)
            | reached @ Self::Extent(_)
            | reached @ Self::PackedLane { .. }
            | reached @ Self::BytePredicate(_)
            | reached @ Self::Case(_)
            | reached @ Self::ExcludedCase
            | reached @ Self::NamedCase { .. }
            | reached @ Self::Unknown
            | reached @ Self::Unestablished
            | reached @ Self::Open
            | reached @ Self::PossiblyOpen
            | reached @ Self::Closed => reached,
        }
    }

    pub(super) fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::Cycle, supply) | (supply, Self::Cycle) => supply,
            (Self::Open, Self::Open) => Self::Open,
            (Self::Open | Self::PossiblyOpen, _) | (_, Self::Open | Self::PossiblyOpen) => {
                Self::PossiblyOpen
            }
            (Self::Unestablished, _) | (_, Self::Unestablished) => Self::Unestablished,
            (Self::Established(left), Self::Established(right)) => {
                Self::Established(left.min(right))
            }
            (left, right) if left == right => left,
            _ => Self::Unknown,
        }
    }

    pub(super) fn without_identity(self) -> Self {
        match self {
            Self::Cycle | Self::Unestablished => self,
            Self::Input(_)
            | Self::InputProjection(_)
            | Self::Value(_)
            | Self::ErasedTerm(_)
            | Self::Zero(_)
            | Self::Extent(_)
            | Self::PackedLane { .. }
            | Self::BytePredicate(_)
            | Self::Case(_)
            | Self::ExcludedCase
            | Self::Established(_)
            | Self::NamedCase { .. }
            | Self::Unknown
            | Self::Open
            | Self::PossiblyOpen
            | Self::Closed => Self::Unknown,
        }
    }

    pub(super) fn established_without_identity(self, depth: usize) -> Self {
        match self {
            Self::Cycle | Self::Unestablished => self,
            Self::Input(_)
            | Self::InputProjection(_)
            | Self::Value(_)
            | Self::ErasedTerm(_)
            | Self::Zero(_)
            | Self::Extent(_)
            | Self::PackedLane { .. }
            | Self::BytePredicate(_)
            | Self::Case(_)
            | Self::ExcludedCase
            | Self::Established(_)
            | Self::NamedCase { .. }
            | Self::Unknown
            | Self::Open
            | Self::PossiblyOpen
            | Self::Closed => Self::Established(depth),
        }
    }
}

/// A block entry has one fallback value per backing place. Later reads are
/// stored in a flat CSR keyed by `ReadCell` with each cell's observations
/// ordered by their authored operation position so a write can invalidate an
/// earlier read without per-cell `Vec` allocations or O(N^2) `Vec::insert` shifts.
#[derive(Default)]
pub(super) struct BlockObservations {
    pub(super) at_entry: Vec<(Lineage, ValueId)>,
    read_cells: Vec<reads::read_selectors::ReadCell>,
    read_offsets: Vec<u32>,
    read_entries: Vec<ObservedRead>,
}

impl BlockObservations {
    pub(super) fn entry_value(&self, leaf: &Lineage) -> Option<ValueId> {
        if self.at_entry.len() <= 8 {
            self.at_entry
                .iter()
                .find(|(key, _)| key == leaf)
                .map(|(_, value)| *value)
        } else {
            self.at_entry
                .binary_search_by(|(key, _)| key.cmp(leaf))
                .ok()
                .map(|entry_index| self.at_entry[entry_index].1)
        }
    }

    pub(super) fn record_entry_raw(&mut self, place: Lineage, value: ValueId) {
        self.at_entry.push((place, value));
    }

    pub(super) fn finalize_entries(&mut self) {
        if self.at_entry.len() <= 1 {
            return;
        }
        // Stable sort preserves the earliest declared value per backing place.
        if !self.at_entry.is_sorted_by(|left, right| left.0 <= right.0) {
            self.at_entry.sort_by(|left, right| left.0.cmp(&right.0));
        }
        self.at_entry
            .dedup_by(|later, earlier| later.0 == earlier.0);
    }

    pub(super) fn has_reads(&self) -> bool {
        !self.read_entries.is_empty()
    }

    pub(super) fn reads_for(
        &self,
        key: &reads::read_selectors::ReadCell,
    ) -> Option<&[ObservedRead]> {
        lookup_sorted_csr(
            &self.read_cells,
            &self.read_offsets,
            &self.read_entries,
            key,
        )
    }

    pub(super) fn set_reads(
        &mut self,
        raw_reads: &mut Vec<(reads::read_selectors::ReadCell, ObservedRead)>,
    ) {
        pack_sorted_csr(
            raw_reads,
            &mut self.read_cells,
            &mut self.read_offsets,
            &mut self.read_entries,
        );
    }
}

fn pack_sorted_csr<K: Ord, V>(
    raw: &mut Vec<(K, V)>,
    keys: &mut Vec<K>,
    offsets: &mut Vec<u32>,
    entries: &mut Vec<V>,
) {
    keys.clear();
    offsets.clear();
    entries.clear();
    if raw.is_empty() {
        return;
    }
    // Stable sort groups identical keys while keeping authored order within each group.
    if raw.len() > 1 && !raw.is_sorted_by(|left, right| left.0 <= right.0) {
        raw.sort_by(|left, right| left.0.cmp(&right.0));
    }
    entries.reserve(raw.len());
    for (key, value) in raw.drain(..) {
        if keys.last() != Some(&key) {
            offsets.push(entries.len() as u32);
            keys.push(key);
        }
        entries.push(value);
    }
    offsets.push(entries.len() as u32);
}

fn lookup_sorted_csr<'a, K: Ord, V>(
    keys: &[K],
    offsets: &[u32],
    entries: &'a [V],
    target: &K,
) -> Option<&'a [V]> {
    if keys.is_empty() {
        return None;
    }
    let key_pos = if keys.len() <= 8 {
        keys.iter().position(|key| key == target)
    } else {
        keys.binary_search(target).ok()
    }?;
    let start = offsets[key_pos] as usize;
    let end = offsets[key_pos + 1] as usize;
    Some(&entries[start..end])
}

pub(super) struct ObservedRead {
    pub(super) payloads: Vec<Backing>,
    pub(super) operation: OperationId,
    pub(super) position: usize,
    pub(super) value: ValueId,
}

/// Local to one requested byte predicate; declarations provide its dense IDs.
pub(super) enum BytePredicateState {
    Unseen,
    Visiting,
    Resolved(ScalarTerm),
}

/// A storage trace must retain which block entries it crossed. A descriptor
/// saved on an earlier loop iteration cannot use today's endpoint SSA values.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum QueryKind {
    Contents,
    Case(Option<StructuralCaseId>),
}

/// A selected case answers the discriminator query directly, or rules out
/// a different case when the query asks for an exclusion.
pub(super) fn case_selection(
    selected: StructuralCaseId,
    excluded: Option<StructuralCaseId>,
) -> Reached {
    match excluded {
        None => Reached::Case(selected),
        Some(case) if case != selected => Reached::ExcludedCase,
        Some(_) => Reached::Unknown,
    }
}

/// What reaches one equation: a real store, entry, or case selection, or
/// the result of another equation before a copy or block argument transfer.
/// How many enclosing path segments were established together at a call or
/// invocation boundary on every arriving path.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum BoundaryDepth {
    Cycle,
    Established(usize),
    Local,
}

impl BoundaryDepth {
    pub(super) fn within(self, limit: usize) -> Self {
        match self {
            Self::Established(depth) => Self::Established(depth.min(limit)),
            other @ Self::Cycle | other @ Self::Local => other,
        }
    }

    pub(super) fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::Cycle, supply) | (supply, Self::Cycle) => supply,
            (Self::Established(left), Self::Established(right)) => {
                Self::Established(left.min(right))
            }
            (Self::Local, _) | (_, Self::Local) => Self::Local,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Supply {
    Direct(Reached),
    Boundary {
        value: ValueId,
        depth: usize,
    },
    Transfer {
        source: usize,
        depth: usize,
        identity_loss: IdentityLoss,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum IdentityLoss {
    None,
    Unknown,
    Established(usize),
}

impl Supply {
    pub(super) fn transfer(source: usize) -> Self {
        Self::Transfer {
            source,
            depth: usize::MAX,
            identity_loss: IdentityLoss::None,
        }
    }

    pub(super) fn within(self, limit: usize) -> Self {
        match self {
            Self::Direct(reached) => Self::Direct(reached.within(limit)),
            Self::Boundary { value, depth } => Self::Boundary {
                value,
                depth: depth.min(limit),
            },
            Self::Transfer {
                source,
                depth,
                identity_loss,
            } => Self::Transfer {
                source,
                depth: depth.min(limit),
                identity_loss: match identity_loss {
                    IdentityLoss::Established(established) => {
                        IdentityLoss::Established(established.min(limit))
                    }
                    other @ IdentityLoss::None | other @ IdentityLoss::Unknown => other,
                },
            },
        }
    }

    pub(super) fn without_identity(self) -> Self {
        match self {
            Self::Direct(reached) => Self::Direct(reached.without_identity()),
            Self::Boundary { .. } => Self::Direct(Reached::Unknown),
            Self::Transfer { source, depth, .. } => Self::Transfer {
                source,
                depth,
                identity_loss: IdentityLoss::Unknown,
            },
        }
    }

    pub(super) fn established_without_identity(self, established_depth: usize) -> Self {
        match self {
            Self::Direct(reached) => {
                Self::Direct(reached.established_without_identity(established_depth))
            }
            Self::Boundary { .. } => Self::Direct(Reached::Established(established_depth)),
            Self::Transfer { source, depth, .. } => Self::Transfer {
                source,
                depth,
                identity_loss: IdentityLoss::Established(established_depth),
            },
        }
    }
}

const NO_TRANSFER: u32 = u32::MAX;

#[derive(Clone, Copy)]
pub(super) struct Transfer {
    pub(super) destination: usize,
    pub(super) depth: usize,
    pub(super) identity_loss: IdentityLoss,
}

#[derive(Clone, Copy)]
pub(super) struct TransferNode {
    pub(super) transfer: Transfer,
    pub(super) next: u32,
}

#[derive(Clone, Copy)]
pub(super) struct EntryFallback {
    pub(super) upstream: usize,
    pub(super) destination: usize,
    pub(super) value: ValueId,
}

#[derive(Clone, Copy)]
pub(super) struct ReachingEquation {
    pub(super) seed: Reached,
    pub(super) seed_boundary: BoundaryDepth,
    pub(super) direct: Reached,
    pub(super) boundary: BoundaryDepth,
    pub(super) first_transfer: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Observations {
    None,
    BytePredicate(semantic_vocabulary::ByteSequencePredicate),
    WholeInput,
    Boundary,
    All,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Initialization {
    NotAsked,
    Leaf,
    Discriminant,
    WholeArray,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct ReachingKey {
    pub(super) point: (BlockId, usize),
    pub(super) place: Lineage,
    pub(super) query: QueryKind,
    pub(super) window: Option<std::sync::Arc<DescriptorCallOrigin>>,
}

#[inline]
fn mix_reaching_u64(hash: u64, value: u64) -> u64 {
    let low = value & 0xFFFF_FFFF;
    let high = value >> 32;
    let mixed = ((hash & 0x01FF_FFFF_FFFF_FFFF) << 7)
        ^ (hash >> 11)
        ^ (low << 13)
        ^ (high << 23)
        ^ low
        ^ high;
    mixed ^ (mixed >> 31)
}

fn reaching_key_hash(
    point: (BlockId, usize),
    place: &Lineage,
    query: QueryKind,
    window: Option<&DescriptorCallOrigin>,
) -> u64 {
    let mut hash = mix_reaching_u64(point.0.get(), point.1 as u64);
    hash = mix_reaching_u64(hash, place.root.get());
    hash = mix_reaching_u64(hash, place.segments.len() as u64);
    for &segment in &place.segments {
        let (tag, payload) = match segment {
            Segment::Field(id) => (1u64, id.get()),
            Segment::Case(id) => (2u64, id.get()),
            Segment::FixedIndex(index) => (3u64, index),
            Segment::RuntimeIndex { selector } => (4u64, selector.get()),
            Segment::Referent => (5u64, 0u64),
            Segment::Extent => (6u64, 0u64),
            Segment::FixedRange { start, end } => (7u64, start ^ end.rotate_left(17)),
            Segment::RepresentationView { .. } => (8u64, 0u64),
            Segment::AnyElement => (9u64, 0u64),
            Segment::UnknownContents => (10u64, 0u64),
        };
        hash = mix_reaching_u64(hash, (tag << 56) ^ payload);
    }
    let query_tag = match query {
        QueryKind::Contents => 1u64,
        QueryKind::Case(None) => 2u64,
        QueryKind::Case(Some(case)) => (3u64 << 56) ^ case.get(),
    };
    hash = mix_reaching_u64(hash, query_tag);
    if window.is_some() {
        hash = mix_reaching_u64(hash, 0xA5A5_5A5A);
    }
    hash ^ (hash >> 33) ^ (hash >> 16)
}

const EMPTY_REACHING_SLOT: u32 = u32::MAX;

fn encode_reaching_slot(entry_index: usize) -> u32 {
    u32::try_from(entry_index)
        .ok()
        .filter(|&slot| slot != EMPTY_REACHING_SLOT)
        .expect("reaching table entry index fits in u32 slot")
}

/// Open-addressed power-of-two linear-probing equation key index for reaching
/// walks. Probes by borrowed `(point, place, query, window)` so repeated visits
/// avoid cloning `Lineage` or `DescriptorCallOrigin`, and inserts in O(1)
/// amortized time without O(K^2) `Vec::insert` shifts.
#[derive(Default)]
pub(super) struct ReachingKeyTable {
    entries: Vec<(u64, ReachingKey, usize)>, // `(precomputed_hash, key, equation_address)`.
    slots: Vec<u32>, // Power-of-two linear-probing table storing indices into `entries`, or `EMPTY_REACHING_SLOT`.
    dirty_slots: Vec<usize>, // Occupied slot indices for O(dirty) clearing in `clear_dirty`.
}

impl ReachingKeyTable {
    pub(super) fn entries(&self) -> &[(u64, ReachingKey, usize)] {
        &self.entries
    }

    pub(super) fn clear_dirty(&mut self) {
        if self.entries.is_empty() {
            return;
        }
        for slot_index in self.dirty_slots.drain(..) {
            self.slots[slot_index] = EMPTY_REACHING_SLOT;
        }
        self.entries.clear();
    }

    pub(super) fn lookup(
        &self,
        point: (BlockId, usize),
        place: &Lineage,
        query: QueryKind,
        window: Option<&DescriptorCallOrigin>,
    ) -> Result<usize, u64> {
        let matches = |key: &ReachingKey| {
            key.point == point
                && key.query == query
                && key.place == *place
                && key.window.as_deref() == window
        };
        // Keep the first equation unindexed until the walk follows a copy or
        // a block argument. A direct store needs neither buckets nor a dirty list.
        if self.entries.len() <= 1 {
            return self
                .entries
                .first()
                .and_then(|(_, key, address)| matches(key).then_some(*address))
                .ok_or_else(|| reaching_key_hash(point, place, query, window));
        }
        let key_hash = reaching_key_hash(point, place, query, window);
        let mask = self.slots.len() - 1;
        let mut slot_index = (key_hash as usize) & mask;
        loop {
            let slot_value = self.slots[slot_index];
            if slot_value == EMPTY_REACHING_SLOT {
                return Err(key_hash);
            }
            let (existing_hash, existing_key, address) = &self.entries[slot_value as usize];
            if *existing_hash == key_hash && matches(existing_key) {
                return Ok(*address);
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    pub(super) fn insert_with_hash(&mut self, key_hash: u64, key: ReachingKey, address: usize) {
        let entry_index = self.entries.len();
        self.entries.push((key_hash, key, address));
        if entry_index == 0 {
            return;
        }
        if self.entries.len() * 2 > self.slots.len() {
            let capacity = (self.slots.len() * 2).max(8);
            self.slots.clear();
            self.slots.resize(capacity, EMPTY_REACHING_SLOT);
            self.dirty_slots.clear();
            for position in 0..self.entries.len() {
                self.index_entry(position);
            }
        } else {
            if entry_index == 1 {
                self.index_entry(0);
            }
            self.index_entry(entry_index);
        }
    }

    fn index_entry(&mut self, entry_index: usize) {
        let key_hash = self.entries[entry_index].0;
        let mask = self.slots.len() - 1;
        let mut slot_index = (key_hash as usize) & mask;
        while self.slots[slot_index] != EMPTY_REACHING_SLOT {
            slot_index = (slot_index + 1) & mask;
        }
        self.slots[slot_index] = encode_reaching_slot(entry_index);
        self.dirty_slots.push(slot_index);
    }
}

#[inline]
fn initialization_key_hash(
    mode: Initialization,
    point: (BlockId, usize),
    place: &Lineage,
    query: QueryKind,
) -> u64 {
    let mode_tag = match mode {
        Initialization::NotAsked => 0u64,
        Initialization::Leaf => 1u64,
        Initialization::Discriminant => 2u64,
        Initialization::WholeArray => 3u64,
    };
    mix_reaching_u64(reaching_key_hash(point, place, query, None), mode_tag)
}

/// Solved initialization equation results retained across `Storage::uses`
/// touches for context-independent inline queries. Stores the exact pre-mapping
/// lattice value (`Cycle`, `Unknown`, or `Unestablished`) and a conservative
/// depth upper bound so downstream touches and shared `BlockParameter` chains
/// resolve in O(1) without altering depth-budget or cycle behavior.
#[derive(Default)]
pub(super) struct SolvedInitialization {
    entries: Vec<(
        u64,
        Initialization,
        (BlockId, usize),
        Lineage,
        QueryKind,
        Reached,
        usize,
    )>,
    slots: Vec<u32>,
}

impl SolvedInitialization {
    pub(super) fn lookup(
        &self,
        mode: Initialization,
        point: (BlockId, usize),
        place: &Lineage,
        query: QueryKind,
    ) -> Result<(Reached, usize), u64> {
        let key_hash = initialization_key_hash(mode, point, place, query);
        if self.slots.is_empty() {
            return Err(key_hash);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = (key_hash as usize) & mask;
        loop {
            let slot_value = self.slots[slot_index];
            if slot_value == EMPTY_REACHING_SLOT {
                return Err(key_hash);
            }
            let (
                existing_hash,
                existing_mode,
                existing_point,
                existing_place,
                existing_query,
                reached,
                max_depth,
            ) = &self.entries[slot_value as usize];
            if *existing_hash == key_hash
                && *existing_mode == mode
                && *existing_point == point
                && *existing_query == query
                && *existing_place == *place
            {
                return Ok((*reached, *max_depth));
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    pub(super) fn record(
        &mut self,
        mode: Initialization,
        point: (BlockId, usize),
        place: &Lineage,
        query: QueryKind,
        reached: Reached,
        max_depth: usize,
    ) {
        let key_hash = initialization_key_hash(mode, point, place, query);
        if !self.slots.is_empty() {
            let mask = self.slots.len() - 1;
            let mut slot_index = (key_hash as usize) & mask;
            loop {
                let slot_value = self.slots[slot_index];
                if slot_value == EMPTY_REACHING_SLOT {
                    break;
                }
                let entry = &mut self.entries[slot_value as usize];
                if entry.0 == key_hash
                    && entry.1 == mode
                    && entry.2 == point
                    && entry.4 == query
                    && entry.3 == *place
                {
                    entry.6 = entry.6.min(max_depth);
                    return;
                }
                slot_index = (slot_index + 1) & mask;
            }
        }
        let entry_index = self.entries.len();
        self.entries.push((
            key_hash,
            mode,
            point,
            place.clone(),
            query,
            reached,
            max_depth,
        ));
        if self.slots.is_empty() {
            self.rehash(16);
        } else if self.entries.len() * 2 > self.slots.len() {
            self.rehash(self.slots.len() * 2);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = (key_hash as usize) & mask;
        while self.slots[slot_index] != EMPTY_REACHING_SLOT {
            slot_index = (slot_index + 1) & mask;
        }
        self.slots[slot_index] = encode_reaching_slot(entry_index);
    }

    fn rehash(&mut self, new_slot_count: usize) {
        let mut next_slots = vec![EMPTY_REACHING_SLOT; new_slot_count];
        let mask = new_slot_count - 1;
        for slot_value in self.slots.drain(..) {
            if slot_value == EMPTY_REACHING_SLOT {
                continue;
            }
            let key_hash = self.entries[slot_value as usize].0;
            let mut slot_index = (key_hash as usize) & mask;
            while next_slots[slot_index] != EMPTY_REACHING_SLOT {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = slot_value;
        }
        self.slots = next_slots;
    }
}

/// Each active copy depth needs its own visit marks and backing. A recursive
/// transfer must keep the caller's path intact while examining the source.
#[derive(Default)]
struct WalkScratch {
    walked: InlineBitset,
    direct: super::views::backing::DirectBacking,
}

pub(crate) struct Reaching {
    pub(super) keys: ReachingKeyTable,
    pub(super) equations: Vec<ReachingEquation>,
    pub(super) fallbacks: Vec<EntryFallback>, // Deferred block-entry snapshots applied after upstream equations solve.
    pub(super) boundary: BoundaryDepth,
    pub(super) initialization: Initialization,
    pub(super) observations: Observations,
    /// Only an actual selected dispatch payload may condition type provenance.
    /// Ordinary reads, value equations and initialization leave this absent.
    pub(super) selected_payload_case: Option<StructuralCaseId>,
    /// A join may forget which case was selected while still observing the
    /// same storage boundary on every arrival.
    pub(super) use_case_edges: bool,
    pub(super) remaining: usize, // Remaining copy-chain recursion budget; decremented per nested walk.
    pub(super) min_remaining: usize, // Lowest `remaining` observed; used to bound cached `SolvedInitialization` depth.
    pub(super) context_dependent: bool, // Set when referent crossings, runtime indices, or cleanup disqualify caching.
    // A moved source is checked immediately before its own log row. Nested
    // whole-aggregate checks can revisit that same row via every back edge.
    // Keep only completed results from this query, separated by remaining
    // shortcut depth. The ordinary leaf walk still decides at the limit.
    pub(super) partial_writes: Vec<((usize, u8), bool)>,
    pub(super) partial_write_depth: u8, // Caps recursive whole-array partial-write checks at 8 levels.
    pub(super) crossed_entries: CrossedEntries,
    // Entries whose current selector evaluations justify a reaching store.
    // A later-discovered backedge retires this correspondence too.
    pub(super) selector_entries: Vec<BlockId>,
    pub(super) used: Option<ProgramPoint>,
    pub(super) origin_point: Option<(BlockId, usize)>,
    pub(super) checking_vacancy_closure: bool, // Guards against recursive vacancy-closure sub-walks.
    /// Only goal-bound observation walks (`Held::observation` with
    /// `recast_bounds`) may retain cross-carrier scalar values written through
    /// a `RepresentationView`, because they emit the canonical range guard.
    pub(super) preserve_cross_carrier_scalar_view: bool,
    pub(super) solve_pending: Vec<usize>,
    pub(super) solve_queued: InlineBitset,
    pub(super) transfer_nodes: Vec<TransferNode>, // Flat pool of intrusive linked-list edges owned by `equations`.
    free_walks: Vec<WalkScratch>,
    pub(super) pending_stack: Vec<(BlockId, usize, usize)>, // Segmented work stack shared across nested walks via `pending_mark`.
    #[cfg(test)]
    pub(super) scanned_rows: usize,
}

/// Explicit dynamic pool of reusable [`Reaching`] states with O(dirty) resets.
/// Callers pass the pool explicitly rather than using hidden interior mutable
/// or thread-local state.
#[derive(Default)]
pub(crate) struct ReachingPool {
    idle: Vec<Reaching>,
}

impl ReachingPool {
    pub(crate) fn checkout(&mut self, block_count: usize, reaching_budget: usize) -> Reaching {
        self.idle
            .pop()
            .map(|mut reused| {
                reused.reset_dirty(block_count, reaching_budget);
                reused
            })
            .unwrap_or_else(|| Reaching::new(block_count, reaching_budget))
    }

    pub(crate) fn recycle(&mut self, reaching: Reaching) {
        if self.idle.len() < 16 {
            self.idle.push(reaching);
        }
    }
}

impl Reaching {
    pub(super) fn new(block_count: usize, reaching_budget: usize) -> Self {
        Self {
            keys: ReachingKeyTable::default(),
            equations: Vec::new(),
            fallbacks: Vec::new(),
            boundary: BoundaryDepth::Cycle,
            initialization: Initialization::NotAsked,
            observations: Observations::None,
            selected_payload_case: None,
            use_case_edges: true,
            remaining: reaching_budget,
            min_remaining: reaching_budget,
            context_dependent: false,
            partial_writes: Default::default(),
            partial_write_depth: 0,
            crossed_entries: CrossedEntries::new(block_count),
            selector_entries: Vec::new(),
            used: None,
            origin_point: None,
            checking_vacancy_closure: false,
            preserve_cross_carrier_scalar_view: false,
            solve_pending: Vec::new(),
            solve_queued: InlineBitset::new(),
            transfer_nodes: Vec::new(),
            free_walks: Vec::new(),
            pending_stack: Vec::new(),
            #[cfg(test)]
            scanned_rows: 0,
        }
    }

    pub(in crate::storage::places) fn reset_dirty(
        &mut self,
        block_count: usize,
        reaching_budget: usize,
    ) {
        self.keys.clear_dirty();
        if !self.equations.is_empty() {
            self.equations.clear();
        }
        if !self.transfer_nodes.is_empty() {
            self.transfer_nodes.clear();
        }
        if !self.fallbacks.is_empty() {
            self.fallbacks.clear();
        }
        self.boundary = BoundaryDepth::Cycle;
        self.initialization = Initialization::NotAsked;
        self.observations = Observations::None;
        self.selected_payload_case = None;
        self.use_case_edges = true;
        self.remaining = reaching_budget;
        self.min_remaining = reaching_budget;
        self.context_dependent = false;
        self.partial_writes.clear();
        self.partial_write_depth = 0;
        self.crossed_entries.reset(block_count);
        if !self.selector_entries.is_empty() {
            self.selector_entries.clear();
        }
        self.used = None;
        self.origin_point = None;
        self.checking_vacancy_closure = false;
        self.preserve_cross_carrier_scalar_view = false;
        if !self.solve_pending.is_empty() {
            self.solve_pending.clear();
        }
        self.solve_queued.clear_dirty();
        if !self.pending_stack.is_empty() {
            self.pending_stack.clear();
        }
        #[cfg(test)]
        {
            self.scanned_rows = 0;
        }
    }

    pub(super) fn record_remaining(&mut self, remaining: usize) {
        if remaining < self.min_remaining {
            self.min_remaining = remaining;
        }
    }

    fn with_walk<Output>(
        &mut self,
        visit: impl FnOnce(&mut Self, &mut WalkScratch) -> Output,
    ) -> Output {
        let mut scratch = self.free_walks.pop().unwrap_or_default();
        let result = visit(self, &mut scratch);
        if self.free_walks.len() < 32 {
            scratch.walked.clear_dirty();
            self.free_walks.push(scratch);
        }
        result
    }

    #[inline]
    pub(super) fn pending_mark(&self) -> usize {
        self.pending_stack.len()
    }

    #[inline]
    pub(super) fn push_pending(&mut self, entry: (BlockId, usize, usize)) {
        self.pending_stack.push(entry);
    }

    #[inline]
    pub(super) fn pop_pending(&mut self, mark: usize) -> Option<(BlockId, usize, usize)> {
        if self.pending_stack.len() > mark {
            self.pending_stack.pop()
        } else {
            None
        }
    }

    #[inline]
    pub(super) fn restore_pending(&mut self, mark: usize) {
        self.pending_stack.truncate(mark);
    }

    pub(super) fn add_equation(&mut self) -> usize {
        let address = self.equations.len();
        self.equations.push(ReachingEquation {
            seed: Reached::Cycle,
            seed_boundary: BoundaryDepth::Cycle,
            direct: Reached::Cycle,
            boundary: BoundaryDepth::Cycle,
            first_transfer: NO_TRANSFER,
        });
        address
    }

    pub(super) fn add_supply(&mut self, destination: usize, supply: Supply) {
        match supply {
            Supply::Direct(reached) => {
                let boundary = match reached {
                    Reached::Cycle => BoundaryDepth::Cycle,
                    Reached::Established(depth)
                        if self.initialization == Initialization::NotAsked =>
                    {
                        BoundaryDepth::Established(depth)
                    }
                    Reached::Input(_)
                    | Reached::InputProjection(_)
                    | Reached::Value(_)
                    | Reached::ErasedTerm(_)
                    | Reached::Zero(_)
                    | Reached::Extent(_)
                    | Reached::PackedLane { .. }
                    | Reached::BytePredicate(_)
                    | Reached::Case(_)
                    | Reached::ExcludedCase
                    | Reached::Established(_)
                    | Reached::NamedCase { .. }
                    | Reached::Unknown
                    | Reached::Unestablished
                    | Reached::Open
                    | Reached::PossiblyOpen
                    | Reached::Closed => BoundaryDepth::Local,
                };
                let equation = &mut self.equations[destination];
                equation.seed =
                    equation
                        .seed
                        .merge(if self.initialization != Initialization::NotAsked {
                            reached.without_identity()
                        } else {
                            reached
                        });
                equation.seed_boundary = equation.seed_boundary.merge(boundary);
            }
            Supply::Boundary { value, depth } => {
                let equation = &mut self.equations[destination];
                if self.initialization != Initialization::NotAsked {
                    equation.seed = equation.seed.merge(Reached::Unknown);
                    equation.seed_boundary = equation.seed_boundary.merge(BoundaryDepth::Local);
                } else {
                    equation.seed = equation.seed.merge(Reached::Value(value));
                    equation.seed_boundary = equation
                        .seed_boundary
                        .merge(BoundaryDepth::Established(depth));
                }
            }
            Supply::Transfer {
                source,
                depth,
                identity_loss,
            } => {
                let node_index = u32::try_from(self.transfer_nodes.len())
                    .ok()
                    .filter(|&index| index != NO_TRANSFER)
                    .expect("reaching transfer node index fits in u32");
                let next = self.equations[source].first_transfer;
                self.transfer_nodes.push(TransferNode {
                    transfer: Transfer {
                        destination,
                        depth,
                        identity_loss,
                    },
                    next,
                });
                self.equations[source].first_transfer = node_index;
            }
        }
    }

    pub(super) fn solve(&mut self, root: usize) -> Reached {
        self.solve_pending.clear();
        self.solve_queued.clear_dirty();
        for (address, row) in self.equations.iter_mut().enumerate() {
            row.direct = row.seed;
            row.boundary = row.seed_boundary;
            if row.direct != Reached::Cycle || row.boundary != BoundaryDepth::Cycle {
                self.solve_queued.insert(address);
                self.solve_pending.push(address);
            }
        }
        // Copies have no independent contents. Propagate real arrivals until
        // every equation agrees with its predecessors. A cycle with no real
        // supply remains empty, including one with projected copies.
        while let Some(source) = self.solve_pending.pop() {
            self.solve_queued.remove(source);
            let previous = self.equations[source].direct;
            let previous_boundary = self.equations[source].boundary;
            let mut cursor = self.equations[source].first_transfer;
            while cursor != NO_TRANSFER {
                let node = self.transfer_nodes[cursor as usize];
                let transfer = node.transfer;
                cursor = node.next;
                let (reached, boundary) = match transfer.identity_loss {
                    IdentityLoss::Unknown => (previous.without_identity(), BoundaryDepth::Local),
                    IdentityLoss::Established(established_depth) => {
                        let reached = previous.established_without_identity(established_depth);
                        let boundary = if matches!(reached, Reached::Established(_)) {
                            BoundaryDepth::Established(established_depth)
                        } else {
                            BoundaryDepth::Local
                        };
                        (reached, boundary)
                    }
                    IdentityLoss::None => (
                        previous.within(transfer.depth),
                        previous_boundary.within(transfer.depth),
                    ),
                };
                let destination = &mut self.equations[transfer.destination];
                let merged = destination.direct.merge(reached);
                let merged_boundary = destination.boundary.merge(boundary);
                if merged != destination.direct || merged_boundary != destination.boundary {
                    destination.direct = merged;
                    destination.boundary = merged_boundary;
                    if self.solve_queued.insert(transfer.destination) {
                        self.solve_pending.push(transfer.destination);
                    }
                }
            }
        }
        self.equations[root].direct
    }
}

/// What a place is, by the lowered form's own declarations.
#[derive(Clone, Copy)]
pub(super) enum Shape<'a> {
    /// A range captures backing bytes. Only a representation view gives them a value type.
    ArrayWindow {
        element: StructuralTypeId,
        start: u64,
        end: u64,
    },
    Scalar(ScalarType),
    Atomic(semantic_vocabulary::AtomicCellType),
    Typed(StructuralTypeId),
    /// A shared byte view stored in a field: the descriptor is the field's
    /// own contents, with no structural type of its own (structural_access.md,
    /// `StructuralByteViewFieldStore`). It is one leaf, as a view held whole
    /// is (`leaves_of`), and nothing lies beneath it.
    View,
    /// The payload namespace of one case of a sum: a `Case` segment, which
    /// holds no storage of its own and is followed by a payload field.
    Payload((StructuralTypeId, &'a StructuralCaseDeclaration)),
}

/// What the walk is asked about a place.
#[derive(Clone, Copy)]
pub(super) enum Asked<'q> {
    /// What this scalar leaf, or this sum's discriminator, holds.
    Contents(&'q Lineage),
    /// The selected case, or whether the given case is excluded.
    Case(&'q Lineage, Option<StructuralCaseId>),
    /// Whether the invariant window that the operation `by` opened on
    /// `place` is still open: dependent_values.md, "Otherwise the write
    /// opens a window on the place ... The domain must be proved again at
    /// the next consumption point". `restored` are the stores that proved
    /// the window's clause of that place where they wrote
    /// (data_and_literals.md: "Construction and every restoring write prove
    /// the owning default-domain clauses.").
    Window {
        /// The backing captured when the window opened, independent of the
        /// descriptor names that may later be moved, rebound or retired.
        backing: &'q Backing,
        by: OperationId,
        restored: &'q [OperationId],
        established_uses: &'q [(BlockId, usize)],
    },
}

impl<'q> Asked<'q> {
    pub(super) fn place(self) -> &'q Lineage {
        match self {
            Self::Contents(place) | Self::Case(place, _) => place,
            Self::Window { backing, .. } => &backing.place,
        }
    }

    pub(super) fn at<'p>(self, place: &'p Lineage) -> Asked<'p>
    where
        'q: 'p,
    {
        match self {
            Self::Contents(_) => Asked::Contents(place),
            Self::Case(_, excluded) => Asked::Case(place, excluded),
            Self::Window {
                backing,
                by,
                restored,
                established_uses,
            } => Asked::Window {
                backing,
                by,
                restored,
                established_uses,
            },
        }
    }

    /// A write beneath the sum changes its payload without replacing its tag.
    pub(super) fn observed_storage(self, initialization: Initialization) -> Self {
        match (self, initialization) {
            (Self::Contents(sum), Initialization::Discriminant) => Self::Case(sum, None),
            _ => self,
        }
    }

    /// Whether a logged row ends a path of the walk. For contents, any
    /// write to an overlapping place. For a case, any write that may
    /// overlap the sum except one beneath it: a write to the sum or to a
    /// place above it (structural_access.md: "A write to the sum or any
    /// prefix retires these facts"), and a write that may reach it through
    /// another path, such as a store to `items[j]` while the case of
    /// `items[0]` is known (a store crossing a runtime element "overlaps
    /// every element of that array"). A store beneath the sum changes a
    /// payload and not the case. Both questions use the one `overlap`
    /// relation, so a refinement of it reaches case facts too. For a window, the write that opened it, a
    /// write that replaces the place whole (to it or to a place above it:
    /// the new contents arrived as an established value) and a restoring
    /// store; any other store beneath the place only changes the contents
    /// of a window that stays open.
    pub(super) fn ended_by(
        self,
        storage: &Storage,
        watched: &Backing,
        row: &Logged,
        crossed: &CrossedEntries,
    ) -> bool {
        if matches!(row.stored, Stored::ViewPayload) {
            let view = &row.backing.place;
            return watched.possible_regions().any(|place| {
                crate::places::overlap(&storage.field_overlaps, view, place)
                    && matches!(
                        place.segments.get(view.segments.len()),
                        Some(Segment::FixedIndex(_) | Segment::RuntimeIndex { .. })
                    )
            });
        }
        if let Stored::UnknownPayloadWrite {
            receiving,
            contents,
        } = &row.stored
        {
            debug_assert_eq!(contents.location.root, row.destination.root);
            // The ordinary call row establishes the receiving subtree. Other
            // possible aliases still lose facts through this pending effect.
            return !receiving.definitely_contains(watched)
                && !receiving.current_subject_contains(watched, crossed)
                && crate::places::overlap(&storage.field_overlaps, &row.backing, watched);
        }
        if !crate::places::overlap(&storage.field_overlaps, &row.backing, watched) {
            return false;
        }
        // Moving or vacating a reference carrier slot changes that slot, not
        // the remote referent reached across `Segment::Referent` from it.
        if matches!(row.stored, Stored::Vacated | Stored::Moved(_))
            && row.backing.only_carrier_above_referent(storage, watched)
        {
            return false;
        }
        match self {
            Self::Contents(_) => !row.backing.writes_payload_below_extent(
                storage,
                watched,
                Construct::Operation(row.operation),
            ),
            Self::Case(..) => {
                !watched.strictly_contains(&row.backing)
                    && !watched.current_subject_strictly_contains(&row.backing, crossed)
            }
            Self::Window { by, restored, .. } => {
                row.operation == by
                    || row.backing.definitely_contains(watched)
                    || row.backing.current_subject_contains(watched, crossed)
                    || restored.binary_search(&row.operation).is_ok()
                        && (watched.definitely_contains(&row.backing)
                            || watched.current_subject_contains(&row.backing, crossed))
            }
        }
    }
}

#[cfg(test)]
mod block_observations_csr_tests {
    use super::{
        BlockObservations, Lineage, ObservedRead, Reached, Reaching, Supply, lookup_sorted_csr,
        pack_sorted_csr,
    };
    use semantic_vocabulary::{BlockId, OperationId, PlaceId, ValueId};

    fn root_lineage(place: u64) -> Lineage {
        Lineage {
            root: PlaceId::new(place).expect("place id"),
            segments: Vec::new(),
        }
    }

    #[test]
    fn nested_walks_isolate_and_recycle_visit_marks_and_direct_paths() {
        let mut trace = Reaching::new(100, 128);
        let mut outer = root_lineage(1);
        outer.segments.push(super::Segment::FixedIndex(4));
        let inner = root_lineage(2);
        trace.with_walk(|trace, scratch| {
            let backing = scratch.direct.for_place(&outer);
            assert!(scratch.walked.insert(0));
            assert!(scratch.walked.insert(97));
            trace.with_walk(|_, nested| {
                assert!(!nested.walked.contains(0));
                assert!(nested.walked.insert(97));
                assert_eq!(nested.direct.for_place(&inner).single_place(), Some(&inner));
            });
            assert!(scratch.walked.contains(0));
            assert!(scratch.walked.contains(97));
            assert_eq!(backing.place, outer);
            assert_eq!(backing.single_place(), Some(&outer));
        });
        trace.reset_dirty(100, 128);
        trace.with_walk(|_, scratch| {
            assert!(!scratch.walked.contains(0));
            assert!(!scratch.walked.contains(97));
            let backing = scratch.direct.for_place(&inner);
            assert_eq!(backing.place, inner);
            assert_eq!(backing.single_place(), Some(&inner));
        });
    }

    fn observed(op: u64, position: usize, value: u64) -> ObservedRead {
        ObservedRead {
            payloads: Vec::new(),
            operation: OperationId::new(op).expect("operation id"),
            position,
            value: ValueId::new(value).expect("value id"),
        }
    }

    #[test]
    fn block_observations_keeps_first_entry_and_groups_reads_in_flat_csr() {
        let mut obs = BlockObservations::default();
        let value_1 = ValueId::new(1).expect("v1");
        let value_2 = ValueId::new(2).expect("v2");
        let value_3 = ValueId::new(3).expect("v3");
        obs.record_entry_raw(root_lineage(5), value_1);
        obs.record_entry_raw(root_lineage(2), value_2);
        obs.record_entry_raw(root_lineage(5), value_3);
        obs.finalize_entries();

        assert_eq!(obs.entry_value(&root_lineage(2)), Some(value_2));
        assert_eq!(obs.entry_value(&root_lineage(5)), Some(value_1));
        assert_eq!(obs.entry_value(&root_lineage(9)), None);

        let mut raw_reads = vec![
            (4u64, observed(1, 1, 10)),
            (2u64, observed(2, 2, 20)),
            (4u64, observed(3, 5, 30)),
            (2u64, observed(4, 7, 40)),
        ];
        let mut cells = Vec::new();
        let mut offsets = Vec::new();
        let mut entries = Vec::new();
        pack_sorted_csr(&mut raw_reads, &mut cells, &mut offsets, &mut entries);
        assert!(raw_reads.is_empty());

        let cell2 = lookup_sorted_csr(&cells, &offsets, &entries, &2u64).expect("cell 2 reads");
        assert_eq!(
            cell2.iter().map(|r| r.position).collect::<Vec<_>>(),
            vec![2, 7]
        );
        let cell4 = lookup_sorted_csr(&cells, &offsets, &entries, &4u64).expect("cell 4 reads");
        assert_eq!(
            cell4.iter().map(|r| r.position).collect::<Vec<_>>(),
            vec![1, 5]
        );
        assert!(lookup_sorted_csr(&cells, &offsets, &entries, &9u64).is_none());
    }

    #[test]
    fn reaching_key_table_probes_by_borrow_and_rehashes_cleanly() {
        use super::{QueryKind, ReachingKey, ReachingKeyTable};
        use semantic_vocabulary::{BlockId, StructuralCaseId};

        let mut table = ReachingKeyTable::default();
        let block_1 = BlockId::new(1).expect("b1");
        let block_2 = BlockId::new(2).expect("b2");
        let c1 = StructuralCaseId::new(3).expect("c1");
        let p1 = root_lineage(10);
        let p2 = root_lineage(20);

        let h1 = table
            .lookup((block_1, 0), &p1, QueryKind::Contents, None)
            .unwrap_err();
        table.insert_with_hash(
            h1,
            ReachingKey {
                point: (block_1, 0),
                place: p1.clone(),
                query: QueryKind::Contents,
                window: None,
            },
            0,
        );
        assert_eq!(
            table.lookup((block_1, 0), &p1, QueryKind::Contents, None),
            Ok(0)
        );
        assert!(
            table
                .lookup((block_1, 0), &p1, QueryKind::Case(Some(c1)), None)
                .is_err()
        );

        for step in 1..25usize {
            let h = table
                .lookup((block_2, step), &p2, QueryKind::Case(None), None)
                .unwrap_err();
            table.insert_with_hash(
                h,
                ReachingKey {
                    point: (block_2, step),
                    place: p2.clone(),
                    query: QueryKind::Case(None),
                    window: None,
                },
                step,
            );
            assert_eq!(
                table.lookup((block_2, step), &p2, QueryKind::Case(None), None),
                Ok(step)
            );
        }
        assert!(table.slots.len() >= 64);
        assert_eq!(
            table.lookup((block_1, 0), &p1, QueryKind::Contents, None),
            Ok(0)
        );

        // A recycled walk must forget the old generation, including the
        // first entry when the retained index has room for the next pair.
        table.clear_dirty();
        for (address, place) in [&p2, &p1].into_iter().enumerate() {
            let hash = table
                .lookup((block_1, 0), place, QueryKind::Contents, None)
                .unwrap_err();
            table.insert_with_hash(
                hash,
                ReachingKey {
                    point: (block_1, 0),
                    place: place.clone(),
                    query: QueryKind::Contents,
                    window: None,
                },
                address,
            );
            assert_eq!(
                table.lookup((block_1, 0), place, QueryKind::Contents, None),
                Ok(address)
            );
        }
        assert_eq!(
            table.lookup((block_1, 0), &p2, QueryKind::Contents, None),
            Ok(0)
        );
        assert!(
            table
                .lookup((block_2, 1), &p2, QueryKind::Case(None), None)
                .is_err()
        );
    }

    #[test]
    fn solved_initialization_table_separates_modes_tightens_depth_and_rehashes() {
        use super::{Initialization, QueryKind, Reached, SolvedInitialization};
        use semantic_vocabulary::BlockId;

        let mut solved = SolvedInitialization::default();
        let block_1 = BlockId::new(1).expect("b1");
        let block_2 = BlockId::new(2).expect("b2");
        let p1 = root_lineage(10);
        let p2 = root_lineage(20);

        solved.record(
            Initialization::Leaf,
            (block_1, usize::MAX),
            &p1,
            QueryKind::Contents,
            Reached::Unknown,
            6,
        );
        assert_eq!(
            solved.lookup(
                Initialization::Leaf,
                (block_1, usize::MAX),
                &p1,
                QueryKind::Contents
            ),
            Ok((Reached::Unknown, 6))
        );
        // Different initialization mode must not alias the Leaf entry.
        assert!(
            solved
                .lookup(
                    Initialization::WholeArray,
                    (block_1, usize::MAX),
                    &p1,
                    QueryKind::Contents,
                )
                .is_err()
        );
        // Re-recording the same key keeps the tighter depth bound.
        solved.record(
            Initialization::Leaf,
            (block_1, usize::MAX),
            &p1,
            QueryKind::Contents,
            Reached::Unknown,
            3,
        );
        assert_eq!(
            solved.lookup(
                Initialization::Leaf,
                (block_1, usize::MAX),
                &p1,
                QueryKind::Contents
            ),
            Ok((Reached::Unknown, 3))
        );
        // Exercise rehash growth and preserve earlier keys.
        for step in 1..25usize {
            solved.record(
                Initialization::Discriminant,
                (block_2, step),
                &p2,
                QueryKind::Contents,
                Reached::Cycle,
                step,
            );
            assert_eq!(
                solved.lookup(
                    Initialization::Discriminant,
                    (block_2, step),
                    &p2,
                    QueryKind::Contents,
                ),
                Ok((Reached::Cycle, step))
            );
        }
        assert!(solved.slots.len() >= 64);
        assert_eq!(
            solved.lookup(
                Initialization::Leaf,
                (block_1, usize::MAX),
                &p1,
                QueryKind::Contents
            ),
            Ok((Reached::Unknown, 3))
        );
    }

    #[test]
    fn flat_transfer_pool_solves_cycles_projections_and_resets_cleanly() {
        let mut reaching = Reaching::new(4, 32);
        let value_1 = ValueId::new(1).expect("v1");

        // Build a graph with a pure copy cycle (e0 <-> e1), a seeded equation (e2),
        // multiple outgoing transfers from e2 (to e3 with depth=2 and to e4 losing identity),
        // and a fan-in join at e5.
        let e0 = reaching.add_equation();
        let e1 = reaching.add_equation();
        let e2 = reaching.add_equation();
        let e3 = reaching.add_equation();
        let e4 = reaching.add_equation();
        let e5 = reaching.add_equation();

        reaching.add_supply(e0, Supply::transfer(e1));
        reaching.add_supply(e1, Supply::transfer(e0));
        assert_eq!(reaching.solve(e0), Reached::Cycle);

        reaching.add_supply(e2, Supply::Direct(Reached::Established(5)));
        reaching.add_supply(e3, Supply::transfer(e2).within(2));
        reaching.add_supply(e4, Supply::transfer(e2).without_identity());
        reaching.add_supply(e5, Supply::transfer(e3));
        reaching.add_supply(e5, Supply::Direct(Reached::Established(4)));
        assert_eq!(reaching.solve(e3), Reached::Established(2));
        assert_eq!(reaching.solve(e4), Reached::Unknown);
        assert_eq!(reaching.solve(e5), Reached::Established(2));
        assert_eq!(reaching.transfer_nodes.len(), 5);

        // `reset_dirty` clears equations and transfer nodes while preserving reuse.
        reaching.reset_dirty(4, 32);
        assert!(reaching.equations.is_empty());
        assert!(reaching.transfer_nodes.is_empty());
        assert!(reaching.transfer_nodes.capacity() >= 5);

        let fresh_src = reaching.add_equation();
        let fresh_dst = reaching.add_equation();
        reaching.add_supply(fresh_src, Supply::Direct(Reached::Value(value_1)));
        reaching.add_supply(fresh_dst, Supply::transfer(fresh_src));
        assert_eq!(reaching.solve(fresh_dst), Reached::Value(value_1));
    }

    #[test]
    fn segmented_pending_stack_isolates_nested_walk_frames() {
        let mut reaching = Reaching::new(4, 16);
        let block_1 = BlockId::new(1).expect("b1");
        let block_2 = BlockId::new(2).expect("b2");
        let block_3 = BlockId::new(3).expect("b3");

        let outer_mark = reaching.pending_mark();
        reaching.push_pending((block_1, 0, 10));
        reaching.push_pending((block_2, 1, 20));
        assert_eq!(reaching.pop_pending(outer_mark), Some((block_2, 1, 20)));

        // Nested walk frame pushes items and truncates early (simulating error exit)
        // without disturbing the outer frame's remaining entry.
        let inner_mark = reaching.pending_mark();
        reaching.push_pending((block_3, 2, 30));
        reaching.push_pending((block_3, 3, 40));
        assert_eq!(reaching.pop_pending(inner_mark), Some((block_3, 3, 40)));
        reaching.restore_pending(inner_mark);
        assert_eq!(reaching.pop_pending(inner_mark), None);

        // Outer frame still owns its entry cleanly.
        assert_eq!(reaching.pop_pending(outer_mark), Some((block_1, 0, 10)));
        assert_eq!(reaching.pop_pending(outer_mark), None);
        reaching.restore_pending(outer_mark);
        assert!(reaching.pending_stack.is_empty());
    }

    #[test]
    fn established_without_identity_establishes_initialized_and_preserves_unestablished() {
        let mut reaching = Reaching::new(4, 16);
        let value = ValueId::new(1).expect("value id");

        let initialized_src = reaching.add_equation();
        let initialized_dst = reaching.add_equation();
        reaching.add_supply(initialized_src, Supply::Direct(Reached::Value(value)));
        reaching.add_supply(
            initialized_dst,
            Supply::transfer(initialized_src).established_without_identity(3),
        );
        assert_eq!(reaching.solve(initialized_dst), Reached::Established(3));
        assert!(matches!(
            reaching.equations[initialized_dst].boundary,
            super::BoundaryDepth::Established(3)
        ));

        let uninit_src = reaching.add_equation();
        let uninit_dst = reaching.add_equation();
        reaching.add_supply(uninit_src, Supply::Direct(Reached::Unestablished));
        reaching.add_supply(
            uninit_dst,
            Supply::transfer(uninit_src).established_without_identity(3),
        );
        assert_eq!(reaching.solve(uninit_dst), Reached::Unestablished);
        assert!(matches!(
            reaching.equations[uninit_dst].boundary,
            super::BoundaryDepth::Local
        ));
    }
}
