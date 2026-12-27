// We define normalized atomic memory events, alias classification over
// structural types, and the independent happens-before coherence verifier over
// `reads_from` and `modification_after` residency edges.

use language_core::atomic::{AtomicCompareExchangeOnceResultCustody, MemoryOrdering};
use semantic_vocabulary::{
    BlockId, OperationId, PlaceId, StructuralFieldId, StructuralPlaceKind, StructuralTypeId,
    ValueId,
};
use terminal_psi::{
    StructuralAccess, StructuralFieldType, StructuralOperationResult,
    StructuralPathSegment as PathSegment, StructuralTypeDeclaration, StructuralTypeShape,
};

use crate::{AbstractOperation, AbstractResult};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AbstractAtomicReadModifyWrite {
    FetchAdd,
    FetchSub,
    FetchXor,
    FetchOr,
    FetchAnd,
}

impl From<terminal_psi::AtomicReadModifyWrite> for AbstractAtomicReadModifyWrite {
    fn from(operation: terminal_psi::AtomicReadModifyWrite) -> Self {
        match operation {
            terminal_psi::AtomicReadModifyWrite::FetchAdd => Self::FetchAdd,
            terminal_psi::AtomicReadModifyWrite::FetchSub => Self::FetchSub,
            terminal_psi::AtomicReadModifyWrite::FetchAnd => Self::FetchAnd,
            terminal_psi::AtomicReadModifyWrite::FetchOr => Self::FetchOr,
            terminal_psi::AtomicReadModifyWrite::FetchXor => Self::FetchXor,
        }
    }
}

impl From<AbstractAtomicReadModifyWrite> for terminal_psi::AtomicReadModifyWrite {
    fn from(operation: AbstractAtomicReadModifyWrite) -> Self {
        match operation {
            AbstractAtomicReadModifyWrite::FetchAdd => Self::FetchAdd,
            AbstractAtomicReadModifyWrite::FetchSub => Self::FetchSub,
            AbstractAtomicReadModifyWrite::FetchAnd => Self::FetchAnd,
            AbstractAtomicReadModifyWrite::FetchOr => Self::FetchOr,
            AbstractAtomicReadModifyWrite::FetchXor => Self::FetchXor,
        }
    }
}

pub use language_core::atomic::FenceOrdering as AbstractAtomicFenceOrdering;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum AtomicResidencyEdge {
    InitialResidency, // Pre-activation residency; no earlier write to the place may precede on any path.
    Write {
        operation: OperationId, // Atomic write event standing under this operation ID in the checked activation.
    },
    AfterEffect {
        operation: OperationId, // Latest potentially modifying opaque operation on every incoming path.
    },
    PathAlternatives {
        sources: Vec<AtomicResidencySource>, // Sorted, distinct latest residencies across actual incoming paths.
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AtomicResidencySource {
    Initial,
    Write { operation: OperationId },
    AfterEffect { operation: OperationId },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AtomicEdgeViolation {
    NonMemberEdge,
    MissingEdge,
    InitialResidencyAfterWrite,
    InvalidPathAlternatives,
    Unresolved { claimed: OperationId },
    OutsideModificationOrder { claimed: OperationId },
    NotHappensBefore { claimed: OperationId },
    Overwritten { claimed: OperationId },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AtomicCoherenceViolation {
    ReadsFrom(AtomicEdgeViolation),
    ModificationAfter(AtomicEdgeViolation),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AbstractAtomicLocation {
    pub root: PlaceId,
    pub path: Vec<PathSegment>,
}

/// Scalar containment depends only on this immutable declaration roster.
/// Each machine lowering owns its own walk, so an active type identifies a
/// cycle in the current query. No alias decision is shared between accesses.
pub struct AtomicStorageTypes<'types> {
    declarations: &'types [StructuralTypeDeclaration],
    rows: std::cell::OnceCell<arena::FlatFnvMap<u64, StorageType<'types>>>,
    #[cfg(test)]
    classified: std::cell::Cell<usize>,
}

struct StorageType<'types> {
    declaration: &'types StructuralTypeDeclaration,
    state: std::cell::Cell<ScalarContainment>,
}

#[derive(Clone, Copy)]
enum ScalarContainment {
    Unseen,
    Visiting,
    Known(bool),
}

impl<'types> AtomicStorageTypes<'types> {
    pub fn new(declarations: &'types [StructuralTypeDeclaration]) -> Self {
        Self {
            declarations,
            rows: Default::default(),
            #[cfg(test)]
            classified: Default::default(),
        }
    }

    pub fn declarations(&self) -> &'types [StructuralTypeDeclaration] {
        self.declarations
    }

    fn contains_only_scalars(&self, root: StructuralTypeId) -> bool {
        // Most machines never ask an atomic alias question. Index only on
        // demand and size by declaration count even for sparse identities.
        let rows = self.rows.get_or_init(|| {
            let mut rows: arena::FlatFnvMap<u64, StorageType<'types>> =
                arena::FlatFnvMap::with_capacity(self.declarations.len());
            for declaration in self.declarations {
                let key = declaration.id.get();
                if let Some(existing) = rows.get_mut(key) {
                    existing.state.set(ScalarContainment::Known(false));
                } else {
                    rows.insert(
                        key,
                        StorageType {
                            declaration,
                            state: std::cell::Cell::new(ScalarContainment::Unseen),
                        },
                    );
                }
            }
            rows
        });
        let Some(row) = rows.get(root.get()) else {
            return false;
        };
        match row.state.get() {
            ScalarContainment::Known(answer) => return answer,
            ScalarContainment::Visiting => return false,
            ScalarContainment::Unseen => {}
        }
        row.state.set(ScalarContainment::Visiting);
        #[cfg(test)]
        self.classified.set(self.classified.get() + 1);
        let answer = self.classify(row.declaration);
        row.state.set(ScalarContainment::Known(answer));
        answer
    }

    fn classify(&self, declaration: &StructuralTypeDeclaration) -> bool {
        if declaration.owns_linear_claim
            || declaration.quotient_carrier.is_some()
            || declaration.scalar_restriction.is_some()
        {
            return false;
        }
        let field = |field: &terminal_psi::StructuralFieldDeclaration| {
            if field.storage.is_some() {
                return false;
            }
            if field.relevance.is_erased() {
                return matches!(field.field_type, StructuralFieldType::Erased { .. });
            }
            match field.field_type {
                StructuralFieldType::Scalar(_) => true,
                StructuralFieldType::Structural(child) => self.contains_only_scalars(child),
                StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_)
                | StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Erased { .. } => false,
            }
        };
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(_) => true,
            StructuralTypeShape::Record {
                fields,
                storage: terminal_psi::StructuralRecordStorage::Packed,
            } => fields.iter().all(field),
            StructuralTypeShape::Sum { cases } => {
                cases.iter().flat_map(|case| &case.fields).all(field)
            }
            StructuralTypeShape::Mixed { fields, cases } => fields
                .iter()
                .chain(cases.iter().flat_map(|case| &case.fields))
                .all(field),
            StructuralTypeShape::FixedArray { element, .. } => self.contains_only_scalars(*element),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record {
                storage:
                    terminal_psi::StructuralRecordStorage::FiniteFamily
                    | terminal_psi::StructuralRecordStorage::AccessView(_)
                    | terminal_psi::StructuralRecordStorage::Accessor(_)
                    | terminal_psi::StructuralRecordStorage::Authored(_)
                    | terminal_psi::StructuralRecordStorage::TargetLayout(_),
                ..
            }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => false,
        }
    }
}

pub fn atomic_projections_may_alias<'parameters>(
    places: &[terminal_psi::StructuralPlaceDeclaration],
    arrivals: impl Iterator<Item = &'parameters [terminal_psi::StructuralParameterDeclaration]>,
    types: &AtomicStorageTypes<'_>,
    left: PlaceId,
    left_path: &[PathSegment],
    right: PlaceId,
    right_path: &[PathSegment],
) -> bool {
    let immutable_image = |root| {
        places.iter().any(|place| {
            place.id == root
                && matches!(place.kind, StructuralPlaceKind::ByteSequenceLiteral { .. })
        })
    };
    let scalar_owned = |root, path: &[PathSegment]| {
        !path.contains(&PathSegment::Referent)
            && places.iter().any(|place| {
                place.id == root
                    && match place.kind {
                        StructuralPlaceKind::OperationResult {
                            structural_type, ..
                        } => types.contains_only_scalars(structural_type),
                        StructuralPlaceKind::Parameter { .. }
                        | StructuralPlaceKind::BlockParameter { .. }
                        | StructuralPlaceKind::Result
                        | StructuralPlaceKind::ByteSequenceLiteral { .. }
                        | StructuralPlaceKind::ProviderAttachment { .. }
                        | StructuralPlaceKind::TrivialAffineLocal { .. } => false,
                    }
            })
    };
    left == right
        || (!immutable_image(left)
            && !immutable_image(right)
            && !scalar_owned(left, left_path)
            && !scalar_owned(right, right_path)
            && (left_path.contains(&PathSegment::Referent)
                || right_path.contains(&PathSegment::Referent)
                || !arrivals.into_iter().any(|parameters| {
                    let exclusive = |root| {
                        parameters.iter().any(|parameter| {
                            parameter.place == root
                                && matches!(
                                    parameter.access,
                                    StructuralAccess::Owned | StructuralAccess::MutableBorrow
                                )
                        })
                    };
                    let closed_exclusive = |root| {
                        parameters.iter().any(|parameter| {
                            parameter.place == root
                                && matches!(
                                    parameter.access,
                                    StructuralAccess::Owned
                                        | StructuralAccess::MutableBorrow
                                        | StructuralAccess::WriteOnlyBorrow
                                )
                                && types.contains_only_scalars(parameter.structural_type)
                        })
                    };
                    let has_root =
                        |root| parameters.iter().any(|parameter| parameter.place == root);
                    exclusive(left) && exclusive(right)
                        || closed_exclusive(left) && has_root(right)
                        || closed_exclusive(right) && has_root(left)
                })))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AbstractAtomicEvent {
    Load {
        location: AbstractAtomicLocation,
        ordering: MemoryOrdering,
        result: AbstractResult,
    },
    Store {
        location: AbstractAtomicLocation,
        ordering: MemoryOrdering,
        value: ValueId,
    },
    ReadModifyWrite {
        location: AbstractAtomicLocation,
        operation: AbstractAtomicReadModifyWrite,
        ordering: MemoryOrdering,
        operand: ValueId,
        prior: AbstractResult,
    },
    Swap {
        location: AbstractAtomicLocation,
        ordering: MemoryOrdering,
        value: ValueId,
        prior: AbstractResult,
    },
    CompareExchange {
        location: AbstractAtomicLocation,
        success: MemoryOrdering,
        failure: MemoryOrdering,
        expected: ValueId,
        replacement: ValueId,
        observed: AbstractResult,
    },
    CompareExchangeOnce {
        location: AbstractAtomicLocation,
        success: MemoryOrdering,
        failure: MemoryOrdering,
        expected: ValueId,
        replacement: ValueId,
        outcome: StructuralOperationResult,
        custody: AtomicCompareExchangeOnceResultCustody,
    },
    Fence {
        ordering: AbstractAtomicFenceOrdering,
    },
}

impl AbstractAtomicEvent {
    pub const fn replacement(&self) -> Option<ValueId> {
        match self {
            Self::Store { value, .. } | Self::Swap { value, .. } => Some(*value),
            Self::CompareExchange { replacement, .. }
            | Self::CompareExchangeOnce { replacement, .. } => Some(*replacement),
            Self::Load { .. } | Self::ReadModifyWrite { .. } | Self::Fence { .. } => None,
        }
    }

    pub const fn location(&self) -> Option<&AbstractAtomicLocation> {
        match self {
            Self::Load { location, .. }
            | Self::Store { location, .. }
            | Self::ReadModifyWrite { location, .. }
            | Self::Swap { location, .. }
            | Self::CompareExchange { location, .. }
            | Self::CompareExchangeOnce { location, .. } => Some(location),
            Self::Fence { .. } => None,
        }
    }

    pub fn location_mut(&mut self) -> Option<&mut AbstractAtomicLocation> {
        match self {
            Self::Load { location, .. }
            | Self::Store { location, .. }
            | Self::ReadModifyWrite { location, .. }
            | Self::Swap { location, .. }
            | Self::CompareExchange { location, .. }
            | Self::CompareExchangeOnce { location, .. } => Some(location),
            Self::Fence { .. } => None,
        }
    }

    pub fn place(&self) -> Option<PlaceId> {
        self.location().map(|location| location.root)
    }

    pub const fn ordering_is_legal(&self) -> bool {
        match self {
            Self::Load { ordering, .. } => ordering.valid_for_load(),
            Self::Store { ordering, .. } => ordering.valid_for_store(),
            Self::ReadModifyWrite { .. } | Self::Swap { .. } => true,
            Self::CompareExchange {
                success, failure, ..
            }
            | Self::CompareExchangeOnce {
                success, failure, ..
            } => failure.valid_compare_exchange_failure(*success),
            Self::Fence { .. } => true,
        }
    }

    pub const fn custody_is_consistent(&self) -> bool {
        match self {
            Self::CompareExchangeOnce { custody, .. } => custody.is_canonical(),
            Self::Load { .. }
            | Self::Store { .. }
            | Self::ReadModifyWrite { .. }
            | Self::Swap { .. }
            | Self::CompareExchange { .. }
            | Self::Fence { .. } => true,
        }
    }

    pub const fn observes_resident(&self) -> bool {
        match self {
            Self::Load { .. }
            | Self::ReadModifyWrite { .. }
            | Self::Swap { .. }
            | Self::CompareExchange { .. }
            | Self::CompareExchangeOnce { .. } => true,
            Self::Store { .. } | Self::Fence { .. } => false,
        }
    }

    pub const fn joins_modification_order(&self) -> bool {
        match self {
            Self::Store { .. }
            | Self::ReadModifyWrite { .. }
            | Self::Swap { .. }
            | Self::CompareExchange { .. }
            | Self::CompareExchangeOnce { .. } => true,
            Self::Load { .. } | Self::Fence { .. } => false,
        }
    }

    /// True for atomic read-modify-write operations (`fetch_*`, `swap`,
    /// `compare_exchange`, `try_exchange` / single-attempt variants).
    pub const fn is_read_modify_write(&self) -> bool {
        matches!(
            self,
            Self::ReadModifyWrite { .. }
                | Self::Swap { .. }
                | Self::CompareExchange { .. }
                | Self::CompareExchangeOnce { .. }
        )
    }

    /// True when this write heads a publication sequence on its own
    /// (`Publish`, `ReceivePublish`, or `GlobalOrder` store or RMW).
    pub const fn heads_publication_sequence(&self) -> bool {
        match self {
            Self::Store { ordering, .. }
            | Self::ReadModifyWrite { ordering, .. }
            | Self::Swap { ordering, .. } => ordering.publishes(),
            Self::CompareExchange { success, .. } | Self::CompareExchangeOnce { success, .. } => {
                success.publishes()
            }
            Self::Load { .. } | Self::Fence { .. } => false,
        }
    }

    /// True when this write extends an active publication sequence on the same
    /// location. Under the ratified rule (`concurrency.md#fences-and-participants`),
    /// any successful RMW of any ordering (including `NoOrdering`) extends a
    /// publication sequence; a separate plain `NoOrdering` store breaks it.
    pub const fn extends_publication_sequence(&self) -> bool {
        self.is_read_modify_write()
    }

    /// True when this observation directly receives a publication sequence
    /// (`Receive`, `ReceivePublish`, or `GlobalOrder` load or RMW).
    pub const fn receives_publication(&self) -> bool {
        match self {
            Self::Load { ordering, .. }
            | Self::ReadModifyWrite { ordering, .. }
            | Self::Swap { ordering, .. } => ordering.receives(),
            Self::CompareExchange { success, .. } | Self::CompareExchangeOnce { success, .. } => {
                success.receives()
            }
            Self::Store { .. } | Self::Fence { .. } => false,
        }
    }
}

/// One atomic event in a per-location trace for checking the ratified
/// publication-sequence rule (`wiki/spec/language/concurrency.md#fences-and-participants`).
pub struct PublicationTraceEvent<'a> {
    pub id: OperationId,
    pub event: &'a AbstractAtomicEvent,
    /// The write this event reads from (`None` for initial residency or plain stores).
    pub reads_from: Option<OperationId>,
    /// True when a `Publish` / `ReceivePublish` fence is sequenced before this
    /// `NoOrdering` store on the same participant, heading a publication sequence.
    pub preceded_by_publish_fence: bool,
    /// True when a `Receive` / `ReceivePublish` fence is sequenced after this
    /// `NoOrdering` load on the same participant, completing synchronization.
    pub followed_by_receive_fence: bool,
}

/// Returns `true` when `observer` synchronizes with `publisher` under the
/// ratified publication-sequence rule:
/// - `publisher` is a `Publish`/`ReceivePublish`/`GlobalOrder` store or RMW,
///   or a `NoOrdering` store preceded by a `Publish`/`ReceivePublish` fence.
/// - `observer` is a `Receive`/`ReceivePublish`/`GlobalOrder` load or RMW, or
///   a `NoOrdering` load followed by a `Receive`/`ReceivePublish` fence.
/// - `observer` reads from `publisher` or from a maximal contiguous chain of
///   successful atomic RMWs (of any ordering, including `NoOrdering`) on the
///   same location starting at `publisher`. A separate plain `NoOrdering` store
///   does not extend the sequence and breaks synchronization with `publisher`.
#[cfg(test)]
pub fn publication_synchronizes_with(
    trace: &[PublicationTraceEvent<'_>],
    publisher: OperationId,
    observer: OperationId,
) -> bool {
    let trace_sorted = trace.is_sorted_by_key(|entry| entry.id);
    let sorted_index: Vec<(OperationId, usize)> = if trace_sorted {
        Vec::new()
    } else {
        let mut entries = trace
            .iter()
            .enumerate()
            .map(|(trace_index, entry)| (entry.id, trace_index))
            .collect::<Vec<_>>();
        entries.sort_unstable();
        entries
    };
    let find_entry = |id: OperationId| {
        if trace_sorted {
            let index = trace.partition_point(|entry| entry.id < id);
            trace.get(index).filter(|entry| entry.id == id)
        } else {
            let index = sorted_index.partition_point(|&(entry_id, _)| entry_id < id);
            sorted_index
                .get(index)
                .filter(|&&(entry_id, _)| entry_id == id)
                .map(|&(_, trace_index)| &trace[trace_index])
        }
    };
    let Some(observer_entry) = find_entry(observer) else {
        return false;
    };
    let observer_receives = observer_entry.event.receives_publication()
        || (matches!(
            observer_entry.event,
            AbstractAtomicEvent::Load {
                ordering: MemoryOrdering::NoOrdering,
                ..
            }
        ) && observer_entry.followed_by_receive_fence);
    if !observer_receives {
        return false;
    }
    let Some(location) = observer_entry.event.location() else {
        return false;
    };
    // Each write has at most one predecessor. A walk longer than the trace
    // repeats a row. Brent's power-of-two checkpoints catch
    // short cycles early without allocating a visited set.
    let mut checkpoint = None;
    let mut current = observer_entry.reads_from;
    for step in 1..=trace.len() {
        let Some(write_id) = current else {
            return false;
        };
        if checkpoint == current {
            return false;
        }
        if step.is_power_of_two() {
            checkpoint = current;
        }
        let Some(entry) = find_entry(write_id) else {
            return false;
        };
        if entry.event.location() != Some(location) || !entry.event.joins_modification_order() {
            return false;
        }
        if write_id == publisher {
            return entry.event.heads_publication_sequence()
                || (matches!(
                    entry.event,
                    AbstractAtomicEvent::Store {
                        ordering: MemoryOrdering::NoOrdering,
                        ..
                    }
                ) && entry.preceded_by_publish_fence);
        }
        if !entry.event.extends_publication_sequence() {
            return false;
        }
        current = entry.reads_from;
    }
    false
}

const EMPTY_VISITED_BUCKET: usize = usize::MAX;

struct Fnv1a64(u64);

impl Fnv1a64 {
    fn new() -> Self {
        Self(0xcbf2_9ce4_8422_2325)
    }
}

impl std::hash::Hasher for Fnv1a64 {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 ^= u64::from(byte);
            self.0 = self.0.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
}

fn hash_visited_state(block: BlockId, end: usize, location: &AbstractAtomicLocation) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = Fnv1a64::new();
    block.hash(&mut hasher);
    end.hash(&mut hasher);
    location.hash(&mut hasher);
    hasher.finish()
}

#[derive(Default)]
struct FlatVisitedLocations {
    entries: Vec<(u64, BlockId, usize, AbstractAtomicLocation)>, // Precomputed FNV-1a hash beside key to avoid re-hashing on grow/probe.
    buckets: Vec<usize>, // Open-addressed power-of-two table storing indices into `entries`, or `EMPTY_VISITED_BUCKET`.
    touched_buckets: Vec<usize>, // Occupied slots recorded so `clear` resets only touched buckets instead of zeroing the full table.
}

impl FlatVisitedLocations {
    // Linear scan up to 16 entries avoids allocating a hash table on small CFG walks.
    const INLINE_LIMIT: usize = 16;

    fn clear(&mut self) {
        self.entries.clear();
        for slot in self.touched_buckets.drain(..) {
            self.buckets[slot] = EMPTY_VISITED_BUCKET;
        }
    }

    fn grow(&mut self) {
        let next_capacity = self.buckets.len().saturating_mul(2).max(32);
        self.buckets.clear();
        self.buckets.resize(next_capacity, EMPTY_VISITED_BUCKET);
        self.touched_buckets.clear();
        let mask = next_capacity - 1;
        for (entry_index, &(entry_hash, _, _, _)) in self.entries.iter().enumerate() {
            let mut slot = (entry_hash as usize) & mask;
            while self.buckets[slot] != EMPTY_VISITED_BUCKET {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = entry_index;
            self.touched_buckets.push(slot);
        }
    }

    fn insert(
        &mut self,
        block: BlockId,
        end: usize,
        location: AbstractAtomicLocation,
    ) -> Option<&AbstractAtomicLocation> {
        let hash = hash_visited_state(block, end, &location);
        if self.buckets.is_empty() {
            if self.entries.iter().any(
                |(entry_hash, existing_block, existing_end, existing_location)| {
                    *entry_hash == hash
                        && *existing_block == block
                        && *existing_end == end
                        && existing_location == &location
                },
            ) {
                return None;
            }
            let entry_index = self.entries.len();
            self.entries.push((hash, block, end, location));
            if self.entries.len() > Self::INLINE_LIMIT {
                self.grow();
            }
            return Some(&self.entries[entry_index].3);
        }
        // Grow at 70% load (`(len + 1) / cap >= 7/10`) using integer math to avoid division.
        if (self.entries.len() + 1) * 10 >= self.buckets.len() * 7 {
            self.grow();
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let existing_index = self.buckets[slot];
            if existing_index == EMPTY_VISITED_BUCKET {
                let entry_index = self.entries.len();
                self.entries.push((hash, block, end, location));
                self.buckets[slot] = entry_index;
                self.touched_buckets.push(slot);
                return Some(&self.entries[entry_index].3);
            }
            let (entry_hash, existing_block, existing_end, existing_location) =
                &self.entries[existing_index];
            if *entry_hash == hash
                && *existing_block == block
                && *existing_end == end
                && existing_location == &location
            {
                return None;
            }
            slot = (slot + 1) & mask;
        }
    }
}

struct PendingBlock {
    block: BlockId,
    end: usize,
    location: AbstractAtomicLocation,
    ancestry_depth: usize,
}

#[derive(Default)]
struct ReachingWritesScratch {
    reached: Vec<ReachingWrite>,
    claimed_words: Vec<u64>,
    visited: FlatVisitedLocations,
    pending: Vec<PendingBlock>,
    ancestry: Vec<(BlockId, usize, PlaceId)>,
}

fn lookup_block_row<V>(rows: &[(BlockId, V)], block: BlockId) -> Option<&V> {
    if let Some(position) = (block.get() as usize).checked_sub(1)
        && let Some((candidate, value)) = rows.get(position)
        && *candidate == block
    {
        return Some(value);
    }
    rows.binary_search_by_key(&block, |(candidate, _)| *candidate)
        .ok()
        .map(|position| &rows[position].1)
}

fn sort_and_dedup_strict<T: Ord>(values: &mut Vec<T>) {
    if values.len() <= 1 {
        return;
    }
    let mut has_duplicate = false;
    let mut unsorted = false;
    for pair in values.windows(2) {
        match pair[0].cmp(&pair[1]) {
            std::cmp::Ordering::Less => {}
            std::cmp::Ordering::Equal => has_duplicate = true,
            std::cmp::Ordering::Greater => {
                unsorted = true;
                break;
            }
        }
    }
    if unsorted {
        values.sort_unstable();
        values.dedup();
    } else if has_duplicate {
        values.dedup();
    }
}

fn is_strictly_ascending<T: Ord>(values: &[T]) -> bool {
    values.windows(2).all(|pair| pair[0] < pair[1])
}

#[derive(Clone, Copy)]
struct AtomicEventInfo<'a> {
    psi_operation: OperationId,
    block: BlockId,
    position: usize,
    event: &'a AbstractAtomicEvent,
}

pub fn happens_before_atomic_coherence_violation(
    blocks: &[(BlockId, Vec<&AbstractOperation>)],
    predecessors: &[(BlockId, Vec<BlockId>)],
    block_dominates: impl Fn(BlockId, BlockId) -> bool,
    entry: BlockId,
    projection_before_edge: impl Fn(BlockId, BlockId, PlaceId) -> Option<(PlaceId, Vec<PathSegment>)>,
    projections_may_alias: impl Fn(PlaceId, &[PathSegment], PlaceId, &[PathSegment]) -> bool,
    field_projection: impl Fn(PlaceId, &[PathSegment], StructuralFieldId) -> Option<Vec<PathSegment>>,
) -> Option<(BlockId, usize, AtomicCoherenceViolation)> {
    let has_atomic_events = blocks.iter().any(|(_, operations)| {
        operations
            .iter()
            .any(|operation| matches!(operation, AbstractOperation::AtomicEvent { .. }))
    });
    if !has_atomic_events {
        return None;
    }

    let mut block_index: Vec<(BlockId, &[&AbstractOperation])> = blocks
        .iter()
        .map(|(block, ops)| (*block, ops.as_slice()))
        .collect();
    if block_index.len() > 1 && !block_index.is_sorted_by_key(|(block, _)| *block) {
        block_index.sort_unstable_by_key(|(block, _)| *block);
    }
    let mut predecessor_index: Vec<(BlockId, std::borrow::Cow<'_, [BlockId]>)> = predecessors
        .iter()
        .map(|(block, incoming)| {
            let normalized = if is_strictly_ascending(incoming) {
                std::borrow::Cow::Borrowed(incoming.as_slice())
            } else {
                let mut sorted = incoming.clone();
                sort_and_dedup_strict(&mut sorted);
                std::borrow::Cow::Owned(sorted)
            };
            (*block, normalized)
        })
        .collect();
    if predecessor_index.len() > 1 && !predecessor_index.is_sorted_by_key(|(block, _)| *block) {
        predecessor_index.sort_unstable_by_key(|(block, _)| *block);
    }

    let mut events = Vec::new();
    for &(block, operations) in &block_index {
        for (operation_index, operation) in operations.iter().enumerate() {
            if let AbstractOperation::AtomicEvent {
                psi_operation,
                event,
                ..
            } = *operation
            {
                events.push(AtomicEventInfo {
                    psi_operation: *psi_operation,
                    block,
                    position: operation_index,
                    event,
                });
            }
        }
    }
    if !events.is_sorted_by_key(|row| row.psi_operation) {
        events.sort_unstable_by_key(|row| row.psi_operation);
    }

    let mut scratch = ReachingWritesScratch::default();
    for &(block, operations) in &block_index {
        for (operation_index, operation) in operations.iter().enumerate() {
            let AbstractOperation::AtomicEvent {
                event,
                reads_from,
                modification_after,
                ..
            } = *operation
            else {
                continue;
            };
            scratch.reached.clear();
            if let Some(location) = event.location() {
                reaching_writes(
                    &block_index,
                    &predecessor_index,
                    entry,
                    block,
                    operation_index,
                    location,
                    &projection_before_edge,
                    &projections_may_alias,
                    &field_projection,
                    &mut scratch,
                );
            }
            let rosters: [(
                bool,
                Option<&AtomicResidencyEdge>,
                fn(AtomicEdgeViolation) -> AtomicCoherenceViolation,
            ); 2] = [
                (
                    event.observes_resident(),
                    reads_from.as_ref(),
                    AtomicCoherenceViolation::ReadsFrom,
                ),
                (
                    event.joins_modification_order(),
                    modification_after.as_ref(),
                    AtomicCoherenceViolation::ModificationAfter,
                ),
            ];
            let violation = rosters.into_iter().find_map(|(member, edge, coherence)| {
                let refusal = match (member, edge) {
                    (false, Some(_)) => Some(AtomicEdgeViolation::NonMemberEdge),
                    (true, None) => Some(AtomicEdgeViolation::MissingEdge),
                    (false, None) => None,
                    (true, Some(edge)) => residency_edge_violation(
                        event,
                        edge,
                        block,
                        operation_index,
                        &events,
                        &mut scratch,
                        &block_dominates,
                    ),
                };
                refusal.map(coherence)
            });
            if let Some(violation) = violation {
                return Some((block, operation_index, violation));
            }
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum ReachingWrite {
    Initial,
    Atomic(BlockId, usize),
    Effect(OperationId),
    Unknown,
}

fn reaching_writes(
    blocks: &[(BlockId, &[&AbstractOperation])],
    predecessors: &[(BlockId, std::borrow::Cow<'_, [BlockId]>)],
    entry: BlockId,
    block: BlockId,
    operation_index: usize,
    location: &AbstractAtomicLocation,
    projection_before_edge: &impl Fn(BlockId, BlockId, PlaceId) -> Option<(PlaceId, Vec<PathSegment>)>,
    projections_may_alias: &impl Fn(PlaceId, &[PathSegment], PlaceId, &[PathSegment]) -> bool,
    field_projection: &impl Fn(PlaceId, &[PathSegment], StructuralFieldId) -> Option<Vec<PathSegment>>,
    scratch: &mut ReachingWritesScratch,
) {
    scratch.reached.clear();
    scratch.visited.clear();
    scratch.pending.clear();
    scratch.ancestry.clear();
    scratch.pending.push(PendingBlock {
        block,
        end: operation_index,
        location: location.clone(),
        ancestry_depth: 0,
    });
    while let Some(PendingBlock {
        block,
        end,
        location,
        ancestry_depth,
    }) = scratch.pending.pop()
    {
        let Some(location) = scratch.visited.insert(block, end, location) else {
            continue;
        };
        // LIFO traversal finishes descendants before siblings. Restore the
        // parent's prefix before checking this path for a projection cycle.
        scratch.ancestry.truncate(ancestry_depth);
        let coordinate = (block, end, location.root);
        if scratch.ancestry.contains(&coordinate) {
            scratch.reached.push(ReachingWrite::Unknown);
            continue;
        }
        scratch.ancestry.push(coordinate);
        let Some(&operations) = lookup_block_row(blocks, block) else {
            scratch.reached.push(ReachingWrite::Unknown);
            continue;
        };
        let mut stopped = false;
        for (scan_index, operation) in operations[..end].iter().enumerate().rev() {
            if let AbstractOperation::AtomicEvent { event, .. } = operation
                && event.joins_modification_order()
                && event.location() == Some(location)
            {
                scratch
                    .reached
                    .push(ReachingWrite::Atomic(block, scan_index));
                stopped = true;
                break;
            }
            if invalidates_location(operation, location, projections_may_alias, field_projection) {
                scratch.reached.push(
                    operation
                        .psi_operation()
                        .map_or(ReachingWrite::Unknown, ReachingWrite::Effect),
                );
                stopped = true;
                break;
            }
        }
        if stopped {
            continue;
        }
        if block == entry {
            scratch.reached.push(ReachingWrite::Initial);
        }
        let incoming = lookup_block_row(predecessors, block).map(|entry| entry.as_ref());
        if block != entry && incoming.is_none_or(<[BlockId]>::is_empty) {
            scratch.reached.push(ReachingWrite::Unknown);
        }
        for &predecessor in incoming.into_iter().flatten() {
            let Some((root, mut path)) = projection_before_edge(predecessor, block, location.root)
            else {
                scratch.reached.push(ReachingWrite::Unknown);
                continue;
            };
            let Some(&operations) = lookup_block_row(blocks, predecessor) else {
                scratch.reached.push(ReachingWrite::Unknown);
                continue;
            };
            path.extend_from_slice(&location.path);
            scratch.pending.push(PendingBlock {
                block: predecessor,
                end: operations.len(),
                location: AbstractAtomicLocation { root, path },
                ancestry_depth: scratch.ancestry.len(),
            });
        }
    }
    if scratch.reached.is_empty() {
        scratch.reached.push(ReachingWrite::Unknown);
    } else {
        sort_and_dedup_strict(&mut scratch.reached);
    }
}

fn invalidates_location(
    operation: &AbstractOperation,
    location: &AbstractAtomicLocation,
    projections_may_alias: &impl Fn(PlaceId, &[PathSegment], PlaceId, &[PathSegment]) -> bool,
    field_projection: &impl Fn(PlaceId, &[PathSegment], StructuralFieldId) -> Option<Vec<PathSegment>>,
) -> bool {
    if operation
        .structural_result()
        .is_some_and(|(_, result)| result.place == location.root)
    {
        return true;
    }
    if operation.invocation_arguments().iter().any(|argument| {
        argument.place == location.root
            || projections_may_alias(
                argument.place,
                &argument.path,
                location.root,
                &location.path,
            )
    }) {
        return true;
    }
    operation.any_storage_mutation(|mutation| {
        if mutation.place != location.root {
            return projections_may_alias(
                mutation.place,
                mutation.path,
                location.root,
                &location.path,
            );
        }
        // Conservative fail-closed alias fallback: any other AbstractOperation
        // that mutates the same root is assumed to potentially overlap.
        if !matches!(
            operation,
            AbstractOperation::StructuralScalarFieldStore { .. }
                | AbstractOperation::AtomicEvent { .. }
        ) {
            return true;
        }
        let complete;
        let path = if let Some(field) = mutation.field {
            let Some(path) = field_projection(mutation.place, mutation.path, field) else {
                return true;
            };
            complete = path;
            complete.as_slice()
        } else {
            mutation.path
        };
        carrier_paths_may_overlap(path, &location.path)
    })
}

fn carrier_paths_may_overlap(left: &[PathSegment], right: &[PathSegment]) -> bool {
    for (index, (left_segment, right_segment)) in left.iter().zip(right).enumerate() {
        let distinct_siblings = match (left_segment, right_segment) {
            (PathSegment::Field(left_field), PathSegment::Field(right_field)) => {
                Some(left_field != right_field)
            }
            (PathSegment::FixedIndex(left_index), PathSegment::FixedIndex(right_index)) => {
                Some(left_index != right_index)
            }
            (PathSegment::FixedIndex(_), PathSegment::RuntimeIndex { .. })
            | (PathSegment::RuntimeIndex { .. }, PathSegment::FixedIndex(_)) => Some(false),
            (PathSegment::AllElements, _)
            | (_, PathSegment::AllElements)
            | (PathSegment::Case(_), _)
            | (_, PathSegment::Case(_))
            | (PathSegment::FixedRange { .. }, _)
            | (_, PathSegment::FixedRange { .. })
            | (PathSegment::RepresentationView { .. }, _)
            | (_, PathSegment::RepresentationView { .. })
            | (PathSegment::Referent, _)
            | (_, PathSegment::Referent)
            | (PathSegment::RuntimeIndex { .. }, PathSegment::RuntimeIndex { .. })
            | (
                PathSegment::Field(_),
                PathSegment::FixedIndex(_) | PathSegment::RuntimeIndex { .. },
            )
            | (
                PathSegment::FixedIndex(_) | PathSegment::RuntimeIndex { .. },
                PathSegment::Field(_),
            ) => None,
        };
        let Some(distinct_siblings) = distinct_siblings else {
            return true;
        };
        if distinct_siblings {
            // Only the unexamined suffixes can still reach a common referent.
            return left[index + 1..].contains(&PathSegment::Referent)
                || right[index + 1..].contains(&PathSegment::Referent);
        }
    }
    true
}

fn residency_edge_violation(
    event: &AbstractAtomicEvent,
    edge: &AtomicResidencyEdge,
    block: BlockId,
    index: usize,
    events: &[AtomicEventInfo<'_>],
    scratch: &mut ReachingWritesScratch,
    block_dominates: &impl Fn(BlockId, BlockId) -> bool,
) -> Option<AtomicEdgeViolation> {
    let reached = scratch.reached.as_slice();
    let Some(location) = event.location() else {
        return Some(AtomicEdgeViolation::MissingEdge);
    };
    // A claimed write must name one atomic write in this location's
    // modification order that reaches the edge.
    let claimed_write = |claimed: OperationId| {
        // At the lower bound only the next row can make a match ambiguous.
        let start = events.partition_point(|row| row.psi_operation < claimed);
        let Some((writer, rest)) = events[start..].split_first() else {
            return Err(AtomicEdgeViolation::Unresolved { claimed });
        };
        if writer.psi_operation != claimed
            || rest.first().is_some_and(|row| row.psi_operation == claimed)
        {
            return Err(AtomicEdgeViolation::Unresolved { claimed });
        }
        if !writer.event.joins_modification_order()
            || (writer.event.location() != Some(location)
                && reached
                    .binary_search(&ReachingWrite::Atomic(writer.block, writer.position))
                    .is_err())
        {
            return Err(AtomicEdgeViolation::OutsideModificationOrder { claimed });
        }
        Ok((writer.block, writer.position))
    };
    match edge {
        AtomicResidencyEdge::PathAlternatives { sources } => {
            if sources.len() < 2 || sources.windows(2).any(|pair| pair[0] >= pair[1]) {
                return Some(AtomicEdgeViolation::InvalidPathAlternatives);
            }
            // Mark positions in the sorted reaching set. Operation identifiers
            // need not be ordered by the writer's block and position.
            let mut inline = [0u64];
            let claimed = if reached.len() <= 64 {
                &mut inline[..]
            } else {
                scratch.claimed_words.clear();
                scratch.claimed_words.resize(reached.len().div_ceil(64), 0);
                scratch.claimed_words.as_mut_slice()
            };
            let mut has_extra = false;
            for source in sources {
                let source = match *source {
                    AtomicResidencySource::Initial => ReachingWrite::Initial,
                    AtomicResidencySource::AfterEffect { operation } => {
                        ReachingWrite::Effect(operation)
                    }
                    AtomicResidencySource::Write { operation: claimed } => {
                        match claimed_write(claimed) {
                            Ok((writer, position)) => ReachingWrite::Atomic(writer, position),
                            Err(violation) => return Some(violation),
                        }
                    }
                };
                match reached.binary_search(&source) {
                    Ok(position) => claimed[position / 64] |= 1u64 << (position % 64),
                    // A later unresolved writer must still report its specific violation.
                    Err(_) => has_extra = true,
                }
            }
            let covered = claimed
                .iter()
                .map(|word| word.count_ones() as usize)
                .sum::<usize>();
            (has_extra || covered != reached.len())
                .then_some(AtomicEdgeViolation::InvalidPathAlternatives)
        }
        AtomicResidencyEdge::AfterEffect { operation } => (reached
            != [ReachingWrite::Effect(*operation)])
        .then_some(AtomicEdgeViolation::Unresolved {
            claimed: *operation,
        }),
        AtomicResidencyEdge::InitialResidency => (reached != [ReachingWrite::Initial])
            .then_some(AtomicEdgeViolation::InitialResidencyAfterWrite),
        AtomicResidencyEdge::Write { operation: claimed } => {
            let claimed = *claimed;
            let (writer, position) = match claimed_write(claimed) {
                Ok(write) => write,
                Err(violation) => return Some(violation),
            };
            let happens_before = if writer == block {
                position < index
            } else {
                block_dominates(writer, block)
            };
            if !happens_before {
                return Some(AtomicEdgeViolation::NotHappensBefore { claimed });
            }
            (reached != [ReachingWrite::Atomic(writer, position)])
                .then_some(AtomicEdgeViolation::Overwritten { claimed })
        }
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod high_index_trace_tests {
    use super::{
        AbstractAtomicEvent, AbstractAtomicLocation, AbstractAtomicReadModifyWrite, AbstractResult,
        MemoryOrdering, PublicationTraceEvent, publication_synchronizes_with,
    };
    use semantic_vocabulary::{
        IntegerSign, IntegerType, OperationId, PlaceId, ScalarType, ValueId,
    };

    #[test]
    fn publication_synchronizes_with_tracks_high_trace_indices_and_rejects_cycles() {
        let location = AbstractAtomicLocation {
            root: PlaceId::new(1).unwrap(),
            path: Vec::new(),
        };
        let operation = |raw| OperationId::new(raw).unwrap();
        let value = ValueId::new(1).unwrap();
        let result = AbstractResult {
            value: ValueId::new(2).unwrap(),
            scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap()),
        };
        let publish_store = AbstractAtomicEvent::Store {
            location: location.clone(),
            ordering: MemoryOrdering::Publish,
            value,
        };
        let relaxed_rmw = AbstractAtomicEvent::ReadModifyWrite {
            location: location.clone(),
            operation: AbstractAtomicReadModifyWrite::FetchAdd,
            ordering: MemoryOrdering::NoOrdering,
            operand: value,
            prior: result,
        };
        let receive_load = AbstractAtomicEvent::Load {
            location,
            ordering: MemoryOrdering::Receive,
            result,
        };

        let mut trace: [_; 140] = std::array::from_fn(|index| {
            let (event, reads_from) = match index {
                0 | 129 => (&publish_store, None),
                139 => (&receive_load, Some(operation(139))),
                _ => (&relaxed_rmw, Some(operation(index as u64))),
            };
            PublicationTraceEvent {
                id: operation(index as u64 + 1),
                event,
                reads_from,
                preceded_by_publish_fence: false,
                followed_by_receive_fence: false,
            }
        });
        let synchronizes = |trace: &[PublicationTraceEvent<'_>], publisher| {
            publication_synchronizes_with(trace, operation(publisher), operation(140))
        };
        assert!(synchronizes(&trace, 130));
        assert!(!synchronizes(&trace, 1));
        trace[129].event = &relaxed_rmw;
        trace[129].reads_from = Some(operation(129));
        assert!(synchronizes(&trace, 1));
        assert!(!synchronizes(&trace[..139], 1));
        trace[134].reads_from = Some(operation(136));
        assert!(!synchronizes(&trace, 1));
        trace[134].reads_from = Some(operation(134));
        trace.swap(0, 139);
        assert!(synchronizes(&trace, 1));
        trace[138].reads_from = Some(operation(139));
        assert!(!synchronizes(&trace, 1));

        // The first row with a given ID wins, including on unordered input.
        let row = |number, event, reads_from| PublicationTraceEvent {
            id: operation(number),
            event,
            reads_from,
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        };
        let mut duplicates = [
            row(1, &publish_store, None),
            row(1, &relaxed_rmw, None),
            row(140, &receive_load, Some(operation(1))),
        ];
        assert!(synchronizes(&duplicates, 1));
        duplicates.rotate_right(1);
        assert!(synchronizes(&duplicates, 1));
        duplicates.swap(1, 2);
        assert!(!synchronizes(&duplicates, 1));
    }

    #[test]
    fn flat_visited_locations_promotes_and_clears_only_touched_slots() {
        use super::{BlockId, EMPTY_VISITED_BUCKET, FlatVisitedLocations, PathSegment};
        let mut visited = FlatVisitedLocations::default();
        let root = PlaceId::new(1).unwrap();
        let location = |step: usize| AbstractAtomicLocation {
            root,
            path: vec![PathSegment::FixedIndex(step as u64)],
        };
        let block = BlockId::new(1).unwrap();

        for step in 0..8usize {
            assert!(visited.insert(block, step, location(step)).is_some());
            assert!(visited.insert(block, step, location(step)).is_none());
        }
        assert!(visited.buckets.is_empty());

        for step in 8..32usize {
            assert!(visited.insert(block, step, location(step)).is_some());
            assert!(visited.insert(block, step, location(step)).is_none());
        }
        assert!(!visited.buckets.is_empty());
        assert_eq!(visited.touched_buckets.len(), 32);

        visited.clear();
        assert!(visited.entries.is_empty());
        assert!(visited.touched_buckets.is_empty());
        assert!(
            visited
                .buckets
                .iter()
                .all(|&slot| slot == EMPTY_VISITED_BUCKET)
        );
        assert!(visited.insert(block, 10, location(10)).is_some());
        assert!(visited.insert(block, 10, location(10)).is_none());
    }
}
