// Anchor module for the descriptor dataflow engine (`DescriptorDataflow`).
//
// We drive per-machine forward fixed-point analysis over `DescriptorMachine` CFGs,
// caching per-position snapshots (`PreparedStates`) and interprocedural `Summary`
// records keyed by `MachineId`. Submodules partition the solver by responsibility:
//   - `origin_set.rs`: inline-empty/singleton sorted set of `Origin` values.
//   - `state.rs`: copy-on-write `State`, `Slots` with indirect `AliasIndex`,
//     `FlatSortedMap`, `StorageResolution`, and lattice joins (`merge_state`).
//   - `states.rs`: worklist fixed-point solver in reverse postorder (`RankTable`,
//     `PendingRanks`), pruned case-arm fallback snapshots, and shared `PermissionStates`.
//   - `transfer.rs`: per-operation and per-edge state transfer functions.
//   - `storage_resolution.rs`: canonical storage coordinate resolution across borrows.
//   - `substitution.rs`: instantiating callee `Summary` origins and effects at call sites.
//   - `summaries.rs` & `prepared_worker.rs`: machine summary construction and worker custody.
//   - `write_frames.rs`: bottom-up write-frame and semantic-access derivation.
//
// `DescriptorReadDepth` threads recursion depth (capped at `DATAFLOW_CALL_DEPTH_LIMIT = 128`)
// and active capture-cut history (`HistoryStates`) through nested reads without
// inflating every call signature with mutable state.

// Scope boundary: `DescriptorDataflow` holds per-analysis mutable caches (`summaries`,
// `snapshots`, `requested_machines`) and is single-threaded. Cross-analysis sharing
// flows strictly through read-only/atomic `ModuleSummaries`, `PermissionStates`, and
// `OnceLock` precomputed slices attached at construction.

use super::dispatch::join;
use super::*;
use crate::descriptors::descriptor_lifetimes;
use crate::descriptors::descriptor_lifetimes::DescriptorFlowSource;
use prepared_worker::prepared_worker_summary;
use std::sync::Arc;

mod origin_set;
mod prepared_worker;
mod state;
mod states;
pub(crate) use states::PermissionStates;
pub use states::ReferenceHistory;
mod storage_resolution;
mod substitution;
mod summaries;
mod transfer;
mod write_frames;

pub(crate) use origin_set::OriginSet;
#[cfg(test)]
use state::Slots;
pub(in crate::descriptors::dataflow) use state::StorageCoordinate;
use state::{
    AliasIndex, MutableStates, TransferDestination, is_empty_case_slot, merge_state,
    sort_and_merge_assigned,
};
pub(crate) use state::{
    EffectObservations, InvocationStates, ResultObservations, State, States, StorageFrame,
    StorageResolution, UnobservedWrite,
};
use substitution::CallInputs;
pub(crate) use summaries::Summary;
use summaries::{direct_target_summary, selected_target_summary};
pub(crate) use write_frames::{
    ForwardedWriteSite, RawDirectWriteFrameDependency, RawWriteFrameMapping, RawWriteFrameTarget,
    StaticCallbackWriteSite,
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Origin {
    Provider(DescriptorProviderOrigin<Origin>),
    Backing(DescriptorCallOrigin),
    Incoming(DescriptorLocation),
    IncomingContents(DescriptorContentsQuery, Projection),
    ProducedContents(ProducedContents<Origin>),
    OwnerBacking(OwnerBacking<Origin>),
    Storage(DescriptorLocation),
    /// A borrowed header captures an address account, not a fresh lookup
    /// through a descriptor that may subsequently be replaced.
    CapturedStorage(StorageResolution),
}
pub(crate) type Value = Option<OriginSet>;

/// One completed preparation owns every observation of a machine. Keeping
/// these views together prevents a before-call history from being mistaken
/// for its cleanup-action or normal-exit history.
#[derive(Clone)]
pub(crate) struct PreparedStates {
    pub(crate) before: Arc<States>,
    /// Pre-operation snapshots for case-pruned (provably unreachable) blocks,
    /// kept separate from `before` so frames, summaries, effects, and
    /// reachability stay strictly over reachable executions while per-position
    /// loan and storage checks on exhaustive arms still see live outer borrows.
    pub(crate) pruned_before: Arc<MutableStates>,
    pub(crate) arrivals: MutableStates,
    pub(crate) invocations: InvocationStates,
    pub(crate) normal_exits: MutableStates,
    /// Sorted, unique requests shared with the published module summary.
    pub(crate) callees: Arc<[MachineId]>,
    #[cfg(test)]
    visits: usize,
}

impl PreparedStates {
    pub(crate) fn state_at(&self, position: &DescriptorPosition) -> Option<&State> {
        self.before
            .get(position)
            .or_else(|| self.pruned_before.get(position))
    }
}

pub(crate) enum PreparedStateCache {
    Preparing,
    Ready(Arc<PreparedStates>),
    Failed(DescriptorGraphError),
}

impl PreparedStateCache {
    pub(crate) fn ready(&self) -> Option<&PreparedStates> {
        match self {
            Self::Ready(states) => Some(states.as_ref()),
            Self::Preparing | Self::Failed(_) => None,
        }
    }

    pub(crate) fn ready_arc(&self) -> Option<&Arc<PreparedStates>> {
        match self {
            Self::Ready(states) => Some(states),
            Self::Preparing | Self::Failed(_) => None,
        }
    }
}

// Plain data occupies its resident home. References, views and access
// records carry a location or permission for other storage.
pub(in crate::descriptors) fn carries_backing(shape: &StructuralTypeShape) -> bool {
    shape.is_borrowed_descriptor() || shape.is_access_record()
}

/// The type index an analysis reads. An analysis over a `ModuleAnalyses` bundle
/// borrows the bundle's index; any other analysis builds its own.
pub(crate) enum DataflowTypeIndex<'a> {
    Built(descriptor_lifetimes::locations::StructuralTypeIndex<'a>),
    Borrowed(&'a descriptor_lifetimes::locations::StructuralTypeIndex<'a>),
}

impl<'a> std::ops::Deref for DataflowTypeIndex<'a> {
    type Target = descriptor_lifetimes::locations::StructuralTypeIndex<'a>;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Built(index) => index,
            Self::Borrowed(index) => index,
        }
    }
}

/// A contiguous run of one-based machine identities can be probed directly.
/// Sparse runs use the same sorted lookup for dataflow rows and mutable tables.
fn machine_position<Row>(
    rows: &[Row],
    identity: MachineId,
    key: impl Fn(&Row) -> MachineId,
) -> Result<usize, usize> {
    if let Ok(position) = usize::try_from(identity.get() - 1)
        && rows.get(position).is_some_and(|row| key(row) == identity)
    {
        return Ok(position);
    }
    rows.binary_search_by_key(&identity, key)
}

fn unique_machine_row<Row>(
    rows: &[Row],
    identity: MachineId,
    key: impl Fn(&Row) -> MachineId,
) -> Option<&Row> {
    let position = machine_position(rows, identity, &key).ok()?;
    // Either lookup may hit the middle of a run of equal identities.
    if (position > 0 && key(&rows[position - 1]) == identity)
        || rows
            .get(position + 1)
            .is_some_and(|row| key(row) == identity)
    {
        return None;
    }
    Some(&rows[position])
}

/// Borrow ordered input directly. Reordered input needs just one reference
/// per row and keeps duplicates visible for uniqueness checks.
pub(crate) enum SliceRowsById<'a> {
    Ordered(&'a [DescriptorMachine]),
    Indexed(std::sync::Arc<[&'a DescriptorMachine]>),
}

impl<'a> SliceRowsById<'a> {
    pub(crate) fn new(rows: &'a [DescriptorMachine]) -> Self {
        if rows.is_sorted_by_key(|row| row.id) {
            return Self::Ordered(rows);
        }
        let mut ordered: Vec<_> = rows.iter().collect();
        ordered.sort_unstable_by_key(|row| row.id);
        Self::Indexed(std::sync::Arc::from(ordered))
    }

    fn unique(&self, identity: MachineId) -> Option<&'a DescriptorMachine> {
        match self {
            Self::Ordered(rows) => unique_machine_row(rows, identity, |row| row.id),
            Self::Indexed(rows) => unique_machine_row(rows, identity, |row| row.id).copied(),
        }
    }
}

enum DataflowSliceRows<'a> {
    Owned(SliceRowsById<'a>),
    Borrowed(&'a SliceRowsById<'a>),
}

impl<'a> DataflowSliceRows<'a> {
    fn unique(&self, identity: MachineId) -> Option<&'a DescriptorMachine> {
        match self {
            Self::Owned(rows) => rows.unique(identity),
            Self::Borrowed(rows) => rows.unique(identity),
        }
    }
}

/// Flat table keyed by `MachineId`, keeping sorted order without tree nodes.
pub(crate) struct MachineTable<T> {
    rows: Vec<(MachineId, T)>,
}

#[test]
fn cleared_snapshot_tables_reuse_bounded_capacity() {
    let mut table = MachineTable::<u32>::new();
    table.rows.reserve(32);
    let capacity = table.rows.capacity();
    table.rows.push((MachineId::new(1).unwrap(), 1));
    table.clear();
    assert!(table.is_empty());
    assert_eq!(table.rows.capacity(), capacity);
    table.rows.reserve(8192);
    table.clear();
    assert!(table.rows.capacity() <= 4096);
}

impl<T> MachineTable<T> {
    pub(crate) fn new() -> Self {
        Self { rows: Vec::new() }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub(crate) fn clear(&mut self) {
        // Drop snapshot payloads immediately and reuse the table across
        // machines. Bound the allocation retained after an outlier.
        self.rows.clear();
        if self.rows.capacity() > 4096 {
            self.rows.shrink_to(4096);
        }
    }

    fn position(&self, identity: MachineId) -> Result<usize, usize> {
        machine_position(&self.rows, identity, |(key, _)| *key)
    }

    pub(crate) fn contains_key(&self, id: &MachineId) -> bool {
        self.position(*id).is_ok()
    }

    pub(crate) fn get(&self, id: &MachineId) -> Option<&T> {
        self.position(*id).ok().map(|index| &self.rows[index].1)
    }

    pub(crate) fn get_mut(&mut self, id: &MachineId) -> Option<&mut T> {
        self.position(*id).ok().map(|index| &mut self.rows[index].1)
    }

    pub(crate) fn insert(&mut self, id: MachineId, value: T) -> Option<T> {
        if !self.rows.last().is_some_and(|(last, _)| *last >= id) {
            self.rows.push((id, value));
            return None;
        }
        match self.position(id) {
            Ok(index) => Some(std::mem::replace(&mut self.rows[index].1, value)),
            Err(index) => {
                self.rows.insert(index, (id, value));
                None
            }
        }
    }

    pub(crate) fn remove(&mut self, id: &MachineId) -> Option<T> {
        let index = self.position(*id).ok()?;
        Some(self.rows.remove(index).1)
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (&MachineId, &T)> {
        self.rows.iter().map(|(id, value)| (id, value))
    }
}

impl<T> std::ops::Index<&MachineId> for MachineTable<T> {
    type Output = T;

    fn index(&self, id: &MachineId) -> &Self::Output {
        self.get(id).expect("no entry found for MachineId")
    }
}

/// The machines whose summaries differ from the module's shared ones because
/// their own row, or the row of something they call, was replaced.
#[derive(Clone, Copy)]
pub(crate) struct ReplacedRows<'a> {
    pub(crate) slots: &'a crate::module_analyses::MachineSlots,
    pub(crate) affected: &'a [bool], // By machine slot; a machine without a slot counts as affected.
    /// Original summaries usable only for unaffected machines.
    pub(crate) original: &'a super::module_summaries::ModuleSummaries<'a>,
}

pub(crate) struct DescriptorDataflow<'a> {
    pub(crate) types: &'a [StructuralTypeDeclaration],
    pub(crate) type_index: DataflowTypeIndex<'a>,
    pub(crate) slot_kind: DescriptorSlotKind, // Selects which descriptor family (views, references, borrowed storage, access origins) populates slots.
    pub(crate) follows_current_returns: bool, // When true, direct calls whose callee has no normal exit stop local propagation.
    /// Exact Boolean inputs for a call whose possible returned loans depend on them.
    call_inputs: Option<&'a CallInputs<'a>>,
    /// When set, `shared` belongs exclusively to this write-frame inference.
    pub(crate) replaced_rows: Option<ReplacedRows<'a>>,
    pub(crate) machines: crate::module_analyses::DescriptorRowView<'a>,
    /// Present when `machines` is a caller's slice.
    slice_rows: Option<DataflowSliceRows<'a>>,
    /// Summaries are shared, not copied: a summary hit, an adoption from
    /// `ModuleSummaries` and a publication each clone only the `Arc`. Adding
    /// a storage frame later copies the summary first if anything else
    /// still holds it (`Arc::make_mut`).
    pub(crate) summaries: MachineTable<Option<Arc<Summary>>>,
    /// Completed summaries (with write frames attached) from earlier
    /// bottom-up DAG nodes in `derive_write_frames`, indexed by `MachineId::get()`.
    pub(crate) precomputed: Option<&'a [std::sync::OnceLock<Option<Arc<Summary>>>]>,
    /// Shared validated graph postorders across parallel `derive_write_frames`
    /// workers, indexed by `MachineId::get()`.
    pub(crate) precomputed_graphs:
        Option<&'a [std::sync::OnceLock<Option<Arc<super::case_flow::ValidatedGraph>>>]>,
    /// Shared transitive empty-interface body status across parallel
    /// `derive_write_frames` workers, indexed by `MachineId::get()`
    /// (`0 = unknown, 1 = clean, 2 = invalidates/fails`).
    pub(crate) precomputed_empty_interface: Option<&'a [std::sync::atomic::AtomicU8]>,
    /// Shared transitive typed-storage status across parallel
    /// `derive_write_frames` workers, indexed by `MachineId::get()`
    /// (`0 = unknown, 1 = typed_ok, 2 = not_typed`).
    pub(crate) precomputed_typed_storage: Option<&'a [std::sync::atomic::AtomicU8]>,
    pub(crate) snapshots: MachineTable<PreparedStateCache>, // Caches `Preparing` / `Ready` / `Failed` per machine to break recursive cycles cleanly.
    reference_history: Option<&'a ReferenceHistory<'a>>,
    permission_states: Option<&'a PermissionStates<'a>>,
    /// A local analysis can inspect a single machine deep in the module.
    /// Allocate one row per visited graph, including failed validations.
    validated_graphs: std::sync::Mutex<MachineTable<Option<Arc<super::case_flow::ValidatedGraph>>>>,
    /// Completed summaries this module's other analyses may already hold.
    pub(crate) shared: Option<&'a super::module_summaries::ModuleSummaries<'a>>,
    /// Cached zero-write and shared-hit write frames keyed by `MachineId`,
    /// avoiding building full `Summary` records for pure or cached bodies.
    pub(crate) local_write_frames: MachineTable<(Arc<Option<Vec<StorageWriteTarget>>>, bool)>,
    /// While sharing, flat frame stack holding the summaries each in-progress
    /// state analysis has asked for so far (zero per-frame heap allocations).
    requested_frame_starts: Vec<usize>,
    requested_machines: Vec<MachineId>,
}

#[derive(Clone, Copy)]
pub(crate) enum HistoryStates<'state> {
    Map(&'state States),
    Ranked {
        unique_states: &'state [State],
        state_id_by_rank: &'state [u32],
        ranks: &'state states::RankTable<'state>,
    },
}

impl<'state> HistoryStates<'state> {
    #[inline]
    pub(crate) fn get(&self, position: &DescriptorPosition) -> Option<&'state State> {
        match self {
            Self::Map(map) => map.get(position),
            Self::Ranked {
                unique_states,
                state_id_by_rank,
                ranks,
            } => ranks.get(position).and_then(|rank| {
                let id = *state_id_by_rank.get(rank)?;
                (id != u32::MAX).then(|| &unique_states[id as usize])
            }),
        }
    }
}

/// A state analysis this many nested calls deep is refused rather than
/// overflowing the stack.
const DATAFLOW_CALL_DEPTH_LIMIT: usize = 128;
#[derive(Default)]
pub(crate) struct DescriptorReadDepth<'state> {
    depth: std::cell::Cell<usize>, // Incremented by `enter()`; refuses reads at `DATAFLOW_CALL_DEPTH_LIMIT`.
    pub(super) captured: std::cell::Cell<Option<(MachineId, DescriptorPosition)>>, // Active frozen snapshot cut for reading captured return rosters.
    pub(super) history: Option<(&'state DescriptorMachine, HistoryStates<'state>)>, // In-progress or completed per-position states for the machine being read.
    pub(super) history_fallback: Option<&'state MutableStates>, // Pruned-arm states consulted only when `history` has no entry for a position.
    pub(super) live: Option<(&'state DescriptorMachine, &'state State)>, // Current live state to restore when crossing a reference out of a captured cut.
}

pub(crate) struct DescriptorReadGuard<'depth> {
    depth: &'depth std::cell::Cell<usize>,
    captured: &'depth std::cell::Cell<Option<(MachineId, DescriptorPosition)>>,
    previous: Option<(MachineId, DescriptorPosition)>,
    entered: bool,
}

impl<'state> DescriptorReadDepth<'state> {
    pub(crate) fn at(
        machine: &'state DescriptorMachine,
        live: &'state State,
        history: Option<&'state States>,
    ) -> Self {
        Self::at_history(machine, live, history.map(HistoryStates::Map))
    }

    pub(crate) fn at_history(
        machine: &'state DescriptorMachine,
        live: &'state State,
        history: Option<HistoryStates<'state>>,
    ) -> Self {
        Self {
            history: history.map(|history| (machine, history)),
            live: Some((machine, live)),
            ..Default::default()
        }
    }

    pub(crate) fn at_with_fallback(
        machine: &'state DescriptorMachine,
        live: &'state State,
        history: &'state States,
        fallback: &'state MutableStates,
    ) -> Self {
        Self::at_history_with_fallback(machine, live, HistoryStates::Map(history), fallback)
    }

    pub(crate) fn at_history_with_fallback(
        machine: &'state DescriptorMachine,
        live: &'state State,
        history: HistoryStates<'state>,
        fallback: &'state MutableStates,
    ) -> Self {
        Self {
            history: Some((machine, history)),
            history_fallback: Some(fallback),
            live: Some((machine, live)),
            ..Default::default()
        }
    }

    pub(crate) fn enter(&self) -> Option<DescriptorReadGuard<'_>> {
        let depth = self.depth.get();
        if depth >= DATAFLOW_CALL_DEPTH_LIMIT {
            return None;
        }
        self.depth.set(depth + 1);
        Some(DescriptorReadGuard {
            depth: &self.depth,
            captured: &self.captured,
            previous: self.captured.get(),
            entered: true,
        })
    }

    pub(crate) fn capture(
        &self,
        cut: Option<(MachineId, DescriptorPosition)>,
    ) -> DescriptorReadGuard<'_> {
        let guard = DescriptorReadGuard {
            depth: &self.depth,
            captured: &self.captured,
            previous: self.captured.get(),
            entered: false,
        };
        self.captured.set(cut);
        guard
    }
}

impl Drop for DescriptorReadGuard<'_> {
    fn drop(&mut self) {
        self.captured.set(self.previous);
        if self.entered {
            self.depth.set(self.depth.get() - 1);
        }
    }
}

impl<'a> DescriptorDataflow<'a> {
    pub(crate) fn new(
        types: &'a [StructuralTypeDeclaration],
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
    ) -> Self {
        Self::with_slot_kind(types, machines, DescriptorSlotKind::Views)
    }
    pub(crate) fn with_slot_kind(
        types: &'a [StructuralTypeDeclaration],
        machines: impl Into<crate::module_analyses::DescriptorRowView<'a>>,
        slot_kind: DescriptorSlotKind,
    ) -> Self {
        Self::over(
            types,
            DataflowTypeIndex::Built(descriptor_lifetimes::locations::StructuralTypeIndex::new(
                types,
            )),
            machines.into(),
            slot_kind,
        )
    }

    /// An analysis that reads a type index built elsewhere over `types`, such
    /// as a `ModuleAnalyses` bundle's.
    pub(crate) fn with_type_index(
        types: &'a [StructuralTypeDeclaration],
        type_index: &'a descriptor_lifetimes::locations::StructuralTypeIndex<'a>,
        machines: crate::module_analyses::DescriptorRowView<'a>,
        slot_kind: DescriptorSlotKind,
    ) -> Self {
        Self::over(
            types,
            DataflowTypeIndex::Borrowed(type_index),
            machines,
            slot_kind,
        )
    }

    pub(crate) fn with_type_index_and_rows(
        types: &'a [StructuralTypeDeclaration],
        type_index: &'a descriptor_lifetimes::locations::StructuralTypeIndex<'a>,
        machines: crate::module_analyses::DescriptorRowView<'a>,
        slice_rows: &'a SliceRowsById<'a>,
        slot_kind: DescriptorSlotKind,
    ) -> Self {
        Self {
            types,
            type_index: DataflowTypeIndex::Borrowed(type_index),
            slot_kind,
            follows_current_returns: false,
            call_inputs: None,
            replaced_rows: None,
            slice_rows: Some(DataflowSliceRows::Borrowed(slice_rows)),
            machines,
            summaries: MachineTable::new(),
            precomputed: None,
            precomputed_graphs: None,
            precomputed_empty_interface: None,
            precomputed_typed_storage: None,
            snapshots: MachineTable::new(),
            reference_history: None,
            permission_states: None,
            validated_graphs: std::sync::Mutex::new(MachineTable::new()),
            shared: None,
            local_write_frames: MachineTable::new(),
            requested_frame_starts: Vec::new(),
            requested_machines: Vec::new(),
        }
    }

    fn over(
        types: &'a [StructuralTypeDeclaration],
        type_index: DataflowTypeIndex<'a>,
        machines: crate::module_analyses::DescriptorRowView<'a>,
        slot_kind: DescriptorSlotKind,
    ) -> Self {
        Self {
            types,
            type_index,
            slot_kind,
            follows_current_returns: false,
            call_inputs: None,
            replaced_rows: None,
            slice_rows: machines
                .as_slice()
                .map(|rows| DataflowSliceRows::Owned(SliceRowsById::new(rows))),
            machines,
            summaries: MachineTable::new(),
            precomputed: None,
            precomputed_graphs: None,
            precomputed_empty_interface: None,
            precomputed_typed_storage: None,
            snapshots: MachineTable::new(),
            reference_history: None,
            permission_states: None,
            validated_graphs: std::sync::Mutex::new(MachineTable::new()),
            shared: None,
            local_write_frames: MachineTable::new(),
            requested_frame_starts: Vec::new(),
            requested_machines: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn cached_write_frame(
        &self,
        identity: MachineId,
    ) -> Option<&Arc<Option<Vec<StorageWriteTarget>>>> {
        self.local_write_frames
            .get(&identity)
            .map(|(frame, _)| frame)
            .or_else(|| {
                self.summaries
                    .get(&identity)
                    .and_then(Option::as_ref)
                    .and_then(|summary| summary.storage_frame.writes.as_ref())
            })
    }

    /// The row for this machine, or `None` when no row or more than one row
    /// has its identity.
    pub(crate) fn machine(&self, identity: MachineId) -> Option<&'a DescriptorMachine> {
        match &self.slice_rows {
            Some(rows) => rows.unique(identity),
            None => self.machines.unique(identity),
        }
    }

    /// Whether `identity` is a unique member of this analysis's rows, without
    /// forcing lazy re-adaptation of an evicted `DescriptorMachine` row.
    pub(crate) fn has_machine(&self, identity: MachineId) -> bool {
        match &self.slice_rows {
            Some(rows) => rows.unique(identity).is_some(),
            None => self.machines.contains_member(identity),
        }
    }

    pub(crate) fn validate_graph_cached(
        &self,
        machine: &DescriptorMachine,
    ) -> Option<Arc<super::case_flow::ValidatedGraph>> {
        if let Some(shared) = self.shared {
            return shared.validated_graph_or_init(machine.id, || {
                super::case_flow::validate_graph(self, machine)
            });
        }
        if let Some(slot) = self
            .precomputed_graphs
            .and_then(|table| table.get(machine.id.get() as usize))
        {
            return slot
                .get_or_init(|| super::case_flow::validate_graph(self, machine).map(Arc::new))
                .clone();
        }
        if let Some(existing) = self
            .validated_graphs
            .lock()
            .expect("validated graphs")
            .get(&machine.id)
        {
            return existing.clone();
        }
        let validated = super::case_flow::validate_graph(self, machine).map(Arc::new);
        self.validated_graphs
            .lock()
            .expect("validated graphs")
            .insert(machine.id, validated.clone());
        validated
    }
    pub(crate) fn parameter(
        &self,
        machine: &'a DescriptorMachine,
        root: PlaceId,
    ) -> Option<(usize, StructuralAccess, StructuralTypeId)> {
        let row = machine.unique_place(root)?;
        match row.definition {
            DescriptorDefinition::Parameter {
                position,
                access,
                structural_type,
            } => Some((position, access, structural_type)),
            _ => None,
        }
    }
    #[inline]
    pub(crate) fn storage_projection_valid(
        &self,
        machine: &DescriptorMachine,
        location: &DescriptorLocation,
    ) -> bool {
        machine.has_location_path_indexed(&self.type_index, location)
    }

    pub(crate) fn storage_projection(
        &self,
        machine: &DescriptorMachine,
        location: &DescriptorLocation,
    ) -> Option<DescriptorCallOrigin> {
        let path = machine.location_path_indexed(&self.type_index, location, None)?;
        Some(DescriptorCallOrigin::Argument {
            source: location.root,
            projection: Projection::new(&path),
        })
    }
}

pub(crate) fn purge_thread_local_scratch() {
    states::purge_thread_local_scratch();
}

#[cfg(test)]
mod snapshot_tests;
