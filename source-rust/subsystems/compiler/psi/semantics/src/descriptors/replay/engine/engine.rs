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
mod storage_resolution;
mod substitution;
mod summaries;
mod transfer;
mod write_frames;

pub(crate) use origin_set::OriginSet;
#[cfg(test)]
use state::Slots;
use state::{
    AliasIndex, TransferDestination, is_empty_case_slot, merge_state, shared_none_value,
    sort_and_merge_assigned,
};
pub(crate) use state::{
    EffectObservations, InvocationStates, ResultObservations, State, States, StorageFrame,
    StorageResolution, UnobservedWrite,
};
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
pub(crate) struct PreparedStates {
    pub(crate) before: Arc<States>,
    /// Pre-operation snapshots for case-pruned (provably unreachable) blocks,
    /// kept separate from `before` so frames, summaries, effects, and
    /// reachability stay strictly over reachable executions while per-position
    /// loan and storage checks on exhaustive arms still see live outer borrows.
    pub(crate) pruned_before: Arc<States>,
    pub(crate) arrivals: States,
    pub(crate) invocations: InvocationStates,
    pub(crate) normal_exits: States,
    /// The summaries this replay asked for, sorted and unique. Recorded
    /// only while module summaries are shared (`ModuleSummaries`).
    pub(crate) callees: Vec<MachineId>,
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
    Ready(PreparedStates),
    Failed(DescriptorGraphError),
}

impl PreparedStateCache {
    pub(crate) fn ready(&self) -> Option<&PreparedStates> {
        match self {
            Self::Ready(states) => Some(states),
            Self::Preparing | Self::Failed(_) => None,
        }
    }
}

// Plain data occupies its resident home. References, views and access
// records carry a location or permission for other storage.
fn carries_backing(shape: &StructuralTypeShape) -> bool {
    shape.is_borrowed_descriptor()
        || matches!(
            shape,
            StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::AccessView(_)
                    | terminal_psi::StructuralRecordStorage::Accessor(_),
                ..
            }
        )
}

/// The type index a replay reads. A replay over a `ModuleAnalyses` bundle
/// borrows the bundle's index; any other replay builds its own.
pub(crate) enum ReplayTypeIndex<'a> {
    Built(descriptor_lifetimes::locations::StructuralTypeIndex<'a>),
    Borrowed(&'a descriptor_lifetimes::locations::StructuralTypeIndex<'a>),
}

impl<'a> std::ops::Deref for ReplayTypeIndex<'a> {
    type Target = descriptor_lifetimes::locations::StructuralTypeIndex<'a>;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Built(index) => index,
            Self::Borrowed(index) => index,
        }
    }
}

/// Rows a caller passed as a slice, sorted by machine identity so
/// `Replay::machine` binary-searches instead of scanning every row. Rows a
/// bundle shares already resolve through its sorted machine lookup and get
/// no copy here.
pub(crate) struct SliceRowsById<'a> {
    /// Sorted by identity. A repeated identity keeps every row, so a lookup
    /// sees the repeat and refuses it as the linear scan did.
    rows: Box<[(MachineId, &'a DescriptorMachine)]>,
}

impl<'a> SliceRowsById<'a> {
    pub(crate) fn new(rows: &'a [DescriptorMachine]) -> Self {
        let mut rows: Box<[_]> = rows.iter().map(|row| (row.id, row)).collect();
        if rows.len() > 1 && !rows.is_sorted_by_key(|(identity, _)| *identity) {
            rows.sort_unstable_by_key(|(identity, _)| *identity);
        }
        Self { rows }
    }

    /// The row with this identity when exactly one row has it.
    fn unique(&self, identity: MachineId) -> Option<&'a DescriptorMachine> {
        if let Some(index) = usize::try_from(identity.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && let Some((found, row)) = self.rows.get(index)
            && *found == identity
        {
            let prev_differs = index == 0 || self.rows[index - 1].0 != identity;
            let next_differs = index + 1 == self.rows.len() || self.rows[index + 1].0 != identity;
            return (prev_differs && next_differs).then_some(*row);
        }
        let start = self.rows.partition_point(|(row, _)| *row < identity);
        match self.rows.get(start..)? {
            [(first, row), rest @ ..]
                if *first == identity && rest.first().is_none_or(|(next, _)| *next != identity) =>
            {
                Some(*row)
            }
            _ => None,
        }
    }
}

enum ReplaySliceRows<'a> {
    Owned(SliceRowsById<'a>),
    Borrowed(&'a SliceRowsById<'a>),
}

impl<'a> ReplaySliceRows<'a> {
    fn unique(&self, identity: MachineId) -> Option<&'a DescriptorMachine> {
        match self {
            Self::Owned(rows) => rows.unique(identity),
            Self::Borrowed(rows) => rows.unique(identity),
        }
    }
}

/// Known scalar arguments belong only to this invocation. Nested calls share
/// the same work allowance so a chain of helpers making two calls each
/// cannot expand exponentially. Exhausting it retains all possible lenders.
struct CallInputs<'a> {
    machine: MachineId,
    values: Vec<(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ScalarTerm,
    )>,
    remaining: &'a std::sync::atomic::AtomicUsize,
}

/// Flat table keyed by `MachineId`, keeping sorted order without tree nodes.
pub(crate) struct MachineTable<T> {
    rows: Vec<(MachineId, T)>,
}

impl<T> MachineTable<T> {
    pub(crate) fn new() -> Self {
        Self { rows: Vec::new() }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub(crate) fn clear(&mut self) {
        self.rows.clear();
    }

    pub(crate) fn contains_key(&self, id: &MachineId) -> bool {
        self.rows.binary_search_by_key(id, |(key, _)| *key).is_ok()
    }

    pub(crate) fn get(&self, id: &MachineId) -> Option<&T> {
        self.rows
            .binary_search_by_key(id, |(key, _)| *key)
            .ok()
            .map(|index| &self.rows[index].1)
    }

    pub(crate) fn get_mut(&mut self, id: &MachineId) -> Option<&mut T> {
        self.rows
            .binary_search_by_key(id, |(key, _)| *key)
            .ok()
            .map(|index| &mut self.rows[index].1)
    }

    pub(crate) fn insert(&mut self, id: MachineId, value: T) -> Option<T> {
        if self.rows.last().is_none_or(|(last, _)| *last < id) {
            self.rows.push((id, value));
            return None;
        }
        match self.rows.binary_search_by_key(&id, |(key, _)| *key) {
            Ok(index) => Some(std::mem::replace(&mut self.rows[index].1, value)),
            Err(index) => {
                self.rows.insert(index, (id, value));
                None
            }
        }
    }

    #[cfg(test)]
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

pub(crate) struct Replay<'a> {
    pub(crate) types: &'a [StructuralTypeDeclaration],
    pub(crate) type_index: ReplayTypeIndex<'a>,
    pub(crate) slot_kind: DescriptorSlotKind,
    pub(crate) follows_current_returns: bool,
    /// Exact Boolean inputs for a call whose possible returned loans depend on them.
    call_inputs: Option<CallInputs<'a>>,
    pub(crate) machines: crate::module_analyses::DescriptorRowView<'a>,
    /// Present when `machines` is a caller's slice.
    slice_rows: Option<ReplaySliceRows<'a>>,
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
        Option<&'a [std::sync::OnceLock<Option<Arc<[DescriptorPosition]>>>]>,
    pub(crate) snapshots: MachineTable<PreparedStateCache>,
    /// Local validated graph postorder cache when neither `shared` nor
    /// `precomputed_graphs` is attached, indexed by `MachineId::get()`.
    validated_graphs: std::sync::Mutex<Vec<Option<Option<Arc<[DescriptorPosition]>>>>>,
    /// Completed summaries this module's other analyses may already hold.
    pub(crate) shared: Option<&'a super::module_summaries::ModuleSummaries<'a>>,
    /// While sharing, one frame per state replay in progress, holding the
    /// summaries it has asked for so far.
    requested: Vec<Vec<MachineId>>,
}

#[derive(Clone, Copy)]
pub(crate) enum HistoryStates<'state> {
    Map(&'state States),
    Ranked {
        states: &'state [Option<State>],
        ranks:
            &'state std::collections::HashMap<DescriptorPosition, usize, arena::BuildIndexHasher>,
    },
}

impl<'state> HistoryStates<'state> {
    #[inline]
    pub(crate) fn get(&self, position: &DescriptorPosition) -> Option<&'state State> {
        match self {
            Self::Map(map) => map.get(position),
            Self::Ranked { states, ranks } => ranks
                .get(position)
                .and_then(|&rank| states.get(rank)?.as_ref()),
        }
    }
}

/// A state replay this many nested calls deep is refused rather than
/// overflowing the stack.
const STATE_REPLAY_DEPTH_BOUND: usize = 128;
#[derive(Default)]
pub(crate) struct DescriptorReadDepth<'state> {
    depth: std::cell::Cell<usize>,
    pub(super) captured: std::cell::Cell<Option<(MachineId, DescriptorPosition)>>,
    pub(super) history: Option<(&'state DescriptorMachine, HistoryStates<'state>)>,
    pub(super) history_fallback: Option<&'state States>,
    pub(super) live: Option<(&'state DescriptorMachine, &'state State)>,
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
        fallback: &'state States,
    ) -> Self {
        Self::at_history_with_fallback(machine, live, HistoryStates::Map(history), fallback)
    }

    pub(crate) fn at_history_with_fallback(
        machine: &'state DescriptorMachine,
        live: &'state State,
        history: HistoryStates<'state>,
        fallback: &'state States,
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
        if depth >= STATE_REPLAY_DEPTH_BOUND {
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

impl<'a> Replay<'a> {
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
            ReplayTypeIndex::Built(descriptor_lifetimes::locations::StructuralTypeIndex::new(
                types,
            )),
            machines.into(),
            slot_kind,
        )
    }

    /// A replay that reads a type index built elsewhere over `types`, such
    /// as a `ModuleAnalyses` bundle's.
    pub(crate) fn with_type_index(
        types: &'a [StructuralTypeDeclaration],
        type_index: &'a descriptor_lifetimes::locations::StructuralTypeIndex<'a>,
        machines: crate::module_analyses::DescriptorRowView<'a>,
        slot_kind: DescriptorSlotKind,
    ) -> Self {
        Self::over(
            types,
            ReplayTypeIndex::Borrowed(type_index),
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
            type_index: ReplayTypeIndex::Borrowed(type_index),
            slot_kind,
            follows_current_returns: false,
            call_inputs: None,
            slice_rows: Some(ReplaySliceRows::Borrowed(slice_rows)),
            machines,
            summaries: MachineTable::new(),
            precomputed: None,
            precomputed_graphs: None,
            snapshots: MachineTable::new(),
            validated_graphs: std::sync::Mutex::new(Vec::new()),
            shared: None,
            requested: Vec::new(),
        }
    }

    fn over(
        types: &'a [StructuralTypeDeclaration],
        type_index: ReplayTypeIndex<'a>,
        machines: crate::module_analyses::DescriptorRowView<'a>,
        slot_kind: DescriptorSlotKind,
    ) -> Self {
        Self {
            types,
            type_index,
            slot_kind,
            follows_current_returns: false,
            call_inputs: None,
            slice_rows: machines
                .as_slice()
                .map(|rows| ReplaySliceRows::Owned(SliceRowsById::new(rows))),
            machines,
            summaries: MachineTable::new(),
            precomputed: None,
            precomputed_graphs: None,
            snapshots: MachineTable::new(),
            validated_graphs: std::sync::Mutex::new(Vec::new()),
            shared: None,
            requested: Vec::new(),
        }
    }

    /// The row for this machine, or `None` when no row or more than one row
    /// has its identity.
    pub(crate) fn machine(&self, identity: MachineId) -> Option<&'a DescriptorMachine> {
        match &self.slice_rows {
            Some(rows) => rows.unique(identity),
            None => self.machines.unique(identity),
        }
    }

    pub(crate) fn validate_graph_cached(
        &self,
        machine: &DescriptorMachine,
    ) -> Option<Arc<[DescriptorPosition]>> {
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
                .get_or_init(|| super::case_flow::validate_graph(self, machine).map(Arc::from))
                .clone();
        }
        let slot = usize::try_from(machine.id.get())
            .ok()
            .filter(|&idx| idx < 1_048_576);
        if let Some(idx) = slot
            && let Some(Some(cached)) = self
                .validated_graphs
                .lock()
                .expect("validated graphs")
                .get(idx)
        {
            return cached.clone();
        }
        let order = super::case_flow::validate_graph(self, machine).map(Arc::from);
        if let Some(idx) = slot {
            let mut cache = self.validated_graphs.lock().expect("validated graphs");
            if idx >= cache.len() {
                cache.resize(idx + 1, None);
            }
            cache[idx] = Some(order.clone());
        }
        order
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

#[cfg(test)]
mod snapshot_tests;
