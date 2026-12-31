// Lazily shared per-module analysis bundle (`ModuleAnalyses`) built once over
// an immutable `&'m TerminalModule` and reused across every check that queries
// that module.
//
// Each descriptor closure used to rebuild its own inputs: re-sorting the
// machine list, rebuilding the zeroed-case table, and re-adapting every
// reached body even when an earlier closure had already adapted it. We build
// `MachineSlots`, the sorted machine roster, and `StructuralTypeIndex` once,
// and adapt each machine's `DescriptorMachine` row at most once per
// `DescriptorSlotKind` inside a `OnceLock`-backed `DescriptorRowFamily`.
// Borrowed-storage analyses built over that family also share one
// `ModuleSummaries` table under `DescriptorDataflow::adopted_summary`. When a
// caller edits a few machine bodies in place, `into_reusable` / `from_reusable`
// detaches the lifetime-free caches, invalidates only the edited slots, and
// bumps the family identity so stale summaries are never adopted.
//
// Scope boundary: `ModuleAnalyses` shares only derived facts, never a checker
// verdict, under three rules:
// - A closure reaching a dynamic call resolves selectors against its own
//   initial rows, so `descriptor_closure` returns `DescriptorRows::Owned` and
//   never stores those rows in the shared family.
// - A failing row retains its own error in its `OnceLock` cell; closures that
//   reach it are refused while unrelated closures still share the other rows.
// - Shared families hold only default-input rows (no selected boundary calls,
//   no generic-call bindings); non-default queries adapt on demand.
//
// Provenance: unit tests and the pre-bundle oracle live in `tests.rs` and
// `tests/affine.rs`.

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use semantic_vocabulary::{MachineId, StructuralTypeId};
#[cfg(test)]
use semantic_vocabulary::{PlaceId, StructuralCaseId};
use terminal_psi::{
    StructuralTypeDeclaration, StructuralTypeShape, TerminalMachine, TerminalModule,
};

use crate::callable_values::{
    BoundCallableValues, CallableBoundaryImplementation, CallableValuePreparationError,
    CallableValueProgram, CallableValueRows, CallableValueView, ReachedBoundaryCalls,
};
use crate::descriptors::descriptor_lifetimes::StructuralTypeIndex;
#[cfg(test)]
use crate::descriptors::descriptor_lifetimes::{DescriptorLocation, DescriptorPathSegment};
#[cfg(test)]
use crate::descriptors::descriptor_results::DescriptorCasePredicate;
use crate::descriptors::descriptor_results::{
    DescriptorAnalysis, DescriptorGraphError, DescriptorInvocationTarget, DescriptorMachine,
    DescriptorSlotKind, GenericCallInputs, ModuleSummaries, ProviderWriteEffect, terminal_flow,
};
use crate::synchronous_calls::SynchronousCallGraph;

pub(crate) mod body_cursor;
mod tile;
pub use tile::{MachineSummary, MachineTileScratch, ModuleSummaryTable};
mod boundary_index;
mod domain_index;
pub use boundary_index::BoundaryProviderIndex;
pub use domain_index::StructuralDomainIndex;

#[cfg(test)]
pub(crate) mod tests;

type RowResult = Result<DescriptorMachine, DescriptorGraphError>;
type BoundaryCall = (semantic_vocabulary::BoundaryMachineId, MachineId);

const SLOT_KINDS: usize = 4;

pub(crate) fn machine_has_borrowed_storage(
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
) -> bool {
    machine_has_borrowed_storage_body(
        type_index,
        machine,
        body_cursor::MachineBodyRef::from_blocks(&machine.blocks),
    )
}

pub(crate) fn machine_has_borrowed_storage_body(
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    body: body_cursor::MachineBodyRef<'_>,
) -> bool {
    machine
        .structural_parameters
        .iter()
        .any(|parameter| type_index.has_borrowed_storage(parameter.structural_type))
        || body.any_body_structural_type(|ty| type_index.has_borrowed_storage(ty))
}

#[cfg(test)]
fn body_calls_dynamically(body: &TerminalMachine) -> bool {
    body.callable_invocations().next().is_some()
}

fn kind_index(kind: DescriptorSlotKind) -> usize {
    match kind {
        DescriptorSlotKind::Views => 0,
        DescriptorSlotKind::References => 1,
        DescriptorSlotKind::BorrowedStorage => 2,
        DescriptorSlotKind::AccessOrigins => 3,
    }
}

/// The effects read by a descriptor row. Frame inference and invalidation
/// must follow the same checked providers and activation workers.
pub(crate) fn for_each_callee(row: &DescriptorMachine, mut visit: impl FnMut(MachineId)) {
    use crate::descriptor_lifetimes::ActivationAccess;
    for (position, call) in row.known_invocations() {
        if let Some(ActivationAccess::Step(worker)) = row.activation_access(*position, call.owner) {
            visit(worker);
            continue;
        }
        match &call.target {
            DescriptorInvocationTarget::Machine(callee)
            | DescriptorInvocationTarget::PrepareWorker { worker: callee, .. }
            | DescriptorInvocationTarget::Provider {
                write_effect: ProviderWriteEffect::CheckedProvider(callee),
                ..
            } => visit(*callee),
            DescriptorInvocationTarget::Public {
                effects_machine,
                realizations,
                ..
            } => {
                for &callee in effects_machine.iter().chain(realizations) {
                    visit(callee);
                }
            }
            DescriptorInvocationTarget::Provider {
                write_effect:
                    ProviderWriteEffect::None
                    | ProviderWriteEffect::AccessViewWrite
                    | ProviderWriteEffect::Opaque,
                ..
            } => {}
        }
    }
}

fn push_callees(row: &DescriptorMachine, pending: &mut Vec<MachineId>) {
    for_each_callee(row, |callee| pending.push(callee));
}

/// A checked provider always needs independent write-frame inference. A
/// non-opaque operation needs its original effect for the receipt comparison.
#[derive(Clone, Copy)]
enum ProviderFrameCheck {
    Checked,
    Compare(semantic_vocabulary::OperationId, ProviderWriteEffect),
}

fn provider_frame_checks(row: &DescriptorMachine) -> impl Iterator<Item = ProviderFrameCheck> {
    use crate::descriptors::descriptor_results::DescriptorInvocationOwner;

    row.known_invocations().filter_map(|(_, call)| {
        let DescriptorInvocationTarget::Provider { write_effect, .. } = call.target else {
            return None;
        };
        match write_effect {
            ProviderWriteEffect::CheckedProvider(_) => Some(ProviderFrameCheck::Checked),
            ProviderWriteEffect::Opaque => None,
            ProviderWriteEffect::None | ProviderWriteEffect::AccessViewWrite => {
                let DescriptorInvocationOwner::Operation(operation) = call.owner else {
                    return None;
                };
                Some(ProviderFrameCheck::Compare(operation, write_effect))
            }
        }
    })
}

fn needs_write_frame_override(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    checks: impl Iterator<Item = ProviderFrameCheck>,
) -> bool {
    let mut checked_non_opaque_receipts: Option<bool> = None;
    for check in checks {
        let ProviderFrameCheck::Compare(operation_id, write_effect) = check else {
            return true;
        };
        let body = body_cursor::MachineBodyRef::from_machine_in(analyses.module(), machine);
        let has_receipts = *checked_non_opaque_receipts.get_or_insert_with(|| {
            for block_slot in 0..body.len() {
                for op_index in 0..body.block_op_count(block_slot) {
                    if let Some((_, row)) = body.slab_op_row(block_slot, op_index)
                        && row.op_tag()
                            != Some(terminal_psi::machines::body_slab::OpTag::BoundaryCall)
                    {
                        continue;
                    }
                    let operation = body.op_at(block_slot, op_index);
                    if matches!(
                        &operation.kind,
                        terminal_psi::OperationKind::BoundaryCall {
                            completion_receipts,
                            ..
                        } if !completion_receipts.is_empty()
                    ) {
                        return true;
                    }
                }
            }
            false
        });
        if !has_receipts {
            continue;
        }
        let mut matched_op = None;
        'find_op: for block_slot in 0..body.len() {
            for op_index in 0..body.block_op_count(block_slot) {
                if body.op_id_at(block_slot, op_index) == operation_id {
                    matched_op = Some(body.op_at(block_slot, op_index));
                    break 'find_op;
                }
            }
        }
        if let Some(operation) = matched_op
            && crate::descriptor_results::boundary_calls::boundary_call_write_effect_for_row_indexed(
                analyses.module(),
                analyses.types(),
                analyses.unsafe_write_services(),
                machine,
                &operation,
                false,
                |place| machine.structural_place_type(place),
            ) != write_effect
        {
            return true;
        }
    }
    false
}

/// Finds a machine's position in `module.machines` by its identity.
///
/// The sorted roster supports sparse identities and iteration in identity order.
/// Dense identities also get a direct lookup. Duplicate identities are refused.
#[derive(Clone)]
pub struct MachineSlots {
    /// Sorted by machine. The second field is the machine's position in
    /// `module.machines`.
    by_id: Arc<[(MachineId, usize)]>,
    /// One-based slots, with zero for gaps. An empty slice selects binary search.
    dense_handles: Arc<[u32]>,
    pub(crate) first_non_dense: Option<MachineId>,
}

impl MachineSlots {
    pub fn new(module: &TerminalModule) -> Result<Self, DescriptorGraphError> {
        let mut by_id: Vec<(MachineId, usize)> = module
            .machines
            .iter()
            .enumerate()
            .map(|(slot, machine)| (machine.id, slot))
            .collect();
        // Reference disposition requires exact dense order. Preserve the
        // first offending identity before sorting for general slot lookups.
        let first_non_dense = by_id
            .iter()
            .find_map(|&(id, slot)| (id.get() != slot as u64 + 1).then_some(id));
        if by_id.len() > 1 && !by_id.is_sorted_by_key(|(id, _)| *id) {
            by_id.sort_unstable();
        }
        if let Some(pair) = by_id.windows(2).find(|pair| pair[0].0 == pair[1].0) {
            return Err(DescriptorGraphError::MissingOrAmbiguousMachine(pair[1].0));
        }
        // Build a direct-indexed dense table when IDs are compact (max_id <=
        // 4*N + 64) so `slot()` is a single array load; otherwise fall back to
        // binary search over `by_id` to avoid oversized allocations on sparse IDs.
        let max_id = by_id.last().map_or(0, |(id, _)| id.get());
        let dense_limit = by_id.len().saturating_mul(4).saturating_add(64) as u64;
        let dense_handles: Arc<[u32]> =
            if !by_id.is_empty() && max_id <= dense_limit && u32::try_from(by_id.len()).is_ok() {
                let mut table = vec![0u32; max_id as usize + 1];
                for &(id, slot) in &by_id {
                    table[id.get() as usize] = (slot + 1) as u32;
                }
                Arc::from(table)
            } else {
                Arc::from([])
            };
        Ok(Self {
            by_id: Arc::from(by_id),
            dense_handles,
            first_non_dense,
        })
    }

    /// The machine's position in `module.machines`.
    pub fn slot(&self, machine: MachineId) -> Option<usize> {
        if !self.dense_handles.is_empty() {
            let index = usize::try_from(machine.get()).ok()?;
            return self
                .dense_handles
                .get(index)?
                .checked_sub(1)
                .map(|slot| slot as usize);
        }
        let &(first_id, first_slot) = self.by_id.first()?;
        if machine <= first_id {
            return (machine == first_id).then_some(first_slot);
        }
        let last_index = self.by_id.len() - 1;
        let (last_id, last_slot) = self.by_id[last_index];
        if machine >= last_id {
            return (machine == last_id).then_some(last_slot);
        }
        if last_index <= 1 {
            return None;
        }
        if let Some(offset) = machine
            .get()
            .checked_sub(first_id.get())
            .and_then(|slot| usize::try_from(slot).ok())
            && let Some(&(candidate_id, candidate_slot)) = self.by_id.get(offset)
            && candidate_id == machine
        {
            return Some(candidate_slot);
        }
        let index = self.by_id[1..last_index]
            .binary_search_by_key(&machine, |(id, _)| *id)
            .ok()?;
        Some(self.by_id[1 + index].1)
    }

    pub fn len(&self) -> usize {
        self.by_id.len()
    }

    pub fn is_empty(&self) -> bool {
        self.by_id.is_empty()
    }
}

#[cfg(test)]
type ZeroedCaseRows = Vec<(Vec<DescriptorPathSegment>, StructuralCaseId)>;

/// Whether each zeroed structural type establishes any sum cases, resolved
/// once per type.
///
/// Rows fill through `OnceLock`, so threads that share the bundle may ask
/// concurrently.
pub(crate) struct ReusableZeroedCases {
    types: crate::descriptor_lifetimes::locations::ReusableStructuralTypeIndex,
    #[cfg(test)]
    by_position: Arc<[OnceLock<ZeroedCaseRows>]>,
    has_cases: Arc<[OnceLock<bool>]>,
}

pub(crate) struct ZeroedCases<'m> {
    types: StructuralTypeIndex<'m>,
    #[cfg(test)]
    by_position: Arc<[OnceLock<ZeroedCaseRows>]>,
    has_cases: Arc<[OnceLock<bool>]>,
}

impl<'m> ZeroedCases<'m> {
    pub(crate) fn new(types: &'m [StructuralTypeDeclaration]) -> Self {
        let types = StructuralTypeIndex::new(types);
        #[cfg(test)]
        let by_position = (0..types.len()).map(|_| OnceLock::new()).collect();
        let has_cases = (0..types.len()).map(|_| OnceLock::new()).collect();
        Self {
            types,
            #[cfg(test)]
            by_position,
            has_cases,
        }
    }

    pub(crate) fn into_reusable(self) -> ReusableZeroedCases {
        ReusableZeroedCases {
            types: self.types.into_reusable(),
            #[cfg(test)]
            by_position: self.by_position,
            has_cases: self.has_cases,
        }
    }

    pub(crate) fn from_reusable(
        types: &'m [StructuralTypeDeclaration],
        carried: ReusableZeroedCases,
    ) -> Self {
        if types.len() != carried.has_cases.len() {
            return Self::new(types);
        }
        Self {
            types: StructuralTypeIndex::from_reusable(types, carried.types),
            #[cfg(test)]
            by_position: carried.by_position,
            has_cases: carried.has_cases,
        }
    }

    pub(crate) fn types(&self) -> &StructuralTypeIndex<'m> {
        &self.types
    }

    pub(crate) fn has_zeroed_cases(&self, structural_type: StructuralTypeId) -> bool {
        let Some(row) = self
            .types
            .unique_position(structural_type)
            .and_then(|position| self.has_cases.get(position))
        else {
            return false;
        };
        *row.get_or_init(|| {
            crate::structural::zeroed_structural::has_zeroed_sum_selections_indexed(
                &self.types,
                structural_type,
            )
        })
    }

    #[cfg(test)]
    pub(crate) fn predicates_for(
        &self,
        root: PlaceId,
        structural_type: StructuralTypeId,
    ) -> Vec<DescriptorCasePredicate> {
        let Some(row) = self
            .types
            .position(structural_type)
            .and_then(|position| self.by_position.get(position))
        else {
            return Vec::new();
        };
        row.get_or_init(|| self.selected_paths(root, structural_type))
            .iter()
            .map(|(path, case)| DescriptorCasePredicate {
                subject: DescriptorLocation {
                    root,
                    path: path.clone(),
                }
                .into(),
                case: *case,
            })
            .collect()
    }

    #[cfg(test)]
    fn selected_paths(&self, root: PlaceId, structural_type: StructuralTypeId) -> ZeroedCaseRows {
        let Some(selections) = crate::structural::zeroed_structural::zeroed_sum_selections_indexed(
            &self.types,
            structural_type,
        ) else {
            return Vec::new();
        };
        let mut resolved = Vec::with_capacity(selections.len());
        for (path, case) in selections {
            let Some(location) = self
                .types
                .descriptor_location(root, structural_type, &path, None)
            else {
                return Vec::new();
            };
            resolved.push((location.path, case));
        }
        resolved
    }
}

/// Names one row family for the life of the process, so a dataflow summary
/// table can tell rows of its own family from rows built anywhere else.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RowFamilyIdentity(u64);

impl RowFamilyIdentity {
    fn next() -> Self {
        static NEXT_FAMILY: AtomicU64 = AtomicU64::new(1);
        Self(NEXT_FAMILY.fetch_add(1, Ordering::Relaxed))
    }
}

struct SharedRow {
    machine: Arc<DescriptorMachine>,
    callees: Arc<[MachineId]>,
    entry_state: OnceLock<Option<crate::descriptors::dataflow::engine::State>>,
    estimated_bytes: u32,
}

fn estimate_descriptor_machine_bytes(machine: &DescriptorMachine) -> u32 {
    let bytes = std::mem::size_of::<DescriptorMachine>()
        + machine.places.len() * std::mem::size_of::<crate::descriptor_results::DescriptorPlace>()
        + machine.place_types.len() * 16
        + machine.flow.len() * 128
        + machine.case_constructors.len() * 48
        + machine.zeroed_case_roots.len() * 32
        + machine.case_successors.len() * 48
        + machine.originations.len() * 96
        + machine.projections.len() * 128
        + machine.contents_transfers.len() * 64
        + machine.payload_producers.len() * 24
        + machine.unsigned_index_literals.len() * 16
        + machine.payload_scalar_definitions.len() * 48
        + machine.payload_scalar_postconditions.len() * 96
        + machine.payload_scalar_parameters.len() * 48
        + machine.scalar_payload_reads.len() * 96
        + machine.payload_edge_predicates.len() * 64
        + machine.payload_scalar_bindings.len() * 64
        + machine.scalar_payload_writes.len() * 96
        + machine.payload_invalidations.len() * 64
        + machine.unresolved_contents_writes.len() * 16
        + machine.indexed_call_storage.len() * 128
        + machine.storage_derivations.len() * 96
        + machine.calls.len() * 128
        + machine.normal_exits.len() * 16
        + machine
            .returns
            .as_ref()
            .map_or(0, |returns| returns.len() * 64);
    u32::try_from(bytes).unwrap_or(u32::MAX)
}

/// Immutable, lifetime-free borrowed-storage descriptor row and optional
/// dataflow summary for one closed prelude machine.
#[derive(Clone)]
pub struct BorrowedStorageMachineSemantics {
    tracks_native_addresses: bool,
    machine_id: MachineId,
    row: Arc<DescriptorMachine>,
    callees: Arc<[MachineId]>,
    summary: Option<crate::descriptors::dataflow::module_summaries::PublishedSummary>,
}

impl std::fmt::Debug for BorrowedStorageMachineSemantics {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("BorrowedStorageMachineSemantics")
            .field("machine_id", &self.machine_id)
            .field("tracks_native_addresses", &self.tracks_native_addresses)
            .field("has_summary", &self.summary.is_some())
            .finish()
    }
}

// Reverse calls are needed only during a reference-end invalidation walk.
// Both intrusive linked lists (`first_caller` and `next_pending`) use
// one-based handles so zeroed storage starts empty without `Option`.
#[derive(Clone, Copy, Default)]
struct CallerSlot {
    first_caller: u32, // 1-based head index into `links`, or 0 when empty.
    next_pending: u32, // 1-based next slot in the worklist stack, or 0 at tail.
    affected: bool,
    reached: bool,
    dynamic_target: bool,
}

impl CallerSlot {
    fn enqueue(&mut self, slot: usize, pending: &mut u32) {
        if !self.reached {
            self.affected = true;
            self.reached = true;
            self.next_pending = *pending;
            *pending = slot as u32 + 1;
        }
    }
}

struct CallerLink {
    caller_slot: u32,
    previous: u32,
}

type SharedRowResult = Result<SharedRow, DescriptorGraphError>;
type CachedCalleesResult = Result<Arc<[MachineId]>, DescriptorGraphError>;

/// The descriptor rows of one slot kind, one per machine, each adapted on
/// first use with the default inputs.
pub struct DescriptorRowFamily {
    write_frames_only: bool,
    identity: RowFamilyIdentity, // Bumped on slot invalidation so stale summaries are rejected.
    slot_kind: DescriptorSlotKind, // Slot kind shared by every row in `by_slot`.
    types_len: usize,            // Guards `entry_state_cell` against mismatched type tables.
    by_slot: Box<[OnceLock<SharedRowResult>]>, // Indexed by position in `module.machines`; evictable between waves.
    callees_by_slot: Box<[OnceLock<CachedCalleesResult>]>, // Each cell outlives its evictable body.
    // Filled only by storage waves. An empty slice records a scanned row
    // with no relevant effects. Unseen or invalidated slots have no snapshot.
    provider_checks: Box<[Option<Box<[ProviderFrameCheck]>>]>,
}

impl DescriptorRowFamily {
    fn new(slot_kind: DescriptorSlotKind, types_len: usize, machines: usize) -> Self {
        Self {
            identity: RowFamilyIdentity::next(),
            write_frames_only: false,
            slot_kind,
            types_len,
            by_slot: (0..machines).map(|_| OnceLock::new()).collect(),
            callees_by_slot: (0..machines).map(|_| OnceLock::new()).collect(),
            provider_checks: Box::default(),
        }
    }

    /// The row at `slot` when it has been adapted and succeeded.
    fn adapted(&self, slot: usize) -> Option<&DescriptorMachine> {
        self.by_slot
            .get(slot)?
            .get()?
            .as_ref()
            .ok()
            .map(|row| row.machine.as_ref())
    }

    /// Counts how many slots currently hold an adapted `DescriptorMachine`.
    fn populated_rows(&self) -> usize {
        self.by_slot
            .iter()
            .filter(|cell| cell.get().is_some())
            .count()
    }

    /// Sums the estimated heap footprint of all currently resident adapted rows.
    fn resident_bytes(&self) -> usize {
        self.by_slot
            .iter()
            .filter_map(|cell| cell.get()?.as_ref().ok())
            .map(|row| row.estimated_bytes as usize)
            .sum()
    }

    /// Evicts completed storage slots while preserving `provider_checks` for
    /// `BorrowedStorage` rows before releasing the heavy adapted bodies.
    fn evict_storage_slots(&mut self, slots: &[usize]) {
        if slots.is_empty() {
            return;
        }
        if self.slot_kind != DescriptorSlotKind::BorrowedStorage {
            self.evict_slots(slots);
            return;
        }
        if self.provider_checks.is_empty() {
            self.provider_checks = (0..self.by_slot.len()).map(|_| None).collect();
        }
        let mut evicted: Vec<SharedRowResult> = Vec::new();
        for &slot in slots {
            if let Some(entry) = self.by_slot.get_mut(slot)
                && let Some(row_result) = entry.take()
            {
                if let Ok(ref row) = row_result
                    && let Some(checks) = self.provider_checks.get_mut(slot)
                    && checks.is_none()
                {
                    *checks = Some(provider_frame_checks(&row.machine).collect());
                }
                evicted.push(row_result);
            }
        }
        if evicted.len() >= 64 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            evicted.into_par_iter().for_each(drop);
        }
    }

    /// Evicts resident rows until total resident bytes fall to or below
    /// `target_bytes`, prioritizing completed slots (`remaining_uses == 0`)
    /// before touching live shared callees with higher remaining caller counts.
    fn evict_to_byte_budget(&mut self, target_bytes: usize, remaining_uses: &[u32]) -> Vec<usize> {
        let mut current = self.resident_bytes();
        if current <= target_bytes {
            return Vec::new();
        }
        if self.slot_kind == DescriptorSlotKind::BorrowedStorage && self.provider_checks.is_empty()
        {
            self.provider_checks = (0..self.by_slot.len()).map(|_| None).collect();
        }
        let mut evicted_slots: Vec<usize> = Vec::new();
        let mut evicted_rows: Vec<SharedRowResult> = Vec::new();
        let mut take_slot = |slot: usize,
                             by_slot: &mut [OnceLock<SharedRowResult>],
                             provider_checks: &mut [Option<Box<[ProviderFrameCheck]>>],
                             slot_kind: DescriptorSlotKind,
                             current: &mut usize| {
            if let Some(entry) = by_slot.get_mut(slot)
                && let Some(row_result) = entry.take()
            {
                if let Ok(ref row) = row_result {
                    *current = current.saturating_sub(row.estimated_bytes as usize);
                    if slot_kind == DescriptorSlotKind::BorrowedStorage
                        && let Some(checks) = provider_checks.get_mut(slot)
                        && checks.is_none()
                    {
                        *checks = Some(provider_frame_checks(&row.machine).collect());
                    }
                }
                evicted_slots.push(slot);
                evicted_rows.push(row_result);
            }
        };

        // Pass 1: evict resident slots with zero remaining callers first.
        for slot in 0..self.by_slot.len() {
            if current <= target_bytes {
                break;
            }
            let live_uses = remaining_uses.get(slot).copied().unwrap_or(0);
            if live_uses == 0 && self.by_slot[slot].get().is_some() {
                take_slot(
                    slot,
                    &mut self.by_slot,
                    &mut self.provider_checks,
                    self.slot_kind,
                    &mut current,
                );
            }
        }

        // Pass 2: if an adversarial wide-fanout graph still exceeds the ceiling,
        // trim lowest-use resident rows first while keeping hot callees warm.
        if current > target_bytes {
            let mut candidates: Vec<(u32, usize)> = self
                .by_slot
                .iter()
                .enumerate()
                .filter_map(|(slot, cell)| {
                    cell.get().map(|_| {
                        let uses = remaining_uses.get(slot).copied().unwrap_or(0);
                        (uses, slot)
                    })
                })
                .collect();
            candidates.sort_unstable();
            for (_, slot) in candidates {
                if current <= target_bytes {
                    break;
                }
                take_slot(
                    slot,
                    &mut self.by_slot,
                    &mut self.provider_checks,
                    self.slot_kind,
                    &mut current,
                );
            }
        }

        if evicted_rows.len() >= 64 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            evicted_rows.into_par_iter().for_each(drop);
        }
        evicted_slots
    }

    /// Drops heavy adapted `DescriptorMachine` rows while preserving
    /// `identity` and `callees_by_slot` so already-published `ModuleSummaries`
    /// remain valid and callers can traverse callees without re-adapting.
    fn evict_rows(&mut self) {
        use worker_budget::prelude::*;
        // The previous wave has joined. Release disjoint bodies on the same
        // worker budget before any root in the next wave can request a row.
        self.by_slot.par_chunks_mut(64).for_each(|cells| {
            for cell in cells {
                cell.take();
            }
        });
    }

    /// Drops adapted `DescriptorMachine` rows for completed slots whose
    /// callers have all finished, preserving `identity`, `callees_by_slot`,
    /// and every still-needed callee row.
    fn evict_slots(&mut self, slots: &[usize]) {
        if slots.is_empty() {
            return;
        }
        let by_slot = &mut self.by_slot;
        let mut evicted: Vec<SharedRowResult> = Vec::new();
        for &slot in slots {
            if let Some(entry) = by_slot.get_mut(slot)
                && let Some(row) = entry.take()
            {
                evicted.push(row);
            }
        }
        if evicted.len() >= 64 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            evicted.into_par_iter().for_each(drop);
        }
    }

    fn invalidate_slots(&mut self, slots: &[usize]) {
        if slots.is_empty() {
            return;
        }
        let by_slot = &mut self.by_slot;
        self.identity = RowFamilyIdentity::next();
        let mut evicted: Vec<SharedRowResult> = Vec::new();
        for &slot in slots {
            if let Some(entry) = by_slot.get_mut(slot)
                && let Some(row) = entry.take()
            {
                evicted.push(row);
            }
            if let Some(checks) = self.provider_checks.get_mut(slot) {
                *checks = None;
            }
            if let Some(cell) = self.callees_by_slot.get_mut(slot) {
                cell.take();
            }
        }
        if evicted.len() >= 64 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            evicted.into_par_iter().for_each(drop);
        }
    }

    /// Updates `edge.definitions` in place on uniquely held `BorrowedStorage`
    /// rows whose only edit is a non-`InvokeOwned` cleanup roster change.
    /// Any slot that lacks a unique row or fails exact edge/location
    /// validation is invalidated so callers re-adapt it normally.
    fn refresh_cleanup_definitions(
        &mut self,
        module: &TerminalModule,
        type_index: &StructuralTypeIndex<'_>,
        slots: &[usize],
    ) {
        if slots.is_empty() {
            return;
        }
        if self.slot_kind != DescriptorSlotKind::BorrowedStorage {
            self.invalidate_slots(slots);
            return;
        }
        let by_slot = &mut self.by_slot;
        let mut any_changed = false;
        let mut new_defs: Vec<crate::descriptor_lifetimes::DescriptorLocation> = Vec::new();
        for &slot in slots {
            let Some(entry) = by_slot.get_mut(slot) else {
                continue;
            };
            let Some(machine) = module.machines.get(slot) else {
                *entry = OnceLock::new();
                if let Some(checks) = self.provider_checks.get_mut(slot) {
                    *checks = None;
                }
                self.callees_by_slot[slot].take();
                any_changed = true;
                continue;
            };
            let patched = (|| -> Option<bool> {
                let Ok(shared) = entry.get_mut()? else {
                    return None;
                };
                let row = Arc::get_mut(&mut shared.machine)?;
                if row.id != machine.id {
                    return None;
                }
                let mut machine_changed = false;
                let body = body_cursor::MachineBodyRef::from_module(module, slot);
                for block_slot in 0..body.len() {
                    let block_id = body.block_id(block_slot);
                    let op_count = body.block_op_count(block_slot);
                    let position = (block_id, u32::try_from(op_count).ok()?);
                    let step = row.flow.get_mut(&position)?;
                    let terminator = body.terminator_at(block_slot);
                    if terminator.successor_edge_iter().count() != step.successors.len() {
                        return None;
                    }
                    for ((identity, target), edge) in
                        terminator.successor_edge_iter().zip(&mut step.successors)
                    {
                        if edge.edge != Some(identity) || edge.target != (target, 0) {
                            return None;
                        }
                        let (_, cleanup) = terminator
                            .cleanup_rosters()
                            .find(|(at, _)| *at == identity)?;
                        new_defs.clear();
                        for action in cleanup {
                            let place_type = *row.place_types.get(&action.place())?;
                            let loc = type_index.descriptor_location(
                                action.place(),
                                place_type,
                                action.path(),
                                None,
                            )?;
                            new_defs.push(loc);
                        }
                        if new_defs.len() > 1 && !new_defs.windows(2).all(|pair| pair[0] < pair[1])
                        {
                            if !new_defs.is_sorted() {
                                new_defs.sort_unstable();
                            }
                            new_defs.dedup();
                        }
                        if edge.definitions != new_defs {
                            edge.definitions.clone_from(&new_defs);
                            machine_changed = true;
                        }
                    }
                }
                if machine_changed {
                    shared.entry_state = OnceLock::new();
                }
                Some(machine_changed)
            })();
            match patched {
                Some(true) => any_changed = true,
                Some(false) => {}
                None => {
                    *entry = OnceLock::new();
                    if let Some(checks) = self.provider_checks.get_mut(slot) {
                        *checks = None;
                    }
                    self.callees_by_slot[slot].take();
                    any_changed = true;
                }
            }
        }
        if any_changed {
            self.identity = RowFamilyIdentity::next();
        }
    }
}

/// Resident byte budget for adapted `DescriptorMachine` rows inside one
/// `ModuleAnalyses` bundle. Bottom-up passes evict slots once their last direct
/// caller completes when resident bytes exceed this ceiling, keeping hot shared
/// callees warm across waves without a binary machine-count cliff.
pub const WARM_DESCRIPTOR_ROW_BYTES: usize = 128 * 1024 * 1024;

/// Coordinator-side bottom-up last-caller ref-count tracker for wave-based
/// descriptor row eviction. Uses flat `Box<[u32]>` tables with zero atomics
/// and zero locks: counts remaining wave uses (self + direct callees) via
/// `ModuleSummaryTable` CSR and harvests completed slots once resident bytes
/// exceed `warm_byte_budget`.
pub struct WaveSlotEvictor {
    remaining_uses: Box<[u32]>,
    completed_slots: Box<[u32]>,
    completed_len: usize,
    warm_byte_budget: usize,
    active: bool,
}

impl WaveSlotEvictor {
    /// Builds a ref-counted evictor over `waves` using the default
    /// [`WARM_DESCRIPTOR_ROW_BYTES`] ceiling.
    pub fn from_waves(
        module: &TerminalModule,
        tiles: &ModuleSummaryTable,
        waves: &[Vec<usize>],
    ) -> Self {
        Self::from_waves_with_budget(module, tiles, waves, WARM_DESCRIPTOR_ROW_BYTES)
    }

    /// Builds a ref-counted evictor with an explicit resident byte ceiling.
    pub fn from_waves_with_budget(
        module: &TerminalModule,
        tiles: &ModuleSummaryTable,
        waves: &[Vec<usize>],
        warm_byte_budget: usize,
    ) -> Self {
        let machine_count = module.machines.len();
        if waves.len() <= 1 || machine_count == 0 {
            return Self {
                remaining_uses: Box::default(),
                completed_slots: Box::default(),
                completed_len: 0,
                warm_byte_budget,
                active: false,
            };
        }
        let use_tiles = tiles.get(0).is_some();
        let mut remaining_uses = vec![0u32; machine_count];
        let mut seen_callees: Vec<usize> = Vec::new();
        for wave in waves {
            for &slot in wave {
                if slot >= machine_count {
                    continue;
                }
                remaining_uses[slot] = remaining_uses[slot].saturating_add(1);
                if use_tiles {
                    for &callee in tiles.callees(slot) {
                        let callee_slot = callee as usize;
                        if callee_slot < machine_count && callee_slot != slot {
                            remaining_uses[callee_slot] =
                                remaining_uses[callee_slot].saturating_add(1);
                        }
                    }
                } else {
                    seen_callees.clear();
                    body_cursor::MachineBodyRef::from_module(module, slot)
                        .visit_module_invocation_callees(|callee| {
                            if let Some(callee_slot) = module.machine_position(callee)
                                && callee_slot < machine_count
                                && callee_slot != slot
                            {
                                seen_callees.push(callee_slot);
                            }
                        });
                    if seen_callees.len() > 1 {
                        seen_callees.sort_unstable();
                        seen_callees.dedup();
                    }
                    for &callee_slot in &seen_callees {
                        remaining_uses[callee_slot] = remaining_uses[callee_slot].saturating_add(1);
                    }
                }
            }
        }
        Self {
            remaining_uses: remaining_uses.into_boxed_slice(),
            completed_slots: vec![0u32; machine_count].into_boxed_slice(),
            completed_len: 0,
            warm_byte_budget,
            active: true,
        }
    }

    /// Decrements remaining caller counts for `wave_slots` and their direct
    /// callees, queueing every slot whose ref-count reaches zero.
    pub fn record_completed_wave(
        &mut self,
        module: &TerminalModule,
        tiles: &ModuleSummaryTable,
        wave_slots: &[usize],
    ) {
        if !self.active {
            return;
        }
        let machine_count = self.remaining_uses.len();
        let use_tiles = tiles.get(0).is_some();
        let mut seen_callees: Vec<usize> = Vec::new();
        let mut decrement = |target: usize| {
            if target < machine_count && self.remaining_uses[target] > 0 {
                self.remaining_uses[target] -= 1;
                if self.remaining_uses[target] == 0
                    && self.completed_len < self.completed_slots.len()
                {
                    self.completed_slots[self.completed_len] = target as u32;
                    self.completed_len += 1;
                }
            }
        };
        for &slot in wave_slots {
            if slot >= machine_count {
                continue;
            }
            decrement(slot);
            if use_tiles {
                for &callee in tiles.callees(slot) {
                    let callee_slot = callee as usize;
                    if callee_slot != slot {
                        decrement(callee_slot);
                    }
                }
            } else {
                seen_callees.clear();
                body_cursor::MachineBodyRef::from_module(module, slot)
                    .visit_module_invocation_callees(|callee| {
                        if let Some(callee_slot) = module.machine_position(callee)
                            && callee_slot != slot
                        {
                            seen_callees.push(callee_slot);
                        }
                    });
                if seen_callees.len() > 1 {
                    seen_callees.sort_unstable();
                    seen_callees.dedup();
                }
                for &callee_slot in &seen_callees {
                    decrement(callee_slot);
                }
            }
        }
    }

    /// Evicts completed slots (and trims to 75% of budget if still over
    /// `warm_byte_budget`) only when resident descriptor rows exceed the budget.
    pub fn evict_if_over_budget(&mut self, analyses: &mut ModuleAnalyses<'_>) -> usize {
        if !self.active || analyses.resident_descriptor_bytes() <= self.warm_byte_budget {
            return 0;
        }
        let mut evicted_count = 0usize;
        if self.completed_len > 0 {
            let slots: Vec<usize> = self.completed_slots[..self.completed_len]
                .iter()
                .map(|&slot| slot as usize)
                .collect();
            self.completed_len = 0;
            evicted_count += slots.len();
            analyses.evict_storage_slots(&slots);
        }
        if analyses.resident_descriptor_bytes() > self.warm_byte_budget {
            let target = self.warm_byte_budget * 3 / 4;
            let trimmed = analyses.evict_storage_to_budget(target, &self.remaining_uses);
            evicted_count += trimmed.len();
        }
        evicted_count
    }

    /// Records completion of `wave_slots` and evicts only if resident descriptor
    /// bytes exceed `warm_byte_budget`.
    pub fn finish_wave(
        &mut self,
        analyses: &mut ModuleAnalyses<'_>,
        wave_slots: &[usize],
    ) -> usize {
        if !self.active {
            return 0;
        }
        self.record_completed_wave(analyses.module(), analyses.tiles(), wave_slots);
        self.evict_if_over_budget(analyses)
    }

    /// Records completion of every wave in `batch` and performs at most one
    /// budget-gated harvest.
    pub fn finish_batch(
        &mut self,
        analyses: &mut ModuleAnalyses<'_>,
        batch: &[Vec<usize>],
    ) -> usize {
        if !self.active {
            return 0;
        }
        for wave_slots in batch {
            self.record_completed_wave(analyses.module(), analyses.tiles(), wave_slots);
        }
        self.evict_if_over_budget(analyses)
    }

    /// Records completion of `wave_slots` and synchronizes budget-gated eviction
    /// across `analyses`, `override_cache`, and `affected_summaries`.
    pub(crate) fn finish_wave_with_overrides(
        &mut self,
        analyses: &mut ModuleAnalyses<'_>,
        wave_slots: &[usize],
        mut override_cache: Option<&mut WriteFrameOverrideCache>,
        mut affected_summaries: Option<&mut ModuleSummaries<'_>>,
    ) -> usize {
        if !self.active {
            return 0;
        }
        self.record_completed_wave(analyses.module(), analyses.tiles(), wave_slots);
        if analyses.resident_descriptor_bytes() <= self.warm_byte_budget {
            return 0;
        }
        let mut evicted_count = 0usize;
        if self.completed_len > 0 {
            let slots: Vec<usize> = self.completed_slots[..self.completed_len]
                .iter()
                .map(|&slot| slot as usize)
                .collect();
            self.completed_len = 0;
            evicted_count += slots.len();
            analyses.evict_storage_slots(&slots);
            if let Some(cache) = override_cache.as_mut() {
                cache.evict_slots(&slots);
            }
            if let Some(summaries) = affected_summaries.as_mut() {
                summaries.evict_validated_graphs_for_slots(&slots);
            }
        }
        if analyses.resident_descriptor_bytes() > self.warm_byte_budget {
            let target = self.warm_byte_budget * 3 / 4;
            let trimmed = analyses.evict_storage_to_budget(target, &self.remaining_uses);
            if !trimmed.is_empty() {
                if let Some(cache) = override_cache {
                    cache.evict_slots(&trimmed);
                }
                if let Some(summaries) = affected_summaries {
                    summaries.evict_validated_graphs_for_slots(&trimmed);
                }
                evicted_count += trimmed.len();
            }
        }
        evicted_count
    }
}

/// One immutable planning round. Only walks needing storage force the graph.
pub struct AffineWave<'a> {
    analyses: &'a ModuleAnalyses<'a>,
    roots: Box<[usize]>,
    graph: OnceLock<Option<AffineGraph>>,
}

struct AffineGraph {
    offsets: Box<[usize]>,
    slots: Box<[usize]>,
}

impl<'a> AffineWave<'a> {
    pub fn affine(
        &self,
        machine: MachineId,
    ) -> Result<crate::plain_affine::MachineAffine<'_>, crate::plain_affine::Error> {
        self.analyses.affine(machine).map(|walk| walk.in_wave(self))
    }

    pub(crate) fn view(&self, machine: MachineId) -> Option<DescriptorRowView<'_>> {
        let slot = self.analyses.machine_slots.slot(machine)?;
        let position = self.roots.binary_search(&slot).ok()?;
        let graph = self.graph.get_or_init(|| self.prepare()).as_ref()?;
        let analyses = self.analyses;
        Some(DescriptorRowView {
            rows: ViewRows::Shared {
                analyses,
                family: analyses.family(DescriptorSlotKind::BorrowedStorage),
                machine_slots: &analyses.machine_slots,
                members: &graph.slots[graph.offsets[position]..graph.offsets[position + 1]],
            },
        })
    }

    fn prepare(&self) -> Option<AffineGraph> {
        // Dynamic resolution and graph failures must remain root-specific.
        let analyses = self.analyses;
        if self.roots.len() < 2 || !analyses.dynamic_slots().is_empty() {
            return None;
        }
        let rows = analyses
            .descriptor_closure(
                DescriptorSlotKind::BorrowedStorage,
                self.roots
                    .iter()
                    .map(|&slot| analyses.module.machines[slot].id),
            )
            .ok()?;
        let DescriptorRows::Shared {
            members,
            family,
            machine_slots,
            ..
        } = &rows
        else {
            return None;
        };
        // Project over only the dense reached subgraph (`members.len()`) so
        // masks and SCC propagation scale with the active wave rather than total
        // module machine count.
        let local_count = members.len();
        if local_count == 0 {
            return None;
        }
        let mut offsets = vec![0u32; local_count + 1];
        let mut edges = Vec::new();
        for (local_caller, &caller) in members.iter().enumerate() {
            let callees = family.callees_by_slot[caller].get()?.as_ref().ok()?;
            for &callee in callees.iter() {
                let callee_slot = machine_slots.slot(callee)?;
                let local_callee = members.binary_search(&callee_slot).ok()?;
                offsets[local_callee + 1] += 1;
                edges.push((local_callee, local_caller as u32));
            }
        }
        for local_slot in 0..local_count {
            offsets[local_slot + 1] += offsets[local_slot];
        }
        let mut cursors = offsets.clone();
        let mut callers = vec![0; edges.len()];
        for (local_callee, local_caller) in edges {
            callers[cursors[local_callee] as usize] = local_caller;
            cursors[local_callee] += 1;
        }
        let mut slots = Vec::new();
        let mut starts = vec![0];
        let mut masks = vec![0u64; local_count * self.roots.len().div_ceil(64)];
        for (position, &root) in self.roots.iter().enumerate() {
            let local_root = members.binary_search(&root).ok()?;
            masks[position / 64 * local_count + local_root] |= 1 << (position % 64);
        }
        ModuleSummaryTable::propagate_roots(&offsets, &callers, &mut masks);
        for (chunk, masks) in self.roots.chunks(64).zip(masks.chunks_exact(local_count)) {
            // Transpose only reached pairs, in ascending module slot order.
            fn visit(mut mask: u64, mut emit: impl FnMut(usize)) {
                while mask != 0 {
                    emit(mask.trailing_zeros() as usize);
                    mask &= mask - 1;
                }
            }
            let mut positions = [0usize; 64];
            for &mask in masks.iter().take(local_count) {
                visit(mask, |bit| positions[bit] += 1);
            }
            let mut end = slots.len();
            for position in &mut positions[..chunk.len()] {
                let size = *position;
                *position = end;
                end += size;
                starts.push(end);
            }
            slots.resize(end, 0);
            for (local_slot, &slot) in members.iter().enumerate() {
                visit(masks[local_slot], |bit| {
                    slots[positions[bit]] = slot;
                    positions[bit] += 1;
                });
            }
        }
        Some(AffineGraph {
            offsets: starts.into(),
            slots: slots.into(),
        })
    }
}

/// The descriptor rows of one closure.
pub enum DescriptorRows<'a> {
    /// Members of a bundle's row family, in module order. Every member's row
    /// was validated before this value was built; evicted rows re-adapt lazily.
    Shared {
        analyses: &'a ModuleAnalyses<'a>,
        family: &'a DescriptorRowFamily,
        machine_slots: &'a MachineSlots,
        members: Vec<usize>,
    },
    /// Rows built for this closure alone, such as a closure with a dynamic
    /// call.
    Owned(Vec<DescriptorMachine>),
}

impl<'a> DescriptorRows<'a> {
    /// Read the edges used to build this closure without populating cold
    /// machine bodies. A shared closure has already verified each edge list.
    pub(crate) fn visit_callees(&self, mut visit: impl FnMut(MachineId)) {
        match self {
            Self::Shared {
                family, members, ..
            } => {
                for &slot in members {
                    let callees = family.callees_by_slot[slot]
                        .get()
                        .expect("shared closure validated this slot")
                        .as_ref()
                        .expect("shared closure admitted this row");
                    for &callee in callees.iter() {
                        visit(callee);
                    }
                }
            }
            Self::Owned(rows) => {
                for row in rows {
                    for_each_callee(row, &mut visit);
                }
            }
        }
    }
    pub fn view(&self) -> DescriptorRowView<'_> {
        self.into()
    }

    pub fn iter(&self) -> impl Iterator<Item = &DescriptorMachine> {
        self.view().iter()
    }

    /// The first row for `machine`, as `descriptor_machine` finds it.
    pub fn machine(&self, machine: MachineId) -> Option<&DescriptorMachine> {
        self.view().find(machine)
    }

    pub fn len(&self) -> usize {
        self.view().len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl From<Vec<DescriptorMachine>> for DescriptorRows<'_> {
    fn from(rows: Vec<DescriptorMachine>) -> Self {
        Self::Owned(rows)
    }
}

/// A borrowed, copyable view of one closure's rows. Descriptor analyses read
/// their rows through it, whether a bundle shares them or a caller owns them.
#[derive(Clone, Copy)]
pub struct DescriptorRowView<'a> {
    rows: ViewRows<'a>,
}

/// Per-pass cache of `RowPurpose::WriteFrame` override rows and compact callee
/// rosters for `checked_provider_slots`, scoped strictly to one write-frame
/// inference pass. Completed wave rows are evicted alongside the shared family
/// while `callees` stays warm so later waves never re-adapt finished overrides.
pub(crate) struct WriteFrameOverrideCache {
    rows: Box<[OnceLock<RowResult>]>,
    callees: Box<[OnceLock<CachedCalleesResult>]>,
}

impl WriteFrameOverrideCache {
    pub(crate) fn new(machine_count: usize) -> Self {
        Self {
            rows: (0..machine_count).map(|_| OnceLock::new()).collect(),
            callees: (0..machine_count).map(|_| OnceLock::new()).collect(),
        }
    }

    pub(crate) fn evict_slots(&mut self, slots: &[usize]) {
        if slots.is_empty() {
            return;
        }
        let mut evicted: Vec<RowResult> = Vec::new();
        for &slot in slots {
            if let Some(entry) = self.rows.get_mut(slot)
                && let Some(row) = entry.take()
            {
                evicted.push(row);
            }
        }
        if evicted.len() >= 64 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            evicted.into_par_iter().for_each(drop);
        } else {
            drop(evicted);
        }
    }

    fn adapted(&self, slot: usize) -> Option<&DescriptorMachine> {
        self.rows.get(slot)?.get()?.as_ref().ok()
    }
}

#[derive(Clone, Copy)]
enum ViewRows<'a> {
    Slice(&'a [DescriptorMachine]),
    Shared {
        analyses: &'a ModuleAnalyses<'a>,
        family: &'a DescriptorRowFamily,
        machine_slots: &'a MachineSlots,
        members: &'a [usize],
    },
    SharedWithOverrides {
        analyses: &'a ModuleAnalyses<'a>,
        family: &'a DescriptorRowFamily,
        machine_slots: &'a MachineSlots,
        members: &'a [usize],
        override_cache: &'a WriteFrameOverrideCache,
        checked_provider_slots: &'a [bool],
    },
}

/// Write-frame rows that reuse a bundle's shared `BorrowedStorage` rows for
/// every machine unaffected by `CheckedProvider` boundary calls, overriding
/// only the machines that actually invoke a checked provider body.
pub(crate) struct HybridWriteFrameRows<'a> {
    analyses: &'a ModuleAnalyses<'a>,
    family: &'a DescriptorRowFamily,
    machine_slots: &'a MachineSlots,
    members: Arc<[usize]>,
    override_cache: &'a WriteFrameOverrideCache,
    checked_provider_slots: &'a [bool],
    affected_by_override: Arc<[bool]>,
}

impl<'a> HybridWriteFrameRows<'a> {
    pub(crate) fn view(&self) -> DescriptorRowView<'_> {
        DescriptorRowView {
            rows: ViewRows::SharedWithOverrides {
                analyses: self.analyses,
                family: self.family,
                machine_slots: self.machine_slots,
                members: &self.members,
                override_cache: self.override_cache,
                checked_provider_slots: self.checked_provider_slots,
            },
        }
    }

    pub(crate) fn is_affected(&self, slot: usize) -> bool {
        self.affected_by_override[slot]
    }

    pub(crate) fn affected_slice(&self) -> &[bool] {
        &self.affected_by_override
    }

    pub(crate) fn shared_rows(&self) -> DescriptorRows<'a> {
        DescriptorRows::Shared {
            analyses: self.analyses,
            family: self.family,
            machine_slots: self.machine_slots,
            members: self.members.to_vec(),
        }
    }
}

impl<'a> DescriptorRowView<'a> {
    /// Planning records the dependency set even when it does not read a
    /// callee body. Shared and overridden rows retain their module identities.
    pub(crate) fn machine_ids(self) -> impl ExactSizeIterator<Item = MachineId> + 'a {
        (0..self.len()).map(move |position| match self.rows {
            ViewRows::Slice(rows) => rows[position].id,
            ViewRows::Shared {
                analyses, members, ..
            }
            | ViewRows::SharedWithOverrides {
                analyses, members, ..
            } => analyses.module.machines[members[position]].id,
        })
    }

    /// The rows in closure order.
    pub fn iter(self) -> impl Iterator<Item = &'a DescriptorMachine> + 'a {
        let (slice, shared, hybrid) = match self.rows {
            ViewRows::Slice(rows) => (rows, None, None),
            ViewRows::Shared {
                analyses,
                family,
                members,
                ..
            } => (&[][..], Some((analyses, family, members)), None),
            ViewRows::SharedWithOverrides {
                analyses,
                family,
                members,
                override_cache,
                checked_provider_slots,
                ..
            } => (
                &[][..],
                None,
                Some((
                    analyses,
                    family,
                    members,
                    override_cache,
                    checked_provider_slots,
                )),
            ),
        };
        slice
            .iter()
            .chain(shared.into_iter().flat_map(|(analyses, family, members)| {
                members.iter().filter_map(move |&slot| {
                    family.adapted(slot).or_else(|| {
                        analyses
                            .shared_row(family.slot_kind, family, slot)
                            .as_ref()
                            .ok()
                            .map(|row| row.machine.as_ref())
                    })
                })
            }))
            .chain(hybrid.into_iter().flat_map(
                |(analyses, family, members, override_cache, checked_provider_slots)| {
                    members.iter().filter_map(move |&slot| {
                        if checked_provider_slots[slot] {
                            override_cache.adapted(slot).or_else(|| {
                                analyses
                                    .write_frame_override_row(override_cache, slot)
                                    .as_ref()
                                    .ok()
                            })
                        } else {
                            family.adapted(slot).or_else(|| {
                                analyses
                                    .shared_row(family.slot_kind, family, slot)
                                    .as_ref()
                                    .ok()
                                    .map(|row| row.machine.as_ref())
                            })
                        }
                    })
                },
            ))
    }

    pub fn len(self) -> usize {
        match self.rows {
            ViewRows::Slice(rows) => rows.len(),
            ViewRows::Shared { members, .. } | ViewRows::SharedWithOverrides { members, .. } => {
                members.len()
            }
        }
    }

    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    /// The caller's rows, when a caller passed them as a slice.
    pub(crate) fn as_slice(self) -> Option<&'a [DescriptorMachine]> {
        match self.rows {
            ViewRows::Slice(rows) => Some(rows),
            ViewRows::Shared { .. } | ViewRows::SharedWithOverrides { .. } => None,
        }
    }

    /// The bundle row family these rows come from, if a bundle shares them.
    pub(crate) fn family(self) -> Option<RowFamilyIdentity> {
        match self.rows {
            ViewRows::Slice(_) | ViewRows::SharedWithOverrides { .. } => None,
            ViewRows::Shared { family, .. } => Some(family.identity),
        }
    }

    /// The first row for `machine`, as `descriptor_machine` finds it.
    pub fn find(self, machine: MachineId) -> Option<&'a DescriptorMachine> {
        match self.rows {
            ViewRows::Slice(rows) => rows.iter().find(|row| row.id == machine),
            ViewRows::Shared { .. } | ViewRows::SharedWithOverrides { .. } => {
                self.shared_member(machine)
            }
        }
    }

    /// Whether `machine` has a unique row in this view without forcing
    /// lazy re-adaptation of an evicted `DescriptorMachine` row.
    pub(crate) fn contains_member(self, machine: MachineId) -> bool {
        match self.rows {
            ViewRows::Slice(rows) => {
                let mut matching = rows.iter().filter(|row| row.id == machine);
                matching.next().is_some() && matching.next().is_none()
            }
            ViewRows::Shared {
                machine_slots,
                members,
                ..
            }
            | ViewRows::SharedWithOverrides {
                machine_slots,
                members,
                ..
            } => machine_slots
                .slot(machine)
                .is_some_and(|slot| members_contains(members, slot)),
        }
    }

    /// The row for `machine` when exactly one row has that identity.
    pub fn unique(self, machine: MachineId) -> Option<&'a DescriptorMachine> {
        match self.rows {
            ViewRows::Slice(rows) => {
                let mut matching = rows.iter().filter(|row| row.id == machine);
                let row = matching.next()?;
                matching.next().is_none().then_some(row)
            }
            ViewRows::Shared { .. } | ViewRows::SharedWithOverrides { .. } => {
                self.shared_member(machine)
            }
        }
    }

    /// Whether both views read the very same rows.
    pub(crate) fn same_rows(self, other: Self) -> bool {
        match (self.rows, other.rows) {
            (ViewRows::Slice(left), ViewRows::Slice(right)) => std::ptr::eq(left, right),
            (
                ViewRows::Shared {
                    family: left_family,
                    members: left_members,
                    ..
                },
                ViewRows::Shared {
                    family: right_family,
                    members: right_members,
                    ..
                },
            ) => {
                std::ptr::eq(left_family, right_family) && std::ptr::eq(left_members, right_members)
            }
            (
                ViewRows::SharedWithOverrides {
                    family: left_family,
                    members: left_members,
                    override_cache: left_overrides,
                    ..
                },
                ViewRows::SharedWithOverrides {
                    family: right_family,
                    members: right_members,
                    override_cache: right_overrides,
                    ..
                },
            ) => {
                std::ptr::eq(left_family, right_family)
                    && std::ptr::eq(left_members, right_members)
                    && std::ptr::eq(left_overrides, right_overrides)
            }
            _ => false,
        }
    }

    /// The shared initial dataflow state cell for `machine` when this view reads
    /// from a bundle row family whose slot kind and type table match.
    pub(crate) fn entry_state_cell(
        self,
        machine: &DescriptorMachine,
        slot_kind: DescriptorSlotKind,
        types_len: usize,
    ) -> Option<&'a OnceLock<Option<crate::descriptors::dataflow::engine::State>>> {
        let (analyses, family, machine_slots, members, checked_provider_slots) = match self.rows {
            ViewRows::Shared {
                analyses,
                family,
                machine_slots,
                members,
            } => (analyses, family, machine_slots, members, None),
            ViewRows::SharedWithOverrides {
                analyses,
                family,
                machine_slots,
                members,
                checked_provider_slots,
                ..
            } => (
                analyses,
                family,
                machine_slots,
                members,
                Some(checked_provider_slots),
            ),
            ViewRows::Slice(_) => return None,
        };
        if family.slot_kind != slot_kind || family.types_len != types_len {
            return None;
        }
        let slot = machine_slots.slot(machine.id)?;
        if !members_contains(members, slot) {
            return None;
        }
        if checked_provider_slots.is_some_and(|mask| mask[slot]) {
            return None;
        }
        let row = family
            .by_slot
            .get(slot)?
            .get()
            .unwrap_or_else(|| analyses.shared_row(family.slot_kind, family, slot))
            .as_ref()
            .ok()?;
        std::ptr::eq(row.machine.as_ref(), machine).then_some(&row.entry_state)
    }

    fn shared_member(self, machine: MachineId) -> Option<&'a DescriptorMachine> {
        match self.rows {
            ViewRows::Shared {
                analyses,
                family,
                machine_slots,
                members,
            } => {
                let slot = machine_slots.slot(machine)?;
                if !members_contains(members, slot) {
                    return None;
                }
                family.adapted(slot).or_else(|| {
                    analyses
                        .shared_row(family.slot_kind, family, slot)
                        .as_ref()
                        .ok()
                        .map(|row| row.machine.as_ref())
                })
            }
            ViewRows::SharedWithOverrides {
                analyses,
                family,
                machine_slots,
                members,
                override_cache,
                checked_provider_slots,
            } => {
                let slot = machine_slots.slot(machine)?;
                if !members_contains(members, slot) {
                    return None;
                }
                if checked_provider_slots[slot] {
                    override_cache.adapted(slot).or_else(|| {
                        analyses
                            .write_frame_override_row(override_cache, slot)
                            .as_ref()
                            .ok()
                    })
                } else {
                    family.adapted(slot).or_else(|| {
                        analyses
                            .shared_row(family.slot_kind, family, slot)
                            .as_ref()
                            .ok()
                            .map(|row| row.machine.as_ref())
                    })
                }
            }
            ViewRows::Slice(_) => None,
        }
    }
}

// `members` is sorted ascending. Check endpoints and direct/offset probes
// first so full-module or contiguous closures avoid binary search.
#[inline]
fn members_contains(members: &[usize], slot: usize) -> bool {
    let Some(&first) = members.first() else {
        return false;
    };
    if slot <= first {
        return slot == first;
    }
    let last_index = members.len() - 1;
    let last = members[last_index];
    if slot >= last {
        return slot == last;
    }
    if last_index <= 1 {
        return false;
    }
    if members.get(slot) == Some(&slot) {
        return true;
    }
    let offset = slot - first;
    if members.get(offset) == Some(&slot) {
        return true;
    }
    members[1..last_index].binary_search(&slot).is_ok()
}

impl<'a> From<&'a [DescriptorMachine]> for DescriptorRowView<'a> {
    fn from(rows: &'a [DescriptorMachine]) -> Self {
        Self {
            rows: ViewRows::Slice(rows),
        }
    }
}

impl<'a> From<&'a Vec<DescriptorMachine>> for DescriptorRowView<'a> {
    fn from(rows: &'a Vec<DescriptorMachine>) -> Self {
        rows.as_slice().into()
    }
}

impl<'a, const N: usize> From<&'a [DescriptorMachine; N]> for DescriptorRowView<'a> {
    fn from(rows: &'a [DescriptorMachine; N]) -> Self {
        rows.as_slice().into()
    }
}

impl<'a> From<&'a DescriptorRows<'a>> for DescriptorRowView<'a> {
    fn from(rows: &'a DescriptorRows<'a>) -> Self {
        match rows {
            DescriptorRows::Shared {
                analyses,
                family,
                machine_slots,
                members,
            } => Self {
                rows: ViewRows::Shared {
                    analyses,
                    family,
                    machine_slots,
                    members,
                },
            },
            DescriptorRows::Owned(rows) => rows.into(),
        }
    }
}

/// Machines one closure reached, as positions in `module.machines`, and the
/// call targets it named that the module does not declare.
struct ReachedMachines {
    /// Ascending, so in module order.
    slots: Vec<usize>,
    /// Ascending and without repeats.
    missing: Vec<MachineId>,
}

/// Everything derived from one immutable module that several checks read.
/// See the module documentation for what may be shared.
pub struct ModuleAnalyses<'m> {
    pub(crate) nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
    tracks_native_addresses: bool,
    module: &'m TerminalModule,
    machine_slots: MachineSlots,
    // Borrowed rows belong to this module. Rebinding a reusable bundle
    // must start with an empty index, even when machine IDs are unchanged.
    qualification_changes: OnceLock<crate::structural_qualifications::MachineChangesIndex>,
    zeroed_cases: ZeroedCases<'m>,
    /// Positions of bodies that contain a dynamic call, ascending.
    tiles: ModuleSummaryTable,
    dynamic_slots: OnceLock<Arc<[usize]>>,
    clause_operations: OnceLock<Result<crate::closed_conformances::ClauseOperations, &'static str>>,
    rows: [OnceLock<DescriptorRowFamily>; SLOT_KINDS],
    /// Borrowed-storage dataflow summaries, shared by the analyses this bundle
    /// builds over its borrowed-storage family. Built on the first such
    /// analysis. Family-backed tables match by `RowFamilyIdentity`, so they
    /// carry `'static` empty slices and keep `ModuleAnalyses<'m>` covariant.
    descriptor_summaries: OnceLock<ModuleSummaries<'static>>,
    /// Which calls may run while an owned value is out of borrowed storage,
    /// shared by every affine walk over the module. The tables fill on the
    /// first call inside an open window.
    pub(crate) fences: crate::plain_affine::CallFences<'m>,
    /// Whether the module's type permissions keep every nested ownership
    /// obligation, checked by the first affine walk that needs it.
    pub(crate) type_permissions: crate::plain_affine::TypePermissions,
    /// Module-wide claim type roster and per-type claim path tables shared across
    /// all affine walks over this module.
    pub(crate) claim_catalogue:
        OnceLock<Result<crate::plain_affine::SharedClaimCatalogue, crate::plain_affine::Error>>,
    /// The callable values of every machine with no boundary body selected.
    /// Each binding set reads them through `bound_callable_values`.
    callable_values: OnceLock<Result<CallableValueRows, CallableValuePreparationError>>,
    /// The instantiated field and call types for each verified package use.
    package_sites: OnceLock<Result<crate::packages::CheckedPackageSites, &'static str>>,
    /// Indexed `module.proofs.assembly_linear_disposals` rows sorted by `MachineId`.
    pub(crate) assembly_disposals: OnceLock<Arc<[(MachineId, usize)]>>,
    /// Pass-1 precomputed structural layout property bitmasks (`TYF_NO_PADDING`,
    /// `TYF_ALL_BITS_VALID`, `TYF_HAS_BORROWED_STORAGE`) indexed by dense
    /// declaration slot.
    layout_properties: OnceLock<crate::StructuralLayoutProperties>,
    /// Per-machine flag indexed by `module.machines` position: whether a callee
    /// accepts a writable parameter that can retain stored references.
    callee_may_store: OnceLock<Arc<[bool]>>,
    /// Cached module-wide check for `contains_access_carrier_in_analyses`: true
    /// when any structural type uses `AccessView`/`Accessor` storage or names a
    /// missing child declaration (preserving fail-closed `true` on incomplete graphs).
    has_access_storage_or_missing_child: OnceLock<bool>,
    access_carrier_types: OnceLock<Box<[bool]>>,
    claim_roster: OnceLock<Result<crate::owned_structure::ClaimRoster, ()>>,
    unsafe_write_services: OnceLock<[Option<semantic_vocabulary::ServiceId>; 2]>,
    domain_index: OnceLock<domain_index::StructuralDomainTables>,
    boundary_providers: OnceLock<BoundaryProviderIndex>,
    ingress_scalar_premises: Option<Arc<[bool]>>,
    membership_headers: OnceLock<
        Result<
            crate::membership_facts::PreparedMembershipHeaders,
            crate::membership_facts::MembershipError,
        >,
    >,
    shared_dispositions: OnceLock<Arc<crate::plain_affine::SharedDispositions>>,
    domain_whole_restoration_flags: OnceLock<Arc<[u8]>>,
}

/// Owned, lifetime-free caches detached from a `ModuleAnalyses` so a caller
/// editing a few machine bodies in place can rebind them to the updated module
/// and invalidate only the edited machines' adapted descriptor rows.
pub struct ReusableModuleAnalyses {
    tracks_native_addresses: bool,
    structural_domains_len: usize,
    machine_slots: MachineSlots,
    zeroed_cases: ReusableZeroedCases,
    tiles: ModuleSummaryTable,
    dynamic_slots: OnceLock<Arc<[usize]>>,
    rows: [OnceLock<DescriptorRowFamily>; SLOT_KINDS],
    descriptor_summaries: Option<crate::descriptors::dataflow::module_summaries::ReusableSummaries>,
    fences: crate::plain_affine::ReusableCallFences,
    type_permissions: crate::plain_affine::TypePermissions,
    claim_catalogue:
        OnceLock<Result<crate::plain_affine::SharedClaimCatalogue, crate::plain_affine::Error>>,
    clause_operations: OnceLock<Result<crate::closed_conformances::ClauseOperations, &'static str>>,
    callable_values: OnceLock<Result<CallableValueRows, CallableValuePreparationError>>,
    package_sites: OnceLock<Result<crate::packages::CheckedPackageSites, &'static str>>,
    assembly_disposals: OnceLock<Arc<[(MachineId, usize)]>>,
    layout_properties: OnceLock<crate::StructuralLayoutProperties>,
    callee_may_store: OnceLock<Arc<[bool]>>,
    has_access_storage_or_missing_child: OnceLock<bool>,
    access_carrier_types: OnceLock<Box<[bool]>>,
    claim_roster: OnceLock<Result<crate::owned_structure::ClaimRoster, ()>>,
    unsafe_write_services: OnceLock<[Option<semantic_vocabulary::ServiceId>; 2]>,
    domain_index: OnceLock<domain_index::StructuralDomainTables>,
    ingress_scalar_premises: Option<Arc<[bool]>>,
    membership_headers: OnceLock<
        Result<
            crate::membership_facts::PreparedMembershipHeaders,
            crate::membership_facts::MembershipError,
        >,
    >,
    shared_dispositions: OnceLock<Arc<crate::plain_affine::SharedDispositions>>,
    domain_whole_restoration_flags: OnceLock<Arc<[u8]>>,
}

impl ReusableModuleAnalyses {
    /// True when `module` matches the exact machine count, machine ID at every
    /// slot, structural-type count, and structural-domain count recorded when
    /// this reusable bundle was detached.
    pub fn matches(&self, module: &TerminalModule) -> bool {
        if module.machines.len() != self.machine_slots.by_id.len()
            || module.types.structural_types.len() != self.zeroed_cases.has_cases.len()
            || module.types.structural_domains.len() != self.structural_domains_len
        {
            return false;
        }
        if self.machine_slots.first_non_dense.is_none() {
            module
                .machines
                .iter()
                .enumerate()
                .all(|(slot, machine)| machine.id.get() == slot as u64 + 1)
        } else {
            self.machine_slots.by_id.iter().all(|&(machine_id, slot)| {
                module
                    .machines
                    .get(slot)
                    .is_some_and(|machine| machine.id == machine_id)
            })
        }
    }

    /// True when dynamic-call discovery already ran and confirmed zero dynamic
    /// calls across the module.
    pub fn has_no_dynamic_calls(&self) -> bool {
        self.dynamic_slots
            .get()
            .is_some_and(|slots| slots.is_empty())
    }

    /// Drops heavy adapted `DescriptorMachine` rows and `ValidatedGraph`s while
    /// keeping `ModuleSummaries`, `callees_by_slot`, `CallFences`,
    /// `ClaimCatalogue`, and all module indices warm for subsequent waves.
    pub fn evict_descriptor_rows(&mut self) {
        for family in &mut self.rows {
            if let Some(family) = family.get_mut() {
                family.evict_rows();
            }
        }
        if let Some(summaries) = self.descriptor_summaries.as_mut() {
            summaries.evict_validated_graphs();
        }
    }

    /// Evicts adapted `DescriptorMachine` rows and `ValidatedGraph`s only for
    /// completed machine slots whose remaining caller count reached zero,
    /// avoiding any re-adaptation while keeping wave memory bounded.
    pub fn evict_slots(&mut self, slots: &[usize]) {
        if slots.is_empty() {
            return;
        }
        for family in &mut self.rows {
            if let Some(family) = family.get_mut() {
                family.evict_slots(slots);
            }
        }
        if let Some(summaries) = self.descriptor_summaries.as_mut() {
            summaries.evict_validated_graphs_for_slots(slots);
        }
    }

    /// Evicts adapted `DescriptorMachine` rows only when total resident rows
    /// across families exceed `max_rows`, bounding wave RAM while keeping small
    /// modules and hot callees warm across consecutive waves.
    pub fn evict_descriptor_rows_if_over(&mut self, max_rows: usize) {
        let populated: usize = self
            .rows
            .iter()
            .filter_map(|family| family.get().map(DescriptorRowFamily::populated_rows))
            .sum();
        if populated > max_rows {
            self.evict_descriptor_rows();
        }
    }

    /// Extracts the adapted borrowed-storage descriptor row and optional
    /// dataflow summary for `slot` when the detached bundle had no dynamic calls
    /// and the slot's machine identity matches `machine_id`.
    pub fn take_borrowed_storage_semantics(
        &mut self,
        slot: usize,
        machine_id: MachineId,
    ) -> Option<BorrowedStorageMachineSemantics> {
        if self
            .dynamic_slots
            .get()
            .is_some_and(|slots| !slots.is_empty())
        {
            return None;
        }
        let family = self.rows[kind_index(DescriptorSlotKind::BorrowedStorage)].get_mut()?;
        let cell = family.by_slot.get_mut(slot)?;
        let matches = cell
            .get()
            .and_then(|res| res.as_ref().ok())
            .is_some_and(|shared| shared.machine.as_ref().id == machine_id);
        if !matches {
            return None;
        }
        let Ok(shared) = cell.take()? else {
            return None;
        };
        let row = shared.machine;
        let callees = shared.callees;
        let summary = self
            .descriptor_summaries
            .as_ref()
            .and_then(|summaries| summaries.extract_published(machine_id));
        Some(BorrowedStorageMachineSemantics {
            tracks_native_addresses: self.tracks_native_addresses,
            machine_id,
            row,
            callees,
            summary,
        })
    }
}

pub(crate) fn resolve_unsafe_write_services(
    module: &TerminalModule,
) -> [Option<semantic_vocabulary::ServiceId>; 2] {
    use semantic_vocabulary::dependency_reach::UnsafeAtom::{
        BorrowMutabilityUpgrade, RawMemoryWrite,
    };
    [
        module
            .core_unsafe_service(BorrowMutabilityUpgrade)
            .ok()
            .map(|row| row.id),
        module
            .core_unsafe_service(RawMemoryWrite)
            .ok()
            .map(|row| row.id),
    ]
}

fn machine_needs_ingress_scalar_premises(
    machine: &TerminalMachine,
    body: body_cursor::MachineBodyRef<'_>,
    type_index: &StructuralTypeIndex<'_>,
    domain_index: &StructuralDomainIndex<'_>,
    observes_evidence: bool,
    has_packages: bool,
    package_sites: Option<&crate::packages::CheckedPackageSites>,
) -> bool {
    use semantic_vocabulary::ScalarType;
    use terminal_psi::{OperationKind, StructuralAccess, Terminator};

    if observes_evidence {
        return true;
    }
    let has_bool_param_and_structural_result = machine.result.structural().is_some()
        && machine
            .parameters
            .iter()
            .any(|parameter| parameter.scalar_type.is_boolean());
    let mut has_conditional = false;
    if machine
        .parameters
        .iter()
        .any(|parameter| matches!(parameter.scalar_type, ScalarType::Callable(_)))
    {
        return true;
    }
    for block_slot in 0..body.len() {
        if body
            .block_parameters(block_slot)
            .iter()
            .any(|parameter| matches!(parameter.scalar_type, ScalarType::Callable(_)))
        {
            return true;
        }
        let is_conditional = if let Some((_, term_row)) = body.slab_term_row(block_slot) {
            term_row.term_tag() == Some(terminal_psi::machines::body_slab::TermTag::Conditional)
        } else {
            matches!(
                &*body.terminator_at(block_slot),
                Terminator::Conditional { .. }
            )
        };
        if is_conditional {
            has_conditional = true;
            if has_bool_param_and_structural_result {
                return true;
            }
        }
        for op_index in 0..body.block_op_count(block_slot) {
            let operation = body.op_at(block_slot, op_index);
            if operation
                .result
                .scalar_ref()
                .is_some_and(|result| matches!(result.scalar_type, ScalarType::Callable(_)))
            {
                return true;
            }
            match &operation.kind {
                OperationKind::MoveStructuralValue { source } => {
                    if has_packages
                        && !package_sites.is_some_and(|sites| {
                            sites
                                .projected_structural_type(machine.id, operation.id)
                                .is_none()
                        })
                    {
                        return true;
                    }
                    if let Some(result) = operation.result.structural()
                        && (!result.qualifications.is_empty()
                            || !result.projected_qualifications.is_empty())
                    {
                        let same_owned_static = source.access == StructuralAccess::Owned
                            && !machine.structural_parameter(source.place).is_some_and(
                                |parameter| parameter.access != StructuralAccess::Owned,
                            )
                            && !(0..body.len()).any(|candidate_slot| {
                                body.block_structural_parameters(candidate_slot).iter().any(
                                    |parameter| {
                                        parameter.place == source.place
                                            && parameter.access != StructuralAccess::Owned
                                    },
                                )
                            })
                            && machine
                                .structural_place_type(source.place)
                                .and_then(|root| {
                                    crate::static_projection_tip(type_index, root, &source.path)
                                })
                                .is_some_and(|selected| selected.id == result.structural_type);
                        let all_simple_unrouted = same_owned_static
                            && result
                                .qualifications
                                .iter()
                                .chain(
                                    result
                                        .projected_qualifications
                                        .iter()
                                        .map(|row| &row.domain),
                                )
                                .all(|&domain_id| {
                                    domain_index.is_unrouted_well_formed(domain_id)
                                        && !domain_index.is_byte_carrier_domain(domain_id)
                                        && domain_index.unique(domain_id).is_some_and(
                                            |(_, decl)| {
                                                decl.content_projection.is_none()
                                                    && decl.predicate.is_none()
                                            },
                                        )
                                });
                        if !all_simple_unrouted {
                            return true;
                        }
                    }
                }
                OperationKind::TransformContent { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. } => return true,
                OperationKind::StructuralLeafCopy { .. }
                    if operation.result.structural().is_some_and(|result| {
                        !result.qualifications.is_empty()
                            || !result.projected_qualifications.is_empty()
                    }) =>
                {
                    return true;
                }
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::AtomicFence { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. } => {}
            }
        }
    }
    has_bool_param_and_structural_result && has_conditional
}

impl<'m> ModuleAnalyses<'m> {
    pub fn type_index(&self) -> &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'m> {
        self.zeroed_cases.types()
    }

    pub fn domain_index(&self) -> StructuralDomainIndex<'_> {
        let tables = self.domain_index.get_or_init(|| {
            domain_index::StructuralDomainTables::new(
                &self.module.types.structural_domains,
                self.type_index(),
            )
        });
        StructuralDomainIndex::from_tables(&self.module.types.structural_domains, tables)
    }

    pub fn boundary_providers(&self) -> &BoundaryProviderIndex {
        self.boundary_providers
            .get_or_init(|| BoundaryProviderIndex::new(self.module, &self.machine_slots))
    }

    /// Pass-1 precomputed structural layout property bitmasks for every
    /// declaration in the module, initialized once on first demand.
    pub fn layout_properties(&self) -> &crate::StructuralLayoutProperties {
        self.layout_properties.get_or_init(|| {
            crate::StructuralLayoutProperties::precompute(self.module, self.type_index())
        })
    }

    /// An independent write-frame check cannot rely on scalar premises or a
    /// selected provider body. Keep its rows and summaries separate from
    /// ordinary ownership analysis, including across dynamic calls.
    pub(crate) fn for_write_frames(
        module: &'m TerminalModule,
    ) -> Result<Self, DescriptorGraphError> {
        let analyses = Self::new(module)?;
        // Calls with no storage operands may have no descriptor edges.
        // Validate declared targets before projecting their storage effects,
        // including terminator calls and cleanup actions outside the wave.
        if let Some(missing) = module
            .machines
            .iter()
            .flat_map(TerminalMachine::module_invocations)
            .map(|call| call.inputs.callee)
            .filter(|&target| analyses.machine_slots.slot(target).is_none())
            .min()
        {
            return Err(DescriptorGraphError::MissingOrAmbiguousMachine(missing));
        }
        let kind = DescriptorSlotKind::BorrowedStorage;
        analyses.rows[kind_index(kind)].get_or_init(|| {
            let mut family = DescriptorRowFamily::new(
                kind,
                module.types.structural_types.len(),
                module.machines.len(),
            );
            family.write_frames_only = true;
            family
        });
        Ok(analyses)
    }

    pub(crate) fn write_frames_only(&self) -> bool {
        self.family(DescriptorSlotKind::BorrowedStorage)
            .write_frames_only
    }

    /// A request may select a single owner, but an independent frame check
    /// still rejects an undeclared target anywhere in the supplied module.
    /// Keep only the validated edge lists between batches.
    pub(crate) fn validate_write_frame_targets(
        &mut self,
        width: usize,
        unreadable: &impl Fn(
            DescriptorGraphError,
        ) -> Result<(), crate::borrowed_storage::WriteFrameError>,
    ) -> Result<(), crate::borrowed_storage::WriteFrameError> {
        use crate::borrowed_storage::WriteFrameError;
        let kind = DescriptorSlotKind::BorrowedStorage;
        let mut missing = None;
        let count = self.module.machines.len();
        for start in (0..count).step_by(width) {
            let end = (start + width).min(count);
            let family = self.family(kind);
            self.prepare_root_rows(kind, family, start..end);
            for slot in start..end {
                let machine = &self.module.machines[slot];
                if machine.id.get() != slot as u64 + 1 {
                    return Err(WriteFrameError {
                        machine: Some(machine.id),
                        detail: "write-frame machines are not at their declared positions",
                    });
                }
                match self.shared_row(kind, family, slot) {
                    Ok(row) => {
                        for &callee in row.callees.iter() {
                            if callee.get() > count as u64 {
                                missing = Some(
                                    missing.map_or(callee, |prior: MachineId| prior.min(callee)),
                                );
                            }
                        }
                    }
                    Err(DescriptorGraphError::MissingOrAmbiguousMachine(machine)) => {
                        return Err(WriteFrameError {
                            machine: Some(*machine),
                            detail: "write frame has no unique machine",
                        });
                    }
                    Err(
                        error @ (DescriptorGraphError::IncompleteMachine { .. }
                        | DescriptorGraphError::InexactReferenceBacking { .. }),
                    ) => unreadable(*error)?,
                }
            }
            if count > width {
                self.evict_descriptor_rows();
            }
        }
        if let Some(machine) = missing {
            return Err(WriteFrameError {
                machine: Some(machine),
                detail: "write frame has no unique machine",
            });
        }
        Ok(())
    }

    /// Refuses a module that declares one machine identity twice.
    pub fn new_for_storage(
        module: &'m TerminalModule,
        parallel: bool,
    ) -> Result<Self, DescriptorGraphError> {
        let mut analyses = Self::new(module)?;
        analyses.prepare_tiles(parallel);
        analyses.ingress_scalar_premises = Some(
            (0..module.machines.len())
                .map(|slot| {
                    analyses
                        .tiles
                        .get(slot)
                        .expect("storage tile")
                        .scalar_premises_needed()
                })
                .collect(),
        );
        Ok(analyses)
    }
    pub fn new(module: &'m TerminalModule) -> Result<Self, DescriptorGraphError> {
        let machine_slots = MachineSlots::new(module)?;
        Ok(Self {
            nominal_calls: &[],
            tracks_native_addresses: body_cursor::module_tracks_native_addresses(module),
            module,
            machine_slots,
            qualification_changes: OnceLock::new(),
            zeroed_cases: ZeroedCases::new(&module.types.structural_types),
            tiles: ModuleSummaryTable::default(),
            dynamic_slots: OnceLock::new(),
            clause_operations: OnceLock::new(),
            rows: Default::default(),
            descriptor_summaries: OnceLock::new(),
            fences: if module.wave_bodies.slabs().len() == 1 {
                crate::plain_affine::CallFences::new_slab(
                    module,
                    &module.wave_bodies.slabs()[0],
                    module.wave_bodies.spans(),
                )
            } else {
                crate::plain_affine::CallFences::new(module)
            },
            type_permissions: crate::plain_affine::TypePermissions::new(),
            claim_catalogue: OnceLock::new(),
            callable_values: OnceLock::new(),
            package_sites: OnceLock::new(),
            assembly_disposals: OnceLock::new(),
            layout_properties: OnceLock::new(),
            callee_may_store: OnceLock::new(),
            has_access_storage_or_missing_child: OnceLock::new(),
            access_carrier_types: OnceLock::new(),
            claim_roster: OnceLock::new(),
            unsafe_write_services: OnceLock::new(),
            domain_index: OnceLock::new(),
            boundary_providers: OnceLock::new(),
            ingress_scalar_premises: None,
            membership_headers: OnceLock::new(),
            shared_dispositions: OnceLock::new(),
            domain_whole_restoration_flags: OnceLock::new(),
        })
    }

    /// Ingress-only constructor that enables scalar-premise tables only for
    /// machines that may consume payload histories, evidence calls, boolean
    /// `call_inputs` specialization, or `callable_values` tracking.
    pub fn new_for_ingress(module: &'m TerminalModule) -> Result<Self, DescriptorGraphError> {
        let mut analyses = Self::new(module)?;
        let mut observing_callers = arena::IdSet::<MachineId>::new();
        for call in &module.proofs.proof_output_calls {
            if call.runtime_call.is_some() {
                observing_callers.insert(call.caller);
            }
        }
        let has_packages = !module.execution.packages.schemas.is_empty();
        let package_sites = if has_packages {
            analyses.package_sites().ok()
        } else {
            None
        };
        let type_index = analyses.type_index();
        let domain_index = analyses.domain_index();
        let flags: Vec<bool> =
            if module.machines.len() >= 256 && worker_budget::current_workers() > 1 {
                use worker_budget::prelude::*;
                module
                    .machines
                    .par_iter()
                    .enumerate()
                    .map(|(slot, machine)| {
                        machine_needs_ingress_scalar_premises(
                            machine,
                            body_cursor::MachineBodyRef::from_module(module, slot),
                            type_index,
                            &domain_index,
                            observing_callers.contains(machine.id),
                            has_packages,
                            package_sites,
                        )
                    })
                    .collect()
            } else {
                module
                    .machines
                    .iter()
                    .enumerate()
                    .map(|(slot, machine)| {
                        machine_needs_ingress_scalar_premises(
                            machine,
                            body_cursor::MachineBodyRef::from_module(module, slot),
                            type_index,
                            &domain_index,
                            observing_callers.contains(machine.id),
                            has_packages,
                            package_sites,
                        )
                    })
                    .collect()
            };
        analyses.ingress_scalar_premises = Some(Arc::from(flags));
        Ok(analyses)
    }

    pub(crate) fn unsafe_write_services(&self) -> [Option<semantic_vocabulary::ServiceId>; 2] {
        *self
            .unsafe_write_services
            .get_or_init(|| resolve_unsafe_write_services(self.module))
    }

    pub fn with_nominal_calls(
        mut self,
        rows: &'m [terminal_psi::generic_calls::NominalCallType],
    ) -> Self {
        self.nominal_calls = rows;
        self
    }

    /// Seeds pre-verified closed-prelude borrowed-storage descriptor rows and
    /// dataflow summaries into this bundle before any closure query runs.
    ///
    /// Caller guarantees that every seeded slot belongs to a closed sub-DAG
    /// whose bodies, referenced declarations, and module environment matched
    /// the recording activation bit-for-bit. Fails closed (skips seeding) if
    /// nominal calls, dynamic calls, native-address tracking, or dense machine
    /// identities differ.
    pub fn seed_borrowed_storage_semantics(
        &self,
        entries: &[(usize, BorrowedStorageMachineSemantics)],
    ) {
        if entries.is_empty() || !self.nominal_calls.is_empty() || !self.has_no_dynamic_calls() {
            return;
        }
        let family = self.family(DescriptorSlotKind::BorrowedStorage);
        let mut has_any_summary = false;
        for (slot, entry) in entries {
            if entry.tracks_native_addresses != self.tracks_native_addresses {
                continue;
            }
            let Some(live_machine) = self.module.machines.get(*slot) else {
                continue;
            };
            if live_machine.id != entry.machine_id {
                continue;
            }
            if let Some(cell) = family.by_slot.get(*slot) {
                let _ = family
                    .callees_by_slot
                    .get(*slot)
                    .map(|callees_cell| callees_cell.set(Ok(Arc::clone(&entry.callees))));
                let estimated_bytes = estimate_descriptor_machine_bytes(&entry.row);
                let _ = cell.set(Ok(SharedRow {
                    machine: Arc::clone(&entry.row),
                    callees: Arc::clone(&entry.callees),
                    entry_state: OnceLock::new(),
                    estimated_bytes,
                }));
                if entry.summary.is_some() {
                    has_any_summary = true;
                }
            }
        }
        if has_any_summary {
            let descriptor_summaries = self
                .descriptor_summaries
                .get_or_init(|| ModuleSummaries::for_family(self.module, family.identity));
            for (slot, entry) in entries {
                if entry.tracks_native_addresses != self.tracks_native_addresses {
                    continue;
                }
                if self
                    .module
                    .machines
                    .get(*slot)
                    .is_some_and(|machine| machine.id == entry.machine_id)
                    && let Some(summary) = &entry.summary
                {
                    descriptor_summaries.seed_published(entry.machine_id, summary.clone());
                }
            }
        }
    }

    /// Pre-seeds call edges, published summaries, and write-frame metadata for
    /// every `pure_scalar_tile` slot into the shared `BorrowedStorage` family
    /// and `ModuleSummaries` table without adapting any `DescriptorMachine`.
    ///
    /// Fails closed (does nothing) if the module contains dynamic calls, is in
    /// write-frames-only validation mode, or does not have prepared tiles.
    pub fn seed_pure_scalar_tile_summaries(&self) {
        if !self.has_no_dynamic_calls() || self.write_frames_only() || self.tiles.get(0).is_none() {
            return;
        }
        let has_any = (0..self.module.machines.len()).any(|slot| {
            self.tiles
                .get(slot)
                .is_some_and(MachineSummary::is_pure_scalar_tile)
        });
        if !has_any {
            return;
        }
        use crate::descriptors::dataflow::engine::{
            EffectObservations, ResultObservations, StorageFrame, Summary,
        };
        use crate::descriptors::dataflow::module_summaries::{
            CalleeWriteFrameMeta, PublishedSummary,
        };
        let family = self.family(DescriptorSlotKind::BorrowedStorage);
        let summaries = self
            .descriptor_summaries
            .get_or_init(|| ModuleSummaries::for_family(self.module, family.identity));
        let empty_callees: Arc<[MachineId]> = Arc::from([]);
        let empty_frame = Arc::new(Some(Vec::new()));
        let empty_summary = Arc::new(Summary {
            result: ResultObservations::Observed {
                slots: None,
                contents: Vec::new(),
                unknown: Vec::new(),
            },
            result_cases: Default::default(),
            effects: EffectObservations::Observed(Vec::new()),
            invalidates_contents: false,
            storage_frame: StorageFrame::default(),
        });
        let unsafe_write_services = self.unsafe_write_services();
        for (slot, machine) in self.module.machines.iter().enumerate() {
            if !self
                .tiles
                .get(slot)
                .is_some_and(MachineSummary::is_pure_scalar_tile)
            {
                continue;
            }
            if let Some(cell) = family.callees_by_slot.get(slot) {
                let _ = cell.set(Ok(Arc::clone(&empty_callees)));
            }
            let reach = machine.contract.published_service_ceiling.as_slice();
            let no_native_write_reach = if reach.is_empty() {
                true
            } else {
                !unsafe_write_services
                    .into_iter()
                    .flatten()
                    .any(|service_id| reach.binary_search(&service_id).is_ok())
            };
            summaries.publish_precise_write_frame(
                machine.id,
                Arc::clone(&empty_frame),
                CalleeWriteFrameMeta {
                    typed_memory: true,
                    no_native_write_reach,
                    parameters: Box::default(),
                },
            );
            summaries.record_typed_storage_status(machine.id, true);
            summaries.record_empty_interface_body_status(machine.id, true);
            summaries.seed_published(
                machine.id,
                PublishedSummary {
                    summary: Arc::clone(&empty_summary),
                    callees: Arc::clone(&empty_callees),
                    height: None,
                },
            );
        }
    }

    /// Checks once whether the module's structural type permissions are valid
    /// so Stage 05b storage planning can pre-settle `pure_scalar_tile` slots
    /// without masking a module-level `StructuralTypeDeclaration` error.
    pub fn pure_scalar_type_permissions_ok(&self, probe_slot: usize) -> bool {
        if self.module.types.structural_types.is_empty() {
            return true;
        }
        if let Some(cached) = self.type_permissions.get() {
            return cached.is_ok();
        }
        let Some(machine) = self.module.machines.get(probe_slot) else {
            return false;
        };
        self.affine(machine.id)
            .and_then(|walk| walk.plan_for_publication(false))
            .is_ok()
    }

    /// Drops heavy adapted `DescriptorMachine` rows and `ValidatedGraph`s
    /// between waves while keeping `ModuleSummaries`, `callees_by_slot`,
    /// `CallFences`, `ClaimCatalogue`, and all module indices intact.
    pub fn evict_descriptor_rows(&mut self) {
        for family in &mut self.rows {
            if let Some(family) = family.get_mut() {
                family.evict_rows();
            }
        }
        if let Some(summaries) = self.descriptor_summaries.get_mut() {
            summaries.evict_validated_graphs();
        }
    }

    /// Retain the pre-receipt provider effects once, until the owning slot
    /// changes. This lets every adapted row go before the next wave.
    pub fn evict_storage_wave(&mut self) {
        for family in self.rows.iter_mut().filter_map(OnceLock::get_mut) {
            if family.slot_kind != DescriptorSlotKind::BorrowedStorage {
                family.evict_rows();
                continue;
            }
            if family.provider_checks.is_empty() {
                family.provider_checks = (0..family.by_slot.len()).map(|_| None).collect();
            }
            for (cell, checks) in family.by_slot.iter_mut().zip(&mut family.provider_checks) {
                if let Some(Ok(row)) = cell.take()
                    && checks.is_none()
                {
                    *checks = Some(provider_frame_checks(&row.machine).collect());
                }
            }
        }
        if let Some(summaries) = self.descriptor_summaries.get_mut() {
            summaries.evict_validated_graphs();
        }
    }

    pub(crate) fn warm_borrowed_storage_slots(&self) -> Vec<bool> {
        self.family(DescriptorSlotKind::BorrowedStorage)
            .by_slot
            .iter()
            .map(|cell| cell.get().is_some())
            .collect()
    }

    /// Discard the borrowed-storage workspace of the completed frame wave.
    /// Other row families, validated call edges, and published summaries live on.
    pub(crate) fn evict_borrowed_storage_slots(&mut self, slots: &[usize]) {
        if let Some(family) = self.rows[kind_index(DescriptorSlotKind::BorrowedStorage)].get_mut() {
            family.evict_slots(slots);
        }
        if let Some(summaries) = self.descriptor_summaries.get_mut() {
            summaries.evict_validated_graphs_for_slots(slots);
        }
    }

    /// Total estimated bytes of adapted `DescriptorMachine` rows currently
    /// resident across all row families in this bundle.
    pub fn resident_descriptor_bytes(&self) -> usize {
        self.rows
            .iter()
            .filter_map(|family| family.get().map(DescriptorRowFamily::resident_bytes))
            .sum()
    }

    /// Evicts completed storage slots while preserving `provider_checks`,
    /// `callees_by_slot`, and `ModuleSummaries` for still-live callees.
    pub fn evict_storage_slots(&mut self, slots: &[usize]) {
        if slots.is_empty() {
            return;
        }
        for family in self.rows.iter_mut().filter_map(OnceLock::get_mut) {
            family.evict_storage_slots(slots);
        }
        if let Some(summaries) = self.descriptor_summaries.get_mut() {
            summaries.evict_validated_graphs_for_slots(slots);
        }
    }

    /// Trims resident descriptor rows down to `target_bytes`, prioritizing
    /// slots with `remaining_uses == 0`, and returns the evicted slot indices.
    pub fn evict_storage_to_budget(
        &mut self,
        target_bytes: usize,
        remaining_uses: &[u32],
    ) -> Vec<usize> {
        let mut evicted_borrowed = Vec::new();
        for family in self.rows.iter_mut().filter_map(OnceLock::get_mut) {
            if family.slot_kind == DescriptorSlotKind::BorrowedStorage {
                evicted_borrowed = family.evict_to_byte_budget(target_bytes, remaining_uses);
            } else {
                family.evict_rows();
            }
        }
        if !evicted_borrowed.is_empty()
            && let Some(summaries) = self.descriptor_summaries.get_mut()
        {
            summaries.evict_validated_graphs_for_slots(&evicted_borrowed);
        }
        evicted_borrowed
    }

    /// Trims resident descriptor rows to 75% of [`WARM_DESCRIPTOR_ROW_BYTES`]
    /// only when resident bytes exceed [`WARM_DESCRIPTOR_ROW_BYTES`].
    pub fn evict_storage_if_over_budget(&mut self) {
        if self.resident_descriptor_bytes() > WARM_DESCRIPTOR_ROW_BYTES {
            let _ = self.evict_storage_to_budget(WARM_DESCRIPTOR_ROW_BYTES * 3 / 4, &[]);
        }
    }

    /// Evicts adapted `DescriptorMachine` rows only when total resident rows
    /// across families exceed `max_rows`.
    pub fn evict_descriptor_rows_if_over(&mut self, max_rows: usize) {
        let populated: usize = self
            .rows
            .iter()
            .filter_map(|family| family.get().map(DescriptorRowFamily::populated_rows))
            .sum();
        if populated > max_rows {
            self.evict_descriptor_rows();
        }
    }

    /// Detach the lifetime-free caches before mutating specific machine bodies.
    pub fn into_reusable(self) -> ReusableModuleAnalyses {
        ReusableModuleAnalyses {
            tracks_native_addresses: self.tracks_native_addresses,
            structural_domains_len: self.module.types.structural_domains.len(),
            machine_slots: self.machine_slots,
            zeroed_cases: self.zeroed_cases.into_reusable(),
            tiles: self.tiles,
            dynamic_slots: self.dynamic_slots,
            rows: self.rows,
            descriptor_summaries: self
                .descriptor_summaries
                .into_inner()
                .map(ModuleSummaries::into_reusable),
            fences: self.fences.into_reusable(),
            type_permissions: self.type_permissions,
            claim_catalogue: self.claim_catalogue,
            clause_operations: self.clause_operations,
            callable_values: self.callable_values,
            package_sites: self.package_sites,
            assembly_disposals: self.assembly_disposals,
            layout_properties: self.layout_properties,
            callee_may_store: self.callee_may_store,
            has_access_storage_or_missing_child: self.has_access_storage_or_missing_child,
            access_carrier_types: self.access_carrier_types,
            claim_roster: self.claim_roster,
            unsafe_write_services: self.unsafe_write_services,
            domain_index: self.domain_index,
            ingress_scalar_premises: self.ingress_scalar_premises,
            membership_headers: self.membership_headers,
            shared_dispositions: self.shared_dispositions,
            domain_whole_restoration_flags: self.domain_whole_restoration_flags,
        }
    }

    /// Rebind detached caches to an unchanged `module` without invalidating
    /// rows, rescanning `CallFences`, or eagerly rebuilding the sorted machine
    /// `roster`. Preserves warm `BorrowedStorage` callee summaries and fails
    /// closed to [`Self::new`] if the module's length or machine IDs mismatch.
    pub fn from_reusable_immutable(
        module: &'m TerminalModule,
        carried: ReusableModuleAnalyses,
    ) -> Result<Self, DescriptorGraphError> {
        if !carried.matches(module) {
            return Self::new(module);
        }
        let zeroed_cases =
            ZeroedCases::from_reusable(&module.types.structural_types, carried.zeroed_cases);
        let descriptor_summaries = OnceLock::new();
        if let Some(reusable_summaries) = carried.descriptor_summaries
            && let Some(family) =
                carried.rows[kind_index(DescriptorSlotKind::BorrowedStorage)].get()
        {
            let _ = descriptor_summaries.set(ModuleSummaries::from_reusable_split(
                module,
                family.identity,
                reusable_summaries,
                &[],
                &[],
                |_| None,
            ));
        }
        let fences = crate::plain_affine::CallFences::from_reusable(module, carried.fences, &[]);
        Ok(Self {
            tracks_native_addresses: carried.tracks_native_addresses,
            module,
            nominal_calls: &[],
            machine_slots: carried.machine_slots,
            qualification_changes: OnceLock::new(),
            zeroed_cases,
            tiles: carried.tiles,
            dynamic_slots: carried.dynamic_slots,
            clause_operations: carried.clause_operations,
            rows: carried.rows,
            descriptor_summaries,
            fences,
            type_permissions: carried.type_permissions,
            claim_catalogue: carried.claim_catalogue,
            callable_values: carried.callable_values,
            package_sites: carried.package_sites,
            assembly_disposals: carried.assembly_disposals,
            layout_properties: carried.layout_properties,
            callee_may_store: carried.callee_may_store,
            has_access_storage_or_missing_child: carried.has_access_storage_or_missing_child,
            access_carrier_types: carried.access_carrier_types,
            claim_roster: carried.claim_roster,
            unsafe_write_services: carried.unsafe_write_services,
            domain_index: carried.domain_index,
            boundary_providers: OnceLock::new(),
            ingress_scalar_premises: carried.ingress_scalar_premises,
            membership_headers: carried.membership_headers,
            shared_dispositions: carried.shared_dispositions,
            domain_whole_restoration_flags: carried.domain_whole_restoration_flags,
        })
    }

    /// Rebind detached caches to `module` after editing only `mutated_slots`
    /// (indices into `module.machines`). Unedited machines keep their adapted
    /// descriptor rows and unaffected borrowed-storage summaries; edited slots
    /// are cleared and given a fresh family ID.
    pub fn from_reusable(
        module: &'m TerminalModule,
        carried: ReusableModuleAnalyses,
        mutated_slots: &[usize],
    ) -> Result<Self, DescriptorGraphError> {
        if mutated_slots.is_empty() {
            return Self::from_reusable_immutable(module, carried);
        }
        Self::from_reusable_split(module, carried, &[], mutated_slots)
    }

    /// Rebind detached caches after `publish_results` updated only
    /// `machine.contract.result.reference_sources` on `mutated_slots` (never
    /// blocks, operations, or terminators). Preserves `tiles`, `CallFences`,
    /// `dynamic_slots`, `membership_headers`, and `shared_dispositions`, while
    /// invalidating adapted descriptor rows and summaries only for
    /// `mutated_slots`, their direct callers (whose `adapt_direct_call` reads
    /// callee `reference_sources`), and transitive summary dependents.
    pub fn from_reusable_result_headers(
        module: &'m TerminalModule,
        mut carried: ReusableModuleAnalyses,
        mutated_slots: &[usize],
    ) -> Result<Self, DescriptorGraphError> {
        if mutated_slots.is_empty() {
            return Self::from_reusable_immutable(module, carried);
        }
        if !carried.matches(module) {
            return Self::new(module);
        }
        if carried.tiles.get(0).is_none() {
            return Self::from_reusable_split(module, carried, &[], mutated_slots);
        }
        let machine_count = module.machines.len();
        let mut is_mutated = vec![false; machine_count];
        for &slot in mutated_slots {
            if slot < machine_count {
                is_mutated[slot] = true;
            }
        }
        let mut affected_slots: Vec<usize> = Vec::with_capacity(mutated_slots.len());
        for (slot, &mutated) in is_mutated.iter().enumerate() {
            if mutated {
                affected_slots.push(slot);
                continue;
            }
            let calls_mutated = carried
                .tiles
                .callees(slot)
                .iter()
                .any(|&callee| is_mutated[callee as usize]);
            let unresolved = carried
                .tiles
                .get(slot)
                .is_some_and(|row| row.unresolved_call);
            if calls_mutated || unresolved {
                affected_slots.push(slot);
            }
        }
        let zeroed_cases =
            ZeroedCases::from_reusable(&module.types.structural_types, carried.zeroed_cases);
        for family in &mut carried.rows {
            if let Some(family) = family.get_mut() {
                family.invalidate_slots(&affected_slots);
            }
        }
        let descriptor_summaries = OnceLock::new();
        if let Some(reusable_summaries) = carried.descriptor_summaries
            && let Some(family) =
                carried.rows[kind_index(DescriptorSlotKind::BorrowedStorage)].get()
        {
            let machine_slots = &carried.machine_slots;
            let _ = descriptor_summaries.set(ModuleSummaries::from_reusable_split(
                module,
                family.identity,
                reusable_summaries,
                &[],
                &affected_slots,
                |id| {
                    let slot = machine_slots.slot(id)?;
                    if let Some(callees) = family.callees_by_slot.get(slot)?.get() {
                        return callees.as_ref().ok().map(Arc::as_ref);
                    }
                    let row = family.by_slot.get(slot)?.get()?.as_ref().ok()?;
                    Some(row.callees.as_ref())
                },
            ));
        }
        let fences = crate::plain_affine::CallFences::from_reusable(module, carried.fences, &[]);
        Ok(Self {
            tracks_native_addresses: carried.tracks_native_addresses,
            module,
            nominal_calls: &[],
            machine_slots: carried.machine_slots,
            qualification_changes: OnceLock::new(),
            zeroed_cases,
            tiles: carried.tiles,
            dynamic_slots: carried.dynamic_slots,
            clause_operations: carried.clause_operations,
            rows: carried.rows,
            descriptor_summaries,
            fences,
            type_permissions: carried.type_permissions,
            claim_catalogue: carried.claim_catalogue,
            callable_values: carried.callable_values,
            package_sites: carried.package_sites,
            assembly_disposals: carried.assembly_disposals,
            layout_properties: carried.layout_properties,
            callee_may_store: carried.callee_may_store,
            has_access_storage_or_missing_child: carried.has_access_storage_or_missing_child,
            access_carrier_types: carried.access_carrier_types,
            claim_roster: carried.claim_roster,
            unsafe_write_services: carried.unsafe_write_services,
            domain_index: carried.domain_index,
            boundary_providers: OnceLock::new(),
            ingress_scalar_premises: carried.ingress_scalar_premises,
            membership_headers: carried.membership_headers,
            shared_dispositions: carried.shared_dispositions,
            domain_whole_restoration_flags: carried.domain_whole_restoration_flags,
        })
    }

    /// Rebind detached caches where `local_only_slots` only altered local
    /// ownership/reference positions (such as `ReleaseReference` or non-invoking
    /// cleanup rosters) without changing any caller-visible summary, while
    /// `summary_changed_slots` may affect transitive callers.
    pub fn from_reusable_split(
        module: &'m TerminalModule,
        carried: ReusableModuleAnalyses,
        local_only_slots: &[usize],
        summary_changed_slots: &[usize],
    ) -> Result<Self, DescriptorGraphError> {
        if local_only_slots.is_empty() && summary_changed_slots.is_empty() {
            return Self::from_reusable_immutable(module, carried);
        }
        Self::from_reusable_impl(
            module,
            carried,
            local_only_slots,
            summary_changed_slots,
            false,
        )
    }

    /// Rebind detached caches where `cleanup_only_slots` only edited
    /// non-`InvokeOwned` cleanup rosters on terminator edges. Patches
    /// `edge.definitions` in place on uniquely held `BorrowedStorage` rows
    /// instead of re-adapting the full `DescriptorMachine`.
    pub fn from_reusable_cleanup_only(
        module: &'m TerminalModule,
        carried: ReusableModuleAnalyses,
        cleanup_only_slots: &[usize],
    ) -> Result<Self, DescriptorGraphError> {
        if cleanup_only_slots.is_empty() {
            return Self::from_reusable_immutable(module, carried);
        }
        Self::from_reusable_impl(module, carried, cleanup_only_slots, &[], true)
    }

    fn from_reusable_impl(
        module: &'m TerminalModule,
        mut carried: ReusableModuleAnalyses,
        local_only_slots: &[usize],
        summary_changed_slots: &[usize],
        patch_cleanup_in_place: bool,
    ) -> Result<Self, DescriptorGraphError> {
        if !carried.matches(module) {
            return Self::new(module);
        }
        let any_mutated = !local_only_slots.is_empty() || !summary_changed_slots.is_empty();
        let zeroed_cases =
            ZeroedCases::from_reusable(&module.types.structural_types, carried.zeroed_cases);
        // Non-invoking `DiscardRoot`/`RetireHome` cleanup roster edits never
        // alter tile flags, direct callees, block masks, or scalar premises.
        if carried.tiles.get(0).is_some()
            && !(patch_cleanup_in_place && summary_changed_slots.is_empty())
        {
            let dirty: Vec<_> = local_only_slots
                .iter()
                .chain(summary_changed_slots)
                .copied()
                .collect();
            carried
                .tiles
                .refresh_slots(module, zeroed_cases.types(), &dirty, dirty.len() > 1);
            if let Some(flags) = &mut carried.ingress_scalar_premises {
                let flags = Arc::make_mut(flags);
                for slot in dirty {
                    flags[slot] = carried
                        .tiles
                        .get(slot)
                        .expect("storage tile")
                        .scalar_premises_needed();
                }
            }
        }
        for family in &mut carried.rows {
            if let Some(family) = family.get_mut() {
                if !summary_changed_slots.is_empty() {
                    family.invalidate_slots(summary_changed_slots);
                }
                if !local_only_slots.is_empty() {
                    if patch_cleanup_in_place {
                        family.refresh_cleanup_definitions(
                            module,
                            zeroed_cases.types(),
                            local_only_slots,
                        );
                    } else {
                        family.invalidate_slots(local_only_slots);
                    }
                }
            }
        }
        let descriptor_summaries = OnceLock::new();
        if let Some(reusable_summaries) = carried.descriptor_summaries
            && let Some(family) =
                carried.rows[kind_index(DescriptorSlotKind::BorrowedStorage)].get()
        {
            let machine_slots = &carried.machine_slots;
            let _ = descriptor_summaries.set(ModuleSummaries::from_reusable_split(
                module,
                family.identity,
                reusable_summaries,
                local_only_slots,
                summary_changed_slots,
                |id| {
                    let slot = machine_slots.slot(id)?;
                    if let Some(callees) = family.callees_by_slot.get(slot)?.get() {
                        return callees.as_ref().ok().map(Arc::as_ref);
                    }
                    let row = family.by_slot.get(slot)?.get()?.as_ref().ok()?;
                    Some(row.callees.as_ref())
                },
            ));
        }
        let dynamic_slots = if !any_mutated {
            carried.dynamic_slots
        } else {
            OnceLock::new()
        };
        let fences = if patch_cleanup_in_place && summary_changed_slots.is_empty() {
            crate::plain_affine::CallFences::from_reusable(module, carried.fences, &[])
        } else if local_only_slots.is_empty() {
            crate::plain_affine::CallFences::from_reusable(
                module,
                carried.fences,
                summary_changed_slots,
            )
        } else {
            let mut combined =
                Vec::with_capacity(local_only_slots.len() + summary_changed_slots.len());
            combined.extend_from_slice(local_only_slots);
            combined.extend_from_slice(summary_changed_slots);
            crate::plain_affine::CallFences::from_reusable(module, carried.fences, &combined)
        };
        let storage_tiles = carried.tiles.get(0).is_some();
        Ok(Self {
            tracks_native_addresses: carried.tracks_native_addresses,
            module,
            nominal_calls: &[],
            machine_slots: carried.machine_slots,
            qualification_changes: OnceLock::new(),
            zeroed_cases,
            tiles: carried.tiles,
            dynamic_slots,
            clause_operations: carried.clause_operations,
            rows: carried.rows,
            descriptor_summaries,
            fences,
            type_permissions: carried.type_permissions,
            claim_catalogue: carried.claim_catalogue,
            callable_values: carried.callable_values,
            package_sites: carried.package_sites,
            assembly_disposals: carried.assembly_disposals,
            layout_properties: carried.layout_properties,
            callee_may_store: carried.callee_may_store,
            has_access_storage_or_missing_child: carried.has_access_storage_or_missing_child,
            access_carrier_types: carried.access_carrier_types,
            claim_roster: carried.claim_roster,
            unsafe_write_services: carried.unsafe_write_services,
            domain_index: carried.domain_index,
            boundary_providers: OnceLock::new(),
            ingress_scalar_premises: if summary_changed_slots.is_empty() || storage_tiles {
                carried.ingress_scalar_premises
            } else {
                None
            },
            membership_headers: if summary_changed_slots.is_empty() {
                carried.membership_headers
            } else {
                OnceLock::new()
            },
            shared_dispositions: if summary_changed_slots.is_empty() {
                carried.shared_dispositions
            } else {
                OnceLock::new()
            },
            domain_whole_restoration_flags: carried.domain_whole_restoration_flags,
        })
    }

    pub(crate) fn shared_dispositions(&self) -> &crate::plain_affine::SharedDispositions {
        self.shared_dispositions
            .get_or_init(|| {
                Arc::new(crate::plain_affine::SharedDispositions::new(
                    self.module.types.structural_types.len(),
                ))
            })
            .as_ref()
    }

    /// Dense lookup table indexed by `StructuralDomainId - 1` recording
    /// per-domain whole-referent restoration flags (`DOMAIN_RESTORATION_*`)
    /// across each domain and its transitive `required_domain_closure` (empty
    /// slice when domains are empty or non-dense).
    pub(crate) fn domain_whole_restoration_flags(&self) -> &[u8] {
        self.domain_whole_restoration_flags
            .get_or_init(|| {
                let domains = &self.module.types.structural_domains;
                if domains.is_empty()
                    || !domains
                        .iter()
                        .enumerate()
                        .all(|(slot, row)| usize::try_from(row.id.get() - 1).ok() == Some(slot))
                {
                    return Arc::from([]);
                }
                let direct_flags = |row: &terminal_psi::StructuralDomainDeclaration| -> u8 {
                    let mut mask = 0u8;
                    if row.content_projection.is_some() {
                        mask |= crate::plain_affine::DOMAIN_RESTORATION_CONTENT_PROJECTION;
                    }
                    if row
                        .access_policy
                        .as_ref()
                        .is_some_and(|plan| plan.has_operation_rules())
                    {
                        mask |= crate::plain_affine::DOMAIN_RESTORATION_ACCESS_POLICY;
                    }
                    mask
                };
                let flags: Vec<u8> = domains
                    .iter()
                    .map(|row| {
                        let mut mask = direct_flags(row);
                        if !row.has_no_required_memberships() {
                            match row.required_domain_closure(domains) {
                                Some(required) => {
                                    for member in required {
                                        mask |= direct_flags(member);
                                    }
                                }
                                None => {
                                    mask |=
                                        crate::plain_affine::DOMAIN_RESTORATION_INCOMPLETE_CLOSURE;
                                }
                            }
                        }
                        mask
                    })
                    .collect();
                Arc::from(flags)
            })
            .as_ref()
    }

    pub(crate) fn membership_headers(
        &self,
    ) -> Result<
        &crate::membership_facts::PreparedMembershipHeaders,
        &crate::membership_facts::MembershipError,
    > {
        self.membership_headers
            .get_or_init(|| {
                crate::membership_facts::prepare_membership_headers(self.module, self.type_index())
            })
            .as_ref()
    }

    pub(crate) fn claim_roster(&self) -> Result<&crate::owned_structure::ClaimRoster, ()> {
        self.claim_roster
            .get_or_init(|| {
                crate::owned_structure::ClaimRoster::prepare(&self.module.types.structural_types)
                    .map_err(|_| ())
            })
            .as_ref()
            .ok()
            .ok_or(())
    }

    pub(crate) fn has_access_storage_or_missing_child(&self) -> bool {
        *self.has_access_storage_or_missing_child.get_or_init(|| {
            let types = self.types();
            for declaration in &self.module.types.structural_types {
                match &declaration.shape {
                    StructuralTypeShape::Record {
                        storage:
                            terminal_psi::StructuralRecordStorage::AccessView(_)
                            | terminal_psi::StructuralRecordStorage::Accessor(_),
                        ..
                    } => return true,
                    StructuralTypeShape::Record { fields, .. } => {
                        if fields.iter().any(|field| {
                            !field.relevance.is_erased()
                                && field
                                    .field_type
                                    .as_structural()
                                    .is_some_and(|child| types.unique(child).is_none())
                        }) {
                            return true;
                        }
                    }
                    StructuralTypeShape::Mixed { fields, cases }
                    | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                        if fields
                            .iter()
                            .chain(cases.iter().flat_map(|case| &case.fields))
                            .any(|field| {
                                !field.relevance.is_erased()
                                    && field
                                        .field_type
                                        .as_structural()
                                        .is_some_and(|child| types.unique(child).is_none())
                            })
                        {
                            return true;
                        }
                    }
                    StructuralTypeShape::Sum { cases } => {
                        if cases.iter().flat_map(|case| &case.fields).any(|field| {
                            !field.relevance.is_erased()
                                && field
                                    .field_type
                                    .as_structural()
                                    .is_some_and(|child| types.unique(child).is_none())
                        }) {
                            return true;
                        }
                    }
                    StructuralTypeShape::FixedArray { element, length }
                        if length.literal() != Some(0) && types.unique(*element).is_none() =>
                    {
                        return true;
                    }
                    StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::TypeParameter => {}
                }
            }
            false
        })
    }

    pub(crate) fn access_carrier_types(&self) -> &[bool] {
        self.access_carrier_types.get_or_init(|| {
            crate::access::access_view_plans::compute_access_carrier_table(
                self.types(),
                &self.module.access.access_view_plans,
            )
        })
    }

    /// Per-machine flag (indexed by `module.machines` slot) indicating whether
    /// the callee accepts a writable parameter that can store references.
    /// Derived from parameter declarations alone, so it stays valid across
    /// body-only edits.
    pub fn callee_may_store(&self) -> &[bool] {
        self.callee_may_store.get_or_init(|| {
            let type_index = self.type_index();
            self.module
                .machines
                .iter()
                .enumerate()
                .map(|(slot, machine)| {
                    self.module.machine_has_body(slot)
                        && crate::references::reference_completion::callee_may_store_references_indexed(
                            type_index, machine,
                        )
                })
                .collect()
        })
    }

    pub(crate) fn qualification_changes(
        &self,
        machine: MachineId,
    ) -> crate::structural_qualifications::MachineChanges<'_> {
        self.qualification_changes
            .get_or_init(|| {
                crate::structural_qualifications::MachineChangesIndex::new(
                    &self.module.types.structural_qualification_changes,
                )
            })
            .for_machine(&self.module.types.structural_qualification_changes, machine)
    }

    pub(crate) fn assembly_disposals(&self) -> &[(MachineId, usize)] {
        self.assembly_disposals
            .get_or_init(|| {
                let rows = &self.module.proofs.assembly_linear_disposals;
                if rows.is_empty() {
                    return Arc::from([]);
                }
                let mut indexed: Vec<_> = rows
                    .iter()
                    .enumerate()
                    .map(|(row_index, row)| (row.machine, row_index))
                    .collect();
                if indexed.len() > 1 && !indexed.is_sorted_by_key(|(machine, _)| *machine) {
                    indexed.sort_by_key(|(machine, _)| *machine);
                }
                Arc::from(indexed)
            })
            .as_ref()
    }

    /// Replay the package sites once for all consumers of this module's analyses.
    pub fn package_sites(&self) -> Result<&crate::packages::CheckedPackageSites, &'static str> {
        self.package_sites
            .get_or_init(|| crate::packages::check_package_sites_indexed(self.module, self.types()))
            .as_ref()
            .map_err(|reason| *reason)
    }

    pub fn module(&self) -> &'m TerminalModule {
        self.module
    }

    pub(crate) fn clause_operations(
        &self,
    ) -> Result<&crate::closed_conformances::ClauseOperations, &'static str> {
        self.clause_operations
            .get_or_init(|| crate::closed_conformances::ClauseOperations::from_module(self.module))
            .as_ref()
            .map_err(|reason| *reason)
    }

    pub fn machine_slots(&self) -> &MachineSlots {
        &self.machine_slots
    }

    pub(crate) fn borrowed_storage_summaries(&self) -> Option<&ModuleSummaries<'static>> {
        self.descriptor_summaries.get()
    }

    pub fn machine(&self, machine: MachineId) -> Option<&'m TerminalMachine> {
        let module = self.module;
        module.machines.get(self.machine_slots.slot(machine)?)
    }

    pub fn types(&self) -> &StructuralTypeIndex<'m> {
        self.zeroed_cases.types()
    }

    pub(crate) fn tracks_native_addresses(&self) -> bool {
        self.tracks_native_addresses
    }

    pub fn affine_wave(&self, slots: impl IntoIterator<Item = usize>) -> AffineWave<'_> {
        let mut roots: Vec<_> = slots.into_iter().collect();
        roots.sort_unstable();
        AffineWave {
            analyses: self,
            roots: roots.into(),
            graph: OnceLock::new(),
        }
    }

    /// The affine walks of `machine`. They take the machine's borrowed-storage
    /// closure from this bundle's shared rows, unless the closure reaches a
    /// dynamic call, and share the bundle's call fences, type permissions and
    /// callee summaries.
    pub fn affine(
        &self,
        machine: MachineId,
    ) -> Result<crate::plain_affine::MachineAffine<'_>, crate::plain_affine::Error> {
        if self.module.wave_bodies.slabs().len() == 1 && self.machine_slots.slot(machine).is_some()
        {
            return crate::plain_affine::MachineAffine::from_analyses_slab(
                self,
                machine,
                &self.module.wave_bodies.slabs()[0],
                self.module.wave_bodies.spans(),
            );
        }
        crate::plain_affine::MachineAffine::from_analyses(self, machine)
    }

    /// Whether an analysis of this bundle has completed and published
    /// `machine`'s borrowed-storage summary. Tests read it to show which
    /// callees later walks take from the bundle instead of replaying.
    pub fn holds_summary(&self, machine: MachineId) -> bool {
        self.descriptor_summaries
            .get()
            .is_some_and(|descriptor_summaries| descriptor_summaries.get(machine).is_some())
    }

    /// Returns `true` only when this bundle already holds a complete published
    /// borrowed-storage summary for `machine` proving zero stored reference
    /// effects. Missing or incomplete summaries fail closed (`false`).
    pub fn callee_has_no_stored_effects(&self, machine: MachineId) -> bool {
        self.descriptor_summaries
            .get()
            .and_then(|descriptor_summaries| descriptor_summaries.get(machine))
            .is_some_and(|entry| entry.summary.effects.observed().is_some_and(Vec::is_empty))
    }

    /// The module's callable values, built on first use, with a failure's
    /// structured context kept.
    pub fn callable_values(&self) -> Result<CallableValueView<'_>, &CallableValuePreparationError> {
        self.callable_values
            .get_or_init(|| {
                crate::callable_values::terminal_callable_values_in(self)
                    .map(CallableValueProgram::into_rows)
            })
            .as_ref()
            .map(|rows| rows.view(self.module, Some(self.types())))
    }

    /// The callable values with selected boundary bodies applied, without
    /// building the program again. Refuses what
    /// `terminal_callable_values_with_boundary_implementations` refuses, with
    /// the same message.
    pub fn bound_callable_values(
        &self,
        implementations: &[CallableBoundaryImplementation],
    ) -> Result<BoundCallableValues<'_>, String> {
        crate::callable_values::bind_declared_implementations(
            self.module,
            self.callable_values(),
            implementations,
        )
    }

    /// A call graph over this module that reuses these callable values.
    pub fn calls(&self) -> SynchronousCallGraph<'_> {
        SynchronousCallGraph::shared(self)
    }

    /// `boundary_call_reach(module, entry, implementations)` over the shared
    /// callable values.
    pub fn boundary_call_reach(
        &self,
        entry: MachineId,
        implementations: &[CallableBoundaryImplementation],
    ) -> Result<ReachedBoundaryCalls, String> {
        let values = self.bound_callable_values(implementations)?;
        crate::callable_values::boundary_call_reach_in(self.module, &values, entry)
    }

    /// The rows of every machine the roots reach, or the first failure among
    /// them in module order, then a call target the module does not declare.
    ///
    /// The rows are shared unless a reached body with a successful row calls
    /// dynamically. Then the dynamic callers are adapted against the initial
    /// closure and the full set is returned as `DescriptorRows::Owned`.
    /// Construct a lazy shared closure view over already-validated member slots
    /// without eagerly re-adapting evicted `DescriptorMachine` rows.
    pub(crate) fn shared_rows_from_members(
        &self,
        kind: DescriptorSlotKind,
        members: Vec<usize>,
    ) -> DescriptorRows<'_> {
        DescriptorRows::Shared {
            analyses: self,
            family: self.family(kind),
            machine_slots: &self.machine_slots,
            members,
        }
    }

    /// Validate the `BorrowedStorage` closure of `roots` in bounded waves of
    /// `wave_size` machines, invoking `on_row` for each reached row and
    /// evicting batches only when resident bytes exceed
    /// [`WARM_DESCRIPTOR_ROW_BYTES`] while retaining call edges.
    /// Returns sorted member slots or None when dynamic slots require owned rows.
    pub(crate) fn stream_borrowed_storage_closure<E>(
        &mut self,
        roots: impl IntoIterator<Item = MachineId>,
        wave_size: usize,
        on_row: impl FnMut(&DescriptorMachine) -> Result<(), E>,
    ) -> Result<Result<Option<Vec<usize>>, DescriptorGraphError>, E> {
        self.stream_borrowed_storage_closure_with_budget(
            roots,
            wave_size,
            WARM_DESCRIPTOR_ROW_BYTES,
            on_row,
        )
    }

    pub(crate) fn stream_borrowed_storage_closure_with_budget<E>(
        &mut self,
        roots: impl IntoIterator<Item = MachineId>,
        wave_size: usize,
        budget_bytes: usize,
        mut on_row: impl FnMut(&DescriptorMachine) -> Result<(), E>,
    ) -> Result<Result<Option<Vec<usize>>, DescriptorGraphError>, E> {
        let kind = DescriptorSlotKind::BorrowedStorage;
        let dynamic_slots = self.dynamic_slots().to_vec();
        let machine_count = self.module.machines.len();
        let mut visited = vec![false; machine_count];
        let mut queue = std::collections::VecDeque::new();
        let mut missing: Option<MachineId> = None;
        for root in roots {
            if let Some(slot) = self.machine_slots.slot(root) {
                if !visited[slot] {
                    visited[slot] = true;
                    queue.push_back(slot);
                }
            } else {
                missing = Some(missing.map_or(root, |previous| previous.min(root)));
            }
        }
        let wave_limit = wave_size.max(1);
        let mut batch = Vec::with_capacity(wave_limit);
        let mut pending_callees: Vec<MachineId> = Vec::new();
        let mut reached_slots: Vec<usize> = Vec::new();
        let mut first_error: Option<(usize, DescriptorGraphError)> = None;

        while !queue.is_empty() {
            batch.clear();
            while batch.len() < wave_limit {
                let Some(slot) = queue.pop_front() else {
                    break;
                };
                batch.push(slot);
            }
            if !dynamic_slots.is_empty()
                && batch
                    .iter()
                    .any(|&slot| members_contains(&dynamic_slots, slot))
            {
                if self.resident_descriptor_bytes() > budget_bytes {
                    self.evict_descriptor_rows();
                }
                return Ok(Ok(None));
            }
            pending_callees.clear();
            {
                let family = self.family(kind);
                self.prepare_root_rows(kind, family, batch.iter().copied());
                for &slot in &batch {
                    match self.shared_row(kind, family, slot) {
                        Ok(row) => {
                            reached_slots.push(slot);
                            pending_callees.extend_from_slice(&row.callees);
                            on_row(&row.machine)?;
                        }
                        Err(error) => {
                            first_error = Some(match first_error {
                                Some(previous) if previous.0 <= slot => previous,
                                Some(_) | None => (slot, *error),
                            });
                        }
                    }
                }
            }
            for &callee in &pending_callees {
                if let Some(callee_slot) = self.machine_slots.slot(callee) {
                    if !visited[callee_slot] {
                        visited[callee_slot] = true;
                        queue.push_back(callee_slot);
                    }
                } else {
                    missing = Some(missing.map_or(callee, |previous| previous.min(callee)));
                }
            }
            if self.resident_descriptor_bytes() > budget_bytes {
                self.evict_storage_slots(&batch);
                if self.resident_descriptor_bytes() > budget_bytes {
                    let _ = self.evict_storage_to_budget(budget_bytes * 3 / 4, &[]);
                }
            }
        }
        if let Some((_, error)) = first_error {
            return Ok(Err(error));
        }
        if let Some(machine) = missing {
            return Ok(Err(DescriptorGraphError::MissingOrAmbiguousMachine(
                machine,
            )));
        }
        reached_slots.sort_unstable();
        reached_slots.dedup();
        Ok(Ok(Some(reached_slots)))
    }

    pub fn descriptor_closure(
        &self,
        kind: DescriptorSlotKind,
        roots: impl IntoIterator<Item = MachineId>,
    ) -> Result<DescriptorRows<'_>, DescriptorGraphError> {
        self.descriptor_closure_for_wave(kind, roots, &[])
    }

    /// Validate the entire closure, including possible targets shared by
    /// successive waves. Only the current roots need their bodies up front.
    /// Previously admitted targets can supply their edges after row eviction.
    pub fn descriptor_closure_for_wave(
        &self,
        kind: DescriptorSlotKind,
        roots: impl IntoIterator<Item = MachineId>,
        additional_roots: &[MachineId],
    ) -> Result<DescriptorRows<'_>, DescriptorGraphError> {
        let roots = roots.into_iter().collect::<Vec<_>>();
        let family = self.family(kind);
        let current_slots = roots
            .iter()
            .filter_map(|&root| self.machine_slots.slot(root));
        let cold_targets = additional_roots
            .iter()
            .filter_map(|&root| self.machine_slots.slot(root))
            .filter(|&slot| family.callees_by_slot[slot].get().is_none());
        self.prepare_root_rows(kind, family, current_slots.clone().chain(cold_targets));
        // Populate even a single evicted root before traversing the common
        // edge table. Report failures below in module order.
        for slot in current_slots {
            let _ = self.shared_row(kind, family, slot);
        }
        let dynamic_slots = self.dynamic_slots();
        let all_roots = roots.iter().chain(additional_roots).copied();
        let mut first_error: Option<(usize, DescriptorGraphError)> = None;
        let reached = self.reach(all_roots.clone(), |slot, pending| {
            // A freshly adapted root can fail even when its earlier call
            // edges survived eviction. Only cold rows rely on those edges.
            let edges = if let Some(row) = family.by_slot[slot].get() {
                row.as_ref().map(|row| &row.callees)
            } else if !members_contains(dynamic_slots, slot)
                && let Some(cached) = family.callees_by_slot[slot].get()
            {
                cached.as_ref()
            } else {
                self.shared_row(kind, family, slot)
                    .as_ref()
                    .map(|row| &row.callees)
            };
            match edges {
                Ok(callees) => pending.extend_from_slice(callees),
                Err(error) => {
                    first_error = Some(match first_error {
                        Some(previous) if previous.0 <= slot => previous,
                        Some(_) | None => (slot, *error),
                    });
                }
            }
        });
        if !dynamic_slots.is_empty()
            && reached.slots.iter().any(|slot| {
                family.adapted(*slot).is_some() && members_contains(dynamic_slots, *slot)
            })
        {
            return self
                .closure_rows(kind, all_roots, &[], GenericCallInputs::default())
                .into_iter()
                .collect::<Result<Vec<_>, _>>()
                .map(DescriptorRows::Owned);
        }
        if let Some((_, error)) = first_error {
            return Err(error);
        }
        if let Some(machine) = reached.missing.first() {
            return Err(DescriptorGraphError::MissingOrAmbiguousMachine(*machine));
        }
        Ok(DescriptorRows::Shared {
            analyses: self,
            family,
            machine_slots: &self.machine_slots,
            members: reached.slots,
        })
    }

    /// Generic calls use the nominal bindings of the current source compilation.
    /// Adapt their reachable rows against this module's existing type and machine
    /// indices, retaining the ordinary shared family for fully concrete calls.
    pub fn borrowed_storage_closure(
        &self,
        roots: impl IntoIterator<Item = MachineId>,
        nominal: &[terminal_psi::generic_calls::NominalCallType],
        scoped: &arena::IdTable<MachineId, &[usize]>,
    ) -> Result<DescriptorRows<'_>, DescriptorGraphError> {
        let kind = DescriptorSlotKind::BorrowedStorage;
        if nominal.is_empty() && scoped.values().all(|positions| positions.is_empty()) {
            return self.descriptor_closure(kind, roots);
        }
        self.closure_rows(
            kind,
            roots,
            &[],
            GenericCallInputs {
                nominal,
                scoped: Some(scoped),
            },
        )
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .map(DescriptorRows::Owned)
    }

    // CallMachine joins all catalog realizations, including descriptors
    // passed through parameters or packages without a local SelectMachine.
    fn mark_dynamic_targets(&self, slots: &mut [CallerSlot]) -> Option<()> {
        use terminal_psi::{OperationKind, TerminalActivationOrigin, Terminator};
        let catalog = &self.module.execution.callables;
        let mut mark = |machine| {
            slots[self.machine_slots.slot(machine)?].dynamic_target = true;
            Some(())
        };
        for descriptor in &catalog.descriptors {
            catalog.contract(descriptor.contract)?;
            mark(descriptor.machine)?;
        }
        let interfaces = &self.module.interfaces;
        for callback in interfaces.callback_applications.iter().chain(
            interfaces
                .installed_interrupt_registrations
                .iter()
                .flat_map(|registration| &registration.callbacks),
        ) {
            let mut bodies = self
                .module
                .machines
                .iter()
                .filter(|body| body.declaration.as_ref() == Some(&callback.body));
            mark(bodies.next()?.id)?;
            if bodies.next().is_some() {
                return None;
            }
        }
        for demand in &self.module.execution.task_activation_demands {
            match demand.origin {
                TerminalActivationOrigin::Caller(entry) => mark(entry.entry_machine)?,
                TerminalActivationOrigin::TaskRuntime(_) => {
                    let mut bodies = self.module.machines.iter().filter(|body| {
                        body.declaration.as_ref().is_some_and(|declaration| {
                            declaration.callable == demand.machine_callable_identity
                                && declaration.state.identity() == demand.entry
                        })
                    });
                    mark(bodies.next()?.id)?;
                    for body in bodies {
                        mark(body.id)?;
                    }
                }
            }
        }
        for (machine_slot, machine) in self.module.machines.iter().enumerate() {
            if let Some(application) = machine.closed_reach_application.as_ref() {
                use terminal_psi::ClosedReachParameter;
                for parameter in application.parameters() {
                    match parameter {
                        ClosedReachParameter::Machine(binding) => {
                            if let Some(callee) = binding.callee {
                                mark(callee)?;
                            }
                        }
                        ClosedReachParameter::Type { .. }
                        | ClosedReachParameter::Const { .. }
                        | ClosedReachParameter::Proposition { .. } => {}
                    }
                }
                // Generic callback binders name a schema. The concrete IDs
                // live on its individual call applications.
                for call in &application.calls {
                    if let Some(selected) = &call.application {
                        mark(selected.callee)?;
                    }
                }
            }
            let body = body_cursor::MachineBodyRef::from_module(self.module, machine_slot);
            for block_slot in 0..body.len() {
                if body.slab_term_row(block_slot).is_none() {
                    // Terminal calls and cleanup rosters invoke static callees.
                    // Returns and transfers can forward an existing value only.
                    match &*body.terminator_at(block_slot) {
                        Terminator::EliminateEmpty { .. }
                        | Terminator::InvokeNoNormal { .. }
                        | Terminator::ExternalCompletion { .. }
                        | Terminator::Jump { .. }
                        | Terminator::Conditional { .. }
                        | Terminator::StructuralCase { .. }
                        | Terminator::Return { .. }
                        | Terminator::ReturnUnit { .. }
                        | Terminator::ReturnStructural { .. }
                        | Terminator::Crash { .. }
                        | Terminator::PrivilegeExit { .. } => {}
                    }
                }
                for op_index in 0..body.block_op_count(block_slot) {
                    if let Some((_, row)) = body.slab_op_row(block_slot, op_index)
                        && !matches!(
                            row.op_tag(),
                            Some(
                                terminal_psi::machines::body_slab::OpTag::MachineAddress
                                    | terminal_psi::machines::body_slab::OpTag::SelectMachine
                                    | terminal_psi::machines::body_slab::OpTag::CallMachine
                            )
                        )
                    {
                        continue;
                    }
                    let operation = body.op_at(block_slot, op_index);
                    match &operation.kind {
                        OperationKind::MachineAddress { machine } => mark(*machine)?,
                        OperationKind::SelectMachine { descriptor } => {
                            catalog.descriptor(*descriptor)?;
                        }
                        OperationKind::CallMachine { contract, .. } => {
                            catalog.contract(*contract)?;
                        }
                        // Numeric constants and layout proofs cannot create a
                        // callable identity. Direct calls are static edges.
                        OperationKind::CpuSupports { .. }
                        | OperationKind::ActivateTaskRegister { .. }
                        | OperationKind::PackedIntegerUnary { .. }
                        | OperationKind::PackedIntegerBinary { .. }
                        | OperationKind::PackedIntegerTernary { .. }
                        | OperationKind::PackedFloatUnary { .. }
                        | OperationKind::PackedFloatBinary { .. }
                        | OperationKind::PackedFloatTernary { .. }
                        | OperationKind::ReadTaskRegister { .. }
                        | OperationKind::ReloadSegmentDescriptors { .. }
                        | OperationKind::ReadSegmentSelector { .. }
                        | OperationKind::ReadScalarApplication { .. }
                        | OperationKind::EstablishNativeCodeLayout { .. }
                        | OperationKind::BorrowAt { .. }
                        | OperationKind::UpgradeMutability { .. }
                        | OperationKind::StorageAddress { .. }
                        | OperationKind::StorageAlignment { .. }
                        | OperationKind::FixedArrayLength { .. }
                        | OperationKind::GlobalDescriptorTable { .. }
                        | OperationKind::FxState { .. }
                        | OperationKind::EstablishAccessReference { .. }
                        | OperationKind::EstablishReference { .. }
                        | OperationKind::ReleaseReference { .. }
                        | OperationKind::EstablishScalarArray { .. }
                        | OperationKind::EstablishActivationClaim { .. }
                        | OperationKind::ReleaseActivationClaim { .. }
                        | OperationKind::SplitActivationClaim { .. }
                        | OperationKind::MergeActivationClaim { .. }
                        | OperationKind::EstablishStructuralArray { .. }
                        | OperationKind::EstablishZeroedStructural { .. }
                        | OperationKind::EstablishStructuralLocal { .. }
                        | OperationKind::EstablishPrimitiveLocal { .. }
                        | OperationKind::PrimitiveScalarRead { .. }
                        | OperationKind::StructuralByteSequenceFieldLength { .. }
                        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                        | OperationKind::WriteOnlyPrimitiveStore { .. }
                        | OperationKind::ByteSequenceStore { .. }
                        | OperationKind::StructuralByteSequenceFieldStore { .. }
                        | OperationKind::StructuralByteViewFieldStore { .. }
                        | OperationKind::StructuralByteSequenceFieldRead { .. }
                        | OperationKind::StructuralScalarFieldStore { .. }
                        | OperationKind::MoveStructuralField { .. }
                        | OperationKind::StoreStructuralField { .. }
                        | OperationKind::EstablishScalarCase { .. }
                        | OperationKind::EstablishStructuralCase { .. }
                        | OperationKind::StructuralCaseMembership { .. }
                        | OperationKind::MoveStructuralValue { .. }
                        | OperationKind::DecomposeStructuralValue { .. }
                        | OperationKind::TransformContent { .. }
                        | OperationKind::StructuralLeafCopy { .. }
                        | OperationKind::StructuralCaseLeafCopy { .. }
                        | OperationKind::EstablishByteSequenceConcatenation { .. }
                        | OperationKind::EstablishByteSequenceLiteral { .. }
                        | OperationKind::ByteSequenceLength { .. }
                        | OperationKind::ByteSequenceRead { .. }
                        | OperationKind::ByteSequenceWrite { .. }
                        | OperationKind::ByteSequenceSubslice { .. }
                        | OperationKind::ByteSequencePredicate { .. }
                        | OperationKind::ByteSequenceEqual { .. }
                        | OperationKind::EstablishElementView { .. }
                        | OperationKind::EstablishMutableElementView { .. }
                        | OperationKind::ElementViewLength { .. }
                        | OperationKind::ElementViewRead { .. }
                        | OperationKind::ElementViewSubslice { .. }
                        | OperationKind::ElementViewFixedArray { .. }
                        | OperationKind::ElementViewWrite { .. }
                        | OperationKind::EstablishTrivialAffineLocal { .. }
                        | OperationKind::EstablishRecord { .. }
                        | OperationKind::Call { .. }
                        | OperationKind::CallUnit { .. }
                        | OperationKind::CallStructuralScalar { .. }
                        | OperationKind::CallStructural { .. }
                        | OperationKind::CallStructuralWithScalarArguments { .. }
                        | OperationKind::BoundaryCall { .. }
                        | OperationKind::PortWrite { .. }
                        | OperationKind::RegisterAccess { .. }
                        | OperationKind::IntegerConstant { .. }
                        | OperationKind::BooleanConstant { .. }
                        | OperationKind::IeeeFloatConstant { .. }
                        | OperationKind::FloatResultPolicy { .. }
                        | OperationKind::IeeeFloatCompare { .. }
                        | OperationKind::ScalarRepresentationView { .. }
                        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                        | OperationKind::ScalarStructuralField { .. }
                        | OperationKind::BooleanNot { .. }
                        | OperationKind::BooleanEqual { .. }
                        | OperationKind::IntegerEqual { .. }
                        | OperationKind::IntegerLessThan { .. }
                        | OperationKind::IntegerLessOrEqual { .. }
                        | OperationKind::IntegerBitwiseNot { .. }
                        | OperationKind::IntegerBitOp { .. }
                        | OperationKind::IntegerWiden { .. }
                        | OperationKind::IntegerExactCast { .. }
                        | OperationKind::IntegerBitwiseAnd { .. }
                        | OperationKind::IntegerBitwiseOr { .. }
                        | OperationKind::IntegerBitwiseXor { .. }
                        | OperationKind::WrappingIntegerShiftLeft { .. }
                        | OperationKind::WrappingIntegerShiftRight { .. }
                        | OperationKind::ExactIntegerShiftLeft { .. }
                        | OperationKind::ExactIntegerShiftRight { .. }
                        | OperationKind::ExactIntegerAdd { .. }
                        | OperationKind::ExactIntegerSubtract { .. }
                        | OperationKind::ExactIntegerMultiply { .. }
                        | OperationKind::ExactIntegerDivide { .. }
                        | OperationKind::ExactIntegerRemainder { .. }
                        | OperationKind::WrappingIntegerDivide { .. }
                        | OperationKind::WrappingIntegerRemainder { .. }
                        | OperationKind::SaturatingIntegerDivide { .. }
                        | OperationKind::SaturatingIntegerRemainder { .. }
                        | OperationKind::WrappingIntegerAdd { .. }
                        | OperationKind::SaturatingIntegerAdd { .. }
                        | OperationKind::WrappingIntegerSubtract { .. }
                        | OperationKind::SaturatingIntegerSubtract { .. }
                        | OperationKind::WrappingIntegerMultiply { .. }
                        | OperationKind::SaturatingIntegerMultiply { .. }
                        | OperationKind::TrappingInteger { .. }
                        | OperationKind::AtomicAccess { .. }
                        | OperationKind::AtomicFence { .. }
                        | OperationKind::ScalarSelect { .. }
                        | OperationKind::ScalarClassify { .. }
                        | OperationKind::ScalarDeclassify { .. }
                        | OperationKind::ReclassifyStorage { .. } => {}
                    }
                }
            }
        }
        Some(())
    }

    /// Include local edits and all transitive callers of changed summaries.
    /// Missing identities, unresolvable callables or incomplete edges require
    /// a full scan.
    pub fn reference_end_affected_machines(
        &self,
        local_only: &[MachineId],
        summary_changed: &[MachineId],
    ) -> Option<Vec<MachineId>> {
        if summary_changed.is_empty() {
            let mut affected = local_only.to_vec();
            if !affected.is_sorted() {
                affected.sort_unstable();
            }
            affected.dedup();
            return Some(affected);
        }
        let dynamic_slots = self.dynamic_slots();
        let slot_count = self.machine_slots.len();
        u32::try_from(slot_count).ok()?;
        let mut slots = vec![CallerSlot::default(); slot_count];
        let mut pending = 0;
        for &machine in local_only {
            slots[self.machine_slots.slot(machine)?].affected = true;
        }
        for &machine in summary_changed {
            let slot = self.machine_slots.slot(machine)?;
            slots[slot].enqueue(slot, &mut pending);
        }

        if !dynamic_slots.is_empty() {
            self.mark_dynamic_targets(&mut slots)?;
        }
        let family = self.family(DescriptorSlotKind::BorrowedStorage);
        let mut links = Vec::with_capacity(slot_count);
        for (caller_slot, machine) in self.module.machines.iter().enumerate() {
            let affected = slots[caller_slot].affected;
            let mut link = |callee: usize| {
                let target = slots.get_mut(callee)?;
                links.push(CallerLink {
                    caller_slot: caller_slot as u32,
                    previous: target.first_caller,
                });
                target.first_caller = u32::try_from(links.len()).ok()?;
                Some(())
            };
            let callees = if let Some(row) = family.by_slot[caller_slot].get() {
                &row.as_ref().ok()?.callees
            } else if let Some(edges) = family.callees_by_slot[caller_slot].get() {
                edges.as_ref().ok()?
            } else if let Some(tile) = self.tiles().get(caller_slot) {
                if tile.unresolved_call {
                    return None;
                }
                // Boundary operations may resolve to a provider or worker
                // absent from the static machine-call slice.
                if !tile.has_boundary() {
                    for &callee in self.tiles().callees(caller_slot) {
                        link(callee as usize)?;
                    }
                    continue;
                }
                &self
                    .shared_row(DescriptorSlotKind::BorrowedStorage, family, caller_slot)
                    .as_ref()
                    .ok()?
                    .callees
            } else if affected {
                &self
                    .shared_row(DescriptorSlotKind::BorrowedStorage, family, caller_slot)
                    .as_ref()
                    .ok()?
                    .callees
            } else if self.module.machine_has_body(caller_slot)
                && (machine_has_borrowed_storage_body(
                    self.types(),
                    machine,
                    body_cursor::MachineBodyRef::from_module(self.module, caller_slot),
                ) || body_cursor::MachineBodyRef::from_module(self.module, caller_slot)
                    .has_module_invocation())
            {
                return None;
            } else {
                continue;
            };
            for &callee in callees.iter() {
                link(self.machine_slots.slot(callee)?)?;
            }
        }

        let mut dynamic_enqueued = false;
        while let Some(callee) = pending.checked_sub(1) {
            let target = slots[callee as usize];
            pending = target.next_pending;
            if target.dynamic_target && !dynamic_enqueued {
                dynamic_enqueued = true;
                for &slot in dynamic_slots {
                    slots[slot].enqueue(slot, &mut pending);
                }
            }
            let mut caller = target.first_caller;
            while let Some(index) = caller.checked_sub(1) {
                let link = &links[index as usize];
                let slot = link.caller_slot as usize;
                slots[slot].enqueue(slot, &mut pending);
                caller = link.previous;
            }
        }

        let affected_count = slots.iter().filter(|slot| slot.affected).count();
        let mut affected = Vec::with_capacity(affected_count);
        for &(machine, slot) in self.machine_slots.by_id.iter() {
            if slots[slot].affected {
                affected.push(machine);
            }
        }
        Some(affected)
    }

    /// A descriptor analysis of one closure's rows that reads this bundle's
    /// type index.
    ///
    /// A borrowed-storage analysis over rows this bundle's family shares
    /// takes callee summaries other such analyses completed and publishes
    /// its own. Rows the family does not share, such as the rows of a
    /// closure with a dynamic call, keep their summaries to themselves.
    pub fn analysis<'s>(
        &'s self,
        kind: DescriptorSlotKind,
        rows: &'s DescriptorRows<'_>,
    ) -> DescriptorAnalysis<'s> {
        self.analysis_for_view(kind, rows.view())
    }

    pub(crate) fn analysis_for_view<'s>(
        &'s self,
        kind: DescriptorSlotKind,
        view: DescriptorRowView<'s>,
    ) -> DescriptorAnalysis<'s> {
        let mut analysis = DescriptorAnalysis::with_type_index(self, view, kind);
        if kind == DescriptorSlotKind::BorrowedStorage {
            let descriptor_summaries = self.descriptor_summaries.get_or_init(|| {
                ModuleSummaries::for_family(self.module, self.family(kind).identity)
            });
            analysis.share_summaries(descriptor_summaries, &[]);
        }
        analysis
    }

    /// Rows of the closure of `roots` built for these inputs alone. Each
    /// failure stays in the list: reached rows come in module order, then a
    /// failure for each call target the module does not declare.
    pub(crate) fn closure_rows(
        &self,
        kind: DescriptorSlotKind,
        roots: impl IntoIterator<Item = MachineId>,
        selected_calls: &[BoundaryCall],
        generic_calls: GenericCallInputs<'_>,
    ) -> Vec<RowResult> {
        let mut adapted = Vec::new();
        let reached = self.reach(roots, |slot, pending| {
            let row = self.adapt(kind, slot, selected_calls, generic_calls, None);
            if let Ok(row) = &row {
                push_callees(row, pending);
            }
            adapted.push((slot, row));
        });
        if adapted.len() > 1 && !adapted.is_sorted_by_key(|(slot, _)| *slot) {
            adapted.sort_unstable_by_key(|(slot, _)| *slot);
        }
        let rows = adapted
            .into_iter()
            .map(|(_, row)| row)
            .chain(
                reached
                    .missing
                    .into_iter()
                    .map(|machine| Err(DescriptorGraphError::MissingOrAmbiguousMachine(machine))),
            )
            .collect();
        self.readapt_dynamic(kind, rows, selected_calls, generic_calls)
    }

    /// The callable projection requests every machine, so adaptation can run
    /// independently in table order. Absent callees follow body errors in
    /// the same identity order as a closure walk.
    pub(crate) fn callable_reference_rows(&self) -> Vec<RowResult> {
        let kind = DescriptorSlotKind::References;
        let adapt = |slot| self.adapt(kind, slot, &[], GenericCallInputs::default(), None);
        let slots = 0..self.module.machines.len();
        let mut rows: Vec<_> = slots.map(adapt).collect();
        let mut missing = Vec::new();
        let mut callees = Vec::new();
        for row in rows.iter().flatten() {
            push_callees(row, &mut callees);
            missing.extend(
                callees
                    .drain(..)
                    .filter(|&id| self.machine_slots.slot(id).is_none()),
            );
        }
        if missing.len() > 1 {
            if !missing.is_sorted() {
                missing.sort_unstable();
            }
            missing.dedup();
        }
        rows.extend(
            missing
                .into_iter()
                .map(|id| Err(DescriptorGraphError::MissingOrAmbiguousMachine(id))),
        );
        self.readapt_dynamic(kind, rows, &[], GenericCallInputs::default())
    }

    /// Every machine's row for these inputs, or `None` when any row fails.
    pub(crate) fn module_rows(
        &self,
        kind: DescriptorSlotKind,
        selected_calls: &[BoundaryCall],
    ) -> Option<Vec<DescriptorMachine>> {
        let rows = (0..self.module.machines.len())
            .map(|slot| {
                self.adapt(
                    kind,
                    slot,
                    selected_calls,
                    GenericCallInputs::default(),
                    None,
                )
                .ok()
            })
            .collect::<Option<Vec<_>>>()?;
        self.readapt_dynamic(
            kind,
            rows.into_iter().map(Ok).collect(),
            selected_calls,
            GenericCallInputs::default(),
        )
        .into_iter()
        .map(Result::ok)
        .collect()
    }

    fn family(&self, kind: DescriptorSlotKind) -> &DescriptorRowFamily {
        self.rows[kind_index(kind)].get_or_init(|| {
            DescriptorRowFamily::new(
                kind,
                self.module.types.structural_types.len(),
                self.module.machines.len(),
            )
        })
    }

    /// Root rows depend only on the module. Populate independent cold cells
    /// before the serial walk follows callees and reports errors in module order.
    fn prepare_root_rows(
        &self,
        kind: DescriptorSlotKind,
        family: &DescriptorRowFamily,
        slots: impl Iterator<Item = usize>,
    ) {
        use worker_budget::prelude::*;
        if worker_budget::current_workers() == 1
            || slots.size_hint().1.is_some_and(|count| count < 16)
        {
            return;
        }
        let cold: Vec<_> = slots
            .filter(|&slot| family.by_slot[slot].get().is_none())
            .collect();
        if cold.len() >= 16 {
            cold.par_iter().for_each(|&slot| {
                let _ = self.shared_row(kind, family, slot);
            });
        }
    }

    /// Minimal sorted callee slice needed by `terminal_flow::adapt` when
    /// `machine_slots` is supplied: `FlowAdapter` only reads `machines` for
    /// `block.terminator.module_invocation()` targets, so bodies without
    /// non-normal invocations allocate nothing.
    fn terminal_invocation_callees(&self, slot: usize) -> Vec<&'m TerminalMachine> {
        let mut callees = Vec::new();
        let body = body_cursor::MachineBodyRef::from_module(self.module, slot);
        for block_slot in 0..body.len() {
            if let Some((slab, term_row)) = body.slab_term_row(block_slot) {
                if term_row.term_tag()
                    != Some(terminal_psi::machines::body_slab::TermTag::InvokeNoNormal)
                {
                    continue;
                }
                let terminator = term_row.decode_terminator(slab);
                if let Some(inputs) = terminator.module_invocation()
                    && inputs.required_contract.is_none()
                    && let Some(callee_slot) = self.machine_slots.slot(inputs.callee)
                {
                    callees.push(&self.module.machines[callee_slot]);
                }
            } else {
                let terminator = body.terminator_at(block_slot);
                if let Some(inputs) = terminator.module_invocation()
                    && inputs.required_contract.is_none()
                    && let Some(callee_slot) = self.machine_slots.slot(inputs.callee)
                {
                    callees.push(&self.module.machines[callee_slot]);
                }
            }
        }
        if callees.len() > 1 {
            if !callees.is_sorted_by_key(|callee| callee.id) {
                callees.sort_unstable_by_key(|callee| callee.id);
            }
            callees.dedup_by_key(|callee| callee.id);
        }
        callees
    }

    fn adapt_slot(
        &self,
        slot: usize,
        purpose: terminal_flow::RowPurpose,
        selected_calls: &[BoundaryCall],
        generic_calls: GenericCallInputs<'_>,
    ) -> RowResult {
        let machine = &self.module.machines[slot];
        let terminal_callees = self.terminal_invocation_callees(slot);
        if let Some((slab, span)) = self.module.machine_body(slot) {
            terminal_flow::adapt_slab_with_callee_spans(
                self.tracks_native_addresses,
                self.module,
                &terminal_callees,
                machine,
                slab,
                span,
                self.module.wave_bodies.spans(),
                purpose,
                selected_calls,
                self.tile_summary(slot),
                generic_calls,
                &self.zeroed_cases,
                Some(&self.machine_slots),
                Some(self.unsafe_write_services()),
                Some(self.boundary_providers()),
            )
        } else {
            terminal_flow::adapt(
                self.tracks_native_addresses,
                self.module,
                &terminal_callees,
                machine,
                purpose,
                selected_calls,
                self.tile_summary(slot),
                generic_calls,
                &self.zeroed_cases,
                Some(&self.machine_slots),
                Some(self.unsafe_write_services()),
                Some(self.boundary_providers()),
            )
        }
    }

    fn shared_row<'f>(
        &self,
        kind: DescriptorSlotKind,
        family: &'f DescriptorRowFamily,
        slot: usize,
    ) -> &'f SharedRowResult {
        family.by_slot[slot].get_or_init(|| {
            let row = if family.write_frames_only {
                self.adapt_slot(
                    slot,
                    terminal_flow::RowPurpose::WriteFrame,
                    &[],
                    GenericCallInputs::default(),
                )
            } else {
                self.adapt(kind, slot, &[], GenericCallInputs::default(), None)
            };
            let machine = match row {
                Ok(machine) => machine,
                Err(error) => {
                    let _ = family.callees_by_slot[slot].set(Err(error));
                    return Err(error);
                }
            };
            // A wave evicts only the body. Edits invalidate both cells.
            let callees = family.callees_by_slot[slot]
                .get_or_init(|| {
                    let mut callees = Vec::new();
                    push_callees(&machine, &mut callees);
                    if !callees.is_sorted() {
                        callees.sort_unstable();
                    }
                    callees.dedup();
                    Ok(Arc::from(callees))
                })
                .clone()?;
            let estimated_bytes = estimate_descriptor_machine_bytes(&machine);
            Ok(SharedRow {
                machine: Arc::new(machine),
                callees,
                entry_state: OnceLock::new(),
                estimated_bytes,
            })
        })
    }

    pub fn has_no_dynamic_calls(&self) -> bool {
        self.dynamic_slots().is_empty()
    }

    /// Marks every slot whose already-adapted `BorrowedStorage` row carries a
    /// `CheckedProvider(_)` write effect or a non-`Opaque` provider effect that
    /// no longer matches live `boundary_call_write_effect_for_row(..., false)`
    /// (for example after `completion_receipts` are attached without
    /// invalidating the row). Returns the number of newly marked slots.
    pub(crate) fn mark_stale_write_frame_slots(&self, slots: &mut Vec<bool>) -> usize {
        let Some(family) = self.rows[kind_index(DescriptorSlotKind::BorrowedStorage)].get() else {
            return 0;
        };
        let mut marked = 0usize;
        for (slot, machine) in self.module.machines.iter().enumerate() {
            if slots.get(slot).copied().unwrap_or(false) {
                continue;
            }
            let needs_override = if let Some(Some(checks)) = family.provider_checks.get(slot) {
                needs_write_frame_override(self, machine, checks.iter().copied())
            } else if let Some(row) = family.adapted(slot) {
                needs_write_frame_override(self, machine, provider_frame_checks(row))
            } else {
                continue;
            };
            if needs_override {
                if slots.is_empty() {
                    slots.resize(self.module.machines.len(), false);
                }
                slots[slot] = true;
                marked += 1;
            }
        }
        marked
    }

    fn write_frame_override_row<'c>(
        &self,
        cache: &'c WriteFrameOverrideCache,
        slot: usize,
    ) -> &'c RowResult {
        cache.rows[slot].get_or_init(|| {
            let machine = match self.adapt_slot(
                slot,
                terminal_flow::RowPurpose::WriteFrame,
                &[],
                Default::default(),
            ) {
                Ok(machine) => machine,
                Err(error) => {
                    let _ = cache.callees[slot].set(Err(error));
                    return Err(error);
                }
            };
            let mut callees = Vec::new();
            push_callees(&machine, &mut callees);
            if callees.len() > 1 {
                if !callees.is_sorted() {
                    callees.sort_unstable();
                }
                callees.dedup();
            }
            let _ = cache.callees[slot].set(Ok(Arc::from(callees)));
            Ok(machine)
        })
    }

    /// Build hybrid write-frame rows reusing the bundle's `BorrowedStorage`
    /// rows for every machine NOT in `checked_provider_slots`, adapting
    /// `RowPurpose::WriteFrame` into `override_cache` at most once per override
    /// machine across waves, and computing the exact reverse-caller closure
    /// `affected_by_override`.
    pub(crate) fn hybrid_write_frame_rows<'a>(
        &'a self,
        included_slots: &[usize],
        checked_provider_slots: &'a [bool],
        override_cache: &'a WriteFrameOverrideCache,
        unreadable: &(
             impl Fn(DescriptorGraphError) -> Result<(), crate::borrowed_storage::WriteFrameError>
             + ?Sized
         ),
    ) -> Result<HybridWriteFrameRows<'a>, crate::borrowed_storage::WriteFrameError> {
        let kind = DescriptorSlotKind::BorrowedStorage;
        let family = self.family(kind);
        let machine_count = self.module.machines.len();
        let graph_error = || crate::borrowed_storage::WriteFrameError {
            machine: None,
            detail: "write-frame dependency graph exceeds its index range",
        };
        // Every machine and override index below is a slot in this checked table.
        u32::try_from(machine_count).map_err(|_| graph_error())?;
        if checked_provider_slots.len() != machine_count
            || override_cache.rows.len() != machine_count
        {
            return Err(crate::borrowed_storage::WriteFrameError {
                machine: None,
                detail: "provider override mask does not cover the module",
            });
        }
        let mut visited = vec![false; machine_count];
        let mut frontier = Vec::with_capacity(included_slots.len());
        for &slot in included_slots {
            if slot < machine_count && !visited[slot] {
                visited[slot] = true;
                frontier.push(slot);
            }
        }
        let mut next_frontier: Vec<usize> = Vec::new();
        let mut members = Vec::with_capacity(frontier.len());
        let mut missing: Option<MachineId> = None;
        let mut reverse_edges = Vec::new();
        let mut is_root_level = true;
        let allow_parallel =
            worker_budget::current_workers() > 1 && !worker_budget::on_budget_worker();
        while !frontier.is_empty() {
            if allow_parallel && frontier.len() >= 16 {
                let cold: Vec<usize> = frontier
                    .iter()
                    .copied()
                    .filter(|&slot| {
                        if checked_provider_slots[slot] {
                            if is_root_level {
                                override_cache.rows[slot].get().is_none()
                            } else {
                                override_cache.callees[slot].get().is_none()
                            }
                        } else if is_root_level {
                            family.by_slot[slot].get().is_none()
                        } else {
                            family.callees_by_slot[slot].get().is_none()
                        }
                    })
                    .collect();
                if cold.len() >= 16 {
                    use worker_budget::prelude::*;
                    cold.par_iter().for_each(|&slot| {
                        if checked_provider_slots[slot] {
                            let _ = self.write_frame_override_row(override_cache, slot);
                        } else {
                            let _ = self.shared_row(kind, family, slot);
                        }
                    });
                }
            }
            next_frontier.clear();
            for &slot in &frontier {
                let mut visit_callee = |id: MachineId| {
                    if let Some(callee_slot) = self.machine_slots.slot(id) {
                        reverse_edges.push((callee_slot as u32, slot as u32));
                        if !visited[callee_slot] {
                            visited[callee_slot] = true;
                            next_frontier.push(callee_slot);
                        }
                    } else {
                        missing = Some(missing.map_or(id, |old| old.min(id)));
                    }
                };
                let callees_res: Result<&[MachineId], DescriptorGraphError> =
                    if checked_provider_slots[slot] {
                        if !is_root_level && let Some(cached) = override_cache.callees[slot].get() {
                            cached.as_ref().map(Arc::as_ref).map_err(|err| *err)
                        } else {
                            let _ = self.write_frame_override_row(override_cache, slot);
                            override_cache.callees[slot]
                                .get()
                                .expect("override adaptation populated callees")
                                .as_ref()
                                .map(Arc::as_ref)
                                .map_err(|err| *err)
                        }
                    } else if !is_root_level
                        && let Some(cached) = family.callees_by_slot[slot].get()
                    {
                        cached.as_ref().map(Arc::as_ref).map_err(|err| *err)
                    } else {
                        self.shared_row(kind, family, slot)
                            .as_ref()
                            .map(|shared| shared.callees.as_ref())
                            .map_err(|err| *err)
                    };
                match callees_res {
                    Ok(callees) => {
                        for &id in callees {
                            visit_callee(id);
                        }
                        members.push(slot);
                    }
                    Err(
                        error @ (DescriptorGraphError::IncompleteMachine { .. }
                        | DescriptorGraphError::InexactReferenceBacking { .. }),
                    ) => unreadable(error)?,
                    Err(DescriptorGraphError::MissingOrAmbiguousMachine(machine)) => {
                        return Err(crate::borrowed_storage::WriteFrameError {
                            machine: Some(machine),
                            detail: "write frame has no unique machine",
                        });
                    }
                }
            }
            is_root_level = false;
            std::mem::swap(&mut frontier, &mut next_frontier);
        }
        if let Some(id) = missing {
            return Err(crate::borrowed_storage::WriteFrameError {
                machine: Some(id),
                detail: "write frame has no unique machine",
            });
        }
        if members.len() > 1 && !members.is_sorted() {
            members.sort_unstable();
        }
        // An unreadable replacement has no materialized row but must still
        // invalidate every caller that depended on the original write effect.
        let mut affected_by_override = checked_provider_slots.to_vec();
        crate::dependents::mark_dependents(&reverse_edges, &mut affected_by_override)
            .map_err(|_| graph_error())?;
        Ok(HybridWriteFrameRows {
            analyses: self,
            family,
            machine_slots: &self.machine_slots,
            members: Arc::from(members),
            override_cache,
            checked_provider_slots,
            affected_by_override: Arc::from(affected_by_override),
        })
    }

    /// Borrowed-storage write-frame rows scoped strictly to the transitive call
    /// closure of `included_slots`. Uncalled excluded machines (such as already
    /// finished closed prelude helpers) are never adapted.
    pub(crate) fn borrowed_storage_write_frame_rows_for(
        &self,
        included_slots: &[usize],
        unreadable: &(
             impl Fn(DescriptorGraphError) -> Result<(), crate::borrowed_storage::WriteFrameError>
             + ?Sized
         ),
    ) -> Result<DescriptorRows<'_>, crate::borrowed_storage::WriteFrameError> {
        let kind = DescriptorSlotKind::BorrowedStorage;
        let family = self.family(kind);
        let machine_count = self.module.machines.len();
        let mut visited = vec![false; machine_count];
        let mut worklist = Vec::with_capacity(included_slots.len());
        for &slot in included_slots {
            if slot < machine_count && !visited[slot] {
                visited[slot] = true;
                worklist.push(slot);
            }
        }
        // An admitted root with a published frame needs only its call edges.
        // The shared view still materializes the body on any uncached query.
        let summaries = self.borrowed_storage_summaries();
        self.prepare_root_rows(
            kind,
            family,
            worklist.iter().copied().filter(|&slot| {
                family.callees_by_slot[slot].get().is_none()
                    || summaries
                        .and_then(|table| table.precise_write_frame(self.module.machines[slot].id))
                        .is_none()
            }),
        );
        let mut members = Vec::with_capacity(worklist.len());
        let mut missing: Option<MachineId> = None;
        let mut cursor = 0usize;
        while cursor < worklist.len() {
            let slot = worklist[cursor];
            cursor += 1;
            let mut visit_callee = |id: MachineId| {
                if let Some(callee_slot) = self.machine_slots.slot(id) {
                    if !visited[callee_slot] {
                        visited[callee_slot] = true;
                        worklist.push(callee_slot);
                    }
                } else {
                    missing = Some(missing.map_or(id, |old| old.min(id)));
                }
            };
            if let Some(cached) = family.callees_by_slot[slot].get() {
                match cached {
                    Ok(callees) => {
                        for &id in callees.iter() {
                            visit_callee(id);
                        }
                        members.push(slot);
                    }
                    Err(
                        error @ (DescriptorGraphError::IncompleteMachine { .. }
                        | DescriptorGraphError::InexactReferenceBacking { .. }),
                    ) => unreadable(*error)?,
                    Err(DescriptorGraphError::MissingOrAmbiguousMachine(machine)) => {
                        return Err(crate::borrowed_storage::WriteFrameError {
                            machine: Some(*machine),
                            detail: "write frame has no unique machine",
                        });
                    }
                }
                continue;
            }
            match self.shared_row(kind, family, slot) {
                Ok(shared) => {
                    for &id in shared.callees.as_ref() {
                        visit_callee(id);
                    }
                    members.push(slot);
                }
                Err(
                    error @ (DescriptorGraphError::IncompleteMachine { .. }
                    | DescriptorGraphError::InexactReferenceBacking { .. }),
                ) => unreadable(*error)?,
                Err(DescriptorGraphError::MissingOrAmbiguousMachine(machine)) => {
                    return Err(crate::borrowed_storage::WriteFrameError {
                        machine: Some(*machine),
                        detail: "write frame has no unique machine",
                    });
                }
            }
        }
        if let Some(id) = missing {
            return Err(crate::borrowed_storage::WriteFrameError {
                machine: Some(id),
                detail: "write frame has no unique machine",
            });
        }
        if members.len() > 1 && !members.is_sorted() {
            members.sort_unstable();
        }
        Ok(DescriptorRows::Shared {
            analyses: self,
            family,
            machine_slots: &self.machine_slots,
            members,
        })
    }

    /// Dynamic targets are resolved against the current root set.
    pub fn has_dynamic_calls(&self) -> bool {
        !self.dynamic_slots().is_empty()
    }

    fn dynamic_slots(&self) -> &[usize] {
        self.dynamic_slots.get_or_init(|| {
            self.module
                .machines
                .iter()
                .enumerate()
                .filter(|(slot, _)| {
                    self.tiles.get(*slot).map_or_else(
                        || {
                            body_cursor::MachineBodyRef::from_module(self.module, *slot)
                                .has_dynamic_call()
                        },
                        |row| row.has_dynamic_call(),
                    )
                })
                .map(|(slot, _)| slot)
                .collect()
        })
    }

    fn adapt(
        &self,
        kind: DescriptorSlotKind,
        slot: usize,
        selected_calls: &[BoundaryCall],
        generic_calls: GenericCallInputs<'_>,
        _closure_rows: Option<&[DescriptorMachine]>,
    ) -> RowResult {
        #[cfg(test)]
        if _closure_rows.is_some() {
            tests::SECOND_PASS_BODIES
                .with_borrow_mut(|bodies| bodies.push(self.module.machines[slot].id));
        }
        let purpose = if self
            .ingress_scalar_premises
            .as_ref()
            .is_some_and(|flags| !flags[slot])
        {
            terminal_flow::RowPurpose::AnalysisNoScalarPremises(kind)
        } else {
            terminal_flow::RowPurpose::Analysis(kind)
        };
        self.adapt_slot(slot, purpose, selected_calls, generic_calls)
    }

    /// Visits each declared machine the roots reach once, in call order.
    /// `visit` pushes the calls of the machine at that slot.
    fn reach(
        &self,
        roots: impl IntoIterator<Item = MachineId>,
        mut visit: impl FnMut(usize, &mut Vec<MachineId>),
    ) -> ReachedMachines {
        let mut pending = roots.into_iter().collect::<Vec<_>>();
        let mut reached = ReachedMachines {
            slots: Vec::new(),
            missing: Vec::new(),
        };
        let machine_count = self.module.machines.len();
        REACH_EPOCHS.with(|cell| {
            let mut visited = cell.borrow_mut();
            visited.clear_and_resize(machine_count);
            while let Some(machine) = pending.pop() {
                let Some(slot) = self.machine_slots.slot(machine) else {
                    reached.missing.push(machine);
                    continue;
                };
                if !visited.mark(slot as u32) {
                    continue;
                }
                reached.slots.push(slot);
                visit(slot, &mut pending);
            }
        });
        if reached.slots.len() > 1 && !reached.slots.is_sorted() {
            reached.slots.sort_unstable();
        }
        if reached.missing.len() > 1 {
            if !reached.missing.is_sorted() {
                reached.missing.sort_unstable();
            }
            reached.missing.dedup();
        }
        reached
    }

    /// Only dynamic callers read the initial graph. Resolve all their targets
    /// before replacing any row, then append initial failures in their original order.
    fn readapt_dynamic(
        &self,
        kind: DescriptorSlotKind,
        rows: Vec<RowResult>,
        selected_calls: &[BoundaryCall],
        generic_calls: GenericCallInputs<'_>,
    ) -> Vec<RowResult> {
        let dynamic_slots = self.dynamic_slots();
        if dynamic_slots.is_empty() {
            return rows;
        }
        let callers: Vec<_> = rows
            .iter()
            .filter_map(|row| row.as_ref().ok())
            .enumerate()
            .filter_map(|(index, row)| {
                let slot = self.machine_slots.slot(row.id)?;
                members_contains(dynamic_slots, slot).then_some((index, slot))
            })
            .collect();
        if callers.is_empty() {
            return rows;
        }
        let mut initial = Vec::with_capacity(rows.len());
        let mut failures = Vec::new();
        for row in rows {
            match row {
                Ok(row) => initial.push(row),
                Err(error) => failures.push(Err(error)),
            }
        }
        let replacements: Vec<_> = callers
            .into_iter()
            .map(|(index, slot)| {
                (
                    index,
                    self.adapt(kind, slot, selected_calls, generic_calls, Some(&initial)),
                )
            })
            .collect();
        let mut rows: Vec<_> = initial.into_iter().map(Ok).chain(failures).collect();
        for (index, row) in replacements {
            rows[index] = row;
        }
        rows
    }
}

thread_local! {
    static REACH_EPOCHS: std::cell::RefCell<arena::EpochMarks> =
        std::cell::RefCell::new(arena::EpochMarks::new(0));
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = REACH_EPOCHS.try_with(|cell| {
        *cell.borrow_mut() = arena::EpochMarks::new(0);
    });
}

#[cfg(test)]
mod immutable_reuse_tests {
    use super::*;
    use semantic_vocabulary::OperationId;
    use terminal_psi::{Operation, OperationKind, OperationResult};

    fn machine_id(number: u64) -> MachineId {
        MachineId::new(number).expect("nonzero machine id")
    }

    fn unit_call(operation: u64, callee: u64) -> Operation {
        Operation::unsuspended(
            OperationId::new(operation).expect("nonzero operation id"),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: machine_id(callee),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        )
    }

    fn two_machine_module() -> TerminalModule {
        let mut module = TerminalModule::for_entry(machine_id(1));
        module.machines = vec![
            tests::machine(1, vec![unit_call(1, 2)]),
            tests::machine(2, Vec::new()),
        ];
        module
    }

    #[test]
    fn cold_tiles_follow_static_callers_without_adapting_rows() {
        let module = two_machine_module();
        let analyses = ModuleAnalyses::new_for_storage(&module, false).unwrap();
        assert_eq!(
            analyses.reference_end_affected_machines(&[], &[machine_id(2)]),
            Some(vec![machine_id(1), machine_id(2)])
        );
        let family = analyses.family(DescriptorSlotKind::BorrowedStorage);
        assert!(family.by_slot.iter().all(|row| row.get().is_none()));
    }

    #[test]
    fn dynamic_callers_join_only_when_a_transitive_caller_is_a_descriptor_target() {
        use semantic_vocabulary::{CallableContractId, ContractId, MachineDescriptorId};
        use terminal_psi::{
            BoundaryMachineResult, MachineContract, TerminalCallableContract,
            TerminalCallableEnvelope, TerminalCallableTermination, TerminalIdentityIndex,
            TerminalMachineDescriptor, TerminalMachineDescriptorOrigin, TerminalMachineResult,
        };
        let mut module = two_machine_module();
        let contract = CallableContractId::new(1).unwrap();
        module
            .execution
            .callables
            .contracts
            .push(TerminalCallableContract {
                id: contract,
                identity: TerminalIdentityIndex(1),
                requirement: None,
                scalar_parameters: Vec::new(),
                parameter_order: Vec::new(),
                structural_parameters: Vec::new(),
                result: BoundaryMachineResult::Unit,
                proof_result: TerminalMachineResult::Unit,
                entry_claim_paths: Vec::new(),
                result_claim_paths: Vec::new(),
                proof: MachineContract::empty(ContractId::new(1).unwrap()),
                evidence_contract: Vec::new(),
                envelope: TerminalCallableEnvelope {
                    service_reach: Vec::new(),
                    invocations: Vec::new(),
                    suspends: false,
                    blocks: false,
                    termination: TerminalCallableTermination::NotGuaranteed,
                },
            });
        let dynamic = terminal_psi::Operation::unsuspended(
            semantic_vocabulary::OperationId::new(1).unwrap(),
            terminal_psi::OperationResult::Unit,
            terminal_psi::OperationKind::CallMachine {
                callee: semantic_vocabulary::ValueId::new(1).unwrap(),
                contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
                arguments: Default::default(),
                erased_arguments: Default::default(),
                erased_proof_arguments: Default::default(),
                structural_arguments: Default::default(),
                claim_transfers: Default::default(),
                requirement_obligations: Default::default(),
                crash_continuations: Default::default(),
            },
        );

        module.machines.push(tests::machine(3, vec![dynamic]));
        module
            .machines
            .push(tests::machine(4, vec![unit_call(1, 3)]));
        module.machines.push(tests::machine(5, Vec::new()));
        module
            .execution
            .callables
            .descriptors
            .push(TerminalMachineDescriptor {
                id: MachineDescriptorId::new(1).unwrap(),
                contract,
                machine: machine_id(5),
                origin: TerminalMachineDescriptorOrigin {
                    application: TerminalIdentityIndex(2),
                    conformance: None,
                    requirement: None,
                },
                refinement_obligations: Vec::new(),
                refinement_evidence: Vec::new(),
            });
        let affected = |module: &TerminalModule| {
            ModuleAnalyses::new_for_storage(module, false)
                .unwrap()
                .reference_end_affected_machines(&[], &[machine_id(2)])
        };
        assert_eq!(affected(&module), Some(vec![machine_id(1), machine_id(2)]));
        module.execution.callables.descriptors[0].machine = machine_id(1);
        assert_eq!(affected(&module), Some((1..=4).map(machine_id).collect()));
    }

    fn with_callee_summary(module: &TerminalModule) -> ReusableModuleAnalyses {
        let analyses = ModuleAnalyses::new(module).unwrap();
        let rows = analyses
            .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [machine_id(1)])
            .unwrap();
        let mut flow = analyses.analysis(DescriptorSlotKind::BorrowedStorage, &rows);
        // Write frames and borrowed-storage summaries are cached separately.
        flow.publish_summary(machine_id(2));
        assert!(analyses.holds_summary(machine_id(2)));
        analyses.into_reusable()
    }

    #[test]
    fn from_reusable_immutable_preserves_summaries_and_fails_closed() {
        let module = two_machine_module();
        let reusable = with_callee_summary(&module);
        assert!(reusable.matches(&module));
        let rebound = ModuleAnalyses::from_reusable_immutable(&module, reusable).unwrap();
        assert!(rebound.holds_summary(machine_id(2)));

        // Empty-mutation `from_reusable` uses the same immutable fast path.
        let rebound_again =
            ModuleAnalyses::from_reusable(&module, rebound.into_reusable(), &[]).unwrap();
        assert!(rebound_again.holds_summary(machine_id(2)));

        // Negative twin 1: different machine count fails closed to a fresh bundle.
        let mut grown = two_machine_module();
        grown.machines.push(tests::machine(3, Vec::new()));
        let reusable_for_grown = rebound_again.into_reusable();
        assert!(!reusable_for_grown.matches(&grown));
        let fresh_grown =
            ModuleAnalyses::from_reusable_immutable(&grown, reusable_for_grown).unwrap();
        assert_eq!(fresh_grown.machine_slots().len(), 3);
        assert!(!fresh_grown.holds_summary(machine_id(2)));

        // Negative twin 2: same length with a renamed machine ID fails closed.
        let reusable_for_renamed = with_callee_summary(&module);
        let mut renamed = two_machine_module();
        renamed.machines[1].id = machine_id(99);
        assert!(!reusable_for_renamed.matches(&renamed));
        let fresh_renamed =
            ModuleAnalyses::from_reusable_immutable(&renamed, reusable_for_renamed).unwrap();
        assert!(fresh_renamed.machine(machine_id(99)).is_some());
        assert!(!fresh_renamed.holds_summary(machine_id(2)));

        // Negative twin 3: same length with duplicate machine IDs refuses the module.
        let reusable_for_duplicate = with_callee_summary(&module);
        let mut duplicate = two_machine_module();
        duplicate.machines[1].id = machine_id(1);
        assert!(!reusable_for_duplicate.matches(&duplicate));
        assert!(matches!(
            ModuleAnalyses::from_reusable_immutable(&duplicate, reusable_for_duplicate),
            Err(DescriptorGraphError::MissingOrAmbiguousMachine(id)) if id == machine_id(1)
        ));
    }

    #[test]
    fn from_reusable_result_headers_invalidates_producers_and_callers_keeping_tiles_and_unrelated_warm()
     {
        let mut module = TerminalModule::for_entry(machine_id(1));
        module.machines = vec![
            tests::machine(1, vec![unit_call(1, 2)]),
            tests::machine(2, Vec::new()),
            tests::machine(3, Vec::new()),
        ];
        let analyses = ModuleAnalyses::new_for_storage(&module, false).unwrap();
        let rows_all = analyses
            .descriptor_closure(
                DescriptorSlotKind::BorrowedStorage,
                [machine_id(1), machine_id(3)],
            )
            .unwrap();
        let mut flow = analyses.analysis(DescriptorSlotKind::BorrowedStorage, &rows_all);
        flow.publish_summary(machine_id(1));
        flow.publish_summary(machine_id(2));
        flow.publish_summary(machine_id(3));
        assert!(analyses.holds_summary(machine_id(1)));
        assert!(analyses.holds_summary(machine_id(2)));
        assert!(analyses.holds_summary(machine_id(3)));
        assert!(analyses.tile_summary(0).is_some());
        assert!(analyses.tile_summary(1).is_some());
        assert!(analyses.tile_summary(2).is_some());

        // Mutating machine 2's result header (slot 1) must invalidate slot 1
        // and its direct caller (slot 0), while keeping unrelated slot 2's
        // summary and all storage tiles warm.
        let rebound =
            ModuleAnalyses::from_reusable_result_headers(&module, analyses.into_reusable(), &[1])
                .unwrap();
        assert!(rebound.tile_summary(0).is_some());
        assert!(rebound.tile_summary(1).is_some());
        assert!(rebound.tile_summary(2).is_some());
        assert!(!rebound.holds_summary(machine_id(2)));
        assert!(!rebound.holds_summary(machine_id(1)));
        assert!(rebound.holds_summary(machine_id(3)));
    }

    #[test]
    fn plan_for_publication_warms_write_frames_for_claims_and_refuses_invoking_and_boundary() {
        use semantic_vocabulary::{PlaceId, StructuralPlaceKind, StructuralTypeId};
        use terminal_psi::{
            BoundaryParameterKind, OperationResult, StructuralAccess, StructuralMultiplicity,
            StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralRecordStorage,
            StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
        };

        let make_record =
            |raw: u64, nominal_cleanup: Option<MachineId>| StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: StructuralTypeId::new(raw).unwrap(),
                identity: TerminalIdentityIndex(raw as u32),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Affine,
                no_code_affine_cleanup: nominal_cleanup.is_none(),
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: nominal_cleanup.map(|cleanup_id| {
                    terminal_psi::NominalCleanupSelection {
                        declaration: terminal_psi::NominalDeclarationIdentity::new(
                            TerminalIdentityIndex(raw as u32),
                        ),
                        cleanup_machine: Some(cleanup_id),
                        authorized_consumers: vec![cleanup_id],
                    }
                }),
                quotient_carrier: None,
                scalar_restriction: None,
                requires: Vec::new(),
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
            };
        let make_ref = |raw: u64, referent: u64| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(raw).unwrap(),
            identity: TerminalIdentityIndex(raw as u32),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
            shape: StructuralTypeShape::Reference {
                referent: StructuralTypeId::new(referent).unwrap(),
                access: StructuralAccess::SharedBorrow,
            },
        };
        let attach_borrowed_param = |machine: &mut terminal_psi::TerminalMachine, ref_type: u64| {
            let place = PlaceId::new(1).unwrap();
            machine.contract.structural_parameters = vec![StructuralParameterDeclaration {
                place,
                position: 0,
                structural_type: StructuralTypeId::new(ref_type).unwrap(),
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            }];
            machine.contract.parameter_order = vec![BoundaryParameterKind::Structural];
            machine.structural_places = vec![StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }]
            .into();
        };
        let attach_owned_param = |machine: &mut terminal_psi::TerminalMachine, rec_type: u64| {
            let place = PlaceId::new(2).unwrap();
            machine
                .contract
                .structural_parameters
                .push(StructuralParameterDeclaration {
                    place,
                    position: 1,
                    structural_type: StructuralTypeId::new(rec_type).unwrap(),
                    multiplicity: StructuralMultiplicity::Affine,
                    access: StructuralAccess::Owned,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                });
            machine
                .contract
                .parameter_order
                .push(BoundaryParameterKind::Structural);
            let mut places = machine.structural_places.to_vec();
            places.push(StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position: 1 },
            });
            machine.structural_places = places.into();
        };

        // Case 1 (positive): non-invoking `DiscardRoot` affine param + borrowed param +
        // `with_claims == true` MUST pre-warm `precise_write_frame`.
        let mut clean_module = TerminalModule::for_entry(machine_id(1));
        clean_module.types.structural_types = vec![make_record(1, None), make_ref(2, 1)];
        let mut clean_root = tests::machine(1, vec![unit_call(1, 2)]);
        attach_borrowed_param(&mut clean_root, 2);
        attach_owned_param(&mut clean_root, 1);
        clean_module.machines = vec![clean_root, tests::machine(2, Vec::new())];
        let clean_analyses = ModuleAnalyses::new_for_storage(&clean_module, false).unwrap();
        let clean_plan = clean_analyses
            .affine(machine_id(1))
            .unwrap()
            .plan_for_publication(true)
            .unwrap();
        assert!(clean_plan.unavailable.is_empty());
        assert!(
            clean_analyses
                .descriptor_summaries
                .get()
                .and_then(|summaries| summaries.precise_write_frame(machine_id(1)))
                .is_some(),
            "clean non-invoking machine with `with_claims == true` should pre-warm precise write frame"
        );

        // Case 2 (negative): owned affine param with nominal cleanup (`InvokeOwned`)
        // MUST NOT pre-warm `precise_write_frame` inside `plan_for_publication`.
        let mut invoking_module = TerminalModule::for_entry(machine_id(1));
        invoking_module.types.structural_types =
            vec![make_record(1, Some(machine_id(2))), make_ref(2, 1)];
        let mut invoking_root = tests::machine(1, Vec::new());
        attach_borrowed_param(&mut invoking_root, 2);
        attach_owned_param(&mut invoking_root, 1);
        let mut cleanup_fn = tests::machine(2, Vec::new());
        let cleanup_place = PlaceId::new(1).unwrap();
        cleanup_fn.contract.structural_parameters = vec![StructuralParameterDeclaration {
            place: cleanup_place,
            position: 0,
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Affine,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }];
        cleanup_fn.contract.parameter_order = vec![BoundaryParameterKind::Structural];
        cleanup_fn.structural_places = vec![StructuralPlaceDeclaration {
            id: cleanup_place,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        }]
        .into();
        invoking_module.machines = vec![invoking_root, cleanup_fn];
        let invoking_analyses = ModuleAnalyses::new_for_storage(&invoking_module, false).unwrap();
        let invoking_plan = invoking_analyses
            .affine(machine_id(1))
            .unwrap()
            .plan_for_publication(true)
            .unwrap();
        assert!(
            invoking_plan.cleanup.iter().any(|(_, actions)| {
                actions.iter().any(|action| {
                    matches!(
                        action,
                        terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                    )
                })
            }),
            "setup must produce an InvokeOwned cleanup action"
        );
        assert!(
            invoking_analyses
                .descriptor_summaries
                .get()
                .and_then(|summaries| summaries.precise_write_frame(machine_id(1)))
                .is_none(),
            "InvokeOwned cleanup must not pre-warm precise write frame"
        );

        // Case 3 (negative): boundary-calling machine (`has_boundary == true`)
        // MUST NOT pre-warm `precise_write_frame`.
        let mut boundary_module = TerminalModule::for_entry(machine_id(1));
        boundary_module.types.structural_types = vec![make_record(1, None), make_ref(2, 1)];
        let boundary_id = semantic_vocabulary::BoundaryMachineId::new(1).expect("boundary id");
        boundary_module.interfaces.boundary_machines.push(
            terminal_psi::BoundaryMachineDeclaration {
                id: boundary_id,
                declaration: None,
                numeric_intrinsic: None,
                role: terminal_psi::BoundaryDeclarationRole::Callable,
                kind: terminal_psi::BoundaryRequirementKind::Machine,
                completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                unconditional_termination: true,
                identity: TerminalIdentityIndex(0),
                owner: terminal_psi::NominalDeclarationIdentity::new(TerminalIdentityIndex(0)),
                attachment: None,
                parameter_order: Vec::new(),
                scalar_parameters: Vec::new(),
                scalar_secret_parameters: Vec::new(),
                crash_routes: Vec::new(),
                structural_parameters: Vec::new(),
                result: terminal_psi::BoundaryMachineResult::Unit,
                result_lifetimes: None,
                requires: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
                fixed_service_reach: Vec::new(),
                service_reach_is_installation_bound: false,
                owning_service: None,
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
            },
        );
        let boundary_call = Operation::unsuspended(
            OperationId::new(1).expect("nonzero op"),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: boundary_id,
                arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                completion_receipts: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
            },
        );
        let mut boundary_root = tests::machine(1, vec![boundary_call]);
        attach_borrowed_param(&mut boundary_root, 2);
        boundary_module.machines = vec![boundary_root];
        let boundary_analyses = ModuleAnalyses::new_for_storage(&boundary_module, false).unwrap();
        let _ = boundary_analyses
            .affine(machine_id(1))
            .unwrap()
            .plan_for_publication(true)
            .unwrap();
        assert!(
            boundary_analyses
                .descriptor_summaries
                .get()
                .and_then(|summaries| summaries.precise_write_frame(machine_id(1)))
                .is_none(),
            "boundary-calling machine must not pre-warm precise write frame"
        );
    }
}

#[test]
fn storage_stream_respects_warm_descriptor_byte_budget() {
    let mut module = TerminalModule::declarations();
    module.machines = (1..=300u64)
        .map(|identity| tests::machine(identity, Vec::new()))
        .collect();
    // Under budget: all streamed slots stay resident for downstream passes.
    let mut warm_analyses = ModuleAnalyses::new(&module).unwrap();
    let roots = module.machines.iter().take(257).map(|machine| machine.id);
    let members = warm_analyses
        .stream_borrowed_storage_closure_with_budget(
            roots.clone(),
            256,
            WARM_DESCRIPTOR_ROW_BYTES,
            |_| Ok::<_, ()>(()),
        )
        .unwrap()
        .unwrap()
        .unwrap();
    assert_eq!(members, (0..257).collect::<Vec<_>>());
    let warm_resident = warm_analyses.warm_borrowed_storage_slots();
    assert!(warm_resident[..257].iter().all(|&kept| kept));
    assert!(!warm_resident[257..].contains(&true));

    // Over tight budget: completed batches evict smoothly while keeping call edges intact.
    let mut bounded_analyses = ModuleAnalyses::new(&module).unwrap();
    let bounded_members = bounded_analyses
        .stream_borrowed_storage_closure_with_budget(roots, 256, 1, |_| Ok::<_, ()>(()))
        .unwrap()
        .unwrap()
        .unwrap();
    assert_eq!(bounded_members, (0..257).collect::<Vec<_>>());
    assert_eq!(bounded_analyses.resident_descriptor_bytes(), 0);
    let bounded_resident = bounded_analyses.warm_borrowed_storage_slots();
    assert!(!bounded_resident.contains(&true));
}

#[test]
fn wave_slot_evictor_keeps_live_shared_callee_and_evicts_completed_leaves() {
    let mut module = TerminalModule::declarations();
    // Slot 0 (MachineId 1): shared leaf called by slot 1 (wave 1) and slot 2 (wave 2).
    // Slot 3 (MachineId 4): completed leaf in wave 0 with zero remaining callers.
    let leaf = tests::machine(1, Vec::new());
    let call_leaf = |op_id: u64| {
        terminal_psi::Operation::unsuspended(
            semantic_vocabulary::OperationId::new(op_id).unwrap(),
            terminal_psi::OperationResult::Unit,
            terminal_psi::OperationKind::CallUnit {
                callee: semantic_vocabulary::MachineId::new(1).unwrap(),
                arguments: Default::default(),
                erased_arguments: Default::default(),
                erased_proof_arguments: Default::default(),
                structural_arguments: Default::default(),
                claim_transfers: Default::default(),
                requirement_obligations: Default::default(),
                crash_continuations: Default::default(),
            },
        )
    };
    let caller_a = tests::machine(2, vec![call_leaf(1)]);
    let caller_b = tests::machine(3, vec![call_leaf(1)]);
    let orphan_leaf = tests::machine(4, Vec::new());
    module.machines = vec![leaf, caller_a, caller_b, orphan_leaf];

    let mut analyses = ModuleAnalyses::new_for_storage(&module, false).unwrap();
    let waves = vec![vec![0usize, 3usize], vec![1usize], vec![2usize]];
    // Budget smaller than 2 rows but large enough to hold the single live callee (slot 0).
    let single_row_bytes = {
        let _ = analyses
            .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [module.machines[0].id])
            .unwrap();
        analyses.resident_descriptor_bytes()
    };
    let mut evictor = WaveSlotEvictor::from_waves_with_budget(
        &module,
        analyses.tiles(),
        &waves,
        single_row_bytes,
    );

    // Wave 0 adapts slots 0 and 3 -> resident bytes exceed single_row_bytes.
    let _ = analyses
        .descriptor_closure(
            DescriptorSlotKind::BorrowedStorage,
            [module.machines[0].id, module.machines[3].id],
        )
        .unwrap();
    evictor.finish_wave(&mut analyses, &waves[0]);
    let after_wave0 = analyses.warm_borrowed_storage_slots();
    assert!(
        after_wave0[0],
        "shared callee with remaining callers must stay warm after wave 0"
    );
    assert!(
        !after_wave0[3],
        "completed leaf with zero remaining callers must be evicted"
    );

    // Wave 1 adapts slot 1 (calls slot 0) -> slot 1 completes and evicts; slot 0 STILL has caller_b.
    let _ = analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [module.machines[1].id])
        .unwrap();
    evictor.finish_wave(&mut analyses, &waves[1]);
    let after_wave1 = analyses.warm_borrowed_storage_slots();
    assert!(
        after_wave1[0],
        "shared callee with wave-2 caller still pending must stay warm"
    );
    assert!(!after_wave1[1], "completed caller_a must be evicted");

    // Wave 2 finishes final caller of slot 0 -> both slot 2 and slot 0 reach 0 uses and evict.
    let _ = analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [module.machines[2].id])
        .unwrap();
    evictor.finish_wave(&mut analyses, &waves[2]);
    let after_wave2 = analyses.warm_borrowed_storage_slots();
    assert!(!after_wave2[0] && !after_wave2[2]);
}

#[test]
fn affine_wave_projects_dense_reached_subgraph_and_preserves_dynamic_guard() {
    let mut module = TerminalModule::declarations();
    // 17,000 machines (> legacy 16,384 cliff) with two callers near the end calling a leaf.
    let call_leaf = terminal_psi::Operation::unsuspended(
        semantic_vocabulary::OperationId::new(1).unwrap(),
        terminal_psi::OperationResult::Unit,
        terminal_psi::OperationKind::CallUnit {
            callee: semantic_vocabulary::MachineId::new(1).unwrap(),
            arguments: Default::default(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            structural_arguments: Default::default(),
            claim_transfers: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
        },
    );
    let mut machines = Vec::with_capacity(17_000);
    for id in 1..=16_998u64 {
        machines.push(tests::machine(id, Vec::new()));
    }
    machines.push(tests::machine(16_999, vec![call_leaf.clone()]));
    machines.push(tests::machine(17_000, vec![call_leaf]));
    module.machines = machines;

    let analyses = ModuleAnalyses::new(&module).unwrap();
    let wave = analyses.affine_wave([16_998usize, 16_999usize]);
    let view_a = wave
        .view(semantic_vocabulary::MachineId::new(16_999).unwrap())
        .expect("dense AffineWave must project above legacy 16,384 cliff");
    let view_b = wave
        .view(semantic_vocabulary::MachineId::new(17_000).unwrap())
        .expect("dense AffineWave must project second root above legacy 16,384 cliff");
    let ids_a: Vec<_> = view_a.machine_ids().collect();
    let ids_b: Vec<_> = view_b.machine_ids().collect();
    assert_eq!(
        ids_a,
        vec![
            semantic_vocabulary::MachineId::new(1).unwrap(),
            semantic_vocabulary::MachineId::new(16_999).unwrap(),
        ]
    );
    assert_eq!(
        ids_b,
        vec![
            semantic_vocabulary::MachineId::new(1).unwrap(),
            semantic_vocabulary::MachineId::new(17_000).unwrap(),
        ]
    );

    // Negative twin: adding a dynamic call (`CallMachine`) keeps AffineWave fail-closed (`None`).
    let dynamic_call = terminal_psi::Operation::unsuspended(
        semantic_vocabulary::OperationId::new(1).unwrap(),
        terminal_psi::OperationResult::Unit,
        terminal_psi::OperationKind::CallMachine {
            contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
            callee: semantic_vocabulary::ValueId::new(1).unwrap(),
            arguments: Default::default(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            structural_arguments: Default::default(),
            claim_transfers: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
        },
    );
    module.machines[5] = tests::machine(6, vec![dynamic_call]);
    let dynamic_analyses = ModuleAnalyses::new(&module).unwrap();
    let dynamic_wave = dynamic_analyses.affine_wave([16_998usize, 16_999usize]);
    assert!(
        dynamic_wave
            .view(semantic_vocabulary::MachineId::new(16_999).unwrap())
            .is_none(),
        "AffineWave must fail closed to None whenever dynamic_slots is non-empty"
    );
}
