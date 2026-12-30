// Anchor module for sharing completed per-machine borrowed-storage summaries,
// validated flow graphs, and precise write frames across analyses within one
// `TerminalModule` (including across parallel worker threads).
//
// Each table indexes machines by dense rank in a sorted `machines` Vec and stores
// per-machine `OnceLock` cells so the first worker to complete a machine publishes
// its `Arc` without locking on subsequent reads. Every `PublishedSummary` records
// its sorted `callees` and call-graph `height` so `DescriptorDataflow::adopted_summary`
// only reuses an entry when the caller's remaining depth budget and local cache
// state would reach the exact same result.
//
// When a module edits a subset of machine bodies in place, `into_reusable` /
// `from_reusable_split` detaches the lifetime-free tables, runs CSR reverse-edge
// reachability (`crate::dependents::mark_dependents`) over published callee edges
// to clear summary-mutated machines and their transitive callers, clears only
// local rows for local-only edits, and drops write frames (which depend on direct
// callees outside dataflow summaries).

// Scope boundary: `ModuleSummaries` serves the exact `DescriptorSlotKind` it was built for (`BorrowedStorage` or `References`)
// over unedited rows of the exact row family (or pointer-equal types/nominal-calls
// slice) it was built from, and refuses closures containing dynamic-call machines
// whose adapted rows vary by closure.

// Provenance: unit tests for adoption, depth bounds, and permission-history sharing
// live in `module_summaries/tests.rs` and `module_summaries/bundle_tests.rs`.

use super::StorageWriteTarget;
use super::engine::Summary;
use crate::dependents::mark_dependents;
use crate::descriptors::descriptor_results::{
    DescriptorDefinition, DescriptorMachine, DescriptorSlotKind,
};
use crate::module_analyses::{DescriptorRowView, RowFamilyIdentity};
use semantic_vocabulary::{MachineId, PlaceId, StructuralTypeId};
use std::sync::{Arc, OnceLock};
use terminal_psi::generic_calls::NominalCallType;
use terminal_psi::{StructuralAccess, StructuralTypeDeclaration, TerminalModule};

/// Compact callee parameter and private-storage signature retained alongside
/// `precise_write_frame` so callers can map callee parameter writes and check
/// conservative write ceilings without re-adapting evicted `DescriptorMachine` rows.
#[derive(Clone, Copy)]
pub(crate) struct CalleeWriteFrameParam {
    pub(crate) place: PlaceId,
    pub(crate) position: usize,
    pub(crate) access: StructuralAccess,
    pub(crate) structural_type: StructuralTypeId,
    pub(crate) unique_place: bool,
}

#[derive(Clone)]
pub(crate) struct CalleeWriteFrameMeta {
    pub(crate) typed_memory: bool,
    pub(crate) no_native_write_reach: bool,
    pub(crate) parameters: Box<[CalleeWriteFrameParam]>,
}

impl CalleeWriteFrameMeta {
    pub(crate) fn from_machine(machine: &DescriptorMachine) -> Self {
        let mut parameters = Vec::new();
        for row in &machine.places {
            if let DescriptorDefinition::Parameter {
                position,
                access,
                structural_type,
            } = row.definition
            {
                parameters.push(CalleeWriteFrameParam {
                    place: row.place,
                    position,
                    access,
                    structural_type,
                    unique_place: machine.unique_place(row.place).is_some(),
                });
            }
        }
        Self {
            typed_memory: machine.private_storage.typed_memory,
            no_native_write_reach: machine.private_storage.no_native_write_reach,
            parameters: parameters.into_boxed_slice(),
        }
    }

    pub(crate) fn parameter(
        &self,
        root: PlaceId,
    ) -> Option<(usize, StructuralAccess, StructuralTypeId)> {
        self.parameters
            .iter()
            .find(|param| param.place == root && param.unique_place)
            .map(|param| (param.position, param.access, param.structural_type))
    }
}

/// Completed per-machine summaries (`BorrowedStorage` or `References`) of one module, shared by
/// the analyses that check its machines, including those on other workers.
///
/// An analysis may use this table only if its rows are this module's
/// borrowed-storage closure built with no selected calls and this table's
/// nominal calls (`terminal_borrowed_storage_graph_with_nominal_calls`),
/// unedited. `DescriptorAnalysis::share_summaries` checks what the rows and
/// arguments show of that.
///
/// A `ModuleAnalyses` bundle keeps one table for its borrowed-storage row
/// family. That table serves only rows the family shares: the bundle adapted
/// them from the module it borrows, which nothing can edit while the bundle
/// exists.
#[derive(Default)]
struct MachineSummarySlot {
    published: OnceLock<PublishedSummary>,
    validated_graph: OnceLock<Option<Arc<super::case_flow::ValidatedGraph>>>,
    precise_write_frame: OnceLock<Arc<Option<Vec<StorageWriteTarget>>>>,
    write_frame_meta: OnceLock<CalleeWriteFrameMeta>,
    // 0 = unknown, 1 = transitively typed-memory safe, 2 = reaches untyped/unknown/unresolved write.
    typed_storage_status: std::sync::atomic::AtomicU8,
    // 0 = unknown, 1 = transitively clean for empty_interface_summary, 2 = invalidates/fails.
    empty_interface_body_status: std::sync::atomic::AtomicU8,
}

struct SummaryTables {
    slots: Vec<MachineSummarySlot>,
}

impl SummaryTables {
    fn new(machine_count: usize) -> Self {
        let mut slots = Vec::with_capacity(machine_count);
        slots.resize_with(machine_count, MachineSummarySlot::default);
        Self { slots }
    }
}

pub(crate) struct ReusableSummaries {
    machines: Vec<MachineId>, // Sorted unique machine IDs; index is the dense rank into `tables`.
    dynamic: Vec<MachineId>, // Sorted machine IDs containing dynamic calls; excluded from cross-closure sharing.
    tables: SummaryTables,
}

impl ReusableSummaries {
    /// Extracts a previously completed borrowed-storage summary for `machine`
    /// when the module has no dynamic-call machines.
    pub(crate) fn extract_published(&self, machine: MachineId) -> Option<PublishedSummary> {
        if !self.dynamic.is_empty() {
            return None;
        }
        let rank = machine_rank(&self.machines, machine)?;
        self.tables.slots.get(rank)?.published.get().cloned()
    }

    /// Drops cached per-machine `ValidatedGraph`s while retaining all published
    /// summaries, precise write frames, and transitive status bits.
    pub fn evict_validated_graphs(&mut self) {
        let mut evicted: Vec<Option<Arc<super::case_flow::ValidatedGraph>>> = Vec::new();
        for slot in &mut self.tables.slots {
            if let Some(graph) = slot.validated_graph.take() {
                evicted.push(graph);
            }
        }
        if evicted.len() >= 64 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            evicted.into_par_iter().for_each(drop);
        }
    }

    /// Drops cached `ValidatedGraph`s only for completed slots whose callers
    /// have all finished, keeping every active callee warm.
    pub fn evict_validated_graphs_for_slots(&mut self, slots: &[usize]) {
        let mut evicted: Vec<Option<Arc<super::case_flow::ValidatedGraph>>> = Vec::new();
        for &slot in slots {
            if let Some(entry) = self.tables.slots.get_mut(slot)
                && let Some(graph) = entry.validated_graph.take()
            {
                evicted.push(graph);
            }
        }
        if evicted.len() >= 64 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            evicted.into_par_iter().for_each(drop);
        }
    }
}

pub struct ModuleSummaries<'m> {
    slot_kind: DescriptorSlotKind,
    types: &'m [StructuralTypeDeclaration],
    nominal_calls: &'m [NominalCallType],
    /// The bundle row family this table serves, or `None` for a table that
    /// serves caller-built rows.
    family: Option<RowFamilyIdentity>,
    /// Sorted, unique: an entry's index is its machine's rank here.
    machines: Vec<MachineId>,
    /// Sorted: machines whose bodies make a dynamic call.
    dynamic: Vec<MachineId>,
    tables: SummaryTables,
}

#[derive(Clone)]
pub(crate) struct PublishedSummary {
    /// As first computed, before any storage frame was attached. An analysis
    /// that adopts it and later attaches a frame copies it first.
    pub(crate) summary: Arc<Summary>,
    /// The summaries its state analysis asked for, sorted and unique. Empty
    /// when the summary needed no state analysis.
    pub(crate) callees: Arc<[MachineId]>,
    /// How many nested calls below this one compute states, or `None` when
    /// no state analysis happens at or below it.
    pub(crate) height: Option<usize>,
}

fn machine_rank(machines: &[MachineId], machine: MachineId) -> Option<usize> {
    if let Some(&first) = machines.first()
        && let Some(offset) = machine.get().checked_sub(first.get())
        && let Ok(offset) = usize::try_from(offset)
        && machines.get(offset) == Some(&machine)
    {
        return Some(offset);
    }
    machines.binary_search(&machine).ok()
}

impl<'m> ModuleSummaries<'m> {
    pub fn borrowed_storage(
        module: &'m TerminalModule,
        nominal_calls: &'m [NominalCallType],
    ) -> Self {
        Self::over(
            &module.types.structural_types,
            nominal_calls,
            module.machines.iter().map(|machine| machine.id),
            Vec::new(),
        )
    }

    /// Build a shared summary table for parallel `DescriptorAnalysis::with_reference_slots`
    /// workers over the exact immutable `types` and `machines` slices.
    pub fn reference_slots(
        types: &'m [StructuralTypeDeclaration],
        machines: &'m [DescriptorMachine],
    ) -> Self {
        let mut summaries = Self::over(
            types,
            &[],
            machines.iter().map(|machine| machine.id),
            Vec::new(),
        );
        summaries.slot_kind = DescriptorSlotKind::References;
        summaries
    }

    pub(crate) fn over(
        types: &'m [StructuralTypeDeclaration],
        nominal_calls: &'m [NominalCallType],
        machines: impl IntoIterator<Item = MachineId>,
        dynamic: Vec<MachineId>,
    ) -> Self {
        let mut machines = machines.into_iter().collect::<Vec<_>>();
        if machines.len() > 1 && machines.windows(2).any(|pair| pair[0] >= pair[1]) {
            machines.sort_unstable();
            machines.dedup();
        }
        let tables = SummaryTables::new(machines.len());
        Self {
            slot_kind: DescriptorSlotKind::BorrowedStorage,
            types,
            nominal_calls,
            family: None,
            machines,
            dynamic,
            tables,
        }
    }

    /// The table for a bundle's borrowed-storage row family, which adapts
    /// its rows with no nominal calls. Family-backed tables match rows by
    /// `RowFamilyIdentity`, so they borrow no module slice and keep
    /// `ModuleAnalyses<'m>` covariant in `'m`.
    pub(crate) fn for_family(
        module: &TerminalModule,
        family: RowFamilyIdentity,
    ) -> ModuleSummaries<'static> {
        let mut summaries = ModuleSummaries::over(
            &[],
            &[],
            module.machines.iter().map(|machine| machine.id),
            Vec::new(),
        );
        summaries.family = Some(family);
        summaries
    }

    /// Scoped table for write-frame workers whose rows replace some of the
    /// bundle's (`engine::ReplacedRows`). The rows are the scope's own, so no
    /// analysis outside it can read this table.
    pub(crate) fn for_replaced_rows(module: &TerminalModule) -> ModuleSummaries<'static> {
        ModuleSummaries::over(
            &[],
            &[],
            module.machines.iter().map(|machine| machine.id),
            Vec::new(),
        )
    }

    /// Scoped table shared across workers during native returned-view resolution.
    pub(crate) fn for_returned_views(
        types: &'m [StructuralTypeDeclaration],
        machines: impl IntoIterator<Item = MachineId>,
    ) -> Self {
        let mut machines = machines.into_iter().collect::<Vec<_>>();
        if machines.len() > 1 && machines.windows(2).any(|pair| pair[0] >= pair[1]) {
            machines.sort_unstable();
            machines.dedup();
        }
        let tables = SummaryTables::new(machines.len());
        Self {
            slot_kind: DescriptorSlotKind::BorrowedStorage,
            types,
            nominal_calls: &[],
            family: None,
            machines,
            dynamic: Vec::new(),
            tables,
        }
    }

    /// Detach the lifetime-free summary cache before editing specific machine
    /// bodies in place.
    pub(crate) fn into_reusable(self) -> ReusableSummaries {
        ReusableSummaries {
            machines: self.machines,
            dynamic: self.dynamic,
            tables: self.tables,
        }
    }

    /// Drops cached per-machine `ValidatedGraph`s while retaining all published
    /// summaries, precise write frames, and transitive status bits.
    pub fn evict_validated_graphs(&mut self) {
        let mut evicted: Vec<Option<Arc<super::case_flow::ValidatedGraph>>> = Vec::new();
        for slot in &mut self.tables.slots {
            if let Some(graph) = slot.validated_graph.take() {
                evicted.push(graph);
            }
        }
        if evicted.len() >= 64 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            evicted.into_par_iter().for_each(drop);
        }
    }

    /// Drops cached `ValidatedGraph`s only for completed slots whose callers
    /// have all finished, keeping every active callee warm.
    pub fn evict_validated_graphs_for_slots(&mut self, slots: &[usize]) {
        let mut evicted: Vec<Option<Arc<super::case_flow::ValidatedGraph>>> = Vec::new();
        for &slot in slots {
            if let Some(entry) = self.tables.slots.get_mut(slot)
                && let Some(graph) = entry.validated_graph.take()
            {
                evicted.push(graph);
            }
        }
        if evicted.len() >= 64 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            evicted.into_par_iter().for_each(drop);
        }
    }

    /// Rebinds retained summaries to `module`, clearing rows in both
    /// `local_only_slots` and `summary_changed_slots` while cascading reverse-
    /// caller invalidation only for `summary_changed_slots` (local-only edits
    /// such as `ReleaseReference` or non-invoking cleanup rosters cannot alter
    /// a callee's caller-visible summary or write frame).
    pub(crate) fn from_reusable_split<'r>(
        module: &TerminalModule,
        family: RowFamilyIdentity,
        mut carried: ReusableSummaries,
        local_only_slots: &[usize],
        summary_changed_slots: &[usize],
        direct_callees: impl Fn(MachineId) -> Option<&'r [MachineId]>,
    ) -> ModuleSummaries<'static> {
        if !local_only_slots.is_empty() || !summary_changed_slots.is_empty() {
            if !summary_changed_slots.is_empty() {
                for slot in &mut carried.tables.slots {
                    *slot.typed_storage_status.get_mut() = 0;
                    *slot.empty_interface_body_status.get_mut() = 0;
                }
            } else {
                for &slot in local_only_slots {
                    if let Some(machine) = module.machines.get(slot)
                        && let Some(rank) = machine_rank(&carried.machines, machine.id)
                    {
                        *carried.tables.slots[rank].typed_storage_status.get_mut() = 0;
                        *carried.tables.slots[rank]
                            .empty_interface_body_status
                            .get_mut() = 0;
                    }
                }
            }
            let machine_count = carried.machines.len();
            let mut invalidated = vec![false; machine_count];
            let mut local_invalidated = vec![false; machine_count];
            let mut any_summary_invalidated = false;
            let mut any_local_invalidated = false;
            for &slot in summary_changed_slots {
                if let Some(machine) = module.machines.get(slot)
                    && let Some(rank) = machine_rank(&carried.machines, machine.id)
                    && !invalidated[rank]
                {
                    invalidated[rank] = true;
                    any_summary_invalidated = true;
                }
            }
            for &slot in local_only_slots {
                if let Some(machine) = module.machines.get(slot)
                    && let Some(rank) = machine_rank(&carried.machines, machine.id)
                    && !invalidated[rank]
                    && !local_invalidated[rank]
                {
                    local_invalidated[rank] = true;
                    any_local_invalidated = true;
                }
            }
            if any_summary_invalidated {
                let mut reverse_edges: Vec<(u32, u32)> = Vec::new();
                for (caller_rank, slot) in carried.tables.slots.iter().enumerate() {
                    if invalidated[caller_rank] {
                        continue;
                    }
                    if let Some(entry) = slot.published.get() {
                        for &callee in entry.callees.iter() {
                            if let Some(callee_rank) = machine_rank(&carried.machines, callee) {
                                reverse_edges.push((callee_rank as u32, caller_rank as u32));
                            }
                        }
                    }
                }
                // An unreadable edge leaves no way to tell what is stale.
                if mark_dependents(&reverse_edges, &mut invalidated).is_err() {
                    invalidated.fill(true);
                }
            }
            if any_summary_invalidated || any_local_invalidated {
                let is_self_invalidated =
                    |rank: usize| invalidated[rank] || local_invalidated[rank];
                {
                    for (rank, slot) in carried.tables.slots.iter_mut().enumerate() {
                        if invalidated[rank] {
                            slot.published = OnceLock::new();
                        }
                        if is_self_invalidated(rank) {
                            slot.validated_graph = OnceLock::new();
                        }
                    }
                    // Precise write frames depend transitively on direct callees
                    // (which may differ from dataflow callees). Build the direct
                    // reverse-call closure from warm row callees for
                    // summary-changed slots; local-only slots invalidate only themselves.
                    if !carried.dynamic.is_empty() {
                        for slot in &mut carried.tables.slots {
                            slot.precise_write_frame = OnceLock::new();
                            slot.write_frame_meta = OnceLock::new();
                        }
                    } else {
                        let mut flow_invalidated = invalidated;
                        if any_summary_invalidated {
                            let mut flow_reverse_edges: Vec<(u32, u32)> = Vec::new();
                            for (caller_rank, &caller_id) in carried.machines.iter().enumerate() {
                                if flow_invalidated[caller_rank] {
                                    continue;
                                }
                                let Some(callees) = direct_callees(caller_id) else {
                                    flow_invalidated[caller_rank] = true;
                                    continue;
                                };
                                for &callee in callees {
                                    if let Some(callee_rank) =
                                        machine_rank(&carried.machines, callee)
                                    {
                                        flow_reverse_edges
                                            .push((callee_rank as u32, caller_rank as u32));
                                    } else {
                                        flow_invalidated[caller_rank] = true;
                                        break;
                                    }
                                }
                            }
                            if mark_dependents(&flow_reverse_edges, &mut flow_invalidated).is_err()
                            {
                                flow_invalidated.fill(true);
                            }
                        }
                        for (rank, slot) in carried.tables.slots.iter_mut().enumerate() {
                            if flow_invalidated[rank] || local_invalidated[rank] {
                                slot.precise_write_frame = OnceLock::new();
                                slot.write_frame_meta = OnceLock::new();
                            }
                        }
                    }
                }
            }
        }
        ModuleSummaries {
            slot_kind: DescriptorSlotKind::BorrowedStorage,
            types: &[],
            nominal_calls: &[],
            family: Some(family),
            machines: carried.machines,
            dynamic: carried.dynamic,
            tables: carried.tables,
        }
    }

    /// Whether these rows describe exactly the bodies this
    /// table's entries were computed from. A closure with a dynamic call
    /// adapts every body against that closure's own rows, so its rows can
    /// differ from another closure's rows for the same machine.
    ///
    /// A bundle's table serves rows its own family shares, whatever their
    /// closure: every such row was adapted once from the bundle's module. A
    /// caller-built table compares the declarations and nominal calls it was
    /// built with by address.
    pub(crate) fn serves(
        &self,
        types: &[StructuralTypeDeclaration],
        slot_kind: DescriptorSlotKind,
        rows: DescriptorRowView<'_>,
        nominal_calls: &[NominalCallType],
    ) -> bool {
        if slot_kind != self.slot_kind {
            return false;
        }
        match self.family {
            Some(family) => {
                if rows.family() != Some(family) {
                    return false;
                }
                if self.dynamic.is_empty() {
                    return true;
                }
                rows.machine_ids()
                    .all(|id| self.dynamic.binary_search(&id).is_err())
            }
            None => {
                std::ptr::eq(types, self.types)
                    && std::ptr::eq(nominal_calls, self.nominal_calls)
                    && rows.machine_ids().all(|id| {
                        self.rank(id).is_some()
                            && (self.dynamic.is_empty() || self.dynamic.binary_search(&id).is_err())
                    })
            }
        }
    }

    fn rank(&self, machine: MachineId) -> Option<usize> {
        machine_rank(&self.machines, machine)
    }

    pub(crate) fn get(&self, machine: MachineId) -> Option<&PublishedSummary> {
        self.tables.slots.get(self.rank(machine)?)?.published.get()
    }

    /// Every analysis that publishes a machine computes the same entry, so
    /// the first one kept is the only one.
    pub(crate) fn publish(&self, machine: MachineId, entry: PublishedSummary) {
        if let Some(slot) = self
            .rank(machine)
            .and_then(|rank| self.tables.slots.get(rank))
        {
            let _ = slot.published.set(entry);
        }
    }

    /// Seeds a pre-verified closed-prelude summary into a family-backed table
    /// without recomputing its dataflow fixed point.
    pub(crate) fn seed_published(&self, machine: MachineId, entry: PublishedSummary) {
        if self.family.is_none() || !self.dynamic.is_empty() {
            return;
        }
        self.publish(machine, entry);
    }

    pub(crate) fn precise_write_frame(
        &self,
        machine: MachineId,
    ) -> Option<Arc<Option<Vec<StorageWriteTarget>>>> {
        self.tables
            .slots
            .get(self.rank(machine)?)?
            .precise_write_frame
            .get()
            .cloned()
    }

    pub(crate) fn callee_write_frame_meta(
        &self,
        machine: MachineId,
    ) -> Option<&CalleeWriteFrameMeta> {
        self.tables
            .slots
            .get(self.rank(machine)?)?
            .write_frame_meta
            .get()
    }

    pub(crate) fn publish_precise_write_frame(
        &self,
        machine: MachineId,
        writes: Arc<Option<Vec<StorageWriteTarget>>>,
        meta: CalleeWriteFrameMeta,
    ) {
        if let Some(slot) = self
            .rank(machine)
            .and_then(|rank| self.tables.slots.get(rank))
        {
            let _ = slot.write_frame_meta.set(meta);
            let _ = slot.precise_write_frame.set(writes);
        }
    }

    /// Shared transitive typed-memory check result for `machine` in a
    /// `ModuleAnalyses` row family (where every reachable `Machine` callee is
    /// present in every closure reaching `machine`).
    pub(crate) fn typed_storage_status(&self, machine: MachineId) -> Option<bool> {
        self.family?;
        if !self.dynamic.is_empty() {
            return None;
        }
        let rank = self.rank(machine)?;
        match self.tables.slots[rank]
            .typed_storage_status
            .load(std::sync::atomic::Ordering::Relaxed)
        {
            1 => Some(true),
            2 => Some(false),
            _ => None,
        }
    }

    pub(crate) fn record_typed_storage_status(&self, machine: MachineId, typed_ok: bool) {
        if self.family.is_none() || !self.dynamic.is_empty() {
            return;
        }
        if let Some(rank) = self.rank(machine) {
            let encoded = if typed_ok { 1 } else { 2 };
            self.tables.slots[rank]
                .typed_storage_status
                .store(encoded, std::sync::atomic::Ordering::Relaxed);
        }
    }

    /// Shared transitive empty-interface body check result for `machine` in a
    /// `ModuleAnalyses` row family.
    pub(crate) fn empty_interface_body_status(&self, machine: MachineId) -> Option<bool> {
        self.family?;
        if !self.dynamic.is_empty() {
            return None;
        }
        let rank = self.rank(machine)?;
        match self.tables.slots[rank]
            .empty_interface_body_status
            .load(std::sync::atomic::Ordering::Relaxed)
        {
            1 => Some(true),
            2 => Some(false),
            _ => None,
        }
    }

    pub(crate) fn record_empty_interface_body_status(&self, machine: MachineId, clean: bool) {
        if self.family.is_none() || !self.dynamic.is_empty() {
            return;
        }
        if let Some(rank) = self.rank(machine) {
            let encoded = if clean { 1 } else { 2 };
            self.tables.slots[rank]
                .empty_interface_body_status
                .store(encoded, std::sync::atomic::Ordering::Relaxed);
        }
    }

    pub(crate) fn validated_graph_or_init(
        &self,
        machine: MachineId,
        compute: impl FnOnce() -> Option<super::case_flow::ValidatedGraph>,
    ) -> Option<Arc<super::case_flow::ValidatedGraph>> {
        let slot = self
            .rank(machine)
            .and_then(|rank| self.tables.slots.get(rank));
        match slot {
            Some(cell) => cell
                .validated_graph
                .get_or_init(|| compute().map(Arc::new))
                .clone(),
            None => compute().map(Arc::new),
        }
    }
}

#[cfg(test)]
mod bundle_tests;
#[cfg(test)]
mod tests;
