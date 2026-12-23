// Anchor module for sharing completed per-machine borrowed-storage summaries,
// validated flow graphs, precise write frames, and prepared flows across analyses
// within one `TerminalModule` (including across parallel worker threads).
//
// Each table indexes machines by dense rank in a sorted `machines` Vec and stores
// per-machine `OnceLock` cells so the first worker to complete a machine publishes
// its `Arc` without locking on subsequent reads. Every `PublishedSummary` records
// its sorted `callees` and call-graph `height` so `DescriptorDataflow::adopted_summary`
// only reuses an entry when the caller's remaining depth budget and local cache
// state would reach the exact same result.
//
// When a module edits a subset of machine bodies in place, `into_reusable` /
// `from_reusable` detaches the lifetime-free caches, runs a reverse-edge BFS
// (`propagate_invalidated_callers_bfs`) over published callee edges to clear
// mutated machines and their transitive callers, and drops write frames and
// prepared flows (which depend on direct callees outside dataflow summaries).

// Scope boundary: `ModuleSummaries` serves the exact `DescriptorSlotKind` it was built for (`BorrowedStorage` or `References`)
// over unedited rows of the exact row family (or pointer-equal types/nominal-calls
// slice) it was built from, and refuses closures containing dynamic-call machines
// whose adapted rows vary by closure.

// Provenance: unit tests for adoption, depth bounds, and permission-history sharing
// live in `module_summaries/tests.rs` and `module_summaries/bundle_tests.rs`.

use super::StorageWriteTarget;
use super::engine::Summary;
use crate::descriptors::descriptor_results::{
    DescriptorFlowStep, DescriptorMachine, DescriptorPosition, DescriptorSlotKind, FlatIdMap,
};
use crate::module_analyses::{DescriptorRowView, RowFamilyIdentity};
use semantic_vocabulary::MachineId;
use std::sync::{Arc, OnceLock};
use terminal_psi::generic_calls::NominalCallType;
use terminal_psi::{StructuralTypeDeclaration, TerminalModule};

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
const RETAINED_STATE_POSITIONS_BUDGET: usize = 65_536;
const RETAINED_STATE_MACHINE_LIMIT: usize = 2_048;

struct SummaryTables {
    published: Vec<OnceLock<PublishedSummary>>,
    validated_graphs: Vec<OnceLock<Option<Arc<super::case_flow::ValidatedGraph>>>>,
    precise_write_frames: Vec<OnceLock<Arc<Option<Vec<StorageWriteTarget>>>>>,
    prepared_flows: Vec<OnceLock<Arc<FlatIdMap<DescriptorPosition, DescriptorFlowStep>>>>,
    retained_states: Vec<OnceLock<(usize, Arc<super::engine::PreparedStates>)>>,
    remaining_state_positions: std::sync::atomic::AtomicUsize,
    // 0 = unknown, 1 = transitively typed-memory safe, 2 = reaches untyped/unknown/unresolved write.
    typed_storage_status: Vec<std::sync::atomic::AtomicU8>,
    // 0 = unknown, 1 = transitively clean for empty_interface_summary, 2 = invalidates/fails.
    empty_interface_body_status: Vec<std::sync::atomic::AtomicU8>,
}

impl Drop for SummaryTables {
    fn drop(&mut self) {
        if self.published.len() >= 256 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            let published = std::mem::take(&mut self.published);
            let validated_graphs = std::mem::take(&mut self.validated_graphs);
            let precise_write_frames = std::mem::take(&mut self.precise_write_frames);
            let prepared_flows = std::mem::take(&mut self.prepared_flows);
            let retained_states = std::mem::take(&mut self.retained_states);
            worker_budget::join(
                || {
                    worker_budget::join(
                        || published.into_par_iter().for_each(drop),
                        || validated_graphs.into_par_iter().for_each(drop),
                    );
                },
                || {
                    worker_budget::join(
                        || precise_write_frames.into_par_iter().for_each(drop),
                        || {
                            prepared_flows.into_par_iter().for_each(drop);
                            retained_states.into_par_iter().for_each(drop);
                        },
                    );
                },
            );
        }
    }
}

pub(crate) struct ReusableSummaries {
    machines: Vec<MachineId>, // Sorted unique machine IDs; index is the dense rank into all parallel `OnceLock` tables below.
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
        self.tables.published.get(rank)?.get().cloned()
    }
}

pub struct ModuleSummaries<'m> {
    slot_kind: DescriptorSlotKind,
    types: &'m [StructuralTypeDeclaration],
    nominal_calls: &'m [NominalCallType],
    /// The bundle row family this table serves, or `None` for a table that
    /// serves caller-built rows.
    family: Option<RowFamilyIdentity>,
    /// True only when serving `for_native_returned_views` analyses; keeps
    /// returned-view summaries/states isolated from `ModuleAnalyses`.
    returned_views: bool,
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
        let published = machines.iter().map(|_| OnceLock::new()).collect();
        let validated_graphs = machines.iter().map(|_| OnceLock::new()).collect();
        let precise_write_frames = machines.iter().map(|_| OnceLock::new()).collect();
        let prepared_flows = machines.iter().map(|_| OnceLock::new()).collect();
        let typed_storage_status = (0..machines.len())
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect();
        let empty_interface_body_status = (0..machines.len())
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect();
        let retained_states = if machines.len() <= RETAINED_STATE_MACHINE_LIMIT {
            machines.iter().map(|_| OnceLock::new()).collect()
        } else {
            Vec::new()
        };
        let remaining_state_positions = std::sync::atomic::AtomicUsize::new(
            if machines.len() <= RETAINED_STATE_MACHINE_LIMIT {
                RETAINED_STATE_POSITIONS_BUDGET
            } else {
                0
            },
        );
        Self {
            slot_kind: DescriptorSlotKind::BorrowedStorage,
            types,
            nominal_calls,
            family: None,
            returned_views: false,
            machines,
            dynamic,
            tables: SummaryTables {
                published,
                validated_graphs,
                precise_write_frames,
                prepared_flows,
                retained_states,
                remaining_state_positions,
                typed_storage_status,
                empty_interface_body_status,
            },
        }
    }

    /// The table for a bundle's borrowed-storage row family, which adapts
    /// its rows with no nominal calls.
    pub(crate) fn for_family(module: &'m TerminalModule, family: RowFamilyIdentity) -> Self {
        let mut summaries = Self::borrowed_storage(module, &[]);
        summaries.family = Some(family);
        summaries
    }

    /// Scoped table shared across workers during native returned-view resolution.
    /// Every machine retains its prepared states for the duration of that single pass.
    pub(crate) fn for_returned_views(
        types: &'m [StructuralTypeDeclaration],
        machines: impl IntoIterator<Item = MachineId>,
    ) -> Self {
        let mut machines = machines.into_iter().collect::<Vec<_>>();
        if machines.len() > 1 && machines.windows(2).any(|pair| pair[0] >= pair[1]) {
            machines.sort_unstable();
            machines.dedup();
        }
        let published = machines.iter().map(|_| OnceLock::new()).collect();
        let validated_graphs = machines.iter().map(|_| OnceLock::new()).collect();
        let precise_write_frames = machines.iter().map(|_| OnceLock::new()).collect();
        let prepared_flows = machines.iter().map(|_| OnceLock::new()).collect();
        let retained_states = machines.iter().map(|_| OnceLock::new()).collect();
        let typed_storage_status = (0..machines.len())
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect();
        let empty_interface_body_status = (0..machines.len())
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect();
        Self {
            slot_kind: DescriptorSlotKind::BorrowedStorage,
            types,
            nominal_calls: &[],
            family: None,
            returned_views: true,
            machines,
            dynamic: Vec::new(),
            tables: SummaryTables {
                published,
                validated_graphs,
                precise_write_frames,
                prepared_flows,
                retained_states,
                remaining_state_positions: std::sync::atomic::AtomicUsize::new(usize::MAX),
                typed_storage_status,
                empty_interface_body_status,
            },
        }
    }

    pub(crate) const fn follows_current_returns(&self) -> bool {
        self.returned_views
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

    /// Rebind detached summaries to `module` after editing only `mutated_slots`.
    /// Every mutated machine and any cached summary whose recorded callees
    /// transitively reach a mutated machine are cleared; unaffected summaries stay
    /// valid for the new row family.
    pub(crate) fn from_reusable(
        module: &'m TerminalModule,
        family: RowFamilyIdentity,
        mut carried: ReusableSummaries,
        mutated_slots: &[usize],
    ) -> Self {
        if !mutated_slots.is_empty() {
            for slot in &mut carried.tables.typed_storage_status {
                *slot.get_mut() = 0;
            }
            for slot in &mut carried.tables.empty_interface_body_status {
                *slot.get_mut() = 0;
            }
            let mut invalidated = vec![false; carried.machines.len()];
            let mut any_invalidated = false;
            for &slot in mutated_slots {
                if let Some(machine) = module.machines.get(slot) {
                    let id = machine.id;
                    if let Some(rank) = machine_rank(&carried.machines, id)
                        && !invalidated[rank]
                    {
                        invalidated[rank] = true;
                        any_invalidated = true;
                    }
                }
            }
            if any_invalidated {
                let mut reverse_edges: Vec<(usize, usize)> = Vec::new();
                for (caller_rank, slot) in carried.tables.published.iter().enumerate() {
                    if invalidated[caller_rank] {
                        continue;
                    }
                    if let Some(entry) = slot.get() {
                        for &callee in entry.callees.iter() {
                            if let Some(callee_rank) = machine_rank(&carried.machines, callee) {
                                reverse_edges.push((callee_rank, caller_rank));
                            }
                        }
                    }
                }
                for (caller_rank, slot) in carried.tables.retained_states.iter().enumerate() {
                    if invalidated[caller_rank] {
                        continue;
                    }
                    if let Some((_, entry)) = slot.get() {
                        for &callee in entry.callees.iter() {
                            if let Some(callee_rank) = machine_rank(&carried.machines, callee) {
                                reverse_edges.push((callee_rank, caller_rank));
                            }
                        }
                    }
                }
                propagate_invalidated_callers_bfs(
                    carried.machines.len(),
                    &reverse_edges,
                    &mut invalidated,
                );
                if !carried.tables.retained_states.is_empty() {
                    let mut reclaimed_positions = 0usize;
                    for (rank, slot) in carried.tables.retained_states.iter_mut().enumerate() {
                        if invalidated[rank]
                            && let Some((positions, _)) =
                                std::mem::replace(slot, OnceLock::new()).into_inner()
                        {
                            reclaimed_positions = reclaimed_positions.saturating_add(positions);
                        }
                    }
                    if reclaimed_positions > 0 {
                        let current = *carried.tables.remaining_state_positions.get_mut();
                        *carried.tables.remaining_state_positions.get_mut() = current
                            .saturating_add(reclaimed_positions)
                            .min(RETAINED_STATE_POSITIONS_BUDGET);
                    }
                }
                if worker_budget::current_workers() > 1 && carried.machines.len() >= 256 {
                    use worker_budget::prelude::*;
                    let mut evicted_published = Vec::new();
                    let mut evicted_graphs = Vec::new();
                    for (rank, slot) in carried.tables.published.iter_mut().enumerate() {
                        if invalidated[rank] {
                            if slot.get().is_some() {
                                evicted_published.push(std::mem::replace(slot, OnceLock::new()));
                            }
                            if carried.tables.validated_graphs[rank].get().is_some() {
                                evicted_graphs.push(std::mem::replace(
                                    &mut carried.tables.validated_graphs[rank],
                                    OnceLock::new(),
                                ));
                            }
                        }
                    }
                    let old_write_frames = std::mem::replace(
                        &mut carried.tables.precise_write_frames,
                        (0..carried.machines.len())
                            .map(|_| OnceLock::new())
                            .collect(),
                    );
                    let old_prepared_flows = std::mem::replace(
                        &mut carried.tables.prepared_flows,
                        (0..carried.machines.len())
                            .map(|_| OnceLock::new())
                            .collect(),
                    );
                    worker_budget::join(
                        || {
                            worker_budget::join(
                                || evicted_published.into_par_iter().for_each(drop),
                                || evicted_graphs.into_par_iter().for_each(drop),
                            );
                        },
                        || {
                            worker_budget::join(
                                || old_write_frames.into_par_iter().for_each(drop),
                                || old_prepared_flows.into_par_iter().for_each(drop),
                            );
                        },
                    );
                } else {
                    for (rank, slot) in carried.tables.published.iter_mut().enumerate() {
                        if invalidated[rank] {
                            *slot = OnceLock::new();
                            carried.tables.validated_graphs[rank] = OnceLock::new();
                        }
                    }
                    // Precise write frames and prepared flows depend transitively on
                    // direct callees, which may differ from dataflow callees, so
                    // drop them on any module mutation.
                    for slot in &mut carried.tables.precise_write_frames {
                        *slot = OnceLock::new();
                    }
                    for slot in &mut carried.tables.prepared_flows {
                        *slot = OnceLock::new();
                    }
                }
            }
        }
        Self {
            slot_kind: DescriptorSlotKind::BorrowedStorage,
            types: &module.types.structural_types,
            nominal_calls: &[],
            family: Some(family),
            returned_views: false,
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
                rows.iter()
                    .all(|row| self.dynamic.binary_search(&row.id).is_err())
            }
            None => {
                std::ptr::eq(types, self.types)
                    && std::ptr::eq(nominal_calls, self.nominal_calls)
                    && rows.iter().all(|row| {
                        self.rank(row.id).is_some()
                            && (self.dynamic.is_empty()
                                || self.dynamic.binary_search(&row.id).is_err())
                    })
            }
        }
    }

    fn rank(&self, machine: MachineId) -> Option<usize> {
        machine_rank(&self.machines, machine)
    }

    pub(crate) fn get(&self, machine: MachineId) -> Option<&PublishedSummary> {
        self.tables.published.get(self.rank(machine)?)?.get()
    }

    /// Every analysis that publishes a machine computes the same entry, so
    /// the first one kept is the only one.
    pub(crate) fn publish(&self, machine: MachineId, entry: PublishedSummary) {
        if let Some(slot) = self
            .rank(machine)
            .and_then(|rank| self.tables.published.get(rank))
        {
            let _ = slot.set(entry);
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
            .precise_write_frames
            .get(self.rank(machine)?)?
            .get()
            .cloned()
    }

    pub(crate) fn publish_precise_write_frame(
        &self,
        machine: MachineId,
        writes: Arc<Option<Vec<StorageWriteTarget>>>,
    ) {
        if let Some(slot) = self
            .rank(machine)
            .and_then(|rank| self.tables.precise_write_frames.get(rank))
        {
            let _ = slot.set(writes);
        }
    }

    /// Returns a shared prepared flow for `machine` when this table serves a
    /// `ModuleAnalyses` row family (where every analysis shares identical
    /// package-site bindings).
    /// Shared transitive typed-memory check result for `machine` in a
    /// `ModuleAnalyses` row family (where every reachable `Machine` callee is
    /// present in every closure reaching `machine`).
    pub(crate) fn typed_storage_status(&self, machine: MachineId) -> Option<bool> {
        self.family?;
        if !self.dynamic.is_empty() {
            return None;
        }
        let rank = self.rank(machine)?;
        match self.tables.typed_storage_status[rank].load(std::sync::atomic::Ordering::Relaxed) {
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
            self.tables.typed_storage_status[rank]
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
        match self.tables.empty_interface_body_status[rank]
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
            self.tables.empty_interface_body_status[rank]
                .store(encoded, std::sync::atomic::Ordering::Relaxed);
        }
    }

    pub(crate) fn retained_states(
        &self,
        machine: MachineId,
    ) -> Option<&Arc<super::engine::PreparedStates>> {
        if self.family.is_none() && !self.returned_views {
            return None;
        }
        if self.tables.retained_states.is_empty()
            || (!self.dynamic.is_empty() && self.dynamic.binary_search(&machine).is_ok())
        {
            return None;
        }
        self.tables
            .retained_states
            .get(self.rank(machine)?)?
            .get()
            .map(|(_, states)| states)
    }

    pub(crate) fn publish_retained_states(
        &self,
        machine: MachineId,
        positions: usize,
        states: Arc<super::engine::PreparedStates>,
    ) {
        if (self.family.is_none() && !self.returned_views)
            || self.tables.retained_states.is_empty()
            || (!self.dynamic.is_empty() && self.dynamic.binary_search(&machine).is_ok())
        {
            return;
        }
        let Some(slot) = self
            .rank(machine)
            .and_then(|rank| self.tables.retained_states.get(rank))
        else {
            return;
        };
        if slot.get().is_some() {
            return;
        }
        let count = positions.max(1);
        if self
            .tables
            .remaining_state_positions
            .try_update(
                std::sync::atomic::Ordering::Relaxed,
                std::sync::atomic::Ordering::Relaxed,
                |remaining| remaining.checked_sub(count),
            )
            .is_ok()
            && slot.set((count, states)).is_err()
        {
            self.tables
                .remaining_state_positions
                .fetch_add(count, std::sync::atomic::Ordering::Relaxed);
        }
    }

    pub(crate) fn prepared_flow(
        &self,
        machine: MachineId,
    ) -> Option<Arc<FlatIdMap<DescriptorPosition, DescriptorFlowStep>>> {
        self.family?;
        self.tables
            .prepared_flows
            .get(self.rank(machine)?)?
            .get()
            .cloned()
    }

    pub(crate) fn publish_prepared_flow(
        &self,
        machine: MachineId,
        flow: Arc<FlatIdMap<DescriptorPosition, DescriptorFlowStep>>,
    ) {
        if self.family.is_none() {
            return;
        }
        if let Some(slot) = self
            .rank(machine)
            .and_then(|rank| self.tables.prepared_flows.get(rank))
        {
            let _ = slot.set(flow);
        }
    }

    pub(crate) fn validated_graph_or_init(
        &self,
        machine: MachineId,
        compute: impl FnOnce() -> Option<super::case_flow::ValidatedGraph>,
    ) -> Option<Arc<super::case_flow::ValidatedGraph>> {
        let slot = self
            .rank(machine)
            .and_then(|rank| self.tables.validated_graphs.get(rank));
        match slot {
            Some(cell) => cell.get_or_init(|| compute().map(Arc::new)).clone(),
            None => compute().map(Arc::new),
        }
    }
}

#[cfg(test)]
mod bundle_tests;
#[cfg(test)]
mod tests;

fn propagate_invalidated_callers_bfs(
    machine_count: usize,
    callee_to_caller_edges: &[(usize, usize)],
    invalidated: &mut [bool],
) {
    if machine_count == 0 || callee_to_caller_edges.is_empty() {
        return;
    }
    let mut caller_counts = vec![0usize; machine_count];
    for &(callee_rank, _) in callee_to_caller_edges {
        caller_counts[callee_rank] += 1;
    }
    let mut caller_offsets = Vec::with_capacity(machine_count + 1);
    let mut running_offset = 0usize;
    for &count in &caller_counts {
        caller_offsets.push(running_offset);
        running_offset += count;
    }
    caller_offsets.push(running_offset);
    let mut caller_targets = vec![0usize; running_offset];
    let mut write_cursors = caller_offsets[..machine_count].to_vec();
    for &(callee_rank, caller_rank) in callee_to_caller_edges {
        let cursor = write_cursors[callee_rank];
        caller_targets[cursor] = caller_rank;
        write_cursors[callee_rank] = cursor + 1;
    }

    let mut worklist: Vec<usize> = invalidated
        .iter()
        .enumerate()
        .filter_map(|(rank, &is_inv)| is_inv.then_some(rank))
        .collect();
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let callee_rank = worklist[head_index];
        head_index += 1;
        for &caller_rank in
            &caller_targets[caller_offsets[callee_rank]..caller_offsets[callee_rank + 1]]
        {
            if !invalidated[caller_rank] {
                invalidated[caller_rank] = true;
                worklist.push(caller_rank);
            }
        }
    }
}

#[cfg(test)]
mod invalidation_bfs_tests {
    use super::propagate_invalidated_callers_bfs;

    #[test]
    fn invalidation_bfs_propagates_across_chains_cycles_and_preserves_islands() {
        // Published callers: 0 -> 1 -> 2 <-> 3; island 4 -> 5; unpublished gap blocks 6 -> 7 (no edge for 6).
        // Edge direction is (callee_rank, caller_rank).
        let reverse_edges = [(1, 0), (2, 1), (3, 2), (2, 3), (5, 4)];
        let mut invalidated = [false, false, false, true, false, false, false, true];
        propagate_invalidated_callers_bfs(8, &reverse_edges, &mut invalidated);
        assert_eq!(
            invalidated,
            [true, true, true, true, false, false, false, true]
        );
    }
}
