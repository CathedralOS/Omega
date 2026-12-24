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
// `from_reusable_split` detaches the lifetime-free tables, runs CSR reverse-edge
// reachability (`crate::dependents::mark_dependents`) over published callee edges
// to clear summary-mutated machines and their transitive callers, clears only
// local rows for local-only edits, and drops write frames and prepared flows
// (which depend on direct callees outside dataflow summaries).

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
const RETAINED_STATE_POSITIONS_BUDGET: usize = 2_097_152;
const RETAINED_STATE_MACHINE_LIMIT: usize = 65_536;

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
            for slot in &mut carried.tables.typed_storage_status {
                *slot.get_mut() = 0;
            }
            for slot in &mut carried.tables.empty_interface_body_status {
                *slot.get_mut() = 0;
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
                for (caller_rank, slot) in carried.tables.published.iter().enumerate() {
                    if invalidated[caller_rank] {
                        continue;
                    }
                    if let Some(entry) = slot.get() {
                        for &callee in entry.callees.iter() {
                            if let Some(callee_rank) = machine_rank(&carried.machines, callee) {
                                reverse_edges.push((callee_rank as u32, caller_rank as u32));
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
                if !carried.tables.retained_states.is_empty() {
                    let mut reclaimed_positions = 0usize;
                    for (rank, slot) in carried.tables.retained_states.iter_mut().enumerate() {
                        if is_self_invalidated(rank)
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
                {
                    for (rank, slot) in carried.tables.published.iter_mut().enumerate() {
                        if invalidated[rank] {
                            *slot = OnceLock::new();
                        }
                    }
                    for (rank, slot) in carried.tables.validated_graphs.iter_mut().enumerate() {
                        if is_self_invalidated(rank) {
                            *slot = OnceLock::new();
                        }
                    }
                    // Precise write frames and prepared flows depend transitively on
                    // direct callees (which may differ from dataflow callees). Build
                    // the direct reverse-call closure from warm row callees for
                    // summary-changed slots; local-only slots invalidate only themselves.
                    if !carried.dynamic.is_empty() {
                        for slot in &mut carried.tables.precise_write_frames {
                            *slot = OnceLock::new();
                        }
                        for slot in &mut carried.tables.prepared_flows {
                            *slot = OnceLock::new();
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
                        for (rank, slot) in
                            carried.tables.precise_write_frames.iter_mut().enumerate()
                        {
                            if flow_invalidated[rank] || local_invalidated[rank] {
                                *slot = OnceLock::new();
                            }
                        }
                        for (rank, slot) in carried.tables.prepared_flows.iter_mut().enumerate() {
                            if flow_invalidated[rank] || local_invalidated[rank] {
                                *slot = OnceLock::new();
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
