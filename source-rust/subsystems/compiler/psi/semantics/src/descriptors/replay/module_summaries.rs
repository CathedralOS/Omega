//! One module's machine checks each replay the same callee bodies. A
//! completed summary is shared here so a callee is replayed once per module
//! rather than once per checked caller.
//!
//! A summary is published only when its replay succeeded. A callee whose
//! summary is unavailable fails its caller's replay, so a published summary
//! never saw a recursive call in progress or the replay depth bound: it is
//! the same for every caller and every order in which workers reach it. Each
//! entry keeps the callees its replay asked for and the deepest nested
//! replay below it, so a caller adopts the entry only where its own replay
//! would have reached the same answer (`Replay::adopted_summary`).
//!
//! An entry holds its summary behind an `Arc`, so a replay that adopts it
//! takes another reference rather than copying the summary.

use super::StorageWriteTarget;
use super::engine::Summary;
use crate::descriptors::descriptor_results::{
    DescriptorFlowStep, DescriptorPosition, DescriptorSlotKind, FlatIdMap,
};
use crate::module_analyses::{DescriptorRowView, RowFamilyIdentity};
use semantic_vocabulary::MachineId;
use std::sync::{Arc, OnceLock};
use terminal_psi::generic_calls::NominalCallType;
use terminal_psi::{StructuralTypeDeclaration, TerminalModule};

/// Completed borrowed-storage summaries of one module's machines, shared by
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
pub(crate) struct ReusableSummaries {
    machines: Vec<MachineId>,
    dynamic: Vec<MachineId>,
    published: Vec<OnceLock<PublishedSummary>>,
    validated_graphs: Vec<OnceLock<Option<Arc<[DescriptorPosition]>>>>,
    precise_write_frames: Vec<OnceLock<Arc<Option<Vec<StorageWriteTarget>>>>>,
    prepared_flows: Vec<OnceLock<Arc<FlatIdMap<DescriptorPosition, DescriptorFlowStep>>>>,
}

pub struct ModuleSummaries<'m> {
    types: &'m [StructuralTypeDeclaration],
    nominal_calls: &'m [NominalCallType],
    /// The bundle row family this table serves, or `None` for a table that
    /// serves caller-built rows.
    family: Option<RowFamilyIdentity>,
    /// Sorted, unique: an entry's index is its machine's rank here.
    machines: Vec<MachineId>,
    /// Sorted: machines whose bodies make a dynamic call.
    dynamic: Vec<MachineId>,
    published: Vec<OnceLock<PublishedSummary>>,
    validated_graphs: Vec<OnceLock<Option<Arc<[DescriptorPosition]>>>>,
    /// Completed acyclic transitive write frames (`prepare_precise_write_frame`),
    /// shared across every caller's analysis instead of recomputed per machine.
    precise_write_frames: Vec<OnceLock<Arc<Option<Vec<StorageWriteTarget>>>>>,
    /// Completed per-machine borrowed-storage flow graphs (`prepare_flow`),
    /// shared across passes on the same bundle row family (such as
    /// `reference_ends`, `check_affine`, and `finish_discharge`).
    prepared_flows: Vec<OnceLock<Arc<FlatIdMap<DescriptorPosition, DescriptorFlowStep>>>>,
}

pub(crate) struct PublishedSummary {
    /// As first replayed, before any storage frame was attached. A replay
    /// that adopts it and later attaches a frame copies it first.
    pub(crate) summary: Arc<Summary>,
    /// The summaries its state replay asked for, sorted and unique. Empty
    /// when the summary needed no state replay.
    pub(crate) callees: Box<[MachineId]>,
    /// How many nested calls below this one replay states, or `None` when
    /// no state replay happens at or below it.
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
        Self {
            types,
            nominal_calls,
            family: None,
            machines,
            dynamic,
            published,
            validated_graphs,
            precise_write_frames,
            prepared_flows,
        }
    }

    /// The table for a bundle's borrowed-storage row family, which adapts
    /// its rows with no nominal calls.
    pub(crate) fn for_family(module: &'m TerminalModule, family: RowFamilyIdentity) -> Self {
        Self {
            family: Some(family),
            ..Self::borrowed_storage(module, &[])
        }
    }

    /// Detach the lifetime-free summary cache before editing specific machine
    /// bodies in place.
    pub(crate) fn into_reusable(self) -> ReusableSummaries {
        ReusableSummaries {
            machines: self.machines,
            dynamic: self.dynamic,
            published: self.published,
            validated_graphs: self.validated_graphs,
            precise_write_frames: self.precise_write_frames,
            prepared_flows: self.prepared_flows,
        }
    }

    /// Rebind detached summaries to `module` after editing only `mutated_slots`.
    /// Every mutated machine and any cached summary whose recorded replay callees
    /// transitively reach a mutated machine are cleared; unaffected summaries stay
    /// valid for the new row family.
    pub(crate) fn from_reusable(
        module: &'m TerminalModule,
        family: RowFamilyIdentity,
        mut carried: ReusableSummaries,
        mutated_slots: &[usize],
    ) -> Self {
        if !mutated_slots.is_empty() {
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
                let mut changed = true;
                while changed {
                    changed = false;
                    for (rank, slot) in carried.published.iter().enumerate() {
                        if invalidated[rank] {
                            continue;
                        }
                        if let Some(entry) = slot.get()
                            && entry.callees.iter().any(|callee| {
                                machine_rank(&carried.machines, *callee)
                                    .is_some_and(|r| invalidated[r])
                            })
                        {
                            invalidated[rank] = true;
                            changed = true;
                        }
                    }
                }
                for (rank, slot) in carried.published.iter_mut().enumerate() {
                    if invalidated[rank] {
                        *slot = OnceLock::new();
                        carried.validated_graphs[rank] = OnceLock::new();
                    }
                }
                // Precise write frames and prepared flows depend transitively on
                // direct callees, which may differ from state-replay callees, so
                // drop them on any module mutation.
                for slot in &mut carried.precise_write_frames {
                    *slot = OnceLock::new();
                }
                for slot in &mut carried.prepared_flows {
                    *slot = OnceLock::new();
                }
            }
        }
        Self {
            types: &module.types.structural_types,
            nominal_calls: &[],
            family: Some(family),
            machines: carried.machines,
            dynamic: carried.dynamic,
            published: carried.published,
            validated_graphs: carried.validated_graphs,
            precise_write_frames: carried.precise_write_frames,
            prepared_flows: carried.prepared_flows,
        }
    }

    /// Whether an analysis over these rows replays exactly the bodies this
    /// table's entries were replayed from. A closure with a dynamic call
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
        if slot_kind != DescriptorSlotKind::BorrowedStorage {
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
        self.published.get(self.rank(machine)?)?.get()
    }

    /// Every replay that publishes a machine computes the same entry, so
    /// the first one kept is the only one.
    pub(crate) fn publish(&self, machine: MachineId, entry: PublishedSummary) {
        if let Some(slot) = self.rank(machine).and_then(|rank| self.published.get(rank)) {
            let _ = slot.set(entry);
        }
    }

    pub(crate) fn precise_write_frame(
        &self,
        machine: MachineId,
    ) -> Option<Arc<Option<Vec<StorageWriteTarget>>>> {
        self.precise_write_frames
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
            .and_then(|rank| self.precise_write_frames.get(rank))
        {
            let _ = slot.set(writes);
        }
    }

    /// Returns a shared prepared flow for `machine` when this table serves a
    /// `ModuleAnalyses` row family (where every analysis shares identical
    /// package-site bindings).
    pub(crate) fn prepared_flow(
        &self,
        machine: MachineId,
    ) -> Option<Arc<FlatIdMap<DescriptorPosition, DescriptorFlowStep>>> {
        self.family?;
        self.prepared_flows.get(self.rank(machine)?)?.get().cloned()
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
            .and_then(|rank| self.prepared_flows.get(rank))
        {
            let _ = slot.set(flow);
        }
    }

    pub(crate) fn validated_graph_or_init(
        &self,
        machine: MachineId,
        compute: impl FnOnce() -> Option<Vec<DescriptorPosition>>,
    ) -> Option<Arc<[DescriptorPosition]>> {
        let slot = self
            .rank(machine)
            .and_then(|rank| self.validated_graphs.get(rank));
        match slot {
            Some(cell) => cell.get_or_init(|| compute().map(Arc::from)).clone(),
            None => compute().map(Arc::from),
        }
    }
}

#[cfg(test)]
mod bundle_tests;
#[cfg(test)]
mod tests;
