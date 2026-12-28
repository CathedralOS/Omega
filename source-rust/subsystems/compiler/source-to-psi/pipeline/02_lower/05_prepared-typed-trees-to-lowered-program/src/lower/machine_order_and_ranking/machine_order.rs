// Runs speculative parallel planning over `TerminalModule` machines while
// committing results in deterministic machine/callees-first order and sharing
// one `ModuleWalks` analysis bundle across unchanged rounds.

use semantic_vocabulary::MachineId;
use terminal_check_tables::program::{MachineSources, SourceOrigin};
use terminal_check_tables::{Construct, RefusalReason};
use terminal_psi::{TerminalMachine, TerminalModule};
use terminal_semantics::plain_affine::{self, MachineAffine, Site};
use terminal_semantics::{ModuleAnalyses, ReusableModuleAnalyses};
use worker_budget::prelude::*;

/// Run independent machine queries on the invocation's workers. Keep failures
/// as ordinary rows so publication always sees the first refusal in input order.
pub(crate) fn map_ordered<Input: Send, Output: Send>(
    parallel: bool,
    jobs: impl IntoIterator<Item = Input>
    + IntoParallelIterator<Item = Input, Iter: IndexedParallelIterator>,
    solve: impl Fn(Input) -> Output + Sync,
) -> Vec<Output> {
    if parallel {
        jobs.into_par_iter().map(solve).collect()
    } else {
        jobs.into_iter().map(solve).collect()
    }
}

/// What every affine walk over one unchanged module shares. A round borrows
/// the module, so nothing can edit the module while the round exists. A pass
/// that edits the module drops its round first and builds a new one for the
/// module it leaves.
pub(crate) struct ModuleWalks<'m> {
    module: &'m TerminalModule,
    nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
    /// `None` when the module repeats a machine identity, which the bundle
    /// refuses. Each walk then builds its own closure, which refuses that
    /// module with the same error whenever the walk needs the closure, so
    /// there are no summaries to share.
    analyses: Option<ModuleAnalyses<'m>>,
}

impl<'m> ModuleWalks<'m> {
    pub(crate) fn into_reusable(self) -> Option<ReusableModuleAnalyses> {
        self.analyses.map(ModuleAnalyses::into_reusable)
    }

    pub(crate) fn from_reusable(
        module: &'m TerminalModule,
        nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
        carried: Option<ReusableModuleAnalyses>,
        mutated_slots: &[usize],
    ) -> Self {
        Self::from_reusable_split(module, nominal_calls, carried, &[], mutated_slots)
    }

    pub(crate) fn from_reusable_cleanup_only(
        module: &'m TerminalModule,
        nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
        carried: Option<ReusableModuleAnalyses>,
        cleanup_only_slots: &[usize],
    ) -> Self {
        let analyses = match carried {
            Some(carried) => {
                ModuleAnalyses::from_reusable_cleanup_only(module, carried, cleanup_only_slots)
            }
            None => ModuleAnalyses::new(module),
        }
        .map(|analyses| analyses.with_nominal_calls(nominal_calls))
        .ok();
        Self {
            module,
            nominal_calls,
            analyses,
        }
    }

    pub(crate) fn from_reusable_split(
        module: &'m TerminalModule,
        nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
        carried: Option<ReusableModuleAnalyses>,
        local_only_slots: &[usize],
        summary_changed_slots: &[usize],
    ) -> Self {
        let analyses = match carried {
            Some(carried) => ModuleAnalyses::from_reusable_split(
                module,
                carried,
                local_only_slots,
                summary_changed_slots,
            ),
            None => ModuleAnalyses::new(module),
        }
        .map(|analyses| analyses.with_nominal_calls(nominal_calls))
        .ok();
        Self {
            module,
            nominal_calls,
            analyses,
        }
    }

    pub(crate) fn module(&self) -> &'m TerminalModule {
        self.module
    }

    /// The affine walks of `machine`. They read the machine's
    /// borrowed-storage closure and callee summaries from the round's bundle.
    pub(crate) fn affine(
        &self,
        machine: MachineId,
    ) -> Result<MachineAffine<'_>, plain_affine::Error> {
        match &self.analyses {
            Some(analyses) => analyses.affine(machine),
            None => MachineAffine::new(self.module, machine)
                .map(|walks| walks.with_nominal_calls(self.nominal_calls)),
        }
    }

    /// The reference-end candidates of every machine, or only those listed in
    /// `only_machines` when `Some`.
    pub(crate) fn reference_end_candidates_for(
        &self,
        only_machines: Option<&[MachineId]>,
    ) -> Result<
        arena::IdTable<MachineId, terminal_semantics::reference_ends::Candidates>,
        terminal_semantics::reference_ends::Error,
    > {
        use terminal_semantics::reference_ends::{
            candidates_for_machines, candidates_for_machines_in,
        };
        match &self.analyses {
            Some(analyses) => candidates_for_machines_in(analyses, only_machines),
            None => candidates_for_machines(self.module, only_machines),
        }
    }

    pub(crate) fn reference_end_affected_machines(
        &self,
        local_only: &[MachineId],
        summary_changed: &[MachineId],
    ) -> Option<Vec<MachineId>> {
        self.analyses
            .as_ref()?
            .reference_end_affected_machines(local_only, summary_changed)
    }
}

/// Plan every machine of `module` and apply each plan to its machine in
/// machine order, with the result of the loop that plans machine `k` only
/// after applying the plans of the machines before it.
///
/// The machines are planned in advance on the invocation's workers against
/// the module as it stands, then applied in order. `reads` names the other
/// machines whose state, as `apply` can change it, a plan read; `None` when
/// that is unknown, which counts as every machine. When one of them has
/// changed before the plan's turn, the machine is planned again against the
/// module as it is then. `apply` may change only the machine it is given. The
/// first error `apply` returns ends the loop, as it would in order.
///
/// `plan` receives the `ModuleWalks` round of the module it plans against,
/// which every plan against that same unchanged module shares.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ApplyOutcome {
    /// The machine was not modified.
    Unchanged,
    /// The machine was modified in a way that `ModuleAnalyses` never reads
    /// (e.g. `StoreStructuralField::disposition`), so the edited machine must
    /// be committed while leaving cached analyses warm and avoiding caller
    /// re-plans.
    AnalysisInvariant,
    /// The machine was modified locally in a way that cannot affect any caller's
    /// descriptor summary or call fence (e.g. non-invoking `DiscardRoot` /
    /// `RetireHome` cleanup actions), invalidating only its own cached analysis.
    LocalOnly,
    /// The machine was modified in a way that may affect callers (e.g. adding or
    /// removing an `InvokeOwned` cleanup call), so downstream readers must re-plan.
    AffectsCallers,
}

/// Dirty machine slots split by whether their edits can alter caller-visible summaries.
#[derive(Debug, Default)]
pub(crate) struct DirtySlots {
    pub(crate) local_only: std::sync::Arc<[usize]>,
    pub(crate) summary_changed: std::sync::Arc<[usize]>,
}

impl DirtySlots {
    #[cfg(test)]
    pub(crate) fn is_empty(&self) -> bool {
        self.local_only.is_empty() && self.summary_changed.is_empty()
    }

    pub(crate) fn clear(&mut self) {
        self.local_only = std::sync::Arc::from([]);
        self.summary_changed = std::sync::Arc::from([]);
    }

    #[cfg(test)]
    pub(crate) fn contains(&self, slot: usize) -> bool {
        self.local_only.contains(&slot) || self.summary_changed.contains(&slot)
    }
}

/// Shared module, call metadata, and carried analysis state for a machine-order pass.
pub(crate) struct MachineOrderPass<'a> {
    pub(crate) module: &'a mut TerminalModule,
    pub(crate) nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    pub(crate) parallel: bool,
    pub(crate) carried: Option<ReusableModuleAnalyses>,
    pub(crate) local_only_dirty: &'a [usize],
    pub(crate) summary_changed_dirty: &'a [usize],
}

/// Speculatively plan every machine in one pass against the starting module,
/// then apply in callees-first topological wave order and re-plan only machines
/// whose read set actually mutated with `ApplyOutcome::AffectsCallers`.
pub(crate) fn plan_then_apply_speculative_outcomes<Plan: Send, Error>(
    pass: MachineOrderPass<'_>,
    mut settled: impl FnMut(
        &TerminalMachine,
        &[terminal_psi::StructuralTypeDeclaration],
    ) -> Option<Plan>,
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    mut apply: impl FnMut(&mut TerminalMachine, Plan) -> Result<ApplyOutcome, Error>,
) -> Result<(Option<ReusableModuleAnalyses>, DirtySlots), Error> {
    let MachineOrderPass {
        module,
        nominal_calls,
        parallel,
        mut carried,
        local_only_dirty,
        summary_changed_dirty,
    } = pass;
    let count = module.machines.len();
    let (advance, remaining_local_dirty, remaining_summary_dirty): (
        Vec<Option<Plan>>,
        &[usize],
        &[usize],
    ) = if count >= 2 {
        let mut advance: Vec<Option<Plan>> = module
            .machines
            .iter()
            .map(|machine| settled(machine, &module.types.structural_types))
            .collect();
        if advance.iter().any(Option::is_none) {
            let next_carried = {
                let module = &*module;
                let walks = ModuleWalks::from_reusable_split(
                    module,
                    nominal_calls,
                    carried.take(),
                    local_only_dirty,
                    summary_changed_dirty,
                );
                let fill = |(slot, planned): (usize, &mut Option<Plan>)| {
                    if planned.is_none() {
                        *planned = Some(plan(&walks, &module.machines[slot]));
                    }
                };
                if parallel {
                    advance.par_iter_mut().enumerate().for_each(fill);
                } else {
                    advance.iter_mut().enumerate().for_each(fill);
                }
                walks.into_reusable()
            };
            carried = next_carried;
            (advance, &[], &[])
        } else {
            (advance, local_only_dirty, summary_changed_dirty)
        }
    } else {
        (
            module
                .machines
                .iter()
                .map(|machine| settled(machine, &module.types.structural_types))
                .collect(),
            local_only_dirty,
            summary_changed_dirty,
        )
    };
    plan_then_apply_from_advance_outcomes(
        MachineOrderPass {
            module,
            nominal_calls,
            parallel,
            carried,
            local_only_dirty: remaining_local_dirty,
            summary_changed_dirty: remaining_summary_dirty,
        },
        advance,
        plan,
        reads,
        |machine, _, planned| apply(machine, planned),
    )
}

fn plan_then_apply_from_advance_outcomes<Plan: Send, Error>(
    pass: MachineOrderPass<'_>,
    mut advance: Vec<Option<Plan>>,
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    mut apply: impl FnMut(
        &mut TerminalMachine,
        &[terminal_psi::StructuralTypeDeclaration],
        Plan,
    ) -> Result<ApplyOutcome, Error>,
) -> Result<(Option<ReusableModuleAnalyses>, DirtySlots), Error> {
    let MachineOrderPass {
        module,
        nominal_calls,
        mut carried,
        local_only_dirty: initial_local_dirty,
        summary_changed_dirty: initial_summary_dirty,
        parallel,
    } = pass;
    let count = module.machines.len();
    let can_wave = count >= 2
        && advance
            .iter()
            .all(|item| item.as_ref().is_some_and(|plan| reads(plan).is_some()));
    if can_wave {
        let dense_ids = module
            .machines
            .iter()
            .enumerate()
            .all(|(slot, machine)| machine.id.get() as usize == slot + 1);
        let sparse_ids: Vec<(MachineId, usize)> = if dense_ids {
            Vec::new()
        } else {
            let mut pairs: Vec<(MachineId, usize)> = module
                .machines
                .iter()
                .enumerate()
                .map(|(slot, machine)| (machine.id, slot))
                .collect();
            pairs.sort_unstable_by_key(|&(id, _)| id);
            pairs
        };
        let slot_of = |id: MachineId| -> Option<usize> {
            if dense_ids {
                let slot = usize::try_from(id.get() - 1).ok()?;
                (slot < count).then_some(slot)
            } else {
                sparse_ids
                    .binary_search_by_key(&id, |&(candidate, _)| candidate)
                    .ok()
                    .map(|position| sparse_ids[position].1)
            }
        };
        // Build O(V + E) reverse dependency CSR (callee -> callers) + in-degree counts.
        let mut in_degree = vec![0u32; count];
        let mut reverse_counts = vec![0u32; count];
        let mut seen_dep = arena::EpochMarks::new(count);
        for (caller_slot, item) in advance.iter().enumerate() {
            let Some(read) = item.as_ref().and_then(&reads) else {
                continue;
            };
            seen_dep.clear();
            seen_dep.mark(caller_slot as u32);
            let mut degree = 0u32;
            for &dep_id in read {
                if let Some(dep_slot) = slot_of(dep_id)
                    && seen_dep.mark(dep_slot as u32)
                {
                    degree += 1;
                    reverse_counts[dep_slot] += 1;
                }
            }
            in_degree[caller_slot] = degree;
        }
        let mut reverse_offsets = vec![0u32; count + 1];
        let mut total_edges = 0usize;
        for slot in 0..count {
            reverse_offsets[slot] = total_edges as u32;
            total_edges += reverse_counts[slot] as usize;
        }
        reverse_offsets[count] = total_edges as u32;
        let mut reverse_edges = vec![0u32; total_edges];
        let mut write_cursors = reverse_offsets[..count].to_vec();
        for (caller_slot, item) in advance.iter().enumerate() {
            let Some(read) = item.as_ref().and_then(&reads) else {
                continue;
            };
            seen_dep.clear();
            seen_dep.mark(caller_slot as u32);
            for &dep_id in read {
                if let Some(dep_slot) = slot_of(dep_id)
                    && seen_dep.mark(dep_slot as u32)
                {
                    let cursor = write_cursors[dep_slot] as usize;
                    reverse_edges[cursor] = caller_slot as u32;
                    write_cursors[dep_slot] += 1;
                }
            }
        }
        let mut applied_flags = vec![false; count];
        let mut mutated = arena::IdSet::new();
        let mut any_mutated = false;
        let mut local_dirty = initial_local_dirty.to_vec();
        let mut summary_dirty = initial_summary_dirty.to_vec();
        let mut wave: Vec<usize> = (0..count).filter(|&slot| in_degree[slot] == 0).collect();
        let mut next_wave: Vec<usize> = Vec::new();
        let mut applied_count = 0usize;
        let mut first_unapplied = 0usize;
        while applied_count < count {
            if wave.is_empty() {
                while first_unapplied < count && applied_flags[first_unapplied] {
                    first_unapplied += 1;
                }
                if first_unapplied >= count {
                    break;
                }
                wave.push(first_unapplied);
            }
            let stale: Vec<usize> = if any_mutated {
                wave.iter()
                    .copied()
                    .filter(|&index| {
                        advance[index]
                            .as_ref()
                            .and_then(&reads)
                            .is_none_or(|read| read.iter().any(|dep| mutated.contains(*dep)))
                    })
                    .collect()
            } else {
                Vec::new()
            };
            if !stale.is_empty() {
                let (refreshed, next_carried): (
                    Vec<(usize, Plan)>,
                    Option<ReusableModuleAnalyses>,
                ) = {
                    let module = &*module;
                    let walks = ModuleWalks::from_reusable_split(
                        module,
                        nominal_calls,
                        carried.take(),
                        &local_dirty,
                        &summary_dirty,
                    );
                    let refreshed = map_ordered(parallel, stale, |index| {
                        (index, plan(&walks, &module.machines[index]))
                    });
                    (refreshed, walks.into_reusable())
                };
                carried = next_carried;
                local_dirty.clear();
                summary_dirty.clear();
                for (index, planned) in refreshed {
                    advance[index] = Some(planned);
                }
            }
            next_wave.clear();
            for &index in &wave {
                if applied_flags[index] {
                    continue;
                }
                let id = module.machines[index].id;
                let planned = advance[index].take().expect("wave entry is present");
                match apply(
                    &mut module.machines[index],
                    &module.types.structural_types,
                    planned,
                )? {
                    ApplyOutcome::Unchanged | ApplyOutcome::AnalysisInvariant => {}
                    ApplyOutcome::LocalOnly => {
                        local_dirty.push(index);
                    }
                    ApplyOutcome::AffectsCallers => {
                        mutated.insert(id);
                        any_mutated = true;
                        summary_dirty.push(index);
                    }
                }
                applied_flags[index] = true;
                applied_count += 1;
                let edge_start = reverse_offsets[index] as usize;
                let edge_end = reverse_offsets[index + 1] as usize;
                for &caller in &reverse_edges[edge_start..edge_end] {
                    let caller_slot = caller as usize;
                    if !applied_flags[caller_slot] && in_degree[caller_slot] > 0 {
                        in_degree[caller_slot] -= 1;
                        if in_degree[caller_slot] == 0 {
                            next_wave.push(caller_slot);
                        }
                    }
                }
            }
            if next_wave.len() > 1 && !next_wave.is_sorted() {
                next_wave.sort_unstable();
            }
            std::mem::swap(&mut wave, &mut next_wave);
        }
        return Ok((
            carried,
            DirtySlots {
                local_only: local_dirty.into(),
                summary_changed: summary_dirty.into(),
            },
        ));
    }
    // The machines an application changed so far, tracked as an O(1) dense bitset.
    let mut changed: arena::IdSet<MachineId> = arena::IdSet::new();
    let mut any_changed = false;
    let mut local_dirty = initial_local_dirty.to_vec();
    let mut summary_dirty = initial_summary_dirty.to_vec();
    // Plan every machine without a usable `advance` entry against one shared
    // `ModuleWalks` snapshot without cloning `TerminalMachine`, drop `walks`,
    // then apply the entries in place. Only entries invalidated by an earlier
    // `AffectsCallers` edit are re-planned in a later round.
    let mut stale = Vec::new();
    let mut ordinal = 0;
    while ordinal < count {
        // Apply usable pre-planned `advance` entries directly in place.
        while ordinal < count {
            let machine = &module.machines[ordinal];
            let unchanged = |id: &MachineId| !changed.contains(*id);
            let usable = advance[ordinal].as_ref().is_some_and(|item| {
                !any_changed
                    || unchanged(&machine.id)
                        && reads(item).is_some_and(|read| read.iter().all(unchanged))
            });
            if !usable {
                break;
            }
            let next = advance[ordinal]
                .take()
                .expect("usable advance entry is present");
            let id = machine.id;
            let slot = ordinal;
            ordinal += 1;
            match apply(
                &mut module.machines[slot],
                &module.types.structural_types,
                next,
            )? {
                ApplyOutcome::Unchanged | ApplyOutcome::AnalysisInvariant => {}
                ApplyOutcome::LocalOnly => {
                    local_dirty.push(slot);
                }
                ApplyOutcome::AffectsCallers => {
                    changed.insert(id);
                    any_changed = true;
                    summary_dirty.push(slot);
                }
            }
        }
        if ordinal >= count {
            break;
        }
        stale.clear();
        let (planned_run, next_carried) = {
            let module = &*module;
            let walks = ModuleWalks::from_reusable_split(
                module,
                nominal_calls,
                carried.take(),
                &local_dirty,
                &summary_dirty,
            );
            let mut cursor = ordinal;
            while let Some(machine) = module.machines.get(cursor) {
                let unchanged = |id: &MachineId| !changed.contains(*id);
                let advance_usable = advance[cursor].as_ref().is_some_and(|item| {
                    !any_changed
                        || unchanged(&machine.id)
                            && reads(item).is_some_and(|read| read.iter().all(unchanged))
                });
                if advance_usable {
                    cursor += 1;
                    continue;
                }
                let _ = advance[cursor].take();
                stale.push(cursor);
                cursor += 1;
            }
            let refreshed = map_ordered(parallel, &stale, |&slot| {
                (slot, plan(&walks, &module.machines[slot]))
            });
            (refreshed, walks.into_reusable())
        };
        carried = next_carried;
        local_dirty.clear();
        summary_dirty.clear();
        let mut iter = planned_run.into_iter();
        if let Some((slot, first)) = iter.next() {
            let id = module.machines[slot].id;
            ordinal = slot + 1;
            match apply(
                &mut module.machines[slot],
                &module.types.structural_types,
                first,
            )? {
                ApplyOutcome::Unchanged | ApplyOutcome::AnalysisInvariant => {}
                ApplyOutcome::LocalOnly => {
                    local_dirty.push(slot);
                }
                ApplyOutcome::AffectsCallers => {
                    changed.insert(id);
                    any_changed = true;
                    summary_dirty.push(slot);
                }
            }
        }
        for (slot, next) in iter {
            advance[slot] = Some(next);
        }
    }
    Ok((
        carried,
        DirtySlots {
            local_only: local_dirty.into(),
            summary_changed: summary_dirty.into(),
        },
    ))
}

/// How every caller reports an ownership walk that refused: the construct the
/// error names, why the walk refused and the walk's own message. Storage
/// planning, claim transport and reference ends each add their own context to
/// `detail`, but the reason for each error kind is the same everywhere.
pub(crate) struct WalkRefusal {
    pub(crate) concerns: Construct,
    pub(crate) reason: RefusalReason,
    pub(crate) detail: &'static str,
}

impl WalkRefusal {
    pub(crate) fn new(error: &plain_affine::Error) -> Self {
        use plain_affine::Error;
        let concerns = match error.site() {
            Some(Site::Operation(at)) => Construct::Operation(at),
            Some(Site::Edge(at)) => Construct::Edge(at),
            None => Construct::Machine,
        };
        let (reason, detail) = match error {
            Error::Unavailable(unavailable) => {
                (RefusalReason::Unestablished, unavailable.message())
            }
            Error::LinearReplacement(_) => (
                RefusalReason::Violation,
                Error::linear_replacement_message(),
            ),
            Error::Unconsumed { at_join, .. } => (
                RefusalReason::Violation,
                Error::unconsumed_message(*at_join),
            ),
            Error::MissingActiveCase { .. } => (
                RefusalReason::Unsupported,
                Error::missing_active_case_message(),
            ),
            Error::Unsupported { detail, .. } => (RefusalReason::Unsupported, *detail),
            Error::Violation { detail, .. } => (RefusalReason::Violation, *detail),
            Error::Malformed { detail, .. } => (RefusalReason::ForeignIdentity, *detail),
        };
        Self {
            concerns,
            reason,
            detail,
        }
    }

    /// Where the source wrote the operation or edge the error names.
    pub(crate) fn origin(&self, sources: Option<&MachineSources>) -> Option<SourceOrigin> {
        let sources = sources?;
        match self.concerns {
            Construct::Operation(at) => sources.operations.get(at).copied(),
            Construct::Edge(at) => sources.edges.get(at).copied(),
            _ => None,
        }
    }
}

#[cfg(test)]
mod outcome_tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use terminal_psi::{MachineContract, TerminalMachine, TerminalModule};

    fn empty_machine(raw: u64) -> TerminalMachine {
        let id = MachineId::new(raw).unwrap();
        TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: Default::default(),
            id,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: semantic_vocabulary::BlockId::new(1).unwrap(),
            blocks: Default::default(),
            contract: MachineContract::empty(semantic_vocabulary::ContractId::new(raw).unwrap()),
        }
    }

    #[test]
    fn settled_callers_only_replan_after_observable_callee_edits() {
        let caller = MachineId::new(1).unwrap();
        let callee = MachineId::new(2).unwrap();
        for outcome in [ApplyOutcome::LocalOnly, ApplyOutcome::AffectsCallers] {
            let mut module = TerminalModule::declarations();
            module.machines.extend([empty_machine(1), empty_machine(2)]);
            let replans = AtomicUsize::new(0);
            let mut applied = Vec::new();
            plan_then_apply_speculative_outcomes(
                MachineOrderPass {
                    module: &mut module,
                    nominal_calls: &[],
                    parallel: true,
                    carried: None,
                    local_only_dirty: &[],
                    summary_changed_dirty: &[],
                },
                |machine, _| (machine.id == caller).then(|| vec![callee]),
                |_, machine| {
                    if machine.id == caller {
                        replans.fetch_add(1, Ordering::Relaxed);
                    }
                    Vec::new()
                },
                |dependencies| Some(dependencies.as_slice()),
                |machine, _| -> Result<_, ()> {
                    applied.push(machine.id);
                    Ok(if machine.id == callee {
                        outcome
                    } else {
                        ApplyOutcome::Unchanged
                    })
                },
            )
            .unwrap();
            assert_eq!(applied, [callee, caller]);
            assert_eq!(
                replans.load(Ordering::Relaxed),
                usize::from(outcome == ApplyOutcome::AffectsCallers)
            );
        }
    }

    #[test]
    fn local_only_edits_record_dirty_slots_without_replanning_callers() {
        let caller_id = MachineId::new(1).unwrap();
        let callee_id = MachineId::new(2).unwrap();
        for parallel in [false, true] {
            let mut module = TerminalModule::declarations();
            module.machines.push(empty_machine(1));
            module.machines.push(empty_machine(2));
            let caller_plans = AtomicUsize::new(0);
            let (_, dirty) = plan_then_apply_speculative_outcomes(
                MachineOrderPass {
                    module: &mut module,
                    nominal_calls: &[],
                    parallel,
                    carried: None,
                    local_only_dirty: &[],
                    summary_changed_dirty: &[],
                },
                |_, _| None,
                |_walks, machine| {
                    if machine.id == caller_id {
                        caller_plans.fetch_add(1, Ordering::Relaxed);
                        vec![caller_id, callee_id]
                    } else {
                        vec![callee_id]
                    }
                },
                |reads| Some(reads.as_slice()),
                |machine, _| -> Result<ApplyOutcome, ()> {
                    if machine.id == callee_id {
                        Ok(ApplyOutcome::LocalOnly)
                    } else {
                        Ok(ApplyOutcome::Unchanged)
                    }
                },
            )
            .expect("planning succeeds");
            assert_eq!(
                caller_plans.load(Ordering::Relaxed),
                1,
                "LocalOnly edit must not force callers to re-plan (parallel={parallel})"
            );
            assert!(
                dirty.contains(1),
                "LocalOnly edit must invalidate the edited machine slot in carried analyses (parallel={parallel}): {dirty:?}"
            );
        }
    }

    #[test]
    fn analysis_invariant_edits_commit_without_dirtying_analyses_or_replanning_callers() {
        let caller_id = MachineId::new(1).unwrap();
        let callee_id = MachineId::new(2).unwrap();
        let updated_entry = semantic_vocabulary::BlockId::new(9).unwrap();
        for parallel in [false, true] {
            let mut module = TerminalModule::declarations();
            module.machines.push(empty_machine(1));
            module.machines.push(empty_machine(2));
            let caller_plans = AtomicUsize::new(0);
            let (_, dirty) = plan_then_apply_speculative_outcomes(
                MachineOrderPass {
                    module: &mut module,
                    nominal_calls: &[],
                    parallel,
                    carried: None,
                    local_only_dirty: &[],
                    summary_changed_dirty: &[],
                },
                |_, _| None,
                |_walks, machine| {
                    if machine.id == caller_id {
                        caller_plans.fetch_add(1, Ordering::Relaxed);
                        vec![caller_id, callee_id]
                    } else {
                        vec![callee_id]
                    }
                },
                |reads| Some(reads.as_slice()),
                |machine, _| -> Result<ApplyOutcome, ()> {
                    if machine.id == callee_id {
                        machine.entry = updated_entry;
                        Ok(ApplyOutcome::AnalysisInvariant)
                    } else {
                        Ok(ApplyOutcome::Unchanged)
                    }
                },
            )
            .expect("planning succeeds");
            assert_eq!(
                module.machines[1].entry, updated_entry,
                "AnalysisInvariant edit must commit back to module.machines (parallel={parallel})"
            );
            assert_eq!(
                caller_plans.load(Ordering::Relaxed),
                1,
                "AnalysisInvariant edit must not force callers to re-plan (parallel={parallel})"
            );
            assert!(
                dirty.is_empty(),
                "AnalysisInvariant edit must leave carried analyses warm (parallel={parallel}): {dirty:?}"
            );
        }
    }

    #[test]
    fn changed_machine_id_set_tracks_monotonic_duplicates_and_out_of_order() {
        let mut changed: arena::IdSet<MachineId> = arena::IdSet::new();
        let machine_1 = MachineId::new(1).unwrap();
        let machine_2 = MachineId::new(2).unwrap();
        let machine_3 = MachineId::new(3).unwrap();
        let machine_5 = MachineId::new(5).unwrap();
        let machine_65 = MachineId::new(65).unwrap();
        let machine_130 = MachineId::new(130).unwrap();

        changed.insert(machine_2);
        changed.insert(machine_5);
        changed.insert(machine_5);
        changed.insert(machine_1);
        changed.insert(machine_130);
        changed.insert(machine_3);
        changed.insert(machine_65);
        changed.insert(machine_2);

        for id in [
            machine_1,
            machine_2,
            machine_3,
            machine_5,
            machine_65,
            machine_130,
        ] {
            assert!(changed.contains(id));
        }
        assert!(!changed.contains(MachineId::new(4).unwrap()));
        assert!(!changed.contains(MachineId::new(64).unwrap()));
        assert!(!changed.contains(MachineId::new(129).unwrap()));
    }
}
