// Runs speculative parallel planning over `TerminalModule` machines while
// committing results in deterministic machine/callees-first order and sharing
// one `ModuleWalks` analysis bundle across unchanged rounds.

use semantic_vocabulary::MachineId;
use terminal_check_tables::program::{MachineSources, SourceOrigin};
use terminal_check_tables::{Construct, RefusalReason};
use terminal_psi::{TerminalMachine, TerminalModule};
use terminal_semantics::plain_affine::{self, MachineAffine, Site};
use terminal_semantics::{ModuleAnalyses, ReusableModuleAnalyses};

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
        let analyses = match carried {
            Some(carried) => ModuleAnalyses::from_reusable(module, carried, mutated_slots),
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

/// Shared module, call metadata, and carried analysis state for a machine-order pass.
pub(crate) struct MachineOrderPass<'a> {
    pub(crate) module: &'a mut TerminalModule,
    pub(crate) nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    pub(crate) parallel: bool,
    pub(crate) carried: Option<ReusableModuleAnalyses>,
    pub(crate) dirty: &'a [usize],
}

/// Speculatively plan every machine in one parallel pass against the starting
/// module, then apply in topological order and re-plan only machines whose
/// read set actually mutated with `ApplyOutcome::AffectsCallers`.
pub(crate) fn plan_then_apply_speculative_outcomes<Plan: Send, Error>(
    pass: MachineOrderPass<'_>,
    mut settled: impl FnMut(MachineId) -> Option<Plan>,
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    mut apply: impl FnMut(&mut TerminalMachine, Plan) -> Result<ApplyOutcome, Error>,
) -> Result<(Option<ReusableModuleAnalyses>, Vec<usize>), Error> {
    let MachineOrderPass {
        module,
        nominal_calls,
        parallel,
        mut carried,
        dirty,
    } = pass;
    let count = module.machines.len();
    let (advance, remaining_dirty): (Vec<Option<Plan>>, &[usize]) =
        if parallel && count >= 2 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            let (advance, next_carried) = {
                let module = &*module;
                let walks =
                    ModuleWalks::from_reusable(module, nominal_calls, carried.take(), dirty);
                // Schedule largest machines first (longest-processing-time) so
                // one big machine does not sit in the parallel tail.
                let mut jobs = Vec::with_capacity(count);
                let mut advance = Vec::with_capacity(count);
                for (index, machine) in module.machines.iter().enumerate() {
                    let previous = settled(machine.id);
                    if previous.is_none() {
                        jobs.push(index);
                    }
                    advance.push(previous);
                }
                jobs.sort_unstable_by(|&a, &b| {
                    (module.machines[b].blocks.len(), a).cmp(&(module.machines[a].blocks.len(), b))
                });
                let planned: Vec<(usize, Plan)> = jobs
                    .into_par_iter()
                    .with_max_len(1)
                    .map(|index| (index, plan(&walks, &module.machines[index])))
                    .collect();
                for (index, item) in planned {
                    advance[index] = Some(item);
                }
                (advance, walks.into_reusable())
            };
            carried = next_carried;
            (advance, &[])
        } else {
            ((0..count).map(|_| None).collect(), dirty)
        };
    plan_then_apply_from_advance_outcomes(
        MachineOrderPass {
            module,
            nominal_calls,
            parallel,
            carried,
            dirty: remaining_dirty,
        },
        advance,
        plan,
        reads,
        |machine, _, planned| apply(machine, planned),
    )
}

/// Speculatively plan every machine in one parallel pass against the starting
/// module, then apply in topological order and re-plan only machines whose
/// read set actually mutated. Best for passes where mutations are rare (e.g.
/// claim publication), avoiding dozens of wave barriers.
pub(crate) fn plan_then_apply_speculative<Plan: Send, Error>(
    pass: MachineOrderPass<'_>,
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    mut apply: impl FnMut(&mut TerminalMachine, Plan) -> Result<bool, Error>,
) -> Result<(Option<ReusableModuleAnalyses>, Vec<usize>), Error> {
    plan_then_apply_speculative_outcomes(
        pass,
        |_| None,
        plan,
        reads,
        |machine, planned| {
            Ok(if apply(machine, planned)? {
                ApplyOutcome::AffectsCallers
            } else {
                ApplyOutcome::Unchanged
            })
        },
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
) -> Result<(Option<ReusableModuleAnalyses>, Vec<usize>), Error> {
    let MachineOrderPass {
        module,
        nominal_calls,
        mut carried,
        dirty: initial_dirty,
        ..
    } = pass;
    let count = module.machines.len();
    // When every machine has an advance plan with a known read set, apply in
    // callees-first topological waves: a machine waits until all of its callees
    // are finalized, then is re-planned at most once (in parallel with its
    // wave) against one shared `ModuleWalks` that reuses unchanged descriptor
    // rows from the previous wave.
    let can_wave = count >= 2
        && worker_budget::current_workers() > 1
        && advance
            .iter()
            .all(|item| item.as_ref().is_some_and(|plan| reads(plan).is_some()));
    if can_wave {
        let mut unapplied = arena::IdSet::new();
        for machine in &module.machines {
            unapplied.insert(machine.id);
        }
        let mut mutated = arena::IdSet::new();
        let mut any_mutated = false;
        let mut dirty_slots: Vec<usize> = Vec::new();
        let mut remaining: Vec<usize> = (0..count).collect();
        let mut wave: Vec<usize> = Vec::with_capacity(count);
        let mut next: Vec<usize> = Vec::with_capacity(count);
        while !remaining.is_empty() {
            wave.clear();
            next.clear();
            for &index in &remaining {
                let id = module.machines[index].id;
                let ready = advance[index]
                    .as_ref()
                    .and_then(&reads)
                    .is_some_and(|read| {
                        read.iter()
                            .all(|dep| *dep == id || !unapplied.contains(*dep))
                    });
                if ready {
                    wave.push(index);
                } else {
                    next.push(index);
                }
            }
            if wave.is_empty() {
                wave.push(next.remove(0));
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
                    let walks = ModuleWalks::from_reusable(
                        module,
                        nominal_calls,
                        carried.take(),
                        &dirty_slots,
                    );
                    let refreshed = if stale.len() >= 2 {
                        use worker_budget::prelude::*;
                        stale
                            .into_par_iter()
                            .with_max_len(1)
                            .map(|index| (index, plan(&walks, &module.machines[index])))
                            .collect()
                    } else {
                        stale
                            .into_iter()
                            .map(|index| (index, plan(&walks, &module.machines[index])))
                            .collect()
                    };
                    (refreshed, walks.into_reusable())
                };
                carried = next_carried;
                dirty_slots.clear();
                for (index, planned) in refreshed {
                    advance[index] = Some(planned);
                }
            }
            for &index in &wave {
                let id = module.machines[index].id;
                let planned = advance[index].take().expect("wave entry is present");
                match apply(
                    &mut module.machines[index],
                    &module.types.structural_types,
                    planned,
                )? {
                    ApplyOutcome::Unchanged | ApplyOutcome::AnalysisInvariant => {}
                    ApplyOutcome::LocalOnly => {
                        dirty_slots.push(index);
                    }
                    ApplyOutcome::AffectsCallers => {
                        mutated.insert(id);
                        any_mutated = true;
                        dirty_slots.push(index);
                    }
                }
                unapplied.remove(id);
            }
            std::mem::swap(&mut remaining, &mut next);
        }
        return Ok((carried, dirty_slots));
    }
    // The machines an application changed so far, tracked as an O(1) dense bitset.
    let mut changed: arena::IdSet<MachineId> = arena::IdSet::new();
    let mut any_changed = false;
    let mut dirty_slots: Vec<usize> = initial_dirty.to_vec();
    let mut local_edits: Vec<(usize, TerminalMachine, bool)> = Vec::new();
    let mut ordinal = 0;
    while ordinal < count {
        // While no re-plan has needed a `ModuleWalks` round in this
        // epoch, `module` stays unborrowed so pre-planned `advance` hits apply
        // directly in place without cloning `TerminalMachine`.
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
                    dirty_slots.push(slot);
                }
                ApplyOutcome::AffectsCallers => {
                    changed.insert(id);
                    any_changed = true;
                    dirty_slots.push(slot);
                }
            }
        }
        if ordinal >= count {
            break;
        }
        // Until an application changes a machine in a way callers observe, the
        // module stays as it is here, so the walks planned again share one
        // `ModuleWalks` round reusing unchanged descriptor rows and summaries
        // from `carried`. Local-only and analysis-invariant edits are buffered
        // and committed once the borrow on `module` ends.
        local_edits.clear();
        let (edit, next_carried) = {
            let module = &*module;
            let walks =
                ModuleWalks::from_reusable(module, nominal_calls, carried.take(), &dirty_slots);
            let edit = loop {
                let Some(machine) = module.machines.get(ordinal) else {
                    break None;
                };
                // A plan finds its own machine by identity too, so that
                // identity counts among what it read.
                let unchanged = |id: &MachineId| !changed.contains(*id);
                let next = match advance[ordinal].take() {
                    Some(advance)
                        if !any_changed
                            || unchanged(&machine.id)
                                && reads(&advance)
                                    .is_some_and(|read| read.iter().all(unchanged)) =>
                    {
                        advance
                    }
                    _ => plan(&walks, machine),
                };
                let mut applied = machine.clone();
                let outcome = apply(&mut applied, &module.types.structural_types, next)?;
                let slot = ordinal;
                ordinal += 1;
                match outcome {
                    ApplyOutcome::Unchanged => {}
                    ApplyOutcome::AnalysisInvariant => local_edits.push((slot, applied, false)),
                    ApplyOutcome::LocalOnly => local_edits.push((slot, applied, true)),
                    ApplyOutcome::AffectsCallers => break Some((slot, applied)),
                }
            };
            (edit, walks.into_reusable())
        };
        carried = next_carried;
        dirty_slots.clear();
        for (slot, edited, dirty) in local_edits.drain(..) {
            module.machines[slot] = edited;
            if dirty {
                dirty_slots.push(slot);
            }
        }
        if let Some((slot, applied)) = edit {
            let id = applied.id;
            module.machines[slot] = applied;
            changed.insert(id);
            any_changed = true;
            dirty_slots.push(slot);
        }
    }
    Ok((carried, dirty_slots))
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
            call_formations: Vec::new(),
            assembly_target_requirement: Default::default(),
            id,
            attachment: None,
            ranked_scc: None,
            structural_places: Vec::new(),
            block_entry_claims: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: semantic_vocabulary::BlockId::new(1).unwrap(),
            blocks: Vec::new(),
            contract: MachineContract::empty(semantic_vocabulary::ContractId::new(raw).unwrap()),
        }
    }

    #[test]
    fn settled_callers_only_replan_after_observable_callee_edits() {
        worker_budget::ExecutionBudget::with_workers(2)
            .unwrap()
            .run(|| {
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
                            dirty: &[],
                        },
                        |owner| (owner == caller).then(|| vec![callee]),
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
            });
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
                    dirty: &[],
                },
                |_| None,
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
                dirty.contains(&1),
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
                    dirty: &[],
                },
                |_| None,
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
        let m1 = MachineId::new(1).unwrap();
        let m2 = MachineId::new(2).unwrap();
        let m3 = MachineId::new(3).unwrap();
        let m5 = MachineId::new(5).unwrap();
        let m65 = MachineId::new(65).unwrap();
        let m130 = MachineId::new(130).unwrap();

        changed.insert(m2);
        changed.insert(m5);
        changed.insert(m5);
        changed.insert(m1);
        changed.insert(m130);
        changed.insert(m3);
        changed.insert(m65);
        changed.insert(m2);

        for id in [m1, m2, m3, m5, m65, m130] {
            assert!(changed.contains(id));
        }
        assert!(!changed.contains(MachineId::new(4).unwrap()));
        assert!(!changed.contains(MachineId::new(64).unwrap()));
        assert!(!changed.contains(MachineId::new(129).unwrap()));
    }
}
