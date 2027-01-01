// Orchestrates whole-compilation verdicts across callable arrivals, mathematical laws, generic forms, conformance witnesses, root closures, and Pass 2 post-optimization rechecking.

use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Refusal, RefusalReason};

use super::examination::{ExamineOptions, JudgmentSubject, conclude, examine};
use super::witnesses::{
    CheckedForm, CheckedPart, GenericForm, WitnessExamination, carried, carried_from_parts,
    examine_generic_forms, examine_witnesses, witnesses, witnesses_from_parts,
};
use super::{AppliedContracts, RouteVerdict, judge, judge_owing_with_activity};

/// A compilation refused before a verdict.
#[derive(Debug)]
pub enum CompilationRefusal {
    Elaboration(Refusal),
}

/// Whole-compilation verdict list together with the slice of `verdicts`
/// belonging to conformance witnesses (0-based into `PreparedCompilation::witnesses`).
pub(crate) struct CompilationJudgment {
    pub(crate) verdicts: Vec<Result<RouteVerdict, CompilationRefusal>>,
    pub(crate) witness_start: usize, // 0-based offset into `verdicts` where conformance witness verdicts begin.
    pub(crate) witness_count: usize, // Matches `PreparedCompilation::witnesses.len()` when witnesses were examined.
}

impl CompilationJudgment {
    fn non_witness(verdicts: Vec<Result<RouteVerdict, CompilationRefusal>>) -> Self {
        Self {
            verdicts,
            witness_start: 0,
            witness_count: 0,
        }
    }
}

/// Invariant compilation-wide metadata from Pass 1 reused by Pass 2 when
/// re-checking only the optimized root closure.
pub(crate) struct PassOneReuse {
    pub(crate) root_purpose: terminal_check_tables::RootPurpose,
    pub(crate) synchronization_providers: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        semantic_vocabulary::MachineId,
    )>,
    pub(crate) specializations:
        arena::IdTable<semantic_vocabulary::MachineId, Option<symbols::SymbolHandle>>,
    pub(crate) selection_witnesses: Vec<(usize, usize)>,
    pub(crate) form_templates: Vec<symbols::SymbolHandle>,
    pub(crate) laws: Vec<crate::laws::LawJudgment>,
    // Pass 1 keeps all lowered columns intact when `retain_reuse` is enabled
    // and records only non-empty pre-discharge `forwarded_suppliers` lengths
    // so Pass 2 restores clean lowering inputs in-place with zero table clones.
    pub(crate) lowered_forwarded_supplier_lens: Box<[(semantic_vocabulary::MachineId, usize)]>,
    // These inputs are consumed or extended by conclusion.
    pub(crate) provider_intents: Box<[terminal_psi::ProviderCandidateConformance]>,
    pub(crate) scalar_conditions: terminal_psi::ScalarConditions,
    pub(crate) proof_scope: terminal_psi::ProofApplicationScope,
    pub(crate) post_forms_exhausted_steps: usize, // Seeded into Pass 2 activity so optimization rechecking inherits the post-form budget floor.
    pub(crate) snapshots: Option<crate::PassOneSnapshots>, // Per-machine Pass 1 snapshots verified before reusing unchanged machines in Pass 2.
    pub(crate) reusable_analyses: Option<terminal_semantics::ReusableModuleAnalyses>, // Warm Pass 1 analyses reused incrementally in Pass 2.
}

impl PassOneReuse {
    /// Restores `machines` to the exact post-owned-cleanup, pre-discharge
    /// lowered state before optimization runs: clears Pass 1's inferred
    /// `knowledge`/`propositions` and truncates `forwarded_suppliers` back to
    /// its pre-discharge lengths without cloning any `MachineTables`.
    pub(crate) fn restore_lowered_inputs(
        &self,
        machines: &mut arena::IdTable<
            semantic_vocabulary::MachineId,
            terminal_check_tables::MachineTables,
        >,
    ) {
        for (machine_id, tables) in machines.iter_mut() {
            if !tables.knowledge.is_empty() {
                tables.knowledge = Default::default();
            }
            if !tables.propositions.is_empty() {
                tables.propositions = Default::default();
            }
            if !tables.forwarded_suppliers.is_empty() {
                let keep = self
                    .lowered_forwarded_supplier_lens
                    .binary_search_by_key(&machine_id, |&(id, _)| id)
                    .ok()
                    .map_or(0, |position| {
                        self.lowered_forwarded_supplier_lens[position].1
                    });
                tables.forwarded_suppliers.truncate(keep);
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CompilationJudgmentOptions {
    pub(crate) retain_all: bool,
    pub(crate) advisories: crate::AdvisoryRequest,
    pub(crate) fact_accounting: crate::FactAccountingMode,
}

impl CompilationJudgmentOptions {
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) const RETAIN_ALL: Self = Self {
        retain_all: true,
        advisories: crate::AdvisoryRequest::Deferred,
        fact_accounting: crate::FactAccountingMode::Disabled,
    };

    pub(crate) const fn production(
        advisories: crate::AdvisoryRequest,
        fact_accounting: crate::FactAccountingMode,
    ) -> Self {
        Self {
            retain_all: false,
            advisories,
            fact_accounting,
        }
    }
}

/// Inputs for judging a complete prepared Terminal compilation.
pub(crate) struct CompilationJudgmentRequest<'a> {
    pub policy: crate::ProofWorkPolicy,
    pub options: CompilationJudgmentOptions,
    pub retain_reuse: bool,
    pub proof_session: Option<&'a crate::ProofSession>,
    pub verified_prelude: Option<crate::publication::VerifiedPreludeRequest<'a>>,
    pub retained_analyses: Option<(terminal_semantics::ReusableModuleAnalyses, Box<[usize]>)>,
}

#[cfg(any(test, feature = "test-support"))]
impl<'a> CompilationJudgmentRequest<'a> {
    pub(crate) fn new(policy: crate::ProofWorkPolicy, options: CompilationJudgmentOptions) -> Self {
        Self {
            policy,
            options,
            retain_reuse: false,
            proof_session: None,
            verified_prelude: None,
            retained_analyses: None,
        }
    }
}

pub(crate) struct CompilationJudgmentOutcome {
    pub judgment: CompilationJudgment,
    pub reuse: Option<PassOneReuse>,
    pub reusable_analyses: Option<terminal_semantics::ReusableModuleAnalyses>,
}

impl CompilationJudgmentOutcome {
    fn rejected(judgment: CompilationJudgment) -> Self {
        Self {
            judgment,
            reuse: None,
            reusable_analyses: None,
        }
    }
}

/// Judges the complete prepared Terminal compilation without consulting typed
/// source or invoking a preceding stage. Forms are discharged before reuse by
/// their concrete instances; every demanded conformance still gets a verdict.
#[cfg(any(test, feature = "test-support"))]
pub fn judge_compilation(
    input: terminal_check_tables::compilation::TerminalCompilation,
) -> Vec<Result<RouteVerdict, CompilationRefusal>> {
    judge_compilation_with_policy(input, crate::ProofWorkPolicy::default())
}

/// Judges the complete prepared Terminal compilation under the admitted
/// root Build proof-work policy.
#[cfg(any(test, feature = "test-support"))]
pub fn judge_compilation_with_policy(
    input: terminal_check_tables::compilation::TerminalCompilation,
    policy: crate::ProofWorkPolicy,
) -> Vec<Result<RouteVerdict, CompilationRefusal>> {
    judge_compilation_judgment(
        input,
        CompilationJudgmentRequest::new(policy, CompilationJudgmentOptions::RETAIN_ALL),
    )
    .judgment
    .verdicts
}

/// The strongest check required by the edits to one dense machine slot.
/// A proof-only change cannot affect control, contracts, storage or calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Recheck {
    None,
    Proofs,
    ScalarInputs,
    BranchPolarity,
    Body,
}

pub(crate) struct OptimizationChanges {
    pub(crate) rechecks: Vec<Recheck>,
    pub(crate) storage_scalar_changed: Box<[bool]>,
    pub(crate) ranked_scc_changed: Box<[bool]>,
    pub(crate) ranked_scc_remaps: Box<
        [(
            usize,
            Box<
                [(
                    semantic_vocabulary::CycleComponentId,
                    semantic_vocabulary::CycleComponentId,
                )],
            >,
        )],
    >,
    pub(crate) seal_const_renames: Box<
        [(
            usize,
            Box<[(semantic_vocabulary::ValueId, semantic_vocabulary::ValueId)]>,
        )],
    >,
}

impl OptimizationChanges {
    #[cfg(test)]
    pub(crate) fn from_rechecks(rechecks: Vec<Recheck>) -> Self {
        let count = rechecks.len();
        Self {
            rechecks,
            storage_scalar_changed: vec![true; count].into_boxed_slice(),
            ranked_scc_changed: vec![true; count].into_boxed_slice(),
            ranked_scc_remaps: Box::default(),
            seal_const_renames: Box::default(),
        }
    }
}

/// Re-judges only the optimized root closure in Pass 2 against the already-checked
/// generic forms, conformance witnesses, and laws retained from Pass 1.
pub(crate) fn rejudge_optimized_closure(
    mut accepted: super::AcceptedClosure,
    additional: &mut [super::AcceptedClosure],
    mut reuse: PassOneReuse,
    opt_changes: OptimizationChanges,
    policy: crate::ProofWorkPolicy,
    fact_accounting: crate::FactAccountingMode,
    proof_session: Option<&crate::ProofSession>,
) -> (
    CompilationJudgment,
    Option<terminal_semantics::ReusableModuleAnalyses>,
) {
    let OptimizationChanges {
        rechecks: changes,
        storage_scalar_changed,
        ranked_scc_changed,
        ranked_scc_remaps,
        seal_const_renames,
    } = opt_changes;
    let mut optimized = accepted.elaboration;
    // Conclusion publishes candidates and accepted callable headers.
    // They cannot be premises of their own second judgment.
    optimized.module.interfaces.provider_candidates.clear();
    optimized.module.interfaces.external_providers.clear();
    optimized.provider_candidate_intents = std::mem::take(&mut reuse.provider_intents).into_vec();
    let applications = &mut optimized.module.scalars.scalar_applications;
    applications.conditions = std::mem::take(&mut reuse.scalar_conditions);
    applications.proof_scope = std::mem::take(&mut reuse.proof_scope);
    let has_undeclared_unconditional_route = |machine: &terminal_psi::TerminalMachine| -> bool {
        !machine.blocks.is_empty()
            && machine.contract.declared_crash_routes.is_none()
            && !machine.contract.declared_must_crash
            && machine.contract.crash_routes.iter().any(|bucket| {
                bucket
                    .alternatives
                    .contains(&terminal_psi::CrashRouteGuard::Truth)
            })
    };
    let decompress_selected_cold_tables =
        |tables: &mut arena::IdTable<
            semantic_vocabulary::MachineId,
            terminal_check_tables::MachineTables,
        >,
         slots: &mut [crate::discharge::PassOneSnapshotSlot],
         selected: &[bool]|
         -> Result<
            (),
            (
                semantic_vocabulary::MachineId,
                terminal_check_tables::ColdCodecError,
            ),
        > {
            if tables.len() != slots.len() || slots.len() != selected.len() {
                return Err((
                    semantic_vocabulary::MachineId::new(1).expect("1 is nonzero"),
                    terminal_check_tables::ColdCodecError::LengthMismatch,
                ));
            }
            let work_count = slots
                .iter()
                .zip(selected.iter())
                .filter(|(slot, needed)| **needed && slot.cold_tables.is_some())
                .count();
            if work_count == 0 {
                return Ok(());
            }
            let parallel = worker_budget::current_workers() > 1 && work_count >= 64;
            if parallel {
                use worker_budget::prelude::*;
                let first_raw = tables.first_raw();
                let first_err = tables
                    .values_mut()
                    .par_iter_mut()
                    .zip_eq(slots.par_iter_mut())
                    .zip_eq(selected.par_iter())
                    .enumerate()
                    .find_map_first(|(slot_index, ((machine_tables, snapshot_slot), &needed))| {
                        if !needed {
                            return None;
                        }
                        let blob = snapshot_slot.cold_tables.take()?;
                        machine_tables
                            .restore_cold_tables(&blob)
                            .err()
                            .map(|error| {
                                let machine_id = semantic_vocabulary::MachineId::new(
                                    first_raw + slot_index as u64,
                                )
                                .expect("dense machine id");
                                (machine_id, error)
                            })
                    });
                if let Some(error) = first_err {
                    return Err(error);
                }
                return Ok(());
            }
            for ((machine_id, machine_tables), (snapshot_slot, &needed)) in
                tables.iter_mut().zip(slots.iter_mut().zip(selected.iter()))
            {
                if !needed {
                    continue;
                }
                if let Some(blob) = snapshot_slot.cold_tables.take()
                    && let Err(error) = machine_tables.restore_cold_tables(&blob)
                {
                    return Err((machine_id, error));
                }
            }
            Ok(())
        };
    let machine_reuse = if policy.automatic_discharge == crate::AutomaticDischargeMode::FloorOnly {
        // Conformance checks must decide every obligation at the floor.
        if let Some(mut snapshots) = reuse.snapshots.take() {
            let restore_all = vec![true; snapshots.slots.len()];
            if let Err((machine_id, _)) = decompress_selected_cold_tables(
                &mut optimized.tables.machines,
                &mut snapshots.slots,
                &restore_all,
            ) {
                return (
                    CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Elaboration(
                        crate::refusal(
                            RefusalReason::ForeignIdentity,
                            machine_id,
                            terminal_check_tables::Construct::Machine,
                            "pass 1 compressed cold machine tables failed decoding",
                        ),
                    ))]),
                    None,
                );
            }
        }
        None
    } else {
        let Some(mut snapshots) = reuse.snapshots.take().filter(|captured| {
            captured.slots.len() == changes.len()
                && changes.len() == optimized.module.machines.len()
        }) else {
            return (
                CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Elaboration(
                    Refusal::at(
                        RefusalReason::ForeignIdentity,
                        terminal_check_tables::RefusalSite::Program,
                        "the optimizer lost the dense machine proof inputs",
                    ),
                ))]),
                None,
            );
        };
        let scalar_bodies: Vec<_> = optimized
            .module
            .machines
            .iter()
            .zip(&changes)
            .filter_map(|(machine, &change)| {
                matches!(change, Recheck::ScalarInputs | Recheck::BranchPolarity)
                    .then_some(machine.id)
            })
            .collect();
        if !scalar_bodies.is_empty() {
            // These bodies have no control-edge, contract, or storage edits
            // (BranchPolarity only swaps identical Conditional successor edges).
            // Revalidate membership for any updated scalar operands before reusing
            // Pass 1's affine ownership plan.
            let checked = optimized.with_provisional_provider_candidates(|elaboration| {
                terminal_semantics::scalar_qualifications::validate_for_bodies_keeping_memberships(
                    &elaboration.module,
                    &scalar_bodies,
                )
                .map(drop)
            });
            if let Err(error) = checked {
                return (
                    CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Elaboration(
                        Refusal::at(
                            RefusalReason::ForeignIdentity,
                            terminal_check_tables::RefusalSite::Program,
                            format!("invalid optimized scalar operands: {error:?}"),
                        ),
                    ))]),
                    None,
                );
            }
        }
        // A proven complement swaps two byte-identical Conditional successor
        // edges without changing storage operations, edge IDs, arguments, or
        // cleanup rosters. Its branch proofs are still re-checked via `prove`,
        // while affine ownership and reference ends match Pass 1.
        let body_changes: Vec<_> = changes
            .iter()
            .map(|change| *change == Recheck::Body)
            .collect();
        let structural_changes: Vec<_> = changes
            .iter()
            .map(|change| *change == Recheck::Body)
            .collect();
        let affected = crate::discharge::compute_affected_by_cfg_change(
            &optimized.module,
            &optimized.tables,
            &structural_changes,
        );
        let mut prove = pass_two_proof_recheck_targets(&optimized.tables, &changes, &affected);
        for (slot_index, remaps) in ranked_scc_remaps.iter() {
            if changes.get(*slot_index) != Some(&Recheck::None)
                || prove.get(*slot_index).copied() != Some(false)
            {
                continue;
            }
            let remapped = remap_pass_one_ranked_scc_verdicts(
                fact_accounting,
                *slot_index,
                remaps,
                &optimized.module.machines[*slot_index],
                &mut accepted.discharge,
            );
            if !remapped {
                prove[*slot_index] = true;
            }
        }
        for (slot_index, renames) in seal_const_renames.into_vec() {
            if changes.get(slot_index) != Some(&Recheck::None)
                || prove.get(slot_index).copied() != Some(false)
            {
                continue;
            }
            if fact_accounting != crate::FactAccountingMode::Disabled {
                prove[slot_index] = true;
                continue;
            }
            if let Some(slot) = snapshots.slots.get_mut(slot_index) {
                slot.seal_const_renames = Some(renames);
            } else {
                prove[slot_index] = true;
            }
        }
        let mut needs_cold_decompress = vec![false; snapshots.slots.len()];
        for (slot_index, ((slot, needs_proof), needs_plan)) in snapshots
            .slots
            .iter_mut()
            .zip(prove)
            .zip(&affected)
            .enumerate()
        {
            if *needs_plan {
                slot.borrowed_header_ends = None;
            }
            if needs_proof {
                slot.machine = None;
                slot.seal_const_renames = None;
            }
            let lowered_machine = &optimized.module.machines[slot_index];
            if changes[slot_index] != Recheck::None
                || needs_proof
                || slot.machine.is_none()
                || lowered_machine.hardware_entry().is_some()
                || has_undeclared_unconditional_route(lowered_machine)
            {
                needs_cold_decompress[slot_index] = true;
            }
        }
        if let Err((machine_id, _)) = decompress_selected_cold_tables(
            &mut optimized.tables.machines,
            &mut snapshots.slots,
            &needs_cold_decompress,
        ) {
            return (
                CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Elaboration(
                    crate::refusal(
                        RefusalReason::ForeignIdentity,
                        machine_id,
                        terminal_check_tables::Construct::Machine,
                        "pass 1 compressed cold machine tables failed decoding",
                    ),
                ))]),
                None,
            );
        }
        if crate::reports::slow_check::timed() {
            let proofs = snapshots
                .slots
                .iter()
                .filter(|slot| slot.machine.is_some())
                .count();
            let affine = snapshots
                .slots
                .iter()
                .zip(&body_changes)
                .filter(|(slot, changed)| !**changed && slot.borrowed_header_ends.is_some())
                .count();
            let bodies = body_changes.iter().filter(|&&changed| changed).count();
            let affected_count = affected.iter().filter(|&&flag| flag).count();
            eprintln!(
                "[psi-06] optimization machines={} changed_bodies={bodies} affected={affected_count} eligible_proofs={proofs} eligible_affine={affine}",
                snapshots.slots.len(),
            );
        }
        let mut built = crate::PassOneMachineReuse::build(
            snapshots,
            accepted.discharge,
            accepted.seals,
            accepted.semantic_facts,
            &body_changes,
            structural_changes,
        );
        built.edited_bodies = Some(
            changes
                .iter()
                .map(|change| *change != Recheck::None)
                .collect(),
        );
        Some(built)
    };
    let form_count = reuse.form_templates.len();
    if additional.len() < form_count {
        return (
            CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Elaboration(
                crate::refusal(
                    RefusalReason::ForeignIdentity,
                    semantic_vocabulary::MachineId::new(1).expect("1 is nonzero"),
                    terminal_check_tables::Construct::Machine,
                    "accepted compilation lost its generic forms before optimization recheck",
                ),
            ))]),
            None,
        );
    }
    let mut activity = crate::ProofSearchActivity::with_mode(policy.automatic_discharge);
    activity.set_index_expansion_terms(policy.index_expansion_terms);
    activity.set_exhausted_steps(reuse.post_forms_exhausted_steps);
    let mut further = Vec::new();

    // Pass 1 checked the root closure while forms and witnesses still had their
    // opaque storage shapes hidden (before `conclude` restored them). Hide them
    // again while Pass 2 examines the optimized root so `Carry` sees identical
    // module shapes, then restore them right after `conclude` and before
    // `check_root_callees`.
    let mut hidden_opaque_storage = Vec::new();
    for (index, part) in additional.iter_mut().enumerate() {
        if !part
            .elaboration
            .module
            .types
            .opaque_representations
            .is_empty()
        {
            match part.elaboration.module.take_opaque_storage_shapes() {
                Ok(opaque_storage) => hidden_opaque_storage.push((index, opaque_storage)),
                Err(reason) => {
                    for (restore_index, storage) in hidden_opaque_storage {
                        let _ = storage.restore(&mut additional[restore_index].elaboration.module);
                    }
                    return (
                        CompilationJudgment::non_witness(vec![Err(
                            CompilationRefusal::Elaboration(crate::refusal(
                                RefusalReason::ForeignIdentity,
                                semantic_vocabulary::MachineId::new(1).expect("1 is nonzero"),
                                terminal_check_tables::Construct::Machine,
                                reason,
                            )),
                        )]),
                        None,
                    );
                }
            }
        }
    }

    let examined = {
        let (form_closures, witness_closures) = additional.split_at(form_count);
        let checked_forms: Vec<CheckedForm<'_>> = reuse
            .form_templates
            .iter()
            .zip(form_closures)
            .map(|(&template, form)| CheckedForm {
                template,
                part: CheckedPart {
                    elaboration: &form.elaboration,
                    discharged: &form.discharge,
                },
            })
            .collect();
        let checked_witnesses: Vec<Option<CheckedPart<'_>>> = witness_closures
            .iter()
            .map(|witness| {
                Some(CheckedPart {
                    elaboration: &witness.elaboration,
                    discharged: &witness.discharge,
                })
            })
            .collect();
        let witness_list = witnesses_from_parts(
            &optimized,
            &checked_forms,
            &reuse.specializations,
            &reuse.selection_witnesses,
            &checked_witnesses,
        );
        let carried_list = carried_from_parts(
            &optimized,
            &checked_forms,
            &witness_list,
            &reuse.specializations,
        );
        let retention = crate::discharge::DischargeRetention::ReleaseProofEvidence {
            seal_operations: optimized.generic_binders.is_empty(),
            advisories: crate::AdvisoryRequest::Discard,
            fact_accounting,
        };
        let pass_two_retained_analyses = reuse.reusable_analyses.take().map(|analyses| {
            let dirty_slots: Box<[usize]> = (0..changes.len())
                .filter(|&slot| {
                    changes[slot] == Recheck::Body
                        || (changes[slot] == Recheck::ScalarInputs
                            && storage_scalar_changed.get(slot).copied() != Some(false))
                        || ranked_scc_changed.get(slot).copied() != Some(false)
                })
                .collect();
            (analyses, dirty_slots)
        });
        examine(
            Ok(optimized),
            &carried_list,
            &reuse.laws,
            None,
            ExamineOptions {
                retention,
                pass_one_reuse: machine_reuse.as_ref().map_or(
                    crate::PassOneDischargeReuse::None,
                    crate::PassOneDischargeReuse::Reuse,
                ),
                capture_lowered_forwarded_suppliers: None,
                proof_session,
                verified_prelude: None,
                policy,
                retained_analyses: pass_two_retained_analyses,
            },
            &mut activity,
            &mut further,
        )
    };
    let mut pass_two_reusable_analyses = None;
    let closure_verdict = match examined {
        Ok(mut examined) => {
            pass_two_reusable_analyses = examined.reusable_analyses.take();
            conclude(
                examined,
                AppliedContracts::Undecided,
                JudgmentSubject::SelectedClosure(
                    reuse.root_purpose,
                    &reuse.synchronization_providers,
                ),
                &mut further,
            )
        }
        Err(decided) => decided,
    };

    for (index, opaque_storage) in hidden_opaque_storage {
        if let Err(reason) = opaque_storage.restore(&mut additional[index].elaboration.module) {
            return (
                CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Elaboration(
                    crate::refusal(
                        RefusalReason::ForeignIdentity,
                        semantic_vocabulary::MachineId::new(1).expect("1 is nonzero"),
                        terminal_check_tables::Construct::Machine,
                        reason,
                    ),
                ))]),
                None,
            );
        }
    }

    if let Ok(RouteVerdict::Accepted(ref root)) = closure_verdict {
        if !root.elaboration().root_witness_callees.is_empty() {
            return (
                CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Elaboration(
                    Refusal::at(
                        RefusalReason::ForeignIdentity,
                        terminal_check_tables::RefusalSite::Program,
                        "the root cannot import its own witness helpers",
                    ),
                ))]),
                None,
            );
        }
        for witness in additional.iter() {
            if let Err(refused) = check_root_callees(root.elaboration(), witness.elaboration()) {
                return (
                    CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Elaboration(
                        refused,
                    ))]),
                    None,
                );
            }
        }
    }

    let mut verdicts = Vec::with_capacity(1 + further.len());
    verdicts.push(closure_verdict.map_err(CompilationRefusal::Elaboration));
    verdicts.extend(
        further
            .into_iter()
            .map(|refused| Ok(RouteVerdict::Unsupported(refused))),
    );
    (
        CompilationJudgment::non_witness(verdicts),
        pass_two_reusable_analyses,
    )
}

/// Judges the complete prepared Terminal compilation and retains the witness
/// range within `verdicts` so publication can distinguish witness-only failures
/// from root, form, arrival, or law failures. When `request.retain_reuse` is
/// true, also returns the Pass 1 metadata needed to re-check an optimized root
/// closure without cloning or re-checking forms, witnesses, arrivals, or laws.
pub(crate) fn judge_compilation_judgment(
    input: terminal_check_tables::compilation::TerminalCompilation,
    request: CompilationJudgmentRequest<'_>,
) -> CompilationJudgmentOutcome {
    use terminal_check_tables::compilation::TerminalCompilation;
    let CompilationJudgmentRequest {
        policy,
        options,
        retain_reuse,
        proof_session,
        verified_prelude,
        retained_analyses,
    } = request;
    let mut activity = crate::ProofSearchActivity::with_mode(policy.automatic_discharge);
    activity.set_mode(policy.automatic_discharge);
    activity.set_index_expansion_terms(policy.index_expansion_terms);
    let activity = &mut activity;
    let TerminalCompilation::Prepared(prepared) = input;
    if let Some(verdict) = check_compilation_arrivals(prepared.arrivals, activity) {
        return CompilationJudgmentOutcome::rejected(CompilationJudgment::non_witness(vec![
            verdict,
        ]));
    }

    // Judge the compilation-wide laws before checking machines that cite them.
    let mut mathematics = prepared.mathematics;
    let identities = std::mem::take(&mut mathematics.identities);
    let signature =
        (!mathematics.is_empty()).then(|| crate::laws::judge_with_policy(mathematics, policy));
    let laws = signature
        .as_ref()
        .map_or(&[][..], |judged| judged.theorems.as_slice());
    let mut further = Vec::new();
    let (forms, examined_witnesses) = examine_forms_and_witnesses(
        prepared.forms,
        prepared.witnesses,
        &prepared.selection_witnesses,
        laws,
        &identities,
        options,
        activity,
        &mut further,
    );
    let post_forms_exhausted_steps = activity.exhausted_steps();

    // The application can reuse the checked forms and witnesses above.
    let mut root_snapshots: Option<crate::PassOneSnapshots> = None;
    let mut root_reusable_analyses: Option<terminal_semantics::ReusableModuleAnalyses> = None;
    let mut lowered_forwarded_supplier_lens = Vec::new();
    let mut provider_intents = Box::default();
    let mut scalar_conditions = terminal_psi::ScalarConditions::default();
    let mut proof_scope = terminal_psi::ProofApplicationScope::default();
    let closure_verdict = match prepared.closure {
        Ok(closure) => {
            let witnesses = witnesses(
                &closure,
                &forms,
                &prepared.specializations,
                &prepared.selection_witnesses,
                &examined_witnesses,
            );
            let carried = carried(&closure, &forms, &witnesses, &prepared.specializations);
            let pass_one_advisories =
                if retain_reuse && options.advisories == crate::AdvisoryRequest::Deferred {
                    // Optimized publication always materializes Pass 1 advisories
                    // immediately after acceptance; eager worker materialization
                    // runs against warm KnowledgeIndex scratch and lets Pass 1
                    // compress 100% of cold MachineTables columns per wave.
                    crate::AdvisoryRequest::Eager
                } else {
                    options.advisories
                };
            let retention = if options.retain_all {
                crate::discharge::DischargeRetention::RetainAll
            } else {
                crate::discharge::DischargeRetention::ReleaseProofEvidence {
                    seal_operations: closure.generic_binders.is_empty(),
                    advisories: pass_one_advisories,
                    fact_accounting: options.fact_accounting,
                }
            };
            let reuse_mode = if retain_reuse
                && policy.automatic_discharge != crate::AutomaticDischargeMode::FloorOnly
            {
                crate::PassOneDischargeReuse::Capture(&mut root_snapshots)
            } else {
                crate::PassOneDischargeReuse::None
            };
            match examine(
                Ok(closure),
                &carried,
                laws,
                None,
                ExamineOptions {
                    retention,
                    pass_one_reuse: reuse_mode,
                    capture_lowered_forwarded_suppliers: retain_reuse
                        .then_some(&mut lowered_forwarded_supplier_lens),
                    proof_session,
                    verified_prelude,
                    policy,
                    retained_analyses,
                },
                activity,
                &mut further,
            ) {
                Ok(mut examined) => {
                    let pending_prelude = examined.pending_prelude.take();
                    if retain_reuse {
                        let mut analyses = examined.reusable_analyses.take();
                        if let Some(reusable) = analyses.as_mut()
                            && examined.elaboration.module.machines.len() > 16_384
                        {
                            reusable.evict_descriptor_rows();
                        }
                        root_reusable_analyses = analyses;
                        provider_intents = examined
                            .elaboration
                            .provider_candidate_intents
                            .as_slice()
                            .into();
                        let applications = &examined.elaboration.module.scalars.scalar_applications;
                        scalar_conditions = applications.conditions.clone();
                        proof_scope = applications.proof_scope.clone();
                    }
                    let verdict = conclude(
                        examined,
                        AppliedContracts::Undecided,
                        JudgmentSubject::SelectedClosure(
                            prepared.root_purpose,
                            &prepared.synchronization_providers,
                        ),
                        &mut further,
                    );
                    if let Ok(RouteVerdict::Accepted(ref accepted)) = verdict
                        && let Some(prelude_context) = verified_prelude
                        && let Some(pending) = pending_prelude
                    {
                        crate::publication::prelude_reuse::freeze_accepted_prelude(
                            prelude_context.preludes,
                            pending,
                            accepted,
                        );
                    }
                    verdict
                }
                Err(decided) => decided,
            }
        }
        Err(refused) => {
            judge_owing_with_activity(Err(refused), AppliedContracts::Undecided, activity)
        }
    };
    let form_templates = if retain_reuse {
        forms
            .iter()
            .filter_map(|form| match form {
                GenericForm::Examined { template, .. } => Some(*template),
                GenericForm::Decided(_) => None,
            })
            .collect()
    } else {
        Vec::new()
    };
    let witness_start = 1 + forms.len();
    let witness_count = examined_witnesses.len();
    let mut verdicts = Vec::with_capacity(witness_start + witness_count);
    verdicts.push(closure_verdict.map_err(CompilationRefusal::Elaboration));
    append_form_and_witness_verdicts(forms, examined_witnesses, &mut verdicts, &mut further);
    // A proof-only helper requirement grants no field-write precision. It
    // nevertheless needs the concrete, independently judged root declaration.
    // Join the verdicts only after every adapter and the root have been judged.
    if let Some((Ok(RouteVerdict::Accepted(root)), others)) = verdicts.split_first() {
        if !root.elaboration().root_witness_callees.is_empty() {
            return CompilationJudgmentOutcome::rejected(CompilationJudgment::non_witness(vec![
                Err(CompilationRefusal::Elaboration(Refusal::at(
                    RefusalReason::ForeignIdentity,
                    terminal_check_tables::RefusalSite::Program,
                    "the root cannot import its own witness helpers",
                ))),
            ]));
        }
        for verdict in others {
            if let Ok(RouteVerdict::Accepted(witness)) = verdict
                && let Err(refused) = check_root_callees(root.elaboration(), witness.elaboration())
            {
                return CompilationJudgmentOutcome::rejected(CompilationJudgment::non_witness(
                    vec![Err(CompilationRefusal::Elaboration(refused))],
                ));
            }
        }
    }
    // Report additional lowering refusals in the order lowering found them.
    // Classify each the same way as the closure's own refusal.
    verdicts.extend(
        prepared
            .further
            .into_iter()
            .map(|refused| judge(Err(refused)).map_err(CompilationRefusal::Elaboration)),
    );
    // Report remaining unsupported constructs found during judgment next.
    verdicts.extend(
        further
            .into_iter()
            .map(|refused| Ok(RouteVerdict::Unsupported(refused))),
    );
    let mut reuse_laws = Vec::new();
    if let Some(signature) = signature {
        if retain_reuse {
            reuse_laws = signature.theorems;
        }
        verdicts.push(Ok(match signature.verdict {
            Ok(judged) => RouteVerdict::Laws(std::sync::Arc::new(judged)),
            Err(unproved) => RouteVerdict::UnprovedLaws(unproved),
        }));
    }
    let (reuse, outcome_reusable_analyses) = if retain_reuse {
        (
            Some(PassOneReuse {
                root_purpose: prepared.root_purpose,
                synchronization_providers: prepared.synchronization_providers,
                specializations: prepared.specializations,
                selection_witnesses: prepared.selection_witnesses,
                form_templates,
                laws: reuse_laws,
                lowered_forwarded_supplier_lens: lowered_forwarded_supplier_lens.into_boxed_slice(),
                provider_intents,
                scalar_conditions,
                proof_scope,
                post_forms_exhausted_steps,
                snapshots: root_snapshots,
                reusable_analyses: root_reusable_analyses,
            }),
            None,
        )
    } else {
        (None, root_reusable_analyses)
    };
    CompilationJudgmentOutcome {
        judgment: CompilationJudgment {
            verdicts,
            witness_start,
            witness_count,
        },
        reuse,
        reusable_analyses: outcome_reusable_analyses,
    }
}

/// Computes which machines must re-run proof discharge on Pass 2 after
/// optimization.
///
/// Calls through declared contracts are checked against the same header, and
/// `realized_guarantees` are extra `ensures` clauses on an implementation
/// member's contract header (recorded in `abi_rev`, not `body_rev`, in
/// `discharge/ledger.rs`). Optimization never alters contract headers without
/// forcing `Recheck::Body`, while the callee itself still re-proves its own
/// header against its edited body. Only unfolded `applied_operations` read the
/// callee's defining body equation and therefore propagate proof rechecks to
/// callers. These proof dependencies never invalidate a storage plan by
/// themselves.
/// Remaps Pass 1 `Discharged::FiniteIntegerRanking` witnesses in place after
/// `ControlFlowCleanup` deterministically swaps inverted conditional edges
/// inside `TerminalRankedScc::Natural` cycles. Fails closed (`false`) if fact
/// accounting is active, verdicts were unexpectedly collapsed, or any ranking
/// component lacks a unique matching cycle in `after_machine.ranked_scc`.
fn remap_pass_one_ranked_scc_verdicts(
    fact_accounting: crate::FactAccountingMode,
    slot_index: usize,
    remaps: &[(
        semantic_vocabulary::CycleComponentId,
        semantic_vocabulary::CycleComponentId,
    )],
    after_machine: &terminal_psi::TerminalMachine,
    discharge: &mut crate::Discharge,
) -> bool {
    if fact_accounting != crate::FactAccountingMode::Disabled || remaps.is_empty() {
        return false;
    }
    if discharge
        .verified_obligation_counts
        .get(slot_index)
        .copied()
        .is_some_and(|count| count != crate::Discharge::UNCOLLAPSED_VERDICTS)
    {
        return false;
    }
    let Some(terminal_psi::TerminalRankedScc::Natural(after_cycles)) =
        after_machine.ranked_scc.as_ref()
    else {
        return false;
    };
    let Some(machine_discharge) = discharge.machines.get_mut(after_machine.id) else {
        return false;
    };
    let after_identities: Vec<semantic_vocabulary::CycleComponentId> = after_cycles
        .iter()
        .map(|cycle| {
            terminal_semantics::control_graph::control_cycle_identity(after_machine, cycle)
        })
        .collect();
    let mut updates: Vec<(
        semantic_vocabulary::ObligationId,
        semantic_vocabulary::CycleComponentId,
        usize,
    )> = Vec::new();
    for (obligation_id, verdict) in machine_discharge.verdicts.iter() {
        let Ok(crate::Discharged::FiniteIntegerRanking(ranking)) = verdict else {
            continue;
        };
        let target_id = if let Some(&(_, mapped_id)) = remaps
            .iter()
            .find(|&&(old_id, _)| old_id == ranking.component)
        {
            mapped_id
        } else {
            ranking.component
        };
        let mut matched_cycle_index = None;
        for (cycle_index, &cycle_id) in after_identities.iter().enumerate() {
            if cycle_id == target_id {
                if matched_cycle_index.is_some() {
                    return false;
                }
                matched_cycle_index = Some(cycle_index);
            }
        }
        let Some(cycle_index) = matched_cycle_index else {
            return false;
        };
        updates.push((obligation_id, target_id, cycle_index));
    }
    for (obligation_id, target_id, cycle_index) in updates {
        let Some(Ok(crate::Discharged::FiniteIntegerRanking(ranking_arc))) =
            machine_discharge.verdicts.get_mut(obligation_id)
        else {
            return false;
        };
        let ranking = std::sync::Arc::make_mut(ranking_arc);
        ranking.component = target_id;
        ranking.bindings = after_cycles[cycle_index].clone();
    }
    true
}

fn pass_two_proof_recheck_targets(
    tables: &terminal_check_tables::CheckTables,
    changes: &[super::Recheck],
    affected: &[bool],
) -> Vec<bool> {
    use super::Recheck;

    let count = changes.len();
    if affected.len() != count {
        return vec![true; count];
    }
    let mut prove: Vec<bool> = changes
        .iter()
        .map(|&change| change != Recheck::None)
        .collect();
    let mut equations = Vec::new();
    for (caller, machine_tables) in tables.machines.iter() {
        let Ok(caller_slot) = usize::try_from(caller.get() - 1) else {
            prove.fill(true);
            return prove;
        };
        if caller_slot >= count {
            prove.fill(true);
            return prove;
        }
        if affected[caller_slot]
            && machine_tables.invocations.values().any(|invocation| {
                matches!(
                    invocation.callee,
                    terminal_check_tables::edges::Callee::Selected { .. }
                )
            })
        {
            prove[caller_slot] = true;
        }
        for row in &machine_tables.applied_operations {
            equations.push((
                u32::try_from(row.callee.get() - 1).unwrap_or(u32::MAX),
                u32::try_from(caller.get() - 1).unwrap_or(u32::MAX),
            ));
        }
    }
    if !equations.is_empty()
        && terminal_semantics::dependents::mark_dependents(&equations, &mut prove).is_err()
    {
        // A partial dependency graph cannot justify proof reuse.
        prove.fill(true);
    }
    prove
}

fn check_root_callees(root: &Elaboration, witness: &Elaboration) -> Checked<()> {
    let same_proposition = |witness_prop, root_prop| {
        terminal_psi::types::portable_proposition_digest(&witness.module, witness_prop)
            .zip(terminal_psi::types::portable_proposition_digest(
                &root.module,
                root_prop,
            ))
            .is_some_and(|(left, right)| left == right)
    };
    let witness_requirements =
        crate::effects::ceilings::MachineIdLookup::new(&witness.requirements);
    let root_requirements = crate::effects::ceilings::MachineIdLookup::new(&root.requirements);
    for link in &witness.root_witness_callees {
        let (requirement, body) = (link.requirement, link.body);
        let matches = witness
            .module
            .machine(requirement)
            .zip(root.module.machine(body))
            .is_some_and(|(header, concrete)| {
                header.blocks.is_empty()
                    && header.contract.published_writes.is_none()
                    && header.contract.requires.len() == concrete.contract.requires.len()
                    && header
                        .contract
                        .requires
                        .iter()
                        .zip(&concrete.contract.requires)
                        .all(|(left, right)| same_proposition(left, right))
                    && header.contract.ensures.iter().all(|claimed| {
                        concrete.contract.ensures.iter().any(|proved| {
                            same_proposition(&claimed.proposition, &proved.proposition)
                        })
                    })
                    && witness_requirements.contains(requirement)
                    && !concrete.blocks.is_empty()
                    && !root_requirements.contains(body)
                    && witness
                        .machines
                        .get(requirement)
                        .zip(root.machines.get(body))
                        .is_some_and(|(req_machine, body_machine)| {
                            req_machine == body_machine && req_machine.is_valid()
                        })
                    && link
                        .declaration
                        .as_ref()
                        .zip(concrete.declaration.as_ref())
                        .is_some_and(|(link_decl, concrete_decl)| {
                            link_decl.same_identity_as(
                                &witness.module.identities,
                                concrete_decl,
                                &root.module.identities,
                            )
                        })
            });
        if !matches {
            return Err(Refusal::at(
                RefusalReason::ForeignIdentity,
                terminal_check_tables::RefusalSite::Program,
                "witness helper does not match a checked root body with fixed inputs",
            ));
        }
    }
    Ok(())
}

/// Returns a terminal verdict only when a callable arrival does not check.
fn check_compilation_arrivals(
    arrivals: Vec<Checked<terminal_check_tables::compilation::CallableArrivalWitness>>,
    activity: &mut crate::ProofSearchActivity,
) -> Option<Result<RouteVerdict, CompilationRefusal>> {
    match crate::callable_arrivals::check(arrivals, activity) {
        Ok(unproved) if unproved.is_empty() => None,
        Ok(unproved) => {
            let verdict = if unproved.iter().all(|failure| failure.cause.is_incomplete()) {
                RouteVerdict::Incomplete(unproved)
            } else {
                RouteVerdict::Rejected {
                    violations: Vec::new(),
                    unproved,
                    unestablished: Vec::new(),
                    conflicts: Vec::new(),
                    exceeded: Vec::new(),
                }
            };
            Some(Ok(verdict))
        }
        Err(refused) => Some(
            judge_owing_with_activity(Err(refused), AppliedContracts::Undecided, activity)
                .map_err(CompilationRefusal::Elaboration),
        ),
    }
}

/// Examine generic forms before modular witnesses so specialized machines
/// inside provider witnesses can carry already-checked generic proofs (such as
/// `RecordIndexCompatibility`) instead of re-searching without the generic
/// check form's Identity table.
fn examine_forms_and_witnesses(
    forms: Vec<terminal_check_tables::compilation::GenericForms>,
    witnesses: Vec<Checked<Elaboration>>,
    selection_witnesses: &[(usize, usize)],
    laws: &[crate::laws::LawJudgment],
    identities: &[terminal_check_tables::mathematics::IdentityTable],
    options: CompilationJudgmentOptions,
    activity: &mut crate::ProofSearchActivity,
    further: &mut Vec<Refusal>,
) -> (Vec<GenericForm>, Vec<WitnessExamination>) {
    let forms = examine_generic_forms(forms, laws, identities, activity, further);
    let examined = examine_witnesses(
        witnesses,
        &forms,
        selection_witnesses,
        laws,
        options.retain_all,
        options.advisories,
        activity,
    );
    let mut examined_witnesses = Vec::with_capacity(examined.len());
    for (examined, local_further) in examined {
        further.extend(local_further);
        examined_witnesses.push(examined);
    }
    (forms, examined_witnesses)
}

/// Conclude in parallel when possible, but append forms before witnesses and
/// keep each group's order for both verdicts and its secondary refusals.
fn append_form_and_witness_verdicts(
    forms: Vec<GenericForm>,
    examined_witnesses: Vec<WitnessExamination>,
    verdicts: &mut Vec<Result<RouteVerdict, CompilationRefusal>>,
    further: &mut Vec<Refusal>,
) {
    let conclude_form = |form: GenericForm| {
        let mut local_further = Vec::new();
        let verdict = match form {
            GenericForm::Decided(verdict) => verdict,
            GenericForm::Examined { examined, .. } => conclude(
                examined,
                AppliedContracts::OwnCheckForms,
                JudgmentSubject::GenericFormOrWitness,
                &mut local_further,
            ),
        }
        .map_err(CompilationRefusal::Elaboration);
        (verdict, local_further)
    };
    let conclude_witness = |witness: WitnessExamination| {
        let mut local_further = Vec::new();
        let verdict = match witness {
            Ok(examined) => conclude(
                examined,
                AppliedContracts::OwnCheckForms,
                JudgmentSubject::GenericFormOrWitness,
                &mut local_further,
            ),
            Err(decided) => decided,
        }
        .map_err(CompilationRefusal::Elaboration);
        (verdict, local_further)
    };
    let form_verdicts: Vec<_> = forms.into_iter().map(conclude_form).collect();
    let witness_verdicts: Vec<_> = examined_witnesses
        .into_iter()
        .map(conclude_witness)
        .collect();
    for (verdict, local_further) in form_verdicts.into_iter().chain(witness_verdicts) {
        further.extend(local_further);
        verdicts.push(verdict);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn examine_for_pass_reuse(
        elaboration: Elaboration,
        policy: crate::ProofWorkPolicy,
        pass_one_reuse: crate::PassOneDischargeReuse<'_>,
    ) -> (crate::verdict::examination::Examined, usize) {
        let mut activity = crate::ProofSearchActivity::with_mode(policy.automatic_discharge);
        let examined = examine(
            Ok(elaboration),
            &[],
            &[],
            None,
            ExamineOptions {
                retention: crate::discharge::DischargeRetention::ReleaseProofEvidence {
                    seal_operations: true,
                    advisories: crate::AdvisoryRequest::Discard,
                    fact_accounting: crate::FactAccountingMode::Disabled,
                },
                pass_one_reuse,
                policy,
                ..ExamineOptions::default()
            },
            &mut activity,
            &mut Vec::new(),
        )
        .expect("well-formed test machine");
        (examined, activity.started())
    }

    fn build_pass_two_reuse_forcing_recheck(
        mut snapshots: crate::PassOneSnapshots,
        discharge: crate::Discharge,
    ) -> crate::PassOneMachineReuse {
        let count = snapshots.slots.len();
        for slot in &mut snapshots.slots {
            slot.machine = None;
        }
        crate::PassOneMachineReuse::build(
            snapshots,
            discharge,
            Vec::new(),
            None,
            &vec![true; count],
            vec![true; count],
        )
    }

    #[test]
    fn pass_two_in_process_seals_fail_closed_on_mutated_context_or_dropped_premise() {
        let valid_source = "machine entry(value: u64) -> u64 \
            requires value < 100u64 \
            ensures result < 110u64 \
            { value + 10u64 }";
        let dropped_premise_source = "machine entry(value: u64) -> u64 \
            ensures result < 110u64 \
            { value + 10u64 }";
        let mutated_scalar_type_source = "machine entry(value: u8) -> u8 \
            requires value < 250u8 \
            ensures result < 255u8 \
            { value + 10u8 }";

        // Positive baseline: Pass 1 captures compressed seals and context.
        let mut captured = None;
        let (pass_one, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(valid_source),
            crate::ProofWorkPolicy::default(),
            crate::PassOneDischargeReuse::Capture(&mut captured),
        );
        assert_eq!(pass_one.discharged.in_process_certificates, 0);
        assert!(
            pass_one
                .discharged
                .machines
                .values()
                .all(|machine| machine.verdicts.values().all(Result::is_ok))
        );
        let snapshots = captured.expect("Pass 1 snapshots");
        assert!(
            !snapshots.decode_seals().is_empty(),
            "Pass 1 must capture OperationSafety seals"
        );
        assert!(
            snapshots
                .slots
                .iter()
                .all(|slot| slot.pass_one_context.is_some()),
            "Pass 1 must capture proposition context"
        );

        // Positive twin: Pass 2 rechecking the valid body with carried seals
        // discharges everything via carried seals and DominatorTrail with zero search.
        let positive_reuse = build_pass_two_reuse_forcing_recheck(snapshots, pass_one.discharged);
        assert!(
            positive_reuse.slots.iter().any(|slot| {
                let guard = slot.pending.lock().expect("pending lock");
                guard.pass_one_seals.is_some() && guard.pass_one_context.is_some()
            }),
            "Pass 2 recheck slots must retain pass_one_seals and pass_one_context"
        );
        let (pass_two_valid, pass_two_searches) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(valid_source),
            crate::ProofWorkPolicy::default(),
            crate::PassOneDischargeReuse::Reuse(&positive_reuse),
        );
        assert!(pass_two_valid.discharged.all_machines_verdicts_ok());
        assert!(
            pass_two_valid.discharged.in_process_certificates >= 1,
            "expected exact OperationSafety seal reuse, got {} hits",
            pass_two_valid.discharged.in_process_certificates
        );
        assert_eq!(
            pass_two_searches, 0,
            "cold Pass 2 with identical context and live premises must discharge without searching"
        );

        // Negative twin (a1): Pass 2 drops a dominating assumption (`requires value < 100u64`)
        // while keeping identical ScalarType context (`p1_ctx == p2_ctx`). Both `pass_one_seals`
        // and seeded `VerifiedGoalTable` MUST fail closed and reject the invalid IR.
        let mut captured_for_dropped = None;
        let (pass_one_for_dropped, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(valid_source),
            crate::ProofWorkPolicy::default(),
            crate::PassOneDischargeReuse::Capture(&mut captured_for_dropped),
        );
        let reuse_for_dropped = build_pass_two_reuse_forcing_recheck(
            captured_for_dropped.expect("snapshots"),
            pass_one_for_dropped.discharged,
        );
        let (pass_two_dropped, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(dropped_premise_source),
            crate::ProofWorkPolicy::default(),
            crate::PassOneDischargeReuse::Reuse(&reuse_for_dropped),
        );
        let dropped_unproved: usize = pass_two_dropped
            .discharged
            .machines
            .values()
            .flat_map(|machine| machine.verdicts.values())
            .filter(|verdict| {
                matches!(
                    verdict,
                    Err(refused) if matches!(refused.reason, RefusalReason::Unproved(_))
                )
            })
            .count();
        assert!(
            dropped_unproved >= 2,
            "dropping dominating assumption must reject both OperationSafety and NormalGuarantee (got {dropped_unproved})"
        );

        // Negative twin (a2): Pass 2 mutates ScalarType context (`u64` -> `u8`, `p1_ctx != p2_ctx`)
        // so `value + 10u8` overflows. Neither `pass_one_seals` nor `VerifiedGoalTable` may accept.
        let mut captured_for_mutated = None;
        let (pass_one_for_mutated, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(valid_source),
            crate::ProofWorkPolicy::default(),
            crate::PassOneDischargeReuse::Capture(&mut captured_for_mutated),
        );
        let reuse_for_mutated = build_pass_two_reuse_forcing_recheck(
            captured_for_mutated.expect("snapshots"),
            pass_one_for_mutated.discharged,
        );
        let (pass_two_mutated, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(mutated_scalar_type_source),
            crate::ProofWorkPolicy::default(),
            crate::PassOneDischargeReuse::Reuse(&reuse_for_mutated),
        );
        assert!(
            pass_two_mutated
                .discharged
                .machines
                .values()
                .any(|machine| {
                    machine.verdicts.values().any(|verdict| {
                        matches!(
                            verdict,
                            Err(refused) if matches!(refused.reason, RefusalReason::Unproved(_))
                        )
                    })
                }),
            "mutated Pass 2 ScalarType context must fail closed and reject overflowing arithmetic"
        );
    }

    #[test]
    fn floor_only_mode_carries_zero_pass_one_seals_or_verified_goals() {
        let source = "machine entry(value: u64) -> u64 \
            requires value < 100u64 \
            ensures result < 110u64 \
            { value + 10u64 }";
        let floor_policy = crate::ProofWorkPolicy {
            automatic_discharge: crate::AutomaticDischargeMode::FloorOnly,
            ..crate::ProofWorkPolicy::default()
        };

        let judge_pass_one = |policy| {
            let compilation = terminal_check_tables::compilation::TerminalCompilation::Prepared(
                terminal_check_tables::compilation::PreparedCompilation {
                    root_purpose: terminal_check_tables::RootPurpose::Execution,
                    synchronization_providers: Vec::new(),
                    arrivals: Vec::new(),
                    mathematics: terminal_check_tables::mathematics::MathematicalSignature::default(
                    ),
                    forms: Vec::new(),
                    witnesses: Vec::new(),
                    selection_witnesses: Vec::new(),
                    specializations: arena::IdTable::default(),
                    closure: Ok(crate::test_pipeline::lower_entry_with_core(source)),
                    further: Vec::new(),
                },
            );
            judge_compilation_judgment(
                compilation,
                CompilationJudgmentRequest {
                    policy,
                    options: CompilationJudgmentOptions::production(
                        crate::AdvisoryRequest::Discard,
                        crate::FactAccountingMode::Disabled,
                    ),
                    retain_reuse: true,
                    proof_session: None,
                    verified_prelude: None,
                    retained_analyses: None,
                },
            )
        };
        let outcome = judge_pass_one(floor_policy);
        let pass_one_reuse = outcome.reuse.expect("retain_reuse requested");
        assert!(
            pass_one_reuse.snapshots.is_none(),
            "FloorOnly Pass 1 must never capture Pass 1 snapshots, seals, or verified goals"
        );

        // Even if Pass 1 snapshots from Default mode are handed to Pass 2 under FloorOnly,
        // `rejudge_optimized_closure` sets `machine_reuse = None` and carries zero seals/goals.
        let default_outcome = judge_pass_one(crate::ProofWorkPolicy::default());
        let default_reuse = default_outcome.reuse.expect("default Pass 1 reuse");
        assert!(
            default_reuse
                .snapshots
                .as_ref()
                .is_some_and(|snapshots| !snapshots.decode_seals().is_empty())
        );
        let mut accepted = match default_outcome
            .judgment
            .verdicts
            .into_iter()
            .next()
            .unwrap()
        {
            Ok(RouteVerdict::Accepted(accepted)) => {
                std::sync::Arc::try_unwrap(accepted).expect("sole owner of test closure")
            }
            other => panic!("expected accepted closure, got {other:?}"),
        };
        // Restore the original lowering inputs just as publication does before optimization.
        default_reuse.restore_lowered_inputs(&mut accepted.elaboration.tables.machines);
        let machine_count = accepted.elaboration.module.machines.len();
        let (rejudged, _) = rejudge_optimized_closure(
            accepted,
            &mut [],
            default_reuse,
            OptimizationChanges::from_rechecks(vec![Recheck::Body; machine_count]),
            floor_policy,
            crate::FactAccountingMode::Disabled,
            None,
        );
        assert!(
            matches!(
                rejudged.verdicts.first(),
                Some(Ok(RouteVerdict::Accepted(_)))
            ),
            "FloorOnly recheck failed: {:?}",
            rejudged.verdicts.first()
        );

        // Direct examination must also ignore a populated Pass 1 snapshot.
        let mut captured_default = None;
        let (pass_one_default, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(source),
            crate::ProofWorkPolicy::default(),
            crate::PassOneDischargeReuse::Capture(&mut captured_default),
        );
        let populated_reuse = build_pass_two_reuse_forcing_recheck(
            captured_default.expect("default snapshots"),
            pass_one_default.discharged,
        );
        let (floor_checked, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(source),
            floor_policy,
            crate::PassOneDischargeReuse::Reuse(&populated_reuse),
        );
        assert!(floor_checked.discharged.all_machines_verdicts_ok());
        assert_eq!(floor_checked.discharged.in_process_certificates, 0);
        assert!(
            populated_reuse.slots.iter().any(|slot| {
                let pending = slot.pending.lock().expect("pending lock");
                pending.pass_one_seals.is_some()
            }),
            "FloorOnly must leave the supplied seals untouched"
        );
    }

    #[test]
    fn pass_one_reuse_restores_lowered_tables_without_cloning_and_grafts_gvn_elision_certificates()
    {
        let source = "\
            machine untouched(input: u64) -> u64 { input }\n\
            machine pure_elision(left: u64, right: u64) -> bool8 {\n\
                let less: bool8 = left < right;\n\
                !less\n\
            }\n\
            machine checked_gvn_and_elision(left: u64, bound: u64) -> u64 {\n\
                let first_inc: u64 = left +% 1u64;\n\
                let second_inc: u64 = left +% 1u64;\n\
                let too_big: bool8 = 100u64 < left;\n\
                let ok: bool8 = !too_big;\n\
                let out: u64 = match ok {\n\
                    true -> second_inc + first_inc,\n\
                    false -> bound,\n\
                };\n\
                out\n\
            }\n\
            machine entry(value: u64) -> u64 {\n\
                let keep: bool8 = pure_elision(value, 5u64);\n\
                let out: u64 = match keep {\n\
                    true -> untouched(value) +% checked_gvn_and_elision(value, 7u64),\n\
                    false -> untouched(value),\n\
                };\n\
                out\n\
            }";
        let compilation = terminal_check_tables::compilation::TerminalCompilation::Prepared(
            terminal_check_tables::compilation::PreparedCompilation {
                root_purpose: terminal_check_tables::RootPurpose::Execution,
                synchronization_providers: Vec::new(),
                arrivals: Vec::new(),
                mathematics: terminal_check_tables::mathematics::MathematicalSignature::default(),
                forms: Vec::new(),
                witnesses: Vec::new(),
                selection_witnesses: Vec::new(),
                specializations: arena::IdTable::default(),
                closure: Ok(crate::test_pipeline::lower_entry_with_core(source)),
                further: Vec::new(),
            },
        );
        let policy = crate::ProofWorkPolicy::default();
        let accounting = crate::FactAccountingMode::Disabled;
        let outcome = judge_compilation_judgment(
            compilation,
            CompilationJudgmentRequest {
                policy,
                options: CompilationJudgmentOptions::production(
                    crate::AdvisoryRequest::Deferred,
                    accounting,
                ),
                retain_reuse: true,
                proof_session: None,
                verified_prelude: None,
                retained_analyses: None,
            },
        );
        let mut accepted = match outcome.judgment.verdicts.into_iter().next().unwrap() {
            Ok(RouteVerdict::Accepted(accepted)) => {
                std::sync::Arc::try_unwrap(accepted).expect("sole owner of test closure")
            }
            other => panic!("expected accepted closure, got {other:?}"),
        };
        let reuse = outcome.reuse.expect("Pass 1 reuse captured");
        let original_value_counts: Vec<usize> = accepted
            .elaboration
            .tables
            .machines
            .values()
            .map(|tables| tables.values.len())
            .collect();
        let original_obligation_counts: Vec<usize> = accepted
            .elaboration
            .tables
            .machines
            .values()
            .map(|tables| tables.obligations.len())
            .collect();

        // Simulate a forwarded supplier appended during Pass 1 and verify in-place
        // restoration clears knowledge/propositions and restores exact lowered lengths.
        if let Some((_, tables)) = accepted.elaboration.tables.machines.iter_mut().next() {
            tables.forwarded_suppliers.push((
                semantic_vocabulary::InvocationSite::Operation(
                    semantic_vocabulary::OperationId::new(1).unwrap(),
                ),
                (0, 0),
                (0, 0),
            ));
        }
        reuse.restore_lowered_inputs(&mut accepted.elaboration.tables.machines);
        for (slot, tables) in accepted.elaboration.tables.machines.values().enumerate() {
            assert!(tables.knowledge.is_empty());
            assert!(tables.propositions.is_empty());
            assert_eq!(tables.values.len(), original_value_counts[slot]);
            assert_eq!(tables.obligations.len(), original_obligation_counts[slot]);
        }

        let selections = optimization::PsiOptimizationSelections::new([
            optimization::PsiOptimization::ControlFlowCleanup,
            optimization::PsiOptimization::SparseConditionalConstantPropagation,
            optimization::PsiOptimization::CopyPropagation,
            optimization::PsiOptimization::GlobalValueNumbering,
            optimization::PsiOptimization::DeadPureScalarElimination,
            optimization::PsiOptimization::ProofCheckElision,
            optimization::PsiOptimization::LoopInvariantScalarMotion,
            optimization::PsiOptimization::StateSpecialization,
            optimization::PsiOptimization::RepresentationSpecialization,
        ])
        .unwrap();
        let monitor = crate::reports::slow_check::ClosureMonitor::start(&accepted.elaboration);
        let changes = crate::publication::apply_closure_for_test(
            &mut accepted.elaboration,
            &selections,
            monitor.handle(),
        )
        .expect("apply_closure succeeds");
        let checked_slot = accepted
            .elaboration
            .module
            .machines
            .iter()
            .position(|machine| {
                machine.operations().any(|operation| {
                    matches!(
                        operation.kind,
                        terminal_psi::OperationKind::ExactIntegerAdd { .. }
                    )
                })
            })
            .expect("checked_gvn_and_elision machine");
        assert_eq!(
            changes.rechecks[checked_slot],
            Recheck::BranchPolarity,
            "Pass 1 optimization must schedule BranchPolarity recheck for checked_gvn_and_elision"
        );
        let (rejudged, _) =
            rejudge_optimized_closure(accepted, &mut [], reuse, changes, policy, accounting, None);
        assert!(
            matches!(
                rejudged.verdicts.first(),
                Some(Ok(RouteVerdict::Accepted(_)))
            ),
            "Pass 2 rejudge failed: {:?}",
            rejudged.verdicts.first()
        );
    }

    #[test]
    fn pass_two_propagates_applied_operations_body_edits_but_not_realized_guarantees() {
        let source = "            machine helper(value: u64) -> u64                 requires value < 100u64                 ensures result < 110u64                 { value + 1u64 }\n            machine entry(value: u64) -> u64                 requires value < 100u64                 ensures result < 110u64                 { helper(value) }";
        let lowered = crate::test_pipeline::lower_entry_with_core(source);
        let machine_count = lowered.module.machines.len();
        assert!(machine_count >= 2);
        let callee_id = lowered.module.machines[0].id;
        let caller_id = lowered.module.machines[1].id;
        let callee_slot = usize::try_from(callee_id.get() - 1).unwrap();
        let caller_slot = usize::try_from(caller_id.get() - 1).unwrap();
        let mut changes = vec![Recheck::None; machine_count];
        changes[callee_slot] = Recheck::Proofs;
        let affected = vec![false; machine_count];

        // Positive twin: a header-level `RealizedGuarantee` does not force the
        // caller to re-run proof discharge when only the callee body changes.
        let mut realized_tables = lowered.tables.clone();
        realized_tables
            .machines
            .get_mut(caller_id)
            .unwrap()
            .applied_operations
            .clear();
        realized_tables
            .machines
            .get_mut(caller_id)
            .unwrap()
            .realized_guarantees
            .push(terminal_check_tables::RealizedGuarantee {
                callee: callee_id,
                clause: 0,
                statement: semantic_vocabulary::Proposition::Truth,
            });
        let realized_prove = pass_two_proof_recheck_targets(&realized_tables, &changes, &affected);
        assert!(realized_prove[callee_slot]);
        assert!(
            !realized_prove[caller_slot],
            "header-only realized_guarantees must not trigger caller proof recheck"
        );

        // Negative soundness twin: an unfolded `AppliedOperation` reads the
        // callee's defining equation and MUST propagate proof recheck to the caller.
        let mut applied_tables = lowered.tables.clone();
        applied_tables
            .machines
            .get_mut(caller_id)
            .unwrap()
            .applied_operations
            .push(terminal_check_tables::AppliedOperation {
                callee: callee_id,
                site: None,
                statement: semantic_vocabulary::Proposition::Truth,
            });
        let applied_prove = pass_two_proof_recheck_targets(&applied_tables, &changes, &affected);
        assert!(applied_prove[callee_slot]);
        assert!(
            applied_prove[caller_slot],
            "unfolded applied_operations must force caller proof recheck on callee edit"
        );
    }

    #[test]
    fn pass_two_pure_reuse_succeeds_and_fails_closed_into_active_discharge_on_mismatch() {
        let source = "            machine helper(value: u64) -> u64                 requires value < 100u64                 ensures result < 110u64                 { value + 10u64 }\n            machine entry(value: u64) -> u64                 requires value < 100u64                 ensures result < 110u64                 { helper(value) }";
        let policy = crate::ProofWorkPolicy::default();
        let mut captured = None;
        let (pass_one, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(source),
            policy,
            crate::PassOneDischargeReuse::Capture(&mut captured),
        );
        let snapshots = captured.expect("Pass 1 snapshots");
        let count = snapshots.slots.len();
        assert!(count >= 2);

        // Positive twin: untouched Pass 2 machines settle via the flat pure-reuse
        // pass with zero proof searches and identical verdicts.
        let clean_reuse = crate::PassOneMachineReuse::build(
            snapshots,
            pass_one.discharged,
            Vec::new(),
            None,
            &vec![false; count],
            vec![false; count],
        );
        let (reused_examined, reused_searches) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(source),
            policy,
            crate::PassOneDischargeReuse::Reuse(&clean_reuse),
        );
        assert_eq!(
            reused_searches, 0,
            "pure-reuse Pass 2 must settle without running proof search"
        );
        assert!(
            reused_examined
                .discharged
                .machines
                .values()
                .all(|machine| machine.verdicts.values().all(Result::is_ok))
        );

        // Negative fail-closed twin: corrupting `obligations_len` in a Pass 1
        // snapshot must bounce that machine out of the pure-reuse pass back into
        // active discharge, which catches a weakened body that breaks its contract.
        let mut captured_mismatch = None;
        let (pass_one_mismatch, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(source),
            policy,
            crate::PassOneDischargeReuse::Capture(&mut captured_mismatch),
        );
        let mut bad_snapshots = captured_mismatch.expect("Pass 1 snapshots");
        for slot in &mut bad_snapshots.slots {
            if let Some(snapshot) = slot.machine.as_mut() {
                snapshot.obligations_len = snapshot.obligations_len.wrapping_add(1);
            }
        }
        let mismatch_reuse = crate::PassOneMachineReuse::build(
            bad_snapshots,
            pass_one_mismatch.discharged,
            Vec::new(),
            None,
            &vec![false; count],
            vec![false; count],
        );
        let invalid_source = "            machine helper(value: u64) -> u64                 requires value < 100u64                 ensures result < 110u64                 { value + 100u64 }\n            machine entry(value: u64) -> u64                 requires value < 100u64                 ensures result < 110u64                 { helper(value) }";
        let (rechecked_examined, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(invalid_source),
            policy,
            crate::PassOneDischargeReuse::Reuse(&mismatch_reuse),
        );
        assert!(
            rechecked_examined
                .discharged
                .machines
                .values()
                .any(|machine| machine.verdicts.values().any(Result::is_err)),
            "mismatched Pass 1 snapshot must fail closed into active discharge and reject invalid contract"
        );
    }

    #[test]
    fn pass_one_compresses_structural_cold_tables_and_pass_two_restores_selectively() {
        let source = "\
            data Pair [copy] { first: u64; second: u64; }\n\
            machine untouched(pair: Pair) -> u64 { pair.first }\n\
            machine edited(pair: Pair) -> u64 { pair.first +% pair.second }\n\
            machine entry(input: u64) -> u64 {\n\
                let pair: Pair = Pair { first: input, second: 1u64 };\n\
                untouched(pair) +% edited(pair)\n\
            }";
        let compilation = terminal_check_tables::compilation::TerminalCompilation::Prepared(
            terminal_check_tables::compilation::PreparedCompilation {
                root_purpose: terminal_check_tables::RootPurpose::Execution,
                synchronization_providers: Vec::new(),
                arrivals: Vec::new(),
                mathematics: terminal_check_tables::mathematics::MathematicalSignature::default(),
                forms: Vec::new(),
                witnesses: Vec::new(),
                selection_witnesses: Vec::new(),
                specializations: arena::IdTable::default(),
                closure: Ok(crate::test_pipeline::lower_entry_with_core(source)),
                further: Vec::new(),
            },
        );
        let policy = crate::ProofWorkPolicy::default();
        let accounting = crate::FactAccountingMode::Disabled;
        let outcome = judge_compilation_judgment(
            compilation,
            CompilationJudgmentRequest {
                policy,
                options: CompilationJudgmentOptions::production(
                    crate::AdvisoryRequest::Deferred,
                    accounting,
                ),
                retain_reuse: true,
                proof_session: None,
                verified_prelude: None,
                retained_analyses: None,
            },
        );
        let mut accepted = match outcome.judgment.verdicts.into_iter().next().unwrap() {
            Ok(RouteVerdict::Accepted(accepted)) => {
                std::sync::Arc::try_unwrap(accepted).expect("sole owner of test closure")
            }
            other => panic!("expected accepted closure, got {other:?}"),
        };
        let reuse = outcome.reuse.expect("Pass 1 reuse captured");
        let snapshots = reuse.snapshots.as_ref().expect("Pass 1 snapshots captured");
        let compressed_slots: Vec<usize> = snapshots
            .slots
            .iter()
            .enumerate()
            .filter_map(|(slot, entry)| entry.cold_tables.is_some().then_some(slot))
            .collect();
        assert!(
            compressed_slots.len() >= 2,
            "expected structural machines to extract cold MachineTables blobs, got {}",
            compressed_slots.len()
        );
        for &slot in &compressed_slots {
            let tables = &accepted.elaboration.tables.machines.as_slice()[slot];
            assert!(
                tables.places.is_empty() && tables.roots.is_empty(),
                "compressed Pass 1 machine slot {slot} must clear places and roots"
            );
        }
        reuse.restore_lowered_inputs(&mut accepted.elaboration.tables.machines);

        // Recheck only the first compressed slot while leaving all others untouched.
        let mut rechecks = vec![Recheck::None; snapshots.slots.len()];
        rechecks[compressed_slots[0]] = Recheck::Body;
        let (rejudged, _) = rejudge_optimized_closure(
            accepted,
            &mut [],
            reuse,
            OptimizationChanges::from_rechecks(rechecks),
            policy,
            accounting,
            None,
        );
        assert!(
            matches!(
                rejudged.verdicts.first(),
                Some(Ok(RouteVerdict::Accepted(_)))
            ),
            "Pass 2 selective cold-table restore must accept: {:?}",
            rejudged.verdicts.first()
        );
    }

    #[test]
    fn pass_two_affected_only_reuses_proofs_post_affine_and_fails_closed_on_contract_mismatch() {
        let source = "            machine helper(value: u64) -> u64                 requires value < 100u64                 ensures result < 110u64                 { value + 10u64 }
            machine entry(value: u64) -> u64                 requires value < 100u64                 ensures result < 110u64                 { helper(value) }";
        let policy = crate::ProofWorkPolicy::default();
        let mut captured = None;
        let (pass_one, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(source),
            policy,
            crate::PassOneDischargeReuse::Capture(&mut captured),
        );
        let mut snapshots = captured.expect("Pass 1 snapshots");
        let count = snapshots.slots.len();
        assert!(count >= 2);
        let helper_slot = 0usize;
        let entry_slot = 1usize;

        // Simulate `helper` having `Recheck::Body` while `entry` is `affected_only`
        // (`changes[entry] == None`, `affected[entry] == true`, `prove[entry] == false`):
        // `borrowed_header_ends` is cleared so affine runs fresh on `entry`, while
        // `snapshot` remains intact for post-affine proof reuse.
        let mut body_changes = vec![false; count];
        body_changes[helper_slot] = true;
        snapshots.slots[helper_slot].machine = None;
        snapshots.slots[helper_slot].borrowed_header_ends = None;
        snapshots.slots[entry_slot].borrowed_header_ends = None;
        let post_affine_reuse = crate::PassOneMachineReuse::build(
            snapshots,
            pass_one.discharged,
            Vec::new(),
            None,
            &body_changes,
            body_changes.clone(),
        );
        assert!(
            !post_affine_reuse.can_reuse_machine(entry_slot),
            "affected_only slot must NOT bypass affine via can_reuse_machine"
        );
        assert!(
            post_affine_reuse.has_post_affine_reuse_entry(entry_slot),
            "affected_only slot must retain post-affine proof reuse entry"
        );
        let (reused_examined, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(source),
            policy,
            crate::PassOneDischargeReuse::Reuse(&post_affine_reuse),
        );
        assert!(
            reused_examined
                .discharged
                .machines
                .values()
                .all(|machine| machine.verdicts.values().all(Result::is_ok)),
            "post-affine reuse must accept valid affected_only caller"
        );

        // Negative fail-closed twin: corrupting `callee_contracts_fingerprint`
        // must bounce `entry` out of post-affine reuse into full active discharge
        // and catch a broken contract body.
        let mut captured_bad = None;
        let (pass_one_bad, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(source),
            policy,
            crate::PassOneDischargeReuse::Capture(&mut captured_bad),
        );
        let mut bad_snapshots = captured_bad.expect("Pass 1 snapshots");
        bad_snapshots.slots[helper_slot].machine = None;
        bad_snapshots.slots[helper_slot].borrowed_header_ends = None;
        bad_snapshots.slots[entry_slot].borrowed_header_ends = None;
        if let Some(snapshot) = bad_snapshots.slots[entry_slot].machine.as_mut() {
            snapshot.callee_contracts_fingerprint =
                snapshot.callee_contracts_fingerprint.map(|fp| fp ^ 1);
        }
        let bad_reuse = crate::PassOneMachineReuse::build(
            bad_snapshots,
            pass_one_bad.discharged,
            Vec::new(),
            None,
            &body_changes,
            body_changes.clone(),
        );
        let invalid_entry_source = "            machine helper(value: u64) -> u64                 requires value < 100u64                 ensures result < 110u64                 { value + 10u64 }
            machine entry(value: u64) -> u64                 requires value < 100u64                 ensures result < 50u64                 { helper(value) }";
        let (rejected_examined, _) = examine_for_pass_reuse(
            crate::test_pipeline::lower_entry_with_core(invalid_entry_source),
            policy,
            crate::PassOneDischargeReuse::Reuse(&bad_reuse),
        );
        assert!(
            rejected_examined
                .discharged
                .machines
                .values()
                .any(|machine| machine.verdicts.values().any(Result::is_err)),
            "mismatched callee_contracts_fingerprint must fail closed into full discharge"
        );
    }

    #[test]
    fn pass_two_ranked_scc_and_same_const_seal_renames_verify_and_fail_closed() {
        let source = "            machine count_up(index: u64, limit: u64, total: u64, parity: bool8) -> u64                 requires index <= limit && limit < 100u64 && total <= index                 ensures result <= 100u64                 terminates by limit - index             {
                let one_a: u64 = 1u64;
                let one_b: u64 = 1u64;
                let next_index: u64 = index + one_a;
                let skip_add: bool8 = !parity;
                let next_total: u64 = match skip_add {
                    true -> total,
                    false -> total + one_b,
                };
                transition index >= limit {
                    true -> total,
                    false -> count_up(next_index, limit, next_total, false),
                }
            }
            machine entry(limit: u64) -> u64                 requires limit < 100u64                 ensures result <= 100u64             {
                count_up(0u64, limit, 0u64, false)
            }";
        let compilation = terminal_check_tables::compilation::TerminalCompilation::Prepared(
            terminal_check_tables::compilation::PreparedCompilation {
                root_purpose: terminal_check_tables::RootPurpose::Execution,
                synchronization_providers: Vec::new(),
                arrivals: Vec::new(),
                mathematics: terminal_check_tables::mathematics::MathematicalSignature::default(),
                forms: Vec::new(),
                witnesses: Vec::new(),
                selection_witnesses: Vec::new(),
                specializations: arena::IdTable::default(),
                closure: Ok(crate::test_pipeline::lower_entry_with_core(source)),
                further: Vec::new(),
            },
        );
        let policy = crate::ProofWorkPolicy::default();
        let accounting = crate::FactAccountingMode::Disabled;
        let outcome = judge_compilation_judgment(
            compilation,
            CompilationJudgmentRequest {
                policy,
                options: CompilationJudgmentOptions::production(
                    crate::AdvisoryRequest::Deferred,
                    accounting,
                ),
                retain_reuse: true,
                proof_session: None,
                verified_prelude: None,
                retained_analyses: None,
            },
        );
        let mut accepted = match outcome.judgment.verdicts.into_iter().next().unwrap() {
            Ok(RouteVerdict::Accepted(accepted)) => {
                std::sync::Arc::try_unwrap(accepted).expect("sole owner of test closure")
            }
            other => panic!("expected accepted closure, got {other:?}"),
        };
        let reuse = outcome.reuse.expect("Pass 1 reuse captured");
        reuse.restore_lowered_inputs(&mut accepted.elaboration.tables.machines);

        let selections = optimization::PsiOptimizationSelections::new([
            optimization::PsiOptimization::ControlFlowCleanup,
            optimization::PsiOptimization::SparseConditionalConstantPropagation,
            optimization::PsiOptimization::CopyPropagation,
            optimization::PsiOptimization::GlobalValueNumbering,
            optimization::PsiOptimization::DeadPureScalarElimination,
            optimization::PsiOptimization::ProofCheckElision,
            optimization::PsiOptimization::LoopInvariantScalarMotion,
            optimization::PsiOptimization::StateSpecialization,
            optimization::PsiOptimization::RepresentationSpecialization,
        ])
        .unwrap();
        let monitor = crate::reports::slow_check::ClosureMonitor::start(&accepted.elaboration);
        let changes = crate::publication::apply_closure_for_test(
            &mut accepted.elaboration,
            &selections,
            monitor.handle(),
        )
        .expect("apply_closure succeeds");
        let count_slot = accepted
            .elaboration
            .module
            .machines
            .iter()
            .position(|machine| machine.ranked_scc.is_some())
            .expect("ranked loop machine");
        assert_eq!(
            changes.rechecks[count_slot],
            Recheck::None,
            "deterministic ranked_scc flip + duplicate IntegerConstant GVN must qualify for Recheck::None"
        );
        assert!(
            changes
                .ranked_scc_remaps
                .iter()
                .any(|(slot, remaps)| *slot == count_slot && !remaps.is_empty()),
            "ranked_scc_remaps must record deterministic cycle remap for count_up"
        );
        assert!(
            changes
                .seal_const_renames
                .iter()
                .any(|(slot, renames)| *slot == count_slot && !renames.is_empty()),
            "seal_const_renames must record duplicate IntegerConstant rename for count_up"
        );
        let (rejudged, _) =
            rejudge_optimized_closure(accepted, &mut [], reuse, changes, policy, accounting, None);
        let accepted_pass2 = match rejudged.verdicts.into_iter().next().unwrap() {
            Ok(RouteVerdict::Accepted(accepted)) => accepted,
            other => panic!("Pass 2 rejudge failed: {other:?}"),
        };
        let validator = terminal_codec::EvidenceSealValidator::new(
            &accepted_pass2.elaboration().module,
            accepted_pass2.seals(),
        );
        assert!(
            validator.validate_all().is_ok(),
            "kernel-verified renamed seals must pass EvidenceSealValidator: {:?}",
            validator.validate_all()
        );

        // Negative fail-closed twin: a bogus `ranked_scc_remaps` target must fail
        // closed (return false) instead of accepting a mismatched ranking witness.
        let mut owned_pass2 =
            std::sync::Arc::try_unwrap(accepted_pass2).expect("sole owner of pass 2 closure");
        let bogus_cycle_id = semantic_vocabulary::CycleComponentId::new(999_999).unwrap();
        let original_cycle = match owned_pass2.elaboration.module.machines[count_slot]
            .ranked_scc
            .as_ref()
            .expect("ranked_scc")
        {
            terminal_psi::TerminalRankedScc::Natural(cycles) => {
                terminal_semantics::control_graph::control_cycle_identity(
                    &owned_pass2.elaboration.module.machines[count_slot],
                    &cycles[0],
                )
            }
            terminal_psi::TerminalRankedScc::SynchronizationRetry(_) => {
                panic!("expected Natural ranked_scc")
            }
        };
        assert!(
            !remap_pass_one_ranked_scc_verdicts(
                accounting,
                count_slot,
                &[(original_cycle, bogus_cycle_id)],
                &owned_pass2.elaboration.module.machines[count_slot],
                &mut owned_pass2.discharge,
            ),
            "unknown target CycleComponentId must fail closed"
        );
    }
}
