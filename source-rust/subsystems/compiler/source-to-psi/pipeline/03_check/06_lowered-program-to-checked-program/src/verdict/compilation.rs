// Orchestrates whole-compilation verdicts across callable arrivals, mathematical laws, generic forms, conformance witnesses, root closures, and Pass 2 post-optimization rechecking.

use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Refusal, RefusalReason};

use super::diagnostics::reject_formations;
use super::examination::{JudgmentSubject, conclude, examine_with_retention_and_reuse};
use super::witnesses::{
    CheckedForm, CheckedPart, GenericForm, WitnessExamination, carried, carried_from_parts,
    examine_generic_forms, examine_witnesses, witnesses, witnesses_from_parts,
};
use super::{AppliedContracts, RouteVerdict, judge, judge_owing_with_activity};

/// A compilation refused before a verdict. Binding failures carry their own
/// source identity because no Terminal machine exists at that point.
#[derive(Debug)]
pub enum CompilationRefusal {
    Elaboration(Refusal),
    #[cfg_attr(not(any(test, feature = "test-support")), allow(dead_code))]
    Binding(crate::CallableFormationDefect),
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
    pub(crate) signature: Option<Box<crate::laws::SignatureJudgment>>,
    pub(crate) post_forms_exhausted_steps: usize, // Seeded into Pass 2 activity so optimization rechecking inherits the post-form budget floor.
    pub(crate) snapshots: Option<crate::PassOneSnapshots>, // Per-machine Pass 1 snapshots verified before reusing unchanged machines in Pass 2.
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CompilationJudgmentOptions {
    pub(crate) retain_all: bool,
    pub(crate) eager_branch_warnings: bool,
    pub(crate) fact_accounting: crate::FactAccountingMode,
}

impl CompilationJudgmentOptions {
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) const RETAIN_ALL: Self = Self {
        retain_all: true,
        eager_branch_warnings: false,
        fact_accounting: crate::FactAccountingMode::Disabled,
    };

    pub(crate) const PRODUCTION_LAZY_ADVISORIES: Self = Self {
        retain_all: false,
        eager_branch_warnings: false,
        fact_accounting: crate::FactAccountingMode::Disabled,
    };

    pub(crate) const PRODUCTION_EAGER_ADVISORIES: Self = Self {
        retain_all: false,
        eager_branch_warnings: true,
        fact_accounting: crate::FactAccountingMode::Disabled,
    };

    pub(crate) const PRODUCTION_FACT_ACCOUNTING: Self = Self {
        retain_all: false,
        eager_branch_warnings: false,
        fact_accounting: crate::FactAccountingMode::AccountPublicationBoundary,
    };
}

/// Judges the complete prepared Terminal compilation without consulting typed
/// source or invoking a preceding stage. Forms are discharged before reuse by
/// their concrete instances; every demanded conformance still gets a verdict.
#[cfg(any(test, feature = "test-support"))]
pub fn judge_compilation(
    input: terminal_check_tables::compilation::TerminalCompilation,
) -> Vec<Result<RouteVerdict, CompilationRefusal>> {
    let policy = crate::ProofWorkPolicy::default();
    let mut pending_prior = None;
    judge_compilation_with_activity_and_policy(
        input,
        &mut crate::ProofSearchActivity::with_mode(policy.automatic_discharge),
        policy,
        CompilationJudgmentOptions::RETAIN_ALL,
        false,
        None,
        None,
        false,
        &mut pending_prior,
        None,
    )
    .0
    .verdicts
}

/// Judges the complete prepared Terminal compilation under the admitted
/// root Build proof-work policy.
#[cfg(any(test, feature = "test-support"))]
pub fn judge_compilation_with_policy(
    input: terminal_check_tables::compilation::TerminalCompilation,
    policy: crate::ProofWorkPolicy,
) -> Vec<Result<RouteVerdict, CompilationRefusal>> {
    let mut pending_prior = None;
    judge_compilation_with_activity_and_policy(
        input,
        &mut crate::ProofSearchActivity::with_mode(policy.automatic_discharge),
        policy,
        CompilationJudgmentOptions::RETAIN_ALL,
        false,
        None,
        None,
        false,
        &mut pending_prior,
        None,
    )
    .0
    .verdicts
}

/// Judges the complete prepared Terminal compilation and retains the witness
/// range within `verdicts` so publication can distinguish witness-only failures
/// from root, form, arrival, or law failures. When `retain_reuse` is true, also
/// returns the Pass 1 metadata needed to re-check an optimized root closure
/// without cloning or re-checking forms, witnesses, arrivals, or laws.
#[allow(clippy::too_many_arguments)]
pub(crate) fn judge_compilation_judgment_with_options_and_reuse(
    input: terminal_check_tables::compilation::TerminalCompilation,
    policy: crate::ProofWorkPolicy,
    options: CompilationJudgmentOptions,
    retain_reuse: bool,
    verified_prelude: Option<crate::publication::prelude_reuse::VerifiedPreludeContext<'_>>,
    prior_proof: Option<&crate::publication::prior_proof_reuse::PriorVerifiedProofSet>,
    capture_prior_proof: bool,
    pending_prior_proof: &mut Option<crate::publication::prior_proof_reuse::PendingPriorProof>,
    prior_stats: Option<&mut crate::publication::prior_proof_reuse::PriorProofReuseStats>,
) -> (CompilationJudgment, Option<PassOneReuse>) {
    judge_compilation_with_activity_and_policy(
        input,
        &mut crate::ProofSearchActivity::with_mode(policy.automatic_discharge),
        policy,
        options,
        retain_reuse,
        verified_prelude,
        prior_proof,
        capture_prior_proof,
        pending_prior_proof,
        prior_stats,
    )
}

/// Re-judges only the optimized root closure in Pass 2 against the already-checked
/// generic forms, conformance witnesses, and laws retained from Pass 1.
#[allow(clippy::too_many_arguments)]
pub(crate) fn rejudge_optimized_closure(
    optimized: Elaboration,
    additional: &mut [Box<super::AcceptedClosure>],
    reuse: &PassOneReuse,
    machine_reuse: Option<&crate::PassOneMachineReuse>,
    pass2_prior: Option<&crate::publication::prior_proof_reuse::PriorVerifiedProofSet>,
    capture_pass2_prior: bool,
    pass2_pending_prior: &mut Option<crate::publication::prior_proof_reuse::PendingPriorProof>,
    pass2_prior_stats: Option<&mut crate::publication::prior_proof_reuse::PriorProofReuseStats>,
    policy: crate::ProofWorkPolicy,
    fact_accounting: crate::FactAccountingMode,
) -> CompilationJudgment {
    let form_count = reuse.form_templates.len();
    if additional.len() < form_count {
        return CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Elaboration(
            crate::refusal(
                RefusalReason::ForeignIdentity,
                semantic_vocabulary::MachineId::new(1).expect("1 is nonzero"),
                terminal_check_tables::Construct::Machine,
                "accepted compilation lost its generic forms before optimization recheck",
            ),
        ))]);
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
                    return CompilationJudgment::non_witness(vec![Err(
                        CompilationRefusal::Elaboration(crate::refusal(
                            RefusalReason::ForeignIdentity,
                            semantic_vocabulary::MachineId::new(1).expect("1 is nonzero"),
                            terminal_check_tables::Construct::Machine,
                            reason,
                        )),
                    )]);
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
            retain_branch_warnings: false,
            eager_branch_warnings: false,
            fact_accounting,
        };
        let pass2_prior_ctx = (pass2_prior.is_some() || capture_pass2_prior).then_some(
            super::examination::PriorProofExamination {
                prior: pass2_prior,
                capture: capture_pass2_prior,
                root_purpose: reuse.root_purpose,
                synchronization_providers: &reuse.synchronization_providers,
                pending: pass2_pending_prior,
                stats: pass2_prior_stats,
            },
        );
        examine_with_retention_and_reuse(
            Ok(optimized),
            &carried_list,
            &reuse.laws,
            None,
            retention,
            match machine_reuse {
                Some(cached) => crate::PassOneDischargeReuse::Reuse(cached),
                None => crate::PassOneDischargeReuse::None,
            },
            None,
            pass2_prior_ctx,
            policy,
            &mut None,
            &mut activity,
            &mut further,
        )
    };
    let closure_verdict = match examined {
        Ok(examined) => conclude(
            examined,
            AppliedContracts::Undecided,
            JudgmentSubject::SelectedClosure(reuse.root_purpose, &reuse.synchronization_providers),
            &mut further,
        ),
        Err(decided) => decided,
    };

    for (index, opaque_storage) in hidden_opaque_storage {
        if let Err(reason) = opaque_storage.restore(&mut additional[index].elaboration.module) {
            return CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Elaboration(
                crate::refusal(
                    RefusalReason::ForeignIdentity,
                    semantic_vocabulary::MachineId::new(1).expect("1 is nonzero"),
                    terminal_check_tables::Construct::Machine,
                    reason,
                ),
            ))]);
        }
    }

    if let Ok(RouteVerdict::Accepted(ref root)) = closure_verdict {
        if !root.elaboration().root_witness_callees.is_empty() {
            return CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Elaboration(
                Refusal::at(
                    RefusalReason::ForeignIdentity,
                    terminal_check_tables::RefusalSite::Program,
                    "the root cannot import its own witness helpers",
                ),
            ))]);
        }
        for witness in additional.iter() {
            if let Err(refused) = check_root_callees(root.elaboration(), witness.elaboration()) {
                return CompilationJudgment::non_witness(vec![Err(
                    CompilationRefusal::Elaboration(refused),
                )]);
            }
        }
    }

    let mut verdicts = Vec::with_capacity(1 + further.len());
    verdicts.push(closure_verdict.map_err(CompilationRefusal::Elaboration));
    verdicts.extend(
        further
            .into_iter()
            .map(|refused| Ok(RouteVerdict::FallBack(refused))),
    );
    CompilationJudgment::non_witness(verdicts)
}

#[allow(clippy::too_many_arguments)]
fn judge_compilation_with_activity_and_policy(
    input: terminal_check_tables::compilation::TerminalCompilation,
    activity: &mut crate::ProofSearchActivity,
    policy: crate::ProofWorkPolicy,
    options: CompilationJudgmentOptions,
    retain_reuse: bool,
    verified_prelude: Option<crate::publication::prelude_reuse::VerifiedPreludeContext<'_>>,
    prior_proof: Option<&crate::publication::prior_proof_reuse::PriorVerifiedProofSet>,
    capture_prior_proof: bool,
    pending_prior_proof: &mut Option<crate::publication::prior_proof_reuse::PendingPriorProof>,
    prior_stats: Option<&mut crate::publication::prior_proof_reuse::PriorProofReuseStats>,
) -> (CompilationJudgment, Option<PassOneReuse>) {
    use terminal_check_tables::compilation::TerminalCompilation;
    activity.set_mode(policy.automatic_discharge);
    activity.set_index_expansion_terms(policy.index_expansion_terms);
    let prepared = match input {
        TerminalCompilation::FormationFailures(formations) => {
            return (
                CompilationJudgment::non_witness(vec![Ok(reject_formations(formations))]),
                None,
            );
        }
        TerminalCompilation::FormationDefect(defect) => {
            return (
                CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Binding(defect))]),
                None,
            );
        }
        TerminalCompilation::Prepared(prepared) => prepared,
    };
    if let Some(verdict) = check_compilation_arrivals(prepared.arrivals, activity) {
        return (CompilationJudgment::non_witness(vec![verdict]), None);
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
            let retention = if options.retain_all {
                crate::discharge::DischargeRetention::RetainAll
            } else {
                crate::discharge::DischargeRetention::ReleaseProofEvidence {
                    seal_operations: closure.generic_binders.is_empty(),
                    retain_branch_warnings: true,
                    eager_branch_warnings: options.eager_branch_warnings,
                    fact_accounting: options.fact_accounting,
                }
            };
            let reuse_mode = if retain_reuse {
                crate::PassOneDischargeReuse::Capture(&mut root_snapshots)
            } else {
                crate::PassOneDischargeReuse::None
            };
            let mut pending_prelude = None;
            let prior_ctx = (prior_proof.is_some() || capture_prior_proof).then_some(
                super::examination::PriorProofExamination {
                    prior: prior_proof,
                    capture: capture_prior_proof,
                    root_purpose: prepared.root_purpose,
                    synchronization_providers: &prepared.synchronization_providers,
                    pending: pending_prior_proof,
                    stats: prior_stats,
                },
            );
            match examine_with_retention_and_reuse(
                Ok(closure),
                &carried,
                laws,
                None,
                retention,
                reuse_mode,
                verified_prelude,
                prior_ctx,
                policy,
                &mut pending_prelude,
                activity,
                &mut further,
            ) {
                Ok(examined) => {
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
        for verdict in others {
            if let Ok(RouteVerdict::Accepted(witness)) = verdict
                && let Err(refused) = check_root_callees(root.elaboration(), witness.elaboration())
            {
                return (
                    CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Elaboration(
                        refused,
                    ))]),
                    None,
                );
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
            .map(|refused| Ok(RouteVerdict::FallBack(refused))),
    );
    let mut reuse_laws = Vec::new();
    if let Some(signature) = signature {
        if retain_reuse {
            reuse_laws = signature.theorems;
        }
        verdicts.push(Ok(match signature.verdict {
            Ok(judged) => RouteVerdict::Laws(Box::new(judged)),
            Err(unproved) => RouteVerdict::UnprovedLaws(unproved),
        }));
    }
    let reuse = retain_reuse.then_some(PassOneReuse {
        root_purpose: prepared.root_purpose,
        synchronization_providers: prepared.synchronization_providers,
        specializations: prepared.specializations,
        selection_witnesses: prepared.selection_witnesses,
        form_templates,
        laws: reuse_laws,
        signature: None,
        post_forms_exhausted_steps,
        snapshots: root_snapshots,
    });
    (
        CompilationJudgment {
            verdicts,
            witness_start,
            witness_count,
        },
        reuse,
    )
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
                    formations: Vec::new(),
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
        options.eager_branch_warnings,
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
