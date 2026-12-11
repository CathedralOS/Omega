//! Whole-compilation verdict orchestration across laws, forms, witnesses, and roots.

use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Refusal, RefusalReason};

use super::diagnostics::reject_formations;
use super::examination::{JudgmentSubject, conclude, examine_with_retention};
use super::witnesses::{
    GenericForm, WitnessExamination, carried, examine_generic_forms, examine_witnesses, witnesses,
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
    pub(crate) witness_start: usize,
    pub(crate) witness_count: usize,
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

/// Judges the complete prepared Terminal compilation without consulting typed
/// source or invoking a preceding stage. Forms are discharged before reuse by
/// their concrete instances; every demanded conformance still gets a verdict.
#[cfg(any(test, feature = "test-support"))]
pub fn judge_compilation(
    input: terminal_check_tables::compilation::TerminalCompilation,
) -> Vec<Result<RouteVerdict, CompilationRefusal>> {
    let policy = crate::ProofWorkPolicy::default();
    judge_compilation_with_activity_and_policy(
        input,
        &mut crate::ProofSearchActivity::with_mode(policy.automatic_discharge),
        policy,
        true,
    )
    .verdicts
}

/// Judges the complete prepared Terminal compilation under the admitted
/// root Build proof-work policy.
#[cfg(any(test, feature = "test-support"))]
pub fn judge_compilation_with_policy(
    input: terminal_check_tables::compilation::TerminalCompilation,
    policy: crate::ProofWorkPolicy,
) -> Vec<Result<RouteVerdict, CompilationRefusal>> {
    judge_compilation_judgment_with_policy(input, policy).verdicts
}

/// Judges the complete prepared Terminal compilation and retains the witness
/// range within `verdicts` so publication can distinguish witness-only failures
/// from root, form, arrival, or law failures.
pub(crate) fn judge_compilation_judgment_with_policy(
    input: terminal_check_tables::compilation::TerminalCompilation,
    policy: crate::ProofWorkPolicy,
) -> CompilationJudgment {
    judge_compilation_with_activity_and_policy(
        input,
        &mut crate::ProofSearchActivity::with_mode(policy.automatic_discharge),
        policy,
        false,
    )
}

#[cfg(test)]
pub(crate) fn judge_compilation_with_activity(
    input: terminal_check_tables::compilation::TerminalCompilation,
    activity: &mut crate::ProofSearchActivity,
) -> Vec<Result<RouteVerdict, CompilationRefusal>> {
    judge_compilation_with_activity_and_policy(
        input,
        activity,
        crate::ProofWorkPolicy::default(),
        true,
    )
    .verdicts
}

fn judge_compilation_with_activity_and_policy(
    input: terminal_check_tables::compilation::TerminalCompilation,
    activity: &mut crate::ProofSearchActivity,
    policy: crate::ProofWorkPolicy,
    retain_all: bool,
) -> CompilationJudgment {
    use terminal_check_tables::compilation::TerminalCompilation;
    activity.set_mode(policy.automatic_discharge);
    activity.set_index_expansion_terms(policy.index_expansion_terms);
    let prepared = match input {
        TerminalCompilation::FormationFailures(formations) => {
            return CompilationJudgment::non_witness(vec![Ok(reject_formations(formations))]);
        }
        TerminalCompilation::FormationDefect(defect) => {
            return CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Binding(
                defect,
            ))]);
        }
        TerminalCompilation::Prepared(prepared) => prepared,
    };
    if let Some(verdict) = check_compilation_arrivals(prepared.arrivals, activity) {
        return CompilationJudgment::non_witness(vec![verdict]);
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
        laws,
        &identities,
        activity,
        &mut further,
    );

    // The application can reuse the checked forms and witnesses above.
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
            let retention = if retain_all {
                crate::discharge::DischargeRetention::RetainAll
            } else {
                crate::discharge::DischargeRetention::ReleaseProofEvidence {
                    seal_operations: closure.generic_binders.is_empty(),
                }
            };
            match examine_with_retention(
                Ok(closure),
                &carried,
                laws,
                None,
                retention,
                activity,
                &mut further,
            ) {
                Ok(examined) => conclude(
                    examined,
                    AppliedContracts::Undecided,
                    JudgmentSubject::SelectedClosure(
                        prepared.root_purpose,
                        &prepared.synchronization_providers,
                    ),
                    &mut further,
                ),
                Err(decided) => decided,
            }
        }
        Err(refused) => {
            judge_owing_with_activity(Err(refused), AppliedContracts::Undecided, activity)
        }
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
            return CompilationJudgment::non_witness(vec![Err(CompilationRefusal::Elaboration(
                Refusal::at(
                    RefusalReason::ForeignIdentity,
                    terminal_check_tables::RefusalSite::Program,
                    "the root cannot import its own witness helpers",
                ),
            ))]);
        }
        for verdict in others {
            if let Ok(RouteVerdict::Accepted(witness)) = verdict
                && let Err(refused) = check_root_callees(root.elaboration(), witness.elaboration())
            {
                return CompilationJudgment::non_witness(vec![Err(
                    CompilationRefusal::Elaboration(refused),
                )]);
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
    if let Some(signature) = signature {
        verdicts.push(Ok(match signature.verdict {
            Ok(judged) => RouteVerdict::Laws(Box::new(judged)),
            Err(unproved) => RouteVerdict::UnprovedLaws(unproved),
        }));
    }
    CompilationJudgment {
        verdicts,
        witness_start,
        witness_count,
    }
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
                    && witness.requirements.contains(&requirement)
                    && !concrete.blocks.is_empty()
                    && !root.requirements.contains(&body)
                    && witness
                        .machines
                        .get(requirement)
                        .zip(root.machines.get(body))
                        .is_some_and(|(a, b)| a == b && a.is_valid())
                    && link
                        .declaration
                        .as_ref()
                        .zip(concrete.declaration.as_ref())
                        .is_some_and(|(a, b)| {
                            a.same_identity_as(
                                &witness.module.identities,
                                b,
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
    laws: &[crate::laws::LawJudgment],
    identities: &[terminal_check_tables::mathematics::IdentityTable],
    activity: &mut crate::ProofSearchActivity,
    further: &mut Vec<Refusal>,
) -> (Vec<GenericForm>, Vec<WitnessExamination>) {
    let forms = examine_generic_forms(forms, laws, identities, activity, further);
    let examined = examine_witnesses(witnesses, &forms, laws, activity);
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
    let (form_verdicts, witness_verdicts) =
        if worker_budget::current_workers() == 1 || forms.len() + examined_witnesses.len() < 2 {
            (
                forms.into_iter().map(conclude_form).collect::<Vec<_>>(),
                examined_witnesses
                    .into_iter()
                    .map(conclude_witness)
                    .collect::<Vec<_>>(),
            )
        } else {
            use worker_budget::prelude::*;
            worker_budget::join(
                || {
                    forms
                        .into_par_iter()
                        .with_max_len(1)
                        .map(conclude_form)
                        .collect::<Vec<_>>()
                },
                || {
                    examined_witnesses
                        .into_par_iter()
                        .with_max_len(1)
                        .map(conclude_witness)
                        .collect::<Vec<_>>()
                },
            )
        };
    for (verdict, local_further) in form_verdicts.into_iter().chain(witness_verdicts) {
        further.extend(local_further);
        verdicts.push(verdict);
    }
}
