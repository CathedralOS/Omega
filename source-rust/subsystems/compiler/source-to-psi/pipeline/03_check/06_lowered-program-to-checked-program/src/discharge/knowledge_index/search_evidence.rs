// Counterexample formatting, proof search budget dispatch, and observation axiom helpers.

use super::*;

pub(crate) fn record_counterexample(
    counterexamples: &mut Vec<(ObligationId, prove::OrderCounterexample)>,
    obligation: ObligationId,
    counterexample: prove::OrderCounterexample,
) {
    if let Some((_, existing)) = counterexamples
        .iter_mut()
        .find(|(existing_id, _)| *existing_id == obligation)
    {
        *existing = counterexample;
    } else {
        counterexamples.push((obligation, counterexample));
    }
}

fn format_raw_counterexample(counterexample: &prove::OrderCounterexample) -> String {
    counterexample
        .assignments
        .iter()
        .map(|(subject, value)| match subject {
            prove::CounterexampleSubject::Value(id) => format!("v{} = {value}", id.get()),
            prove::CounterexampleSubject::Read(term) => format!("{term:?} = {value}"),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Declaration formation and executable obligations search the same proof
/// rules. Their callers provide the exact typed inputs and independent facts;
/// the resulting proof evidence still needs the kernel's acceptance.
pub(crate) fn search_proof_evidence<'v>(
    context: &PropositionContext,
    values: impl Into<known::ProofValues<'v>>,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: PropositionSlice<'_>,
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
    diagnose: bool,
) -> Checked<ProofEvidenceEnvelope> {
    search_proof_evidence_with_witnesses(
        context,
        values,
        id,
        obligation,
        goal,
        assumptions,
        axioms,
        unreached,
        &[],
        activity,
        counterexamples,
        diagnose,
    )
}

struct ProofSearchTarget<'a> {
    id: MachineId,
    obligation: ObligationId,
    goal: &'a Proposition,
    assumptions: PropositionSlice<'a>,
    axioms: PropositionSlice<'a>,
    unreached: &'a [ValueId],
    call_witnesses: &'a [prove::CallResultWitness],
}

pub(crate) struct SearchFailureStatus {
    pub(crate) refusal: Refusal,
    pub(crate) budget_exhausted: bool,
    pub(crate) found_scalar_counterexample: bool,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn search_proof_evidence_compact_fast_path_status<'v>(
    context: &PropositionContext,
    values: impl Into<known::ProofValues<'v>>,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: PropositionSlice<'_>,
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
) -> Result<ProofEvidenceEnvelope, SearchFailureStatus> {
    search_proof_evidence_inner(
        context,
        values.into(),
        ProofSearchTarget {
            id,
            obligation,
            goal,
            assumptions,
            axioms,
            unreached,
            call_witnesses: &[],
        },
        activity,
        None,
        false,
        SearchBudget::CompactFastPath,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn search_proof_evidence_speculative_status<'v>(
    context: &PropositionContext,
    values: impl Into<known::ProofValues<'v>>,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: PropositionSlice<'_>,
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
) -> Result<ProofEvidenceEnvelope, SearchFailureStatus> {
    search_proof_evidence_inner(
        context,
        values.into(),
        ProofSearchTarget {
            id,
            obligation,
            goal,
            assumptions,
            axioms,
            unreached,
            call_witnesses: &[],
        },
        activity,
        None,
        false,
        SearchBudget::Speculative,
    )
}

pub(crate) fn search_proof_evidence_full_budget<'v>(
    context: &PropositionContext,
    values: impl Into<known::ProofValues<'v>>,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: PropositionSlice<'_>,
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
) -> Checked<ProofEvidenceEnvelope> {
    search_proof_evidence_full_budget_status(
        context,
        values,
        id,
        obligation,
        goal,
        assumptions,
        axioms,
        unreached,
        activity,
    )
    .map_err(|status| status.refusal)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn search_proof_evidence_full_budget_status<'v>(
    context: &PropositionContext,
    values: impl Into<known::ProofValues<'v>>,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: PropositionSlice<'_>,
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
) -> Result<ProofEvidenceEnvelope, SearchFailureStatus> {
    search_proof_evidence_inner(
        context,
        values.into(),
        ProofSearchTarget {
            id,
            obligation,
            goal,
            assumptions,
            axioms,
            unreached,
            call_witnesses: &[],
        },
        activity,
        None,
        false,
        SearchBudget::Full,
    )
}

pub(crate) fn search_proof_evidence_with_witnesses<'v>(
    context: &PropositionContext,
    values: impl Into<known::ProofValues<'v>>,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: PropositionSlice<'_>,
    unreached: &[ValueId],
    call_witnesses: &[prove::CallResultWitness],
    activity: &mut ProofSearchActivity,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
    diagnose: bool,
) -> Checked<ProofEvidenceEnvelope> {
    search_proof_evidence_inner(
        context,
        values.into(),
        ProofSearchTarget {
            id,
            obligation,
            goal,
            assumptions,
            axioms,
            unreached,
            call_witnesses,
        },
        activity,
        counterexamples,
        diagnose,
        if diagnose {
            SearchBudget::Full
        } else {
            SearchBudget::Speculative
        },
    )
    .map_err(|status| status.refusal)
}

fn search_proof_evidence_inner(
    context: &PropositionContext,
    values: known::ProofValues<'_>,
    target: ProofSearchTarget<'_>,
    activity: &mut ProofSearchActivity,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
    diagnose: bool,
    budget: SearchBudget,
) -> Result<ProofEvidenceEnvelope, SearchFailureStatus> {
    let ProofSearchTarget {
        id,
        obligation,
        goal,
        assumptions,
        axioms,
        unreached,
        call_witnesses,
    } = target;
    #[cfg(feature = "publication-profile")]
    crate::reports::profile::search_inputs((
        id.get(),
        obligation.get(),
        goal,
        assumptions.to_cow(),
        &axioms.to_cow(),
        unreached,
        diagnose,
    ));
    #[cfg(feature = "publication-profile")]
    let _sample = crate::reports::profile::SEARCH.start(assumptions.len() + axioms.len());
    let proof = if let Some(direct) = try_direct_proof(context, goal, assumptions, axioms, 0)
        .or_else(|| {
            (activity.mode() == crate::AutomaticDischargeMode::Default).then(|| {
                activity
                    .scratch
                    .worker()
                    .flat
                    .prove(context, values, goal, assumptions, axioms)
            })?
        }) {
        direct
    } else {
        let mut prover = prove::Prover::from_slice(context, assumptions, axioms, values, activity);
        match budget {
            SearchBudget::Full => {}
            SearchBudget::Speculative => prover = prover.with_speculative_join_budget(),
            SearchBudget::CompactFastPath => prover = prover.with_compact_arrival_budget(goal),
        }
        let searched = prover.prove_with_diagnosis(goal, diagnose);
        let result = searched.map_err(|reason| {
            if !diagnose {
                return unproved(
                    id,
                    obligation,
                    UnprovedCause::NoDerivation,
                    reason.to_owned(),
                );
            }
            // Classified by the goal's form, not by which search path failed
            // last, so the outcome does not depend on search order: the form as
            // written, and the form of the operations that define the values it
            // names (`prove::reach`).
            if prover.steps_exhausted() {
                return unproved(
                    id,
                    obligation,
                    UnprovedCause::GoalStepsExhausted {
                        limit: prover.step_limit(),
                    },
                    reason.to_owned(),
                );
            }
            if prover.establishes_opposite_boolean(goal) {
                return unproved(
                    id,
                    obligation,
                    UnprovedCause::NoDerivation,
                    "the established Boolean value is the opposite of the required value"
                        .to_owned(),
                );
            }
            if prover.proves_modular_offset(goal) {
                return unproved(
                    id,
                    obligation,
                    UnprovedCause::NoDerivation,
                    "the two sides differ by a proved nonzero offset at the declared integer width"
                        .to_owned(),
                );
            }
            if let Some(conflict) = prover.known_bit_conflict(goal) {
                return unproved(
                    id,
                    obligation,
                    UnprovedCause::NoDerivation,
                    conflict.to_string(),
                );
            }
            if diagnose {
                if let Some(counterexample) = prover.order_counterexample(goal) {
                    let detail = match counterexamples {
                        Some(out) => {
                            record_counterexample(out, obligation, counterexample);
                            "does not follow from the premises in scope".to_owned()
                        }
                        None => format!(
                            "does not follow from the premises in scope (counterexample: {})",
                            format_raw_counterexample(&counterexample)
                        ),
                    };
                    return unproved(id, obligation, UnprovedCause::OrderCounterexample, detail);
                }
                if prover.floor_only() {
                    let mut probe_activity = ProofSearchActivity::default();
                    let mut probe_prover = prove::Prover::from_slice(
                        context,
                        assumptions,
                        axioms,
                        values,
                        &mut probe_activity,
                    );
                    if let Ok(default_proof) = probe_prover.prove(goal)
                        && proof_admission::accept_proof_evidence(
                            context,
                            goal,
                            &assumptions.to_cow(),
                            &axioms.to_cow(),
                            &default_proof,
                        )
                        .is_ok()
                    {
                        return unproved(
                            id,
                            obligation,
                            UnprovedCause::NoDerivation,
                            "requires automation beyond the required automatic discharge floor; \
                             cite a lemma, branch, or strengthen premises"
                                .to_owned(),
                        );
                    }
                }
            }
            let cause = if prover.has_rules_for(goal) && !prover.beyond_rules(goal, unreached) {
                UnprovedCause::NoDerivation
            } else if prover.has_input_counterexample_with_calls(goal, unreached, call_witnesses) {
                return unproved(
                    id,
                    obligation,
                    UnprovedCause::NoDerivation,
                    "an input allowed by the stated premises violates this obligation".to_owned(),
                );
            } else {
                UnprovedCause::NoRuleForGoalForm
            };
            unproved(id, obligation, cause, reason.to_owned())
        });
        let budget_exhausted = prover.budget_exhausted();
        let found_scalar_counterexample = prover.found_scalar_counterexample();
        prover.recycle_scratch();
        match result {
            Ok(proof) => proof,
            Err(refusal) => {
                return Err(SearchFailureStatus {
                    refusal,
                    budget_exhausted,
                    found_scalar_counterexample,
                });
            }
        }
    };
    let identity = EvidenceIdentity::new(obligation.get()).ok_or_else(|| SearchFailureStatus {
        refusal: refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Obligation(obligation),
            "obligation identity is not an evidence identity",
        ),
        budget_exhausted: false,
        found_scalar_counterexample: false,
    })?;
    Ok(ProofEvidenceEnvelope {
        identity,
        proof_system_marker: ProofSystemMarker::CURRENT,
        proof,
    })
}

pub(crate) fn unproved(
    id: MachineId,
    obligation: ObligationId,
    cause: UnprovedCause,
    detail: String,
) -> Refusal {
    Refusal {
        reason: RefusalReason::Unproved(cause),
        site: terminal_check_tables::RefusalSite::Machine(id, Construct::Obligation(obligation)),
        source_span: None,
        detail: detail.into_boxed_str(),
        obligation: None,
    }
}

/// Kernel axioms for an already formed obligation. Its observations retain
/// their own bounds regardless of what the enclosing comparison asks for.
/// Observation facts follow the graph facts in first occurrence order so
/// explicit proof replay can reconstruct the same positions.
/// Dynamic observation bounds appended after graph axioms for a formed goal,
/// avoiding any clone of the base graph axioms (empty in the common case).
pub(crate) fn extra_observation_axioms(goal: &Proposition) -> Vec<Proposition> {
    let mut extra = Vec::new();
    goal.visit_scalar_terms(|subject| {
        if let ScalarTerm::StructuralRead { path, .. } = subject
            && let Some(bound) = terminal_semantics::structural_observation_bound(path, subject)
            && !extra.contains(&bound)
        {
            extra.push(bound);
        }
    });
    extra
}

pub(crate) fn formed_observation_axioms<'a>(
    goal: &Proposition,
    graph_axioms: impl Into<std::borrow::Cow<'a, [Proposition]>>,
) -> std::borrow::Cow<'a, [Proposition]> {
    let mut axioms = graph_axioms.into();
    let graph_count = axioms.len();
    goal.visit_scalar_terms(|subject| {
        if let ScalarTerm::StructuralRead { path, .. } = subject
            && let Some(bound) = terminal_semantics::structural_observation_bound(path, subject)
            && !axioms[graph_count..].contains(&bound)
        {
            axioms.to_mut().push(bound);
        }
    });
    axioms
}
