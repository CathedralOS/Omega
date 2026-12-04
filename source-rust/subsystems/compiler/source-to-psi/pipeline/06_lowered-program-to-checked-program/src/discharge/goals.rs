//! Obligation goal formation, proof/identity/case dispatch and verified arrival reuse.

use super::knowledge_index::{KnowledgeIndex, NarrowedKnowledge, connected, search_certificate};
use super::substitution::{CollectionContractBindings, at_call_actuals, substitute_goal};
use super::verification::{Hypotheses, hypotheses, verify, verify_compacted};
use super::{Evidence, refusal};
use crate::ProofSearchActivity;
use crate::calls::call_contracts;
use crate::control_flow::{graph::Graph, joins, rankings};
use crate::effects::crashes;
use crate::proofs::{prove, theorems};
use crate::storage::places;
use arena::IdTable;
use proof_admission::{AcceptedFact, CertificateEnvelope};
use semantic_vocabulary::{
    ClauseIdentity, MachineId, ObligationId, Proposition, PropositionContext, ScalarTerm,
    ScalarType, ValueId,
};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::{
    Checked, Construct, MachineTables, ProgramPoint, Refusal, RefusalReason, UnprovedCause,
};
use terminal_psi::{TerminalMachine, TerminalModule};

/// The goal of one obligation, over this machine's values.
#[allow(clippy::too_many_arguments)]
pub(crate) fn goal<'a>(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    (storage, references): (
        &places::Storage<'a>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    ),
    id: MachineId,
    obligation: ObligationId,
    kind: &ObligationKind,
    tables: &MachineTables,
    types: &IdTable<ValueId, ScalarType>,
    ranking_bindings: &rankings::Bindings,
) -> Checked<Proposition> {
    let goal = stated_goal(
        module,
        lowered,
        (storage, references),
        id,
        obligation,
        kind,
        tables,
        types,
        ranking_bindings,
    )?;
    concrete(tables, id, Construct::Obligation(obligation), &goal)?;
    Ok(goal)
}

pub(crate) fn unproved_conservation(
    machine: MachineId,
    obligation: ObligationId,
    detail: &str,
) -> Refusal {
    refusal(
        RefusalReason::Unproved(terminal_check_tables::UnprovedCause::NoDerivation),
        machine,
        Construct::Obligation(obligation),
        detail,
    )
}

/// Refuses a proposition that names a value of a type parameter.
///
/// A generic check form declares such a value with a stand-in type
/// (`RigidType::DECLARED_AS`), because the lowered form has no other way to
/// declare one. Nothing may be proved about it from that declaration, and no
/// proof rule is yet marked as holding at every type, so a goal or a
/// hypothesis over such a value is refused as outside the route: every goal
/// passes here from `goal`, and every hypothesis from `hypotheses`.
pub(super) fn concrete(
    tables: &MachineTables,
    id: MachineId,
    concerns: Construct,
    proposition: &Proposition,
) -> Checked<()> {
    let rigid = proposition.any_value_id(|value| {
        tables
            .values
            .get(value)
            .is_some_and(|row| row.rigid.is_some())
    });
    if rigid {
        return Err(refusal(
            RefusalReason::Unsupported,
            id,
            concerns,
            "a proposition names a value of a type parameter",
        ));
    }
    Ok(())
}

/// Whether proving `clause` directly entails `target` by structural identity
/// or conjunction elimination (including trivial `Truth`), matching
/// `discharge::project_proof`.
pub(crate) fn contract_covers_goal(clause: &Proposition, target: &Proposition) -> bool {
    if clause == target || *target == Proposition::Truth {
        return true;
    }
    if let Proposition::Conjunction(parts) = clause
        && parts.iter().any(|part| contract_covers_goal(part, target))
    {
        return true;
    }
    if let Proposition::Conjunction(needed) = target {
        return needed.iter().all(|part| contract_covers_goal(clause, part));
    }
    false
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn stated_goal<'a>(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    (storage, references): (
        &places::Storage<'a>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    ),
    id: MachineId,
    obligation: ObligationId,
    kind: &ObligationKind,
    tables: &MachineTables,
    types: &IdTable<ValueId, ScalarType>,
    ranking_bindings: &rankings::Bindings,
) -> Checked<Proposition> {
    let concerns = Construct::Obligation(obligation);
    match *kind {
        ObligationKind::IntegerWidthPositive { parameter } => {
            let integer = semantic_vocabulary::IntegerType::new(
                semantic_vocabulary::IntegerSign::Unsigned,
                64,
            )
            .expect("u64 is a supported carrier");
            Ok(Proposition::LessThan(
                ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Unsigned(0))
                    .expect("zero is a u64 value"),
                ScalarTerm::value(parameter, ScalarType::Integer(integer)),
            ))
        }
        ObligationKind::RecordIndexCompatibility { index } => {
            let goal = tables
                .record_index_equalities
                .get(index as usize)
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "record index compatibility obligation lost its proposition",
                    )
                })?;
            if !matches!(
                goal,
                Proposition::Equal(..) | Proposition::DeclarationIdentity(..)
            ) {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "internal compiler error: record index compatibility check is not an equality proposition",
                ));
            }
            Ok(goal.clone())
        }
        ObligationKind::OperationSafety { site } => storage.safety_goal(site, obligation, types),
        ObligationKind::CollectionRequirement { contract, clause } => {
            let row =
                terminal_check_tables::row(&tables.collection_contracts, contract, id, concerns)?;
            let canonical_bound =
                storage.collection_contract_canonical_goal(row, types, concerns)?;
            let raw_clause = usize::try_from(clause)
                .ok()
                .and_then(|clause| row.requires.get(clause))
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "collection operation contract has no such requires clause",
                    )
                })?;
            let mut bindings = CollectionContractBindings {
                contract: row,
                tables,
            };
            let goal = substitute_goal(raw_clause, &mut bindings)
                .map_err(|unbound| unbound.refusal(id, concerns))?;
            if row.terminal_obligation == Some(obligation) {
                let Some(bound) = canonical_bound else {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "internal compiler error: collection requirement has a proof check with no resolved bound",
                    ));
                };
                if !contract_covers_goal(&goal, &bound) {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "collection operation requires clause does not cover the terminal index/range bound",
                    ));
                }
            }
            Ok(goal)
        }
        ObligationKind::TheoremRequirement { edge, clause } => theorems::goal(
            module,
            id,
            (storage, &mut *references),
            tables,
            edge,
            clause,
        ),
        ObligationKind::CallRequirement { invocation, clause } => {
            let row = terminal_check_tables::row(
                &tables.invocations,
                invocation,
                id,
                Construct::Invocation(invocation),
            )?;
            let call = call_contracts::invocation(module, lowered, tables, invocation, row)?;
            let clause = usize::try_from(clause)
                .ok()
                .and_then(|clause| call.contract.requires.get(clause))
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "callee has no such requires clause",
                    )
                })?;
            at_call_actuals(
                (storage, references),
                tables,
                (invocation, row, &call),
                id,
                concerns,
                |bindings| substitute_goal(clause, bindings),
            )
        }
        ObligationKind::DataDomain { operation, clause } => {
            storage.domain_goal(references, tables, operation, clause, concerns)
        }
        ObligationKind::NormalGuarantee { exit, clause, .. } => {
            let clause = usize::try_from(clause)
                .ok()
                .and_then(|clause| lowered.contract.ensures.get(clause))
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "machine has no such ensures clause",
                    )
                })?;
            substitute_goal(
                &clause.proposition,
                &mut storage.at_return(references, tables, exit, concerns)?,
            )
            .map_err(|unbound| unbound.refusal(id, concerns))
        }
        ObligationKind::PublishedGuarantee { .. } => Err(refusal(
            RefusalReason::Unsupported,
            id,
            concerns,
            "internal compiler error: exported clause must be decided from its exits, not proved",
        )),
        ObligationKind::ArrivalInvariant { edge } => joins::arrival_goal(
            lowered,
            id,
            obligation,
            edge,
            tables,
            storage,
            &module.proofs.scalar_block_invariants,
            references,
        ),
        ObligationKind::CrashCoverage { site, cause } => crashes::coverage_goal(
            module,
            lowered,
            (storage, references),
            tables,
            types,
            id,
            obligation,
            site,
            cause,
        ),
        ObligationKind::RankComparison { component, edge } => rankings::goal(
            lowered,
            ranking_bindings,
            obligation,
            component,
            edge,
            rankings::Comparison::Claimed,
        ),
        ObligationKind::Claim { .. }
        | ObligationKind::Loan { .. }
        | ObligationKind::RestorationWindow { .. }
        | ObligationKind::DomainDebt { .. }
        | ObligationKind::EstablishmentDebt { .. }
        | ObligationKind::ExecutableMembership { .. }
        | ObligationKind::IrrefutableCase { .. }
        | ObligationKind::WellFoundedness { .. } => Err(refusal(
            RefusalReason::Unsupported,
            id,
            concerns,
            "internal compiler error: unexpected proof requirement kind for this route",
        )),
    }
}

/// Proves `goal` from the knowledge available at `point` and has the kernel
/// decide the certificate.
#[allow(clippy::too_many_arguments)]
pub(crate) fn decide(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    id: MachineId,
    obligation: ObligationId,
    point: ProgramPoint,
    goal: Proposition,
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
) -> Checked<Evidence> {
    let hypotheses = hypotheses(graph, tables, id, obligation, point)?;
    // Search and the kernel first see only the facts connected to the goal
    // (`connected`); the full set is tried only when that search fails, so
    // the narrowing never refuses an obligation the full set proves.
    let narrowed = connected(&goal, &hypotheses);
    if let Some(narrowed) = narrowed
        && let Ok(certificate) = search_certificate(
            context,
            &tables.values,
            id,
            obligation,
            &goal,
            &narrowed.assumptions,
            &narrowed.axioms_for(&goal),
            unreached,
            activity,
            None,
            false,
        )
    {
        return verify(context, id, obligation, goal, narrowed, certificate);
    }
    let certificate = search_certificate(
        context,
        &tables.values,
        id,
        obligation,
        &goal,
        &hypotheses.assumptions,
        &hypotheses.axioms_for(&goal),
        unreached,
        activity,
        None,
        true,
    )?;
    verify(context, id, obligation, goal, hypotheses, certificate)
}

/// A portable identity over scalar values may follow from the alternatives
/// in a premise. The bounded prover checks that inference against the exact
/// obligation. Place-dependent identities still need the storage checks in
/// the mathematical equality prover.
pub(crate) fn decide_identity<T>(
    clause: &ClauseIdentity,
    mut certify: impl FnMut(Proposition) -> Checked<T>,
    derive: impl FnOnce() -> Checked<T>,
) -> Checked<T> {
    if clause.integer_subjects().is_some() {
        return match certify(Proposition::DeclarationIdentity(clause.clone())) {
            Err(refused) if matches!(refused.reason, RefusalReason::Unproved(_)) => derive(),
            verdict => verdict,
        };
    }
    let refused = match derive() {
        Ok(proof) => return Ok(proof),
        Err(refused) => refused,
    };
    if !matches!(
        refused.reason,
        RefusalReason::Unproved(UnprovedCause::NoDerivation)
    ) || !clause.is_portable()
    {
        return Err(refused);
    }
    let goal = Proposition::DeclarationIdentity(clause.clone());
    // The value walk is incomplete if any operand depends directly on storage.
    if !goal.visit_value_ids(|_| {}) {
        return Err(refused);
    }
    match certify(goal) {
        Err(error)
            if matches!(
                error.reason,
                RefusalReason::Unproved(
                    UnprovedCause::NoDerivation | UnprovedCause::NoRuleForGoalForm
                )
            ) =>
        {
            Err(refused)
        }
        verdict => verdict,
    }
}

pub(crate) fn is_non_integer_declaration_identity(clause: &ClauseIdentity) -> bool {
    !clause.is_float_meaning() && clause.integer_subjects().is_none()
}

pub(crate) fn contains_non_integer_declaration_identity(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::DeclarationIdentity(clause) => is_non_integer_declaration_identity(clause),
        Proposition::Conjunction(parts) => {
            parts.iter().any(contains_non_integer_declaration_identity)
        }
        _ => false,
    }
}

pub(crate) fn split_mixed_identity_conjunction(
    proposition: &Proposition,
) -> (Vec<&ClauseIdentity>, Vec<Proposition>) {
    fn collect<'a>(
        proposition: &'a Proposition,
        identities: &mut Vec<&'a ClauseIdentity>,
        others: &mut Vec<Proposition>,
    ) {
        match proposition {
            Proposition::Conjunction(parts) => {
                for part in parts {
                    collect(part, identities, others);
                }
            }
            Proposition::DeclarationIdentity(clause)
                if is_non_integer_declaration_identity(clause) =>
            {
                identities.push(clause);
            }
            other => others.push(other.clone()),
        }
    }
    let mut identities = Vec::new();
    let mut others = Vec::new();
    collect(proposition, &mut identities, &mut others);
    (identities, others)
}

pub(crate) struct VerifiedArrivalEvidence {
    used_assumptions: Vec<Proposition>,
    used_axioms: Vec<Proposition>,
    certificate: CertificateEnvelope,
    fact: AcceptedFact,
}

/// How the caller of `decide_indexed_with_arrivals` wants the verified join
/// arrival returned and cached.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ArrivalDisposition {
    /// Store the verified certificate in `verified_arrivals[slot]` by move and
    /// return only the matched premise row indices (`decided.is_none()`).
    CacheOnly,
    /// Return full `Evidence` and also keep a copy in `verified_arrivals[slot]`
    /// in case another weakening wave re-checks this slot.
    ReturnAndCache,
    /// Return full `Evidence` directly without copying it back into
    /// `verified_arrivals[slot]`, taking any cached hit by move.
    ReturnOnce,
}

/// Result of discharging a join arrival obligation.
pub(crate) enum ArrivalOutcome {
    Evidence(Evidence),
    Cached {
        slot: usize,
        assumptions: Vec<terminal_check_tables::KnowledgeId>,
        axioms: Vec<terminal_check_tables::KnowledgeId>,
    },
}

impl VerifiedArrivalEvidence {
    fn resolve_rows(
        &self,
        goal: &Proposition,
        hypotheses: &Hypotheses,
    ) -> Option<(
        Vec<terminal_check_tables::KnowledgeId>,
        Vec<terminal_check_tables::KnowledgeId>,
    )> {
        if self.fact.proposition != *goal {
            return None;
        }
        let mut assumption_rows = Vec::with_capacity(self.used_assumptions.len());
        for needed in &self.used_assumptions {
            let pos = hypotheses.assumptions.iter().position(|p| p == needed)?;
            assumption_rows.push(hypotheses.assumption_rows[pos]);
        }
        let mut axiom_rows = Vec::with_capacity(self.used_axioms.len());
        for needed in &self.used_axioms {
            let pos = hypotheses.axioms.iter().position(|p| p == needed)?;
            axiom_rows.push(hypotheses.axiom_rows[pos]);
        }
        Some((assumption_rows, axiom_rows))
    }

    pub(crate) fn into_evidence(
        self,
        assumptions: Vec<terminal_check_tables::KnowledgeId>,
        axioms: Vec<terminal_check_tables::KnowledgeId>,
    ) -> Evidence {
        Evidence {
            goal: self.fact.proposition.clone(),
            assumptions,
            axioms,
            certificate: self.certificate,
            fact: self.fact,
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn decide_indexed_with_arrivals(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex<'_>,
    id: MachineId,
    obligation: ObligationId,
    point: ProgramPoint,
    goal: Proposition,
    unreached: &[ValueId],
    verified_arrivals: &std::sync::Mutex<Vec<Option<VerifiedArrivalEvidence>>>,
    slot: usize,
    disposition: ArrivalDisposition,
    activity: &mut ProofSearchActivity,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
    diagnose: bool,
) -> Checked<ArrivalOutcome> {
    if goal == Proposition::Truth {
        return decide_indexed(
            context,
            graph,
            tables,
            knowledge,
            id,
            obligation,
            point,
            goal,
            unreached,
            activity,
            counterexamples,
        )
        .map(ArrivalOutcome::Evidence);
    }
    let lookup = |goal: &Proposition, hypotheses: &Hypotheses| -> Option<ArrivalOutcome> {
        let mut guard = verified_arrivals.lock().expect("verified arrivals");
        let cell = guard.get_mut(slot)?;
        let (assumptions, axioms) = cell.as_ref()?.resolve_rows(goal, hypotheses)?;
        match disposition {
            ArrivalDisposition::CacheOnly => Some(ArrivalOutcome::Cached {
                slot,
                assumptions,
                axioms,
            }),
            ArrivalDisposition::ReturnOnce => {
                let entry = cell.take()?;
                Some(ArrivalOutcome::Evidence(
                    entry.into_evidence(assumptions, axioms),
                ))
            }
            ArrivalDisposition::ReturnAndCache => {
                let entry = cell.as_ref()?;
                Some(ArrivalOutcome::Evidence(Evidence {
                    goal: goal.clone(),
                    assumptions,
                    axioms,
                    certificate: entry.certificate.clone(),
                    fact: entry.fact.clone(),
                }))
            }
        }
    };
    let finish = |evidence: Evidence,
                  used_assumptions: Vec<Proposition>,
                  used_axioms: Vec<Proposition>|
     -> ArrivalOutcome {
        match disposition {
            ArrivalDisposition::CacheOnly => {
                let mut guard = verified_arrivals.lock().expect("verified arrivals");
                if let Some(cell) = guard.get_mut(slot) {
                    let Evidence {
                        assumptions,
                        axioms,
                        certificate,
                        fact,
                        ..
                    } = evidence;
                    *cell = Some(VerifiedArrivalEvidence {
                        used_assumptions,
                        used_axioms,
                        certificate,
                        fact,
                    });
                    return ArrivalOutcome::Cached {
                        slot,
                        assumptions,
                        axioms,
                    };
                }
                ArrivalOutcome::Evidence(evidence)
            }
            ArrivalDisposition::ReturnAndCache => {
                let mut guard = verified_arrivals.lock().expect("verified arrivals");
                if let Some(cell) = guard.get_mut(slot) {
                    *cell = Some(VerifiedArrivalEvidence {
                        used_assumptions,
                        used_axioms,
                        certificate: evidence.certificate.clone(),
                        fact: evidence.fact.clone(),
                    });
                }
                ArrivalOutcome::Evidence(evidence)
            }
            ArrivalDisposition::ReturnOnce => ArrivalOutcome::Evidence(evidence),
        }
    };
    let concerns = Construct::Obligation(obligation);
    match knowledge.narrowed_or_full(graph, tables, id, concerns, point, &goal)? {
        NarrowedKnowledge::Narrowed(narrowed) => {
            if let Some(outcome) = lookup(&goal, &narrowed) {
                return Ok(outcome);
            }
            let mut narrowed_activity = activity.continuation();
            let narrowed_result = search_certificate(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                &narrowed.assumptions,
                &narrowed.axioms_for(&goal),
                unreached,
                &mut narrowed_activity,
                None,
                false,
            );
            activity.record_continuation_work(&mut narrowed_activity);
            if let Ok(certificate) = narrowed_result {
                let (evidence, used_assumptions, used_axioms) =
                    verify_compacted(context, id, obligation, goal, narrowed, certificate)?;
                return Ok(finish(evidence, used_assumptions, used_axioms));
            }
            let full = knowledge.full(graph, tables, id, concerns, point)?;
            if let Some(outcome) = lookup(&goal, &full) {
                return Ok(outcome);
            }
            let certificate = search_certificate(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                &full.assumptions,
                &full.axioms_for(&goal),
                unreached,
                activity,
                counterexamples,
                diagnose,
            )?;
            let (evidence, used_assumptions, used_axioms) =
                verify_compacted(context, id, obligation, goal, full, certificate)?;
            Ok(finish(evidence, used_assumptions, used_axioms))
        }
        NarrowedKnowledge::All(hypotheses) => {
            if let Some(outcome) = lookup(&goal, &hypotheses) {
                return Ok(outcome);
            }
            let certificate = search_certificate(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                &hypotheses.assumptions,
                &hypotheses.axioms_for(&goal),
                unreached,
                activity,
                counterexamples,
                diagnose,
            )?;
            let (evidence, used_assumptions, used_axioms) =
                verify_compacted(context, id, obligation, goal, hypotheses, certificate)?;
            Ok(finish(evidence, used_assumptions, used_axioms))
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn decide_indexed(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex<'_>,
    id: MachineId,
    obligation: ObligationId,
    point: ProgramPoint,
    goal: Proposition,
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
) -> Checked<Evidence> {
    let concerns = Construct::Obligation(obligation);
    match knowledge.narrowed_or_full(graph, tables, id, concerns, point, &goal)? {
        NarrowedKnowledge::Narrowed(narrowed) => {
            let mut narrowed_activity = activity.continuation();
            let narrowed_result = search_certificate(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                &narrowed.assumptions,
                &narrowed.axioms_for(&goal),
                unreached,
                &mut narrowed_activity,
                None,
                false,
            );
            activity.record_continuation_work(&mut narrowed_activity);
            if let Ok(certificate) = narrowed_result {
                return verify(context, id, obligation, goal, narrowed, certificate);
            }
            let full = knowledge.full(graph, tables, id, concerns, point)?;
            let certificate = search_certificate(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                &full.assumptions,
                &full.axioms_for(&goal),
                unreached,
                activity,
                counterexamples,
                true,
            )?;
            verify(context, id, obligation, goal, full, certificate)
        }
        NarrowedKnowledge::All(hypotheses) => {
            let certificate = search_certificate(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                &hypotheses.assumptions,
                &hypotheses.axioms_for(&goal),
                unreached,
                activity,
                counterexamples,
                true,
            )?;
            verify(context, id, obligation, goal, hypotheses, certificate)
        }
    }
}

/// Whether every case name a payload access rests on is proved true where
/// the access stands (`places::CaseGoal`). The proof is searched and
/// accepted by the kernel from the knowledge available there, as an
/// obligation's is; the access is a storage use, not an obligation row, so
/// no certificate is kept. `Err` is a defect of the tables, not the program.
pub(crate) fn decide_case_goal(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex<'_>,
    id: MachineId,
    goal: &places::CaseGoal,
    activity: &mut ProofSearchActivity,
) -> Checked<bool> {
    for name in &goal.names {
        let statement = Proposition::Equal(
            ScalarTerm::value(*name, ScalarType::Boolean),
            ScalarTerm::Boolean(true),
        );
        let proved = decide_storage_predicate(
            context, graph, tables, knowledge, id, goal.at, goal.point, &statement, activity,
        )?;
        if !proved {
            return Ok(false);
        }
    }
    Ok(true)
}

/// A storage judgment may rely on a logical relation only after the kernel
/// checks its certificate against the facts available at that operation.
#[allow(clippy::too_many_arguments)]
pub(super) fn decide_storage_predicate(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex<'_>,
    id: MachineId,
    at: Construct,
    point: ProgramPoint,
    statement: &Proposition,
    activity: &mut ProofSearchActivity,
) -> Checked<bool> {
    let accepted = |hypotheses: &Hypotheses, search_activity: &mut ProofSearchActivity| {
        prove::Prover::new(
            context,
            &hypotheses.assumptions,
            &hypotheses.axioms,
            &tables.values,
            search_activity,
        )
        .prove(statement)
        .is_ok_and(|proof| {
            proof_admission::accept_certificate(
                context,
                statement,
                &hypotheses.assumptions,
                &hypotheses.axioms,
                &proof,
            )
            .is_ok()
        })
    };
    Ok(
        match knowledge.narrowed_or_full(graph, tables, id, at, point, statement)? {
            NarrowedKnowledge::Narrowed(narrowed) => {
                let mut narrowed_activity = activity.continuation();
                let hit = accepted(&narrowed, &mut narrowed_activity);
                activity.record_continuation_work(&mut narrowed_activity);
                hit || {
                    let full = knowledge.full(graph, tables, id, at, point)?;
                    accepted(&full, activity)
                }
            }
            NarrowedKnowledge::All(hypotheses) => accepted(&hypotheses, activity),
        },
    )
}

/// An index names the same captured value at another use only if its
/// definition cannot execute again. Invocation parameters and fixed indices
/// retain their values across every block of the machine.
pub(super) fn captured_index_term(
    tables: &MachineTables,
    graph: &Graph,
    selector: terminal_semantics::plain_affine::IndexSelector,
) -> Checked<Option<ScalarTerm>> {
    use terminal_check_tables::values::ValueOrigin;
    use terminal_semantics::plain_affine::IndexSelector;
    let value = match selector {
        IndexSelector::Fixed(index) => {
            let ty = semantic_vocabulary::IntegerType::new(
                semantic_vocabulary::IntegerSign::Unsigned,
                64,
            )
            .expect("u64 is a supported carrier");
            return Ok(ScalarTerm::integer(
                ty,
                semantic_vocabulary::IntegerValue::Unsigned(u128::from(index)),
            )
            .ok());
        }
        IndexSelector::Runtime(value) => value,
    };
    let Some(row) = tables.values.get(value) else {
        return Ok(None);
    };
    if row.rigid.is_some() || !matches!(row.scalar_type, ScalarType::Integer(_)) {
        return Ok(None);
    }
    let definition = match row.origin {
        ValueOrigin::MachineParameter { .. } => None,
        ValueOrigin::BlockParameter { block, .. } => Some(block),
        ValueOrigin::Operation(op) => Some(graph.locate(ProgramPoint::AfterOperation(op))?.0),
        _ => return Ok(None),
    };
    if let Some(block) = definition
        && graph.in_cycle(block)?
    {
        return Ok(None);
    }
    Ok(Some(ScalarTerm::value(value, row.scalar_type)))
}

/// Build `left == right` over the exact SSA values evaluated at the current
/// operation's prestate. Unlike `captured_index_term`, this is evaluated at
/// the point that directly uses `left` and `right`, so values defined in a
/// cycle remain usable when their equality holds at that cut.
pub(super) fn equal_index_proposition(
    tables: &MachineTables,
    left: terminal_semantics::plain_affine::IndexSelector,
    right: terminal_semantics::plain_affine::IndexSelector,
) -> Option<Proposition> {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    use terminal_semantics::plain_affine::IndexSelector;
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is a supported carrier");
    let fixed_term = |ty: IntegerType, index: u64| {
        let value = match ty.sign() {
            IntegerSign::Unsigned => IntegerValue::Unsigned(u128::from(index)),
            IntegerSign::Signed => IntegerValue::Signed(i128::from(index)),
        };
        ScalarTerm::integer(ty, value).ok()
    };
    let runtime_term = |value: ValueId| {
        let row = tables.values.get(value)?;
        if row.rigid.is_some() {
            return None;
        }
        let ScalarType::Integer(ty) = row.scalar_type else {
            return None;
        };
        Some((ty, ScalarTerm::value(value, row.scalar_type)))
    };
    let (a, b) = match (left, right) {
        (IndexSelector::Fixed(a), IndexSelector::Fixed(b)) => {
            (fixed_term(u64_ty, a)?, fixed_term(u64_ty, b)?)
        }
        (IndexSelector::Runtime(v), IndexSelector::Fixed(k)) => {
            let (ty, a) = runtime_term(v)?;
            (a, fixed_term(ty, k)?)
        }
        (IndexSelector::Fixed(k), IndexSelector::Runtime(v)) => {
            let (ty, b) = runtime_term(v)?;
            (fixed_term(ty, k)?, b)
        }
        (IndexSelector::Runtime(l), IndexSelector::Runtime(r)) => {
            let (lty, a) = runtime_term(l)?;
            let (rty, b) = runtime_term(r)?;
            if lty != rty {
                return None;
            }
            (a, b)
        }
    };
    Some(Proposition::Equal(a, b))
}
