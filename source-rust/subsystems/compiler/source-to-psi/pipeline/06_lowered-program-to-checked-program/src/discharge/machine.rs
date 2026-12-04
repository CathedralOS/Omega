//! Per-machine checking: body facts, contract facts and obligation dispatch.

use super::goals::{
    decide_case_goal, decide_identity, decide_indexed, goal, unproved_conservation,
};
use super::knowledge_index::KnowledgeIndex;
use super::preparation::{ModuleReplays, PreparedMachine, with_prepared_machine};
use super::substitution::{
    ErasedTerms, entry_snapshot_conjuncts, erased_actuals, position, published, push_knowledge,
    result_equation, returned_guarantee, substitute,
};
use super::{Discharged, MachineDischarge, TargetCondition, WindowUse, refusal, terminal_machine};
use crate::calls::call_contracts;
use crate::control_flow::rankings;
use crate::obligations::{formation, minted};
use crate::proofs::{equality, laws, membership_tests, theorems};
use crate::reports::branch_warnings;
use crate::storage::{owned_cleanup, places};
use crate::{Carried, ProofSearchActivity};
use arena::IdTable;
use semantic_vocabulary::{
    ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, EdgeId, InvocationSite, MachineId,
    ObligationId, OperationId, PlaceId, Proposition, ScalarTerm, ScalarType, ValueId,
};
use terminal_check_tables::edges::Callee;
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::values::Justification;
use terminal_check_tables::{
    Checked, Construct, MachineTables, ProgramPoint, Refusal, RefusalReason,
};
use terminal_psi::{TerminalMachine, TerminalModule, Terminator};

#[allow(clippy::too_many_arguments)]
pub(super) fn machine(
    formed: formation::FormedModule<'_>,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    id: MachineId,
    tables: &mut MachineTables,
    unreached: &[ValueId],
    carried: Option<&Carried<'_>>,
    branches: &[terminal_check_tables::program::Branch],
    law_instances: equality::LawScope<'_>,
    proved: &[(MachineId, &laws::LawJudgment)],
    empty_contracts: &terminal_semantics::inhabitation::TerminalContracts<'_>,
    summaries: &ModuleReplays<'_, '_>,
    borrow_ends: Option<&[(EdgeId, PlaceId)]>,
    activity: &mut ProofSearchActivity,
) -> Checked<MachineDischarge> {
    let module = formed.source();
    terminal_machine(&module.machines, id, id)?;
    if !tables.knowledge.is_empty() {
        return Err(refusal(
            RefusalReason::Unsupported,
            id,
            Construct::Machine,
            "knowledge rows already present",
        ));
    }
    let (prepared, mut discharge) = with_prepared_machine(
        formed,
        None,
        id,
        tables,
        inhabitation,
        minted::ClaimRows::Module(summaries),
        |prepared, tables| {
            check_prepared_machine(
                prepared,
                summaries.analyses,
                inhabitation,
                tables,
                unreached,
                carried,
                law_instances,
                proved,
                empty_contracts,
                borrow_ends,
                activity,
            )
        },
    )?;
    if !branches.is_empty() {
        discharge.branch_warnings = branch_warnings::Deferred::new(prepared.structure);
    }
    Ok(discharge)
}

/// `analyses` are those of `prepared`'s module (`finish_discharge` checks
/// it), so the semantic judgments below read the descriptor rows the module's
/// other checks already adapted.
#[allow(clippy::too_many_arguments)]
fn check_prepared_machine(
    mut prepared: PreparedMachine<'_, '_>,
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    tables: &mut MachineTables,
    unreached: &[ValueId],
    carried: Option<&Carried<'_>>,
    law_instances: equality::LawScope<'_>,
    proved: &[(MachineId, &laws::LawJudgment)],
    empty_contracts: &terminal_semantics::inhabitation::TerminalContracts<'_>,
    borrow_ends: Option<&[(EdgeId, PlaceId)]>,
    activity: &mut ProofSearchActivity,
) -> Checked<MachineDischarge> {
    let mut decided: Vec<Option<Checked<Discharged>>> =
        (0..tables.obligations.len()).map(|_| None).collect();
    let (module, id) = (prepared.module, prepared.id);
    for (index, verdict) in membership_tests::judge(analyses, id, prepared.graph, tables)? {
        decided[index] = Some(verdict);
    }
    // Declared block invariants (a loop head's, the `requires` of the
    // machine lowered beneath it) and inferred join predicates are one kind
    // of row: each is known from its block's entry on and is proved on every
    // arrival before it may justify anything downstream (fact_validity.md:
    // "Every arrival must check before the destination predicate can justify
    // downstream obligations."). A declared one holds because every arrival
    // proves it, and the closure is accepted only when every obligation is
    // discharged (`judge`).
    let mut counterexamples = Vec::new();
    let _weakened_joins = prepared.check_joins(
        tables,
        Some(&mut decided),
        Some(&mut counterexamples),
        unreached,
        law_instances,
        activity,
    )?;
    let PreparedMachine {
        lowered,
        types,
        graph,
        context,
        ranking_bindings,
        storage,
        ref mut references,
        ..
    } = prepared;
    // Certificates next; a published clause is then decided from its exits.
    // A machine stage 04 generated takes each one its generic form proved,
    // and searches only where none is carried (`discharge_carrying`).
    let carrier = carried.and_then(|carried| carried.carrier(tables, lowered, module));
    let mut layout_conditions = terminal_semantics::layout_call_conditions_in(analyses, lowered)
        .map_err(|detail| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                detail,
            )
        })?
        .into_iter()
        .peekable();
    let mut target_ranges = terminal_semantics::target_scalar_ranges_in(analyses, lowered, types)
        .map_err(|detail| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                detail,
            )
        })?
        .into_iter()
        .peekable();
    let content_returns =
        terminal_semantics::content_transformations::forwarding::checked_returns_in(
            analyses, lowered,
        )
        .map_err(|failure| match failure.unproved {
            Some(obligation) => unproved_conservation(id, obligation, failure.detail),
            None => refusal(
                RefusalReason::Unestablished,
                id,
                Construct::Machine,
                failure.detail,
            ),
        })?;
    let mut knowledge = KnowledgeIndex::new(graph, tables)?;
    // Compatibility may use the same checked index facts as other
    // obligations. Lifetime, access and backing remain structural checks.
    let (lent, conflicts) = storage.loans_with_index_proof(
        references,
        analyses,
        tables,
        borrow_ends,
        &mut |point, relation, left, right| {
            let statement = match relation {
                places::IndexRelation::Distinct => {
                    let Some(a) = super::goals::captured_index_term(tables, graph, left)? else {
                        return Ok(false);
                    };
                    let Some(b) = super::goals::captured_index_term(tables, graph, right)? else {
                        return Ok(false);
                    };
                    Proposition::Disjunction(vec![
                        Proposition::LessThan(a.clone(), b.clone()),
                        Proposition::LessThan(b, a),
                    ])
                }
                places::IndexRelation::Equal => {
                    let Some(equal) = super::goals::equal_index_proposition(tables, left, right)
                    else {
                        return Ok(false);
                    };
                    equal
                }
            };
            super::goals::decide_storage_predicate(
                context,
                graph,
                tables,
                &mut knowledge,
                id,
                Construct::Machine,
                point,
                &statement,
                activity,
            )
        },
    )?;
    for (obligation, verdict) in lent {
        let slot = decided
            .get_mut(usize::try_from(obligation.get() - 1).unwrap_or(usize::MAX))
            .ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Obligation(obligation),
                    "a loan row past the end of this machine",
                )
            })?;
        *slot = Some(verdict.map(|()| Discharged::Lent));
    }
    let has_call_congruence = tables
        .knowledge
        .iter()
        .any(|(_, row)| matches!(row.justification, Justification::CallCongruence { .. }));
    let identity_known = tables
        .knowledge
        .iter()
        .any(|(_, row)| tables.propositions.is_declaration_identity(row.proposition));
    let can_parallelize_obligations = worker_budget::current_workers() > 1
        && activity.has_constant_search_budget()
        && carrier.is_none()
        && !has_call_congruence
        && !identity_known;
    let mut parallel_obligations: Vec<(usize, ObligationId, ProgramPoint, Proposition)> =
        Vec::new();
    for (index, (obligation, row)) in tables.obligations.iter().enumerate() {
        if decided[index].is_some() {
            continue;
        }
        if let ObligationKind::PublishedGuarantee { .. } = row.kind {
            continue;
        }
        if let ObligationKind::WellFoundedness { component } = row.kind {
            decided[index] = Some(
                rankings::well_founded(lowered, ranking_bindings, obligation, component)
                    .map(Discharged::FiniteIntegerRanking),
            );
            continue;
        }
        if layout_conditions
            .peek()
            .is_some_and(|(target, _)| *target == obligation)
            && let Some((_, condition)) = layout_conditions.next()
        {
            if !matches!(row.kind, ObligationKind::CallRequirement { .. }) {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Obligation(obligation),
                    "layout condition names a different obligation",
                ));
            }
            decided[index] = Some(Ok(Discharged::TargetCondition(Box::new(
                TargetCondition::Predicate(condition),
            ))));
            continue;
        }
        if target_ranges
            .peek()
            .is_some_and(|range| range.obligation == obligation)
            && let Some(range) = target_ranges.next()
        {
            if !matches!(row.kind, ObligationKind::OperationSafety { .. }) {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Obligation(obligation),
                    "target arithmetic range names a different obligation",
                ));
            }
            decided[index] = Some(Ok(Discharged::TargetCondition(Box::new(
                TargetCondition::Range(range),
            ))));
            continue;
        }
        if let ObligationKind::NormalGuarantee { clause, .. } = row.kind
            && let Ok(index_in_returns) =
                content_returns.binary_search_by_key(&(clause as usize), |&(ordinal, _)| ordinal)
        {
            decided[index] = Some(Ok(Discharged::ConservedContent(
                content_returns[index_in_returns].1.clone(),
            )));
            continue;
        }
        // A theorem over indexed data: the signature proved this clause.
        if let ObligationKind::NormalGuarantee { clause, .. } = row.kind
            && let Some((_, law)) = proved.iter().find(|(_, law)| law.clause == clause)
        {
            decided[index] = Some(Ok(Discharged::Law(Box::new((*law).clone()))));
            continue;
        }
        let formed_goal = goal(
            module,
            lowered,
            (storage, references),
            id,
            obligation,
            &row.kind,
            tables,
            types,
            ranking_bindings,
        );
        // A call's `DataDomain` obligation asks about the storage contents after
        // the callee returns (`domain_goal` binds at `AfterOperation`), so the
        // callee's checked `ensures` are in scope to discharge restoration and
        // close any open window. Entry `CallRequirement` checks still run at
        // `row.created_at` before the call.
        let discharge_point = match row.kind {
            ObligationKind::DataDomain { operation, .. }
                if tables
                    .invocations
                    .values()
                    .any(|invocation| invocation.site == InvocationSite::Operation(operation)) =>
            {
                ProgramPoint::AfterOperation(operation)
            }
            _ => row.created_at,
        };
        if can_parallelize_obligations
            && let Ok(goal) = &formed_goal
            && !matches!(goal, Proposition::DeclarationIdentity(clause) if !clause.is_float_meaning())
            && !super::contains_non_integer_declaration_identity(goal)
        {
            parallel_obligations.push((index, obligation, discharge_point, goal.clone()));
            continue;
        }
        let verdict = formed_goal.and_then(|goal| {
            let expansion_terms = activity.index_expansion_terms();
            let mut certify = |goal| {
                decide_indexed(
                    context,
                    graph,
                    tables,
                    &mut knowledge,
                    id,
                    obligation,
                    discharge_point,
                    goal,
                    unreached,
                    activity,
                    Some(&mut counterexamples),
                )
                .map(Discharged::Certificate)
            };
            if let Proposition::DeclarationIdentity(clause) = &goal
                && !clause.is_float_meaning()
            {
                if let Some(carry) = &carrier
                    && matches!(row.kind, ObligationKind::RecordIndexCompatibility { .. })
                    && let Ok(judgment) = carry.carry_identity(obligation, &row.kind, clause)
                {
                    return Ok(Discharged::Identity(judgment));
                }
                let auto_licenses =
                    matches!(row.kind, ObligationKind::RecordIndexCompatibility { .. })
                        .then_some(expansion_terms);
                return decide_identity(clause, certify, || match row.kind {
                    ObligationKind::NormalGuarantee { exit, .. } => {
                        let mut at_exit = storage.at_return(
                            references,
                            tables,
                            exit,
                            Construct::Obligation(obligation),
                        )?;
                        equality::discharge(
                            module,
                            lowered,
                            tables,
                            graph,
                            storage,
                            discharge_point,
                            obligation,
                            clause,
                            law_instances.instances,
                            law_instances.identities,
                            None,
                            &mut at_exit,
                        )
                        .map(Discharged::Identity)
                    }
                    _ => equality::discharge(
                        module,
                        lowered,
                        tables,
                        graph,
                        storage,
                        discharge_point,
                        obligation,
                        clause,
                        law_instances.instances,
                        law_instances.identities,
                        auto_licenses,
                        &mut storage.at_entry(references, tables),
                    )
                    .map(Discharged::Identity),
                });
            }
            if matches!(goal, Proposition::Conjunction(_))
                && super::contains_non_integer_declaration_identity(&goal)
            {
                let (identity_clauses, mut other_parts) =
                    super::split_mixed_identity_conjunction(&goal);
                let mut certificates = Vec::new();
                let mut identities = Vec::with_capacity(identity_clauses.len());
                for clause in identity_clauses {
                    let discharged = decide_identity(clause, &mut certify, || match row.kind {
                        ObligationKind::NormalGuarantee { exit, .. } => {
                            let mut at_exit = storage.at_return(
                                references,
                                tables,
                                exit,
                                Construct::Obligation(obligation),
                            )?;
                            equality::discharge(
                                module,
                                lowered,
                                tables,
                                graph,
                                storage,
                                discharge_point,
                                obligation,
                                clause,
                                law_instances.instances,
                                law_instances.identities,
                                None,
                                &mut at_exit,
                            )
                            .map(Discharged::Identity)
                        }
                        _ => equality::discharge(
                            module,
                            lowered,
                            tables,
                            graph,
                            storage,
                            discharge_point,
                            obligation,
                            clause,
                            law_instances.instances,
                            law_instances.identities,
                            None,
                            &mut storage.at_entry(references, tables),
                        )
                        .map(Discharged::Identity),
                    })?;
                    match discharged {
                        Discharged::Identity(judgment) => identities.push(judgment),
                        Discharged::Certificate(evidence) => certificates.push(evidence),
                        other => return Ok(other),
                    }
                }
                if !other_parts.is_empty() {
                    let scalar_goal = if other_parts.len() == 1 {
                        other_parts.remove(0)
                    } else {
                        Proposition::Conjunction(other_parts)
                    };
                    if let Discharged::Certificate(evidence) = certify(scalar_goal)? {
                        certificates.push(evidence);
                    }
                }
                return Ok(Discharged::MixedConjunction {
                    certificates,
                    identities,
                });
            }
            if let Some(carry) = &carrier
                && let Ok(evidence) = carry.certify(
                    context,
                    graph,
                    obligation,
                    &row.kind,
                    discharge_point,
                    goal.clone(),
                )
            {
                return Ok(Discharged::Certificate(evidence));
            }
            // A truth value an earlier call of a user comparison returned is
            // that comparison's application, which an equality over the same
            // application proves (`contracts.md#equality-bridges-and-comparison-facts`).
            // `v` is the claim `v == true` and `!v` is `v == false`.
            let truth = match &goal {
                Proposition::Equal(left, right) => Some((left.clone(), right.clone())),
                Proposition::Implication {
                    premise,
                    conclusion,
                } if **conclusion == Proposition::Falsehood => match &**premise {
                    Proposition::Equal(left, ScalarTerm::Boolean(true)) => {
                        Some((left.clone(), ScalarTerm::Boolean(false)))
                    }
                    _ => None,
                },
                _ => None,
            };
            let boolean = |term: ScalarTerm| ClauseValue {
                carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
                operand: ClauseOperand::Scalar(term),
            };
            // `x == y` over one builtin integer type is the truth of that
            // comparison, which identity of its operands proves
            // (contracts.md: "Conversely, that identity establishes that the
            // same comparison is true"), and so is `x == y` over `bool`. A
            // conjunction of such comparisons, as a synthesized record
            // comparison states, is proved one comparison at a time.
            let identical_truth = |part: &Proposition| match part {
                Proposition::Equal(left, right)
                    if let (ScalarType::Integer(scalar_type), ScalarType::Integer(other)) =
                        (left.scalar_type(), right.scalar_type())
                        && scalar_type == other
                        && !scalar_type.is_address() =>
                {
                    Some(ClauseIdentity {
                        values: vec![
                            boolean(ScalarTerm::IntegerEqual {
                                scalar_type,
                                left: Box::new(left.clone()),
                                right: Box::new(right.clone()),
                            }),
                            boolean(ScalarTerm::Boolean(true)),
                        ],
                        left: 0,
                        right: 1,
                    })
                }
                // Two Booleans are equal exactly when they are identical.
                Proposition::Equal(left, right)
                    if left.scalar_type() == ScalarType::Boolean
                        && right.scalar_type() == ScalarType::Boolean =>
                {
                    Some(ClauseIdentity {
                        values: vec![boolean(left.clone()), boolean(right.clone())],
                        left: 0,
                        right: 1,
                    })
                }
                _ => None,
            };
            let comparisons = match truth {
                Some((left, right))
                    if left.scalar_type() == ScalarType::Boolean
                        && right.scalar_type() == ScalarType::Boolean
                        && has_call_congruence =>
                {
                    vec![ClauseIdentity {
                        values: vec![boolean(left), boolean(right)],
                        left: 0,
                        right: 1,
                    }]
                }
                _ if identity_known => match &goal {
                    Proposition::Conjunction(parts) => parts
                        .iter()
                        .map(identical_truth)
                        .collect::<Option<Vec<_>>>()
                        .unwrap_or_default(),
                    part => identical_truth(part).into_iter().collect(),
                },
                _ => Vec::new(),
            };
            let decided = certify(goal);
            match decided {
                Err(unproved)
                    if matches!(unproved.reason, RefusalReason::Unproved(_))
                        && !comparisons.is_empty() =>
                {
                    let mut identities = Vec::with_capacity(comparisons.len());
                    for clause in &comparisons {
                        let identity = match row.kind {
                            ObligationKind::NormalGuarantee { exit, .. } => {
                                let mut at_exit = storage.at_return(
                                    references,
                                    tables,
                                    exit,
                                    Construct::Obligation(obligation),
                                )?;
                                equality::discharge(
                                    module,
                                    lowered,
                                    tables,
                                    graph,
                                    storage,
                                    row.created_at,
                                    obligation,
                                    clause,
                                    law_instances.instances,
                                    law_instances.identities,
                                    None,
                                    &mut at_exit,
                                )
                            }
                            _ => equality::discharge(
                                module,
                                lowered,
                                tables,
                                graph,
                                storage,
                                row.created_at,
                                obligation,
                                clause,
                                law_instances.instances,
                                law_instances.identities,
                                None,
                                &mut storage.at_entry(references, tables),
                            ),
                        };
                        identities.push(identity.map_err(|_| unproved.clone())?);
                    }
                    Ok(match <[_; 1]>::try_from(identities) {
                        Ok([identity]) => Discharged::Identity(identity),
                        Err(identities) => Discharged::Identities(identities),
                    })
                }
                decided => decided,
            }
        });
        decided[index] = Some(verdict);
    }
    if parallel_obligations.len() >= 64 && activity.has_constant_search_budget() {
        use rayon::prelude::*;
        let pool = super::knowledge_index::KnowledgeIndexPool::new(graph, tables)?;
        let mut results: Vec<_> = parallel_obligations
            .into_par_iter()
            .with_max_len(1)
            .map(|(index, obligation, created_at, goal)| {
                let mut local_activity = activity.continuation();
                let mut local_counterexamples = Vec::new();
                let mut knowledge = pool.checkout();
                let verdict = decide_indexed(
                    context,
                    graph,
                    tables,
                    &mut knowledge,
                    id,
                    obligation,
                    created_at,
                    goal,
                    unreached,
                    &mut local_activity,
                    Some(&mut local_counterexamples),
                )
                .map(Discharged::Certificate);
                (index, verdict, local_activity, local_counterexamples)
            })
            .collect();
        for (_, _, local_activity, _) in &mut results {
            activity.record_continuation_work(local_activity);
        }
        for (index, verdict, local_activity, local_counterexamples) in results {
            activity.finish_continuation(local_activity);
            counterexamples.extend(local_counterexamples);
            decided[index] = Some(verdict);
        }
    } else {
        for (index, obligation, created_at, goal) in parallel_obligations {
            let verdict = decide_indexed(
                context,
                graph,
                tables,
                &mut knowledge,
                id,
                obligation,
                created_at,
                goal,
                unreached,
                activity,
                Some(&mut counterexamples),
            )
            .map(Discharged::Certificate);
            decided[index] = Some(verdict);
        }
    }
    rankings::settle_comparisons(
        lowered,
        ranking_bindings,
        &mut decided,
        |obligation, edge, goal| {
            decide_indexed(
                context,
                graph,
                tables,
                &mut knowledge,
                id,
                obligation,
                ProgramPoint::Edge(edge),
                goal,
                unreached,
                activity,
                Some(&mut counterexamples),
            )
        },
    )?;
    for (created_at, captured, operation_id, maybe_goal) in
        storage.proof_gated_boolean_view_goals(references, tables)?
    {
        let Some((index, (obligation, row))) =
            tables.obligations.iter().enumerate().find(|(_, (_, row))| {
                row.created_at == created_at
                    && matches!(
                        row.kind,
                        ObligationKind::Loan {
                            captured: loan_captured,
                            access:
                                language_core::ReferenceAccess::Shared
                                | language_core::ReferenceAccess::Mutable,
                            ..
                        } if loan_captured == captured
                    )
            })
        else {
            return Err(refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Operation(operation_id),
                "proof-gated boolean representation view has no loan obligation",
            ));
        };
        if !matches!(decided[index], Some(Ok(_))) {
            continue;
        }
        let verdict = match maybe_goal {
            Some(goal) => decide_indexed(
                context,
                graph,
                tables,
                &mut knowledge,
                id,
                obligation,
                row.created_at,
                goal,
                unreached,
                activity,
                Some(&mut counterexamples),
            )
            .map(|_| ()),
            None => Err(refusal(
                RefusalReason::Unproved(terminal_check_tables::UnprovedCause::NoDerivation),
                id,
                Construct::Obligation(obligation),
                "boolean representation view requires proof that the stored byte is 0 or 1",
            )),
        };
        if let Err(unproved) = verdict {
            decided[index] = Some(Err(unproved));
        }
    }
    if layout_conditions.next().is_some() || target_ranges.next().is_some() {
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Machine,
            "target condition lost its checked obligation",
        ));
    }
    let irrefutable_cases: Vec<_> = tables
        .obligations
        .iter()
        .enumerate()
        .filter_map(|(index, (obligation, row))| match row.kind {
            ObligationKind::IrrefutableCase { place, case } => {
                Some((index, obligation, row.created_at, place, case))
            }
            _ => None,
        })
        .collect();
    for (index, obligation, created_at, place, case) in irrefutable_cases {
        let concerns = Construct::Obligation(obligation);
        let (block, up_to) = graph.locate(created_at)?;
        let verdict = match storage.judge_irrefutable_case(
            references,
            tables,
            place,
            case,
            (block, up_to),
            created_at,
            concerns,
        )? {
            Ok(None) => Ok(Discharged::RetainedMembership),
            Ok(Some(name)) => {
                let goal = places::CaseGoal {
                    at: concerns,
                    point: created_at,
                    names: vec![name],
                };
                if decide_case_goal(context, graph, tables, &mut knowledge, id, &goal, activity)? {
                    Ok(Discharged::RetainedMembership)
                } else {
                    Err(refusal(
                        RefusalReason::Unestablished,
                        id,
                        concerns,
                        "a case `let` pattern requires live facts that prove the subject holds that case",
                    ))
                }
            }
            Err(rejected) => Err(rejected),
        };
        decided[index] = Some(verdict);
    }
    // Published guarantees read normal-return verdicts, so finish that last
    // dependency pass before moving any certificate out of this table. Once
    // it is complete, settlement owns each result; no duplicate proof tree
    // or intermediate verdict table is needed.
    for (index, (obligation, row)) in tables.obligations.iter().enumerate() {
        if decided[index].is_none()
            && let ObligationKind::PublishedGuarantee { clause } = row.kind
        {
            decided[index] = Some(published(
                tables,
                prepared.normal_guarantees,
                id,
                obligation,
                clause,
                &decided,
            ));
        }
    }
    // A store or a zero establishment that was not shown to keep a clause
    // does not fail: it opens an invariant window, and the clause is owed
    // at the consumption points the window reaches (dependent_values.md,
    // "Invariant windows"). A mutable literal initializes its destination in
    // the same way. An immediately consumed literal owes its clauses here.
    let omission_transfers = storage.omission_transfers(tables)?;
    let mut windows: Vec<places::Window> = Vec::new();
    let mut restoring: Vec<(places::Owner, OperationId)> = Vec::new();
    let mut settled = IdTable::default();
    for ((obligation, row), verdict) in tables.obligations.iter().zip(decided) {
        let verdict = verdict.unwrap_or_else(|| {
            Err(refusal(
                RefusalReason::Unsupported,
                id,
                Construct::Obligation(obligation),
                "obligation left undecided",
            ))
        });
        let ObligationKind::DataDomain { operation, clause } = row.kind else {
            settled.push(verdict);
            continue;
        };
        let concerns = Construct::Obligation(obligation);
        let stores = storage.store(operation)?;
        use places::WindowOrigin;
        let origin = if omission_transfers.starts(tables, operation) {
            WindowOrigin::MutableLiteral
        } else if storage.zero_establishment(operation)?
            || storage.deferred_recast_establishment(operation)?
        {
            WindowOrigin::RawStorage
        } else {
            WindowOrigin::Mutation
        };
        settled.push(match verdict {
            // data_and_literals.md: "Construction and every restoring write
            // prove the owning default-domain clauses."
            Ok(Discharged::Certificate(evidence)) if stores => {
                let owner = storage.owner(operation, clause, concerns)?;
                restoring.push((
                    storage.capture_owner(references, operation, owner, concerns)?,
                    operation,
                ));
                Ok(Discharged::Certificate(evidence))
            }
            Err(unproved)
                if matches!(unproved.reason, RefusalReason::Unproved(_))
                    && (stores || origin != WindowOrigin::Mutation) =>
            {
                let owner = storage.owner(operation, clause, concerns)?;
                if stores && storage.untouched(references, operation, &owner, concerns)? {
                    Ok(Discharged::Preserved)
                } else {
                    storage.open_domain_window(
                        references,
                        &omission_transfers,
                        &mut windows,
                        obligation,
                        operation,
                        owner,
                        origin,
                    )?;
                    Ok(Discharged::Window(Box::new(unproved)))
                }
            }
            verdict => verdict,
        });
    }
    for window in &mut windows {
        window.restored = restoring
            .iter()
            .filter(|(owner, _)| *owner == window.owner)
            .map(|(_, operation)| *operation)
            .collect();
    }
    // A store not shown to keep a clause while that clause's window on the
    // same place is already open opens no second window: the window stays
    // open and the store only changes the contents it holds
    // (dependent_values.md: "whose actual new contents remain available to
    // ordinary flow reasoning"). Its consumption points are the first
    // window's, which names the write that opened it. Zeroed storage is the
    // exception: a store into it makes the leaf hold a written value, so a
    // store that does not keep the clause keeps its own window.
    let mut opened: Vec<places::Window> = Vec::with_capacity(windows.len());
    for window in windows {
        let mut within = false;
        for earlier in &opened {
            if earlier.origin == places::WindowOrigin::Mutation
                && earlier.owner == window.owner
                && storage.open_before(references, tables, earlier, window.opened_by)?
                && storage.open_after(references, tables, earlier, window.opened_by)?
            {
                within = true;
                break;
            }
        }
        if !within {
            opened.push(window);
        }
    }
    let windows = opened;
    let (mut uses, case_goals) = storage.uses(
        references,
        tables,
        &omission_transfers,
        empty_contracts,
        inhabitation,
    )?;
    for goal in case_goals {
        let proved = decide_case_goal(context, graph, tables, &mut knowledge, id, &goal, activity)?;
        if !proved
            && let Some(used) = uses
                .iter_mut()
                .find(|used| used.at == goal.at && used.verdict.is_ok())
        {
            used.verdict = Err(places::unproved_payload_case(id, goal.at));
        }
    }
    // Byte-domain establishments are judged from their actual source at the
    // producer, including qualified transfers whose result is never consumed.
    for judged in storage.byte_predicate_establishments(module, references)? {
        match uses.iter_mut().find(|used| used.at == judged.at) {
            Some(used) if used.verdict.is_ok() => used.verdict = judged.verdict,
            Some(_) => {}
            None => uses.push(judged),
        }
    }
    let mut closures = Vec::new();
    for consumption in storage.consumptions(references, tables, &windows)? {
        let window = windows.get(consumption.window).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                consumption.at,
                "internal compiler error: value consumption is missing its borrow scope",
            )
        })?;
        let proved = consumption.goal.and_then(|goal| {
            decide_indexed(
                context,
                graph,
                tables,
                &mut knowledge,
                id,
                window.obligation,
                consumption.point,
                goal,
                unreached,
                activity,
                None,
            )
        });
        let verdict = match proved {
            // Zeroed storage of a gated type that is observed before its
            // domain holds was never an established value: the use itself
            // is unestablished, which is the initialization judgment's
            // verdict on it.
            Err(unproved)
                if window.origin == places::WindowOrigin::RawStorage
                    && matches!(unproved.reason, RefusalReason::Unproved(_)) =>
            {
                let unestablished = Refusal {
                    reason: RefusalReason::Unestablished,
                    site: terminal_check_tables::RefusalSite::Machine(id, consumption.at),
                    source_span: None,
                    detail: format!(
                        "zeroed storage of a gated type is used before its requires holds: {}",
                        unproved.detail
                    ),
                    obligation: None,
                };
                match uses.iter_mut().find(|used| used.at == consumption.at) {
                    Some(used) if used.verdict.is_ok() => used.verdict = Err(unestablished.clone()),
                    Some(_) => {}
                    None => uses.push(crate::StorageUse {
                        at: consumption.at,
                        verdict: Err(unestablished.clone()),
                    }),
                }
                Err(unestablished)
            }
            proved => proved,
        };
        closures.push(WindowUse {
            opened_by: window.obligation,
            at: consumption.at,
            verdict,
        });
    }
    Ok(MachineDischarge {
        verdicts: settled,
        uses,
        windows: closures,
        #[cfg(any(test, feature = "test-support"))]
        weakened_joins: _weakened_joins,
        conflicts,
        counterexamples,
        branch_warnings: branch_warnings::Deferred::default(),
    })
}

/// Fills one machine's knowledge table from its lowered form: entry
/// `requires`, result equations and field-read equations, branch
/// conditions, dispatch bindings and callee guarantees.
pub(super) fn form_body_facts<'a>(
    module: &TerminalModule,
    id: MachineId,
    lowered: &TerminalMachine,
    tables: &mut MachineTables,
    types: &IdTable<ValueId, ScalarType>,
    (storage, references): (
        &places::Storage<'a>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    ),
) -> Checked<()> {
    let edge_entries = owned_cleanup::edge_entry_points(lowered, tables)?;
    // A sum holds exactly one case at each boundary its case is named at.
    for (point, after, premise) in storage.case_name_premises(tables)? {
        push_knowledge(
            tables,
            premise,
            point,
            match after {
                None => Justification::FormalType,
                Some(call) => Justification::OperationSemantics(call),
            },
        );
    }
    // Each readable record formal of the machine or of a loop head arrived
    // as a member of its type's domain, so the clauses of that type hold of
    // its entry contents, including a clause that relates several fields.
    for (block, premise) in storage.entry_type_premises(references, tables)? {
        push_knowledge(
            tables,
            premise,
            ProgramPoint::BlockEntry(block),
            Justification::FormalType,
        );
    }
    for block in &lowered.blocks {
        for operation in &block.operations {
            if let Some(equation) = result_equation(module, lowered, operation, types)? {
                push_knowledge(
                    tables,
                    equation,
                    ProgramPoint::AfterOperation(operation.id),
                    Justification::OperationSemantics(operation.id),
                );
            }
            match operation.kind {
                terminal_psi::OperationKind::PortWrite { port, value, .. } => {
                    let u16_ty = semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        16,
                    )
                    .expect("u16 is a valid integer carrier");
                    let u8_ty = semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        8,
                    )
                    .expect("u8 is a valid integer carrier");
                    push_knowledge(
                        tables,
                        Proposition::PortWritten {
                            port: ScalarTerm::integer(
                                u16_ty,
                                semantic_vocabulary::IntegerValue::Unsigned(u128::from(port)),
                            )
                            .expect("u16 port literal fits"),
                            byte: ScalarTerm::integer(
                                u8_ty,
                                semantic_vocabulary::IntegerValue::Unsigned(u128::from(value)),
                            )
                            .expect("u8 byte literal fits"),
                        },
                        ProgramPoint::AfterOperation(operation.id),
                        Justification::OperationSemantics(operation.id),
                    );
                }
                terminal_psi::OperationKind::RegisterAccess {
                    event: terminal_psi::RegisterAccessEvent::PortWrite { port, value },
                    ..
                } => {
                    let u16_ty = semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        16,
                    )
                    .expect("u16 is a valid integer carrier");
                    let u8_ty = semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        8,
                    )
                    .expect("u8 is a valid integer carrier");
                    push_knowledge(
                        tables,
                        Proposition::PortWritten {
                            port: ScalarTerm::value(port, ScalarType::Integer(u16_ty)),
                            byte: ScalarTerm::value(value, ScalarType::Integer(u8_ty)),
                        },
                        ProgramPoint::AfterOperation(operation.id),
                        Justification::OperationSemantics(operation.id),
                    );
                }
                terminal_psi::OperationKind::RegisterAccess {
                    event: terminal_psi::RegisterAccessEvent::ModelSpecificWrite { index, value },
                    ..
                } => {
                    let u32_ty = semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        32,
                    )
                    .expect("u32 is a valid integer carrier");
                    let u64_ty = semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        64,
                    )
                    .expect("u64 is a valid integer carrier");
                    push_knowledge(
                        tables,
                        Proposition::ModelSpecificWritten {
                            index: ScalarTerm::value(index, ScalarType::Integer(u32_ty)),
                            value: ScalarTerm::value(value, ScalarType::Integer(u64_ty)),
                        },
                        ProgramPoint::AfterOperation(operation.id),
                        Justification::OperationSemantics(operation.id),
                    );
                }
                _ => {}
            }
            if let terminal_psi::OperationKind::ReadScalarApplication { application } =
                operation.kind
                && let Some(result) = operation.result.scalar_ref()
                && let Some(bound) = terminal_semantics::layout_observation_bound(
                    &module.scalars.scalar_applications,
                    &ScalarTerm::Application {
                        application,
                        scalar_type: result.scalar_type,
                    },
                )
            {
                push_knowledge(
                    tables,
                    bound,
                    ProgramPoint::AfterOperation(operation.id),
                    Justification::OperationSemantics(operation.id),
                );
            }
            // A field read's result is a fresh value; what it equals comes
            // from the write log, not from the operation alone.
            if let Some(equation) = storage.read_equation(references, tables, operation)? {
                push_knowledge(
                    tables,
                    equation,
                    ProgramPoint::AfterOperation(operation.id),
                    Justification::OperationSemantics(operation.id),
                );
            }
            // Storage operations establish constraints on the specific
            // versions they observe or produce.
            for premise in storage
                .read_premises(references, tables, operation)?
                .into_iter()
                .chain(storage.returned_type_premises(references, tables, operation)?)
                .chain(storage.subslice_predicate_premises(references, tables, operation)?)
            {
                push_knowledge(
                    tables,
                    premise,
                    ProgramPoint::AfterOperation(operation.id),
                    Justification::OperationSemantics(operation.id),
                );
            }
        }
        // A conditional's condition holds on its true edge and fails on its
        // false edge. Only a block that edge alone enters is dominated by it.
        if let Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } = &block.terminator
        {
            for (edge, holds) in [(when_true.edge, true), (when_false.edge, false)] {
                push_knowledge(
                    tables,
                    Proposition::Equal(
                        ScalarTerm::value(*condition, ScalarType::Boolean),
                        ScalarTerm::Boolean(holds),
                    ),
                    edge_entries.get(edge).copied().ok_or_else(|| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            id,
                            Construct::Edge(edge),
                            "branch has no exact source edge point",
                        )
                    })?,
                    Justification::BranchCondition { edge, holds },
                );
            }
        }
    }
    // What each edge of a dispatch binds: its payload parameters, each
    // equal to what the payload leaf holds, and each under the clauses the
    // type of that storage states of it, as a payload read would be. The
    // rows hold because that edge was taken and are available on it.
    for block in &lowered.blocks {
        for (edge, selected) in storage.excluded_dispatch_cases(references, tables, block)? {
            push_knowledge(
                tables,
                Proposition::Falsehood,
                ProgramPoint::Edge(edge),
                Justification::ExcludedDispatchCase { edge, selected },
            );
        }
        let equations = storage
            .payload_equations(references, tables, block)?
            .into_iter()
            .chain(storage.dispatch_case_names(references, tables, block)?);
        let premises = storage.payload_premises(references, tables, block)?;
        for (edge, proposition) in equations.chain(
            premises
                .into_iter()
                .map(|(edge, _, premise)| (edge, premise)),
        ) {
            push_knowledge(
                tables,
                proposition,
                ProgramPoint::Edge(edge),
                Justification::DispatchBinding { edge },
            );
        }
    }
    Ok(())
}

/// Inference can strengthen a machine's entry or a callee's result. Bind those
/// clauses in the current module after installing the fixed body facts.
pub(super) fn fill_contract_facts<'a>(
    module: &TerminalModule,
    id: MachineId,
    lowered: &TerminalMachine,
    tables: &mut MachineTables,
    (storage, references): (
        &places::Storage<'a>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    ),
) -> Checked<()> {
    theorems::fill(module, id, tables, (storage, &mut *references))?;
    for (clause, proposition) in lowered.contract.requires.iter().enumerate() {
        let mut premises =
            entry_snapshot_conjuncts(proposition, &mut storage.at_entry(references, tables))
                .map_err(|unbound| unbound.refusal(id, Construct::Machine))?;
        // A clause over a shared input's cell is also stated over the input
        // itself, so a call that selects the cell with an equal value of
        // another identity reads the same term (`at_entry_over_shared_inputs`).
        // Both forms state the one clause at entry; nothing new is assumed.
        let over_inputs = entry_snapshot_conjuncts(
            proposition,
            &mut storage.at_entry_over_shared_inputs(references, tables),
        )
        .map_err(|unbound| unbound.refusal(id, Construct::Machine))?;
        for stated in over_inputs {
            if !premises.contains(&stated) {
                premises.push(stated);
            }
        }
        for stated in premises {
            push_knowledge(
                tables,
                stated,
                ProgramPoint::BlockEntry(lowered.entry),
                Justification::EntryRequirement {
                    clause: position(clause, id)?,
                },
            );
        }
    }
    let sites = call_contracts::MachineCalls::new(lowered, tables)?;
    for invocation in tables.invocations.keys().collect::<Vec<_>>() {
        let row = terminal_check_tables::row(
            &tables.invocations,
            invocation,
            id,
            Construct::Invocation(invocation),
        )?;
        if let InvocationSite::Cleanup {
            edge,
            action_ordinal,
        } = row.site
        {
            let call = sites.invocation(module, lowered, tables, row)?;
            let formals = call.structural_inputs();
            let ensures = call.contract.ensures.scalar_clauses();
            let mut inputs = storage.at_cleanup_call(
                references,
                tables,
                &row.actuals,
                formals,
                edge,
                action_ordinal,
                Construct::Invocation(invocation),
            )?;
            // Cleanup is Unit and its actual is Owned. As for an ordinary
            // owned input, guarantees denote the captured invocation inputs.
            let mut propositions = Vec::new();
            for (position, clause) in ensures {
                if let Some(bound) = returned_guarantee(clause, &mut inputs)
                    .map_err(|unbound| unbound.refusal(id, Construct::Invocation(invocation)))?
                {
                    propositions.push((position, bound));
                }
            }
            for (clause, proposition) in propositions {
                push_knowledge(
                    tables,
                    proposition,
                    ProgramPoint::AfterCleanup {
                        edge,
                        action_ordinal,
                    },
                    Justification::CalleeGuarantee {
                        invocation,
                        clause: position(clause, id)?,
                    },
                );
            }
            continue;
        }
        // A call with no normal completion is a terminator. Its callee's
        // guarantees "apply only on normal return; external exit neither
        // establishes them nor necessarily violates them"
        // (calls_and_outcomes.md), and it has no return, so it adds no
        // knowledge.
        let operation = match row.site {
            InvocationSite::Operation(operation) => operation,
            InvocationSite::InvokeNoNormal(_)
            | InvocationSite::ExternalCompletion(_)
            | InvocationSite::Cleanup { .. } => continue,
        };
        let call = sites.invocation(module, lowered, tables, row)?;
        let contract = &call.contract;
        let erased = erased_actuals(contract, call.inputs, id, invocation)?;
        // What this call returns as the selected operation a clause of
        // this machine names (`AppliedOperation`).
        let applied = match row.callee {
            Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) => tables
                .applied_operations
                .iter()
                .filter(|applied| {
                    applied.callee == callee && applied.site.is_none_or(|site| site == row.site)
                })
                .map(|applied| applied.statement.clone())
                .collect::<Vec<_>>(),
            _ => Vec::new(),
        };
        // What a sibling member of this machine's implementation ensures of
        // itself (`RealizedGuarantee`).
        let realized = match row.callee {
            Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) => tables
                .realized_guarantees
                .iter()
                .filter(|realized| realized.callee == callee)
                .map(|realized| (realized.clause, realized.statement.clone()))
                .collect::<Vec<_>>(),
            _ => Vec::new(),
        };
        let mut ensures = contract.ensures.scalar_clauses().peekable();
        if ensures.peek().is_none() && applied.is_empty() && realized.is_empty() {
            continue;
        }
        let mut returned = storage.after_call(
            references,
            tables,
            &row.actuals,
            &call,
            operation,
            Construct::Invocation(invocation),
        )?;
        // Resolve each guarantee against this invocation's retained inputs and
        // returned storage before mutating the caller's knowledge table.
        let mut propositions = Vec::new();
        for (position, clause) in ensures {
            if let Some(bound) = returned_guarantee(
                clause,
                &mut ErasedTerms {
                    terms: &erased,
                    runtime: &mut returned,
                },
            )
            .map_err(|unbound| unbound.refusal(id, Construct::Invocation(invocation)))?
            {
                propositions.push((position, bound));
            }
        }
        // An argument the statement cannot name leaves the call opaque.
        let applied = applied
            .iter()
            .filter_map(|statement| {
                substitute(
                    statement,
                    &mut ErasedTerms {
                        terms: &erased,
                        runtime: &mut returned,
                    },
                )
                .ok()
            })
            .collect::<Vec<_>>();
        // A clause the call's actuals cannot name leaves it unused.
        let realized = realized
            .iter()
            .filter_map(|(clause, statement)| {
                returned_guarantee(
                    statement,
                    &mut ErasedTerms {
                        terms: &erased,
                        runtime: &mut returned,
                    },
                )
                .ok()
                .flatten()
                .map(|proposition| (*clause, proposition))
            })
            .collect::<Vec<_>>();
        for (clause, proposition) in propositions {
            push_knowledge(
                tables,
                proposition,
                ProgramPoint::AfterOperation(operation),
                Justification::CalleeGuarantee {
                    invocation,
                    clause: position(clause, id)?,
                },
            );
        }
        for proposition in applied {
            push_knowledge(
                tables,
                proposition,
                ProgramPoint::AfterOperation(operation),
                Justification::CallCongruence { invocation },
            );
        }
        for (clause, proposition) in realized {
            push_knowledge(
                tables,
                proposition,
                ProgramPoint::AfterOperation(operation),
                Justification::RealizationGuarantee { invocation, clause },
            );
        }
    }

    Ok(())
}
