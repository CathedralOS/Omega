// Checks one prepared machine end to end: populates body and contract facts, discharges obligations, and tracks storage uses and invariant windows.

use super::goals::{
    SealHintMode, decide_case_goal, decide_identity, decide_indexed, decide_indexed_discharged,
    goal, unproved_conservation,
};
use super::knowledge_index::KnowledgeIndex;
use super::preparation::{ModuleCheckContext, PreparedMachine, with_prepared_machine};
use super::substitution::{
    ErasedTerms, entry_snapshot_conjuncts, erased_actuals, position, published, push_knowledge,
    result_equation, returned_guarantee, semantics_refusal, substitute,
};
use super::{
    DischargeRetention, Discharged, MachineDischarge, TargetCondition, WindowUse, refusal,
    terminal_machine,
};
use crate::calls::call_contracts;
use crate::control_flow::rankings;
use crate::obligations::{formation, minted};
use crate::proofs::{equality, laws, membership_tests, theorems};
use crate::prove;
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

// Amortize scheduling and scratch initialization over several independent
// proofs. Small chunks let idle workers take expensive tails of arithmetic chains.
pub(super) const MIN_PARALLEL_OPERATIONS: usize = 128;
const OPERATIONS_PER_BATCH: usize = 8;

#[derive(Clone)]
struct DeferredObligation {
    index: usize,
    obligation: ObligationId,
    point: ProgramPoint,
    goal: Proposition,
    mode: SealHintMode,
}

type DeferredVerdict = (
    usize,
    Checked<(Discharged, Option<terminal_codec::ObligationEvidenceSeal>)>,
);

/// Run a bounded window of independent searches with the same initial budget.
/// Publish only the serially valid prefix, including the batch that first
/// exhausted its allowance. The caller checks any remaining suffix in order.
fn check_operation_batches<Operation: Sync, Output: Send>(
    operations: &[Operation],
    activity: &mut ProofSearchActivity,
    check: impl Fn(&[Operation], &mut ProofSearchActivity) -> Output + Sync,
    mut publish: impl FnMut(Output),
) -> usize {
    use worker_budget::prelude::*;
    let mut committed = 0;
    // Each participating worker retains proof scratch. Bound that footprint
    // even on wide hosts, and divide a costly tail across workers by dealing
    // consecutive batches to different jobs.
    let workers = worker_budget::current_workers().min(3);
    let window_size = OPERATIONS_PER_BATCH * workers * 16;
    for window in operations.chunks(window_size) {
        if activity.exhausted_steps() != 0 {
            break;
        }
        let mut batches: Vec<_> = (0..workers)
            .into_par_iter()
            .flat_map(|worker| {
                window
                    .chunks(OPERATIONS_PER_BATCH)
                    .enumerate()
                    .skip(worker)
                    .step_by(workers)
                    .map(|(index, chunk)| {
                        let mut local = activity.continuation();
                        let output = check(chunk, &mut local);
                        (index, chunk.len(), local, output)
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
        batches.sort_unstable_by_key(|batch| batch.0);
        for (_, count, mut local, output) in batches {
            if activity.exhausted_steps() == 0 {
                activity.merge(local);
                publish(output);
                committed += count;
            } else {
                // Account for discarded work without charging the next goal.
                activity.record_continuation_work(&mut local);
            }
        }
    }
    committed
}

pub(super) fn machine(
    formed: formation::FormedModule<'_>,
    owned_formed: Option<Checked<crate::FormedMachine>>,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    id: MachineId,
    tables: &mut MachineTables,
    unreached: &[ValueId],
    call_witnesses: &[prove::CallResultWitness],
    carried: Option<&Carried<'_>>,
    branches: &[terminal_check_tables::program::Branch],
    law_instances: equality::LawScope<'_>,
    proved: &[(MachineId, &laws::LawJudgment)],
    empty_contracts: &terminal_semantics::inhabitation::TerminalContracts<'_>,
    summaries: &ModuleCheckContext<'_, '_>,
    borrow_ends: Option<&[(EdgeId, PlaceId)]>,
    retention: DischargeRetention,
    allow_nested_parallel: bool,
    proof_hints: Option<super::MachineProofHints<'_>>,
    body_storage: Option<super::PassOneBodyStorageFlow<'_>>,
    precomputed_conditions: Option<super::PrecomputedMachineConditions>,
    reuse_loans: bool,
    activity: &mut ProofSearchActivity,
    monitor: &mut crate::reports::slow_check::MachineGuard,
) -> Checked<MachineDischarge> {
    let module = formed.source();
    terminal_machine(&module.machines, id, id)?;
    if !tables.knowledge.is_empty() {
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Machine,
            "knowledge rows already present",
        ));
    }
    monitor.set_subphase("prepare_machine", 0);
    let (prepared, mut discharge) = with_prepared_machine(
        formed,
        owned_formed,
        None,
        body_storage,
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
                call_witnesses,
                carried,
                law_instances,
                proved,
                empty_contracts,
                borrow_ends,
                retention,
                allow_nested_parallel,
                proof_hints,
                precomputed_conditions,
                reuse_loans,
                activity,
                monitor,
            )
        },
    )?;
    if !branches.is_empty() && retention.retains_branch_warnings() {
        discharge.branch_warnings =
            branch_warnings::Deferred::new(prepared.structure.branch_inputs.clone());
    }
    Ok(discharge)
}

/// `analyses` belongs to `prepared`'s module (`finish_discharge` verifies this),
/// so checks below reuse the module's shared descriptor analyses.
fn check_prepared_machine(
    mut prepared: PreparedMachine<'_, '_>,
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    tables: &mut MachineTables,
    unreached: &[ValueId],
    call_witnesses: &[prove::CallResultWitness],
    carried: Option<&Carried<'_>>,
    law_instances: equality::LawScope<'_>,
    proved: &[(MachineId, &laws::LawJudgment)],
    empty_contracts: &terminal_semantics::inhabitation::TerminalContracts<'_>,
    borrow_ends: Option<&[(EdgeId, PlaceId)]>,
    retention: DischargeRetention,
    allow_nested_parallel: bool,
    proof_hints: Option<super::MachineProofHints<'_>>,
    precomputed_conditions: Option<super::PrecomputedMachineConditions>,
    reuse_loans: bool,
    activity: &mut ProofSearchActivity,
    monitor: &mut crate::reports::slow_check::MachineGuard,
) -> Checked<MachineDischarge> {
    fn seal_hint_mode(
        retention: DischargeRetention,
        tables: &MachineTables,
        obligation: ObligationId,
        kind: &ObligationKind,
    ) -> SealHintMode {
        match retention {
            DischargeRetention::RetainAll => SealHintMode::Retained,
            DischargeRetention::ReleaseProofEvidence {
                fact_accounting: crate::FactAccountingMode::AccountPublicationBoundary,
                ..
            } => SealHintMode::Retained,
            DischargeRetention::ReleaseProofEvidence {
                seal_operations: false,
                ..
            } => SealHintMode::None,
            DischargeRetention::ReleaseProofEvidence {
                seal_operations: true,
                fact_accounting: crate::FactAccountingMode::Disabled,
                ..
            } => match kind {
                ObligationKind::OperationSafety { .. } => SealHintMode::OperationSafety,
                ObligationKind::CollectionRequirement { contract, .. } => {
                    if tables
                        .collection_contracts
                        .get(*contract)
                        .is_some_and(|row| row.terminal_obligation == Some(obligation))
                    {
                        SealHintMode::CollectionRequirement
                    } else {
                        SealHintMode::None
                    }
                }
                ObligationKind::Claim { .. }
                | ObligationKind::Loan { .. }
                | ObligationKind::RestorationWindow { .. }
                | ObligationKind::DomainDebt { .. }
                | ObligationKind::EstablishmentDebt { .. }
                | ObligationKind::ExecutableMembership { .. }
                | ObligationKind::IrrefutableCase { .. }
                | ObligationKind::IntegerWidthPositive { .. }
                | ObligationKind::RecordIndexCompatibility { .. }
                | ObligationKind::TheoremRequirement { .. }
                | ObligationKind::CallRequirement { .. }
                | ObligationKind::AssemblyInstructionContract { .. }
                | ObligationKind::DataDomain { .. }
                | ObligationKind::ArrivalInvariant { .. }
                | ObligationKind::NormalGuarantee { .. }
                | ObligationKind::PublishedGuarantee { .. }
                | ObligationKind::CrashCoverage { .. }
                | ObligationKind::WellFoundedness { .. }
                | ObligationKind::RankComparison { .. } => SealHintMode::None,
            },
        }
    }

    fn keep_proof_evidence(
        retention: DischargeRetention,
        tables: &MachineTables,
        obligation: ObligationId,
        kind: &ObligationKind,
    ) -> bool {
        match retention {
            DischargeRetention::RetainAll => true,
            DischargeRetention::ReleaseProofEvidence {
                fact_accounting: crate::FactAccountingMode::AccountPublicationBoundary,
                ..
            } => true,
            DischargeRetention::ReleaseProofEvidence {
                seal_operations: false,
                ..
            } => false,
            DischargeRetention::ReleaseProofEvidence {
                seal_operations: true,
                ..
            } => match kind {
                ObligationKind::OperationSafety { .. } => true,
                ObligationKind::CollectionRequirement { contract, .. } => tables
                    .collection_contracts
                    .get(*contract)
                    .is_some_and(|row| row.terminal_obligation == Some(obligation)),
                ObligationKind::Claim { .. }
                | ObligationKind::Loan { .. }
                | ObligationKind::RestorationWindow { .. }
                | ObligationKind::DomainDebt { .. }
                | ObligationKind::EstablishmentDebt { .. }
                | ObligationKind::ExecutableMembership { .. }
                | ObligationKind::IrrefutableCase { .. }
                | ObligationKind::IntegerWidthPositive { .. }
                | ObligationKind::RecordIndexCompatibility { .. }
                | ObligationKind::TheoremRequirement { .. }
                | ObligationKind::CallRequirement { .. }
                | ObligationKind::AssemblyInstructionContract { .. }
                | ObligationKind::DataDomain { .. }
                | ObligationKind::ArrivalInvariant { .. }
                | ObligationKind::NormalGuarantee { .. }
                | ObligationKind::PublishedGuarantee { .. }
                | ObligationKind::CrashCoverage { .. }
                | ObligationKind::WellFoundedness { .. }
                | ObligationKind::RankComparison { .. } => false,
            },
        }
    }
    let mut decided: Vec<Option<Checked<Discharged>>> =
        (0..tables.obligations.len()).map(|_| None).collect();
    let mut reused_seals: Vec<terminal_codec::ObligationEvidenceSeal> = Vec::new();
    let verified_goals = super::goals::VerifiedGoalTable::default();
    let (module, id) = (prepared.module, prepared.id);
    // Verify the Pass 1 `PropositionContext` once per machine instead of
    // re-running full structural equality on every arrival and obligation.
    let proof_hints = match proof_hints {
        Some(super::MachineProofHints::Reuse { hints, .. })
            if !hints.context_matches(prepared.context) =>
        {
            None
        }
        other => other,
    };
    if let Some(super::MachineProofHints::Capture(sink)) = proof_hints
        && let Ok(mut guard) = sink.lock()
    {
        guard.context = Some(prepared.context.clone());
    }
    monitor.set_subphase("membership_tests", tables.knowledge.len());
    for (index, verdict) in membership_tests::judge(analyses, id, prepared.graph, tables)? {
        decided[index] = Some(verdict);
    }
    // Check declared block invariants and inferred join predicates on every arrival
    // before using them downstream (`fact_validity.md`).
    monitor.set_subphase("check_joins", tables.knowledge.len());
    let mut counterexamples = Vec::new();
    let release_proofs = matches!(
        retention,
        DischargeRetention::ReleaseProofEvidence {
            fact_accounting: crate::FactAccountingMode::Disabled,
            ..
        }
    );
    let (_weakened_joins, reusable_knowledge) = prepared.check_joins(
        tables,
        Some(super::preparation::JoinDecisions {
            verdicts: &mut decided,
            release_proofs,
        }),
        Some(&mut counterexamples),
        unreached,
        law_instances,
        allow_nested_parallel,
        proof_hints,
        Some(&verified_goals),
        activity,
    )?;
    monitor.set_subphase("loans", tables.knowledge.len());
    if release_proofs {
        for slot in &mut decided {
            if matches!(slot, Some(Ok(Discharged::ProofEvidence(_)))) {
                *slot = Some(Ok(Discharged::Verified));
            }
        }
    }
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
    // Check proof goals first, then decide published guarantees from exit verdicts.
    // Specialized machines reuse carried proofs from their generic form (`discharge_carrying`).
    let carrier = carried.and_then(|carried| carried.carrier(tables, lowered, module));
    // Layout substitution can walk the callee graph. The layout pass emits
    // conditions and errors only for clauses zipped with requirement IDs.
    // Include terminator and cleanup calls via the module iterator.
    let has_call_requirements = lowered
        .module_invocations()
        .any(|call| !call.inputs.requirement_obligations.is_empty())
        || lowered
            .boundary_invocations()
            .any(|call| !call.requirement_obligations.is_empty());
    let conditions = if let Some(precomputed) = precomputed_conditions {
        precomputed
    } else {
        let layout_calls_vec = if has_call_requirements {
            terminal_semantics::layout_call_conditions_in(analyses, lowered).map_err(|detail| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Machine,
                    detail,
                )
            })?
        } else {
            Vec::new()
        };
        let return_conditions = terminal_semantics::layout_return_conditions_in(analyses, lowered)
            .map_err(|detail| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Machine,
                    detail,
                )
            })?;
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
        super::PrecomputedMachineConditions::new(
            layout_calls_vec,
            return_conditions,
            content_returns,
        )
    };
    let layout_calls_slice: &[(ObligationId, terminal_psi::ScalarPredicateCondition)] =
        if has_call_requirements {
            conditions.layout_calls.as_ref()
        } else {
            &[]
        };
    let return_conditions = conditions.layout_returns.as_ref();
    let content_returns = conditions.content_returns.as_ref();
    let mut layout_conditions = layout_calls_slice.iter().peekable();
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
    let mut knowledge = match reusable_knowledge {
        Some(index) => index,
        None => KnowledgeIndex::checkout_from(&mut activity.scratch, graph, tables)?,
    };
    // Loan checking can use index proofs here; lifetime, access, and backing stay structural.
    let (lent, conflicts) = if reuse_loans {
        let lent = tables
            .obligations
            .iter()
            .filter_map(|(obligation, row)| {
                matches!(row.kind, ObligationKind::Loan { .. }).then_some((obligation, Ok(())))
            })
            .collect();
        (lent, Vec::new())
    } else {
        storage.loans_with_index_proof(
            references,
            analyses,
            tables,
            borrow_ends,
            &mut super::goals::StorageIndexOracle::new(
                super::goals::DecisionContext {
                    context,
                    graph,
                    tables,
                    knowledge: &mut knowledge,
                    id,
                    activity,
                    proof_hints: None,
                    verified_goals: Some(&verified_goals),
                },
                Construct::Machine,
            ),
        )?
    };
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
    // Keep the established deferral order even for machines that will run
    // serially. Dependent goals must still be decided as they are formed.
    const DEFER_THRESHOLD: usize = 16;
    let can_defer = (allow_nested_parallel || tables.obligations.len() >= DEFER_THRESHOLD)
        && worker_budget::current_workers() > 1
        && activity.has_constant_search_budget()
        && carrier.is_none()
        && !has_call_congruence
        && !identity_known;
    let mut deferred = Vec::new();
    let mut deferred_target_ranges: Vec<(
        usize,
        ObligationId,
        terminal_semantics::TargetScalarRange,
    )> = Vec::new();
    monitor.set_subphase("obligations", tables.knowledge.len());
    for (index, (obligation, row)) in tables.obligations.iter().enumerate() {
        if decided[index].is_some() {
            continue;
        }
        if let ObligationKind::PublishedGuarantee { .. } = row.kind {
            continue;
        }
        // A clause stated over a closed member's call as written is decided
        // with the same clause unfolded to the call's body, below.
        if let ObligationKind::NormalGuarantee { clause, .. } = row.kind
            && tables
                .restated_ensures
                .iter()
                .any(|(written, _)| *written == clause)
        {
            continue;
        }
        if let ObligationKind::WellFoundedness { component } = row.kind {
            decided[index] = Some(
                rankings::well_founded(lowered, ranking_bindings, obligation, component)
                    .map(|ranking| Discharged::FiniteIntegerRanking(std::sync::Arc::new(ranking))),
            );
            continue;
        }
        if matches!(row.kind, ObligationKind::RankComparison { .. })
            && let Some(super::MachineProofHints::Reuse {
                hints,
                allow_collection_seal_reuse: true,
                use_settled_joins: true,
                ..
            }) = proof_hints
            && hints
                .settled_preserving
                .as_deref()
                .is_some_and(|ids| ids.binary_search(&obligation).is_ok())
        {
            decided[index] = Some(Err(refusal(
                RefusalReason::Unproved(terminal_check_tables::UnprovedCause::NoDerivation),
                id,
                Construct::Obligation(obligation),
                "prior pass settled this rank edge to preserving",
            )));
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
            decided[index] = Some(Ok(Discharged::TargetCondition(std::sync::Arc::new(
                TargetCondition::Predicate(condition.clone()),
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
            // Prefer a target-independent proof from relational facts in scope;
            // fall back to the coarse interval target condition only when the
            // ordinary prover cannot discharge the operation without layout values.
            deferred_target_ranges.push((index, obligation, range));
        }
        if let ObligationKind::NormalGuarantee { clause, .. } = row.kind
            && let Ok(index_in_returns) =
                content_returns.binary_search_by_key(&(clause as usize), |&(ordinal, _)| ordinal)
        {
            decided[index] = Some(Ok(Discharged::ConservedContent(std::sync::Arc::clone(
                &content_returns[index_in_returns].1,
            ))));
            continue;
        }
        // A proof for the body's clause cannot establish a different public contract.
        if let ObligationKind::NormalGuarantee { clause, .. } = row.kind
            && tables.has_body_law_contract
            && let Some((_, law)) = proved.iter().find(|(_, law)| law.clause == clause)
        {
            decided[index] = Some(Ok(Discharged::Law(std::sync::Arc::new((*law).clone()))));
            continue;
        }
        let formed_goal = {
            let mut goal_ctx = super::goals::GoalBuildContext {
                module,
                lowered,
                storage,
                references,
                id,
                tables,
                types,
                ranking_bindings,
                join_predicates: None,
            };
            goal(&mut goal_ctx, obligation, &row.kind)
        };
        // A guarantee about a payload a return cannot hold, such as a field
        // of `Ok` on a return of `Err`, has no term there. When the facts
        // at that return are contradictory, no execution reaches it, and
        // the proof evidence of `Falsehood` discharges the guarantee there.
        if let (
            ObligationKind::CrashCoverage {
                site: terminal_check_tables::obligations::CrashSite::Operation(operation),
                cause: semantic_vocabulary::CrashCause::Trap,
            },
            Err(refused),
        ) = (&row.kind, &formed_goal)
            && matches!(refused.reason, RefusalReason::Unsupported)
        {
            let disabled_guards: Vec<Proposition> = tables
                .cpu_obligations
                .iter()
                .filter_map(|&(site, feature, policy)| {
                    (site == *operation
                        && policy == language_core::cpu_features::CpuFeaturePolicy::Disabled)
                        .then_some(Proposition::CpuSupports(feature))
                })
                .collect();
            if !disabled_guards.is_empty() {
                let guard_goal = if disabled_guards.len() == 1 {
                    disabled_guards[0].clone()
                } else {
                    Proposition::Conjunction(disabled_guards)
                };
                if let Ok(proved_guard) = decide_indexed(
                    &mut super::goals::DecisionContext {
                        context,
                        graph,
                        tables,
                        knowledge: &mut knowledge,
                        id,
                        activity,
                        proof_hints,
                        verified_goals: Some(&verified_goals),
                    },
                    super::goals::ObligationTarget {
                        obligation,
                        point: row.created_at,
                        goal: guard_goal,
                        unreached,
                    },
                    call_witnesses,
                    None,
                ) {
                    decided[index] = Some(Ok(
                        if keep_proof_evidence(retention, tables, obligation, &row.kind) {
                            Discharged::ProofEvidence(std::sync::Arc::new(proved_guard))
                        } else {
                            Discharged::Verified
                        },
                    ));
                    continue;
                }
            }
        }
        if let (ObligationKind::NormalGuarantee { .. }, Err(refused)) = (&row.kind, &formed_goal)
            && matches!(refused.reason, RefusalReason::Unproved(_))
            && let Ok(unreachable) = decide_indexed(
                &mut super::goals::DecisionContext {
                    context,
                    graph,
                    tables,
                    knowledge: &mut knowledge,
                    id,
                    activity,
                    proof_hints,
                    verified_goals: Some(&verified_goals),
                },
                super::goals::ObligationTarget {
                    obligation,
                    point: row.created_at,
                    goal: Proposition::Falsehood,
                    unreached,
                },
                call_witnesses,
                None,
            )
        {
            decided[index] = Some(Ok(
                if keep_proof_evidence(retention, tables, obligation, &row.kind) {
                    Discharged::ProofEvidence(std::sync::Arc::new(unreachable))
                } else {
                    Discharged::Verified
                },
            ));
            continue;
        }
        // Check a call's `DataDomain` after the call (`AfterOperation`) so callee `ensures`
        // can prove restoration. Entry `CallRequirement` checks still run before the call.
        let discharge_point = match row.kind {
            ObligationKind::DataDomain { operation, .. }
                if tables
                    .invocations
                    .values()
                    .any(|invocation| invocation.site == InvocationSite::Operation(operation)) =>
            {
                ProgramPoint::AfterOperation(operation)
            }
            ObligationKind::Claim { .. }
            | ObligationKind::Loan { .. }
            | ObligationKind::RestorationWindow { .. }
            | ObligationKind::DomainDebt { .. }
            | ObligationKind::EstablishmentDebt { .. }
            | ObligationKind::ExecutableMembership { .. }
            | ObligationKind::IrrefutableCase { .. }
            | ObligationKind::IntegerWidthPositive { .. }
            | ObligationKind::RecordIndexCompatibility { .. }
            | ObligationKind::TheoremRequirement { .. }
            | ObligationKind::CallRequirement { .. }
            | ObligationKind::CollectionRequirement { .. }
            | ObligationKind::OperationSafety { .. }
            | ObligationKind::AssemblyInstructionContract { .. }
            | ObligationKind::DataDomain { .. }
            | ObligationKind::ArrivalInvariant { .. }
            | ObligationKind::NormalGuarantee { .. }
            | ObligationKind::PublishedGuarantee { .. }
            | ObligationKind::CrashCoverage { .. }
            | ObligationKind::WellFoundedness { .. }
            | ObligationKind::RankComparison { .. } => row.created_at,
        };
        let formed_goal = match formed_goal {
            Ok(goal)
                if can_defer
                    && !matches!(&goal, Proposition::DeclarationIdentity(clause) if !clause.is_float_meaning())
                    && !super::contains_non_integer_declaration_identity(&goal) =>
            {
                deferred.push(DeferredObligation {
                    index,
                    obligation,
                    point: discharge_point,
                    goal,
                    mode: seal_hint_mode(retention, tables, obligation, &row.kind),
                });
                continue;
            }
            other => other,
        };
        let verdict = formed_goal.and_then(|goal| {
            let expansion_terms = activity.index_expansion_terms();
            let seal_mode = seal_hint_mode(retention, tables, obligation, &row.kind);
            let mut certify = |goal| {
                let (discharged, maybe_seal) = decide_indexed_discharged(
                    &mut super::goals::DecisionContext {
                        context,
                        graph,
                        tables,
                        knowledge: &mut knowledge,
                        id,
                        activity,
                        proof_hints,
                        verified_goals: Some(&verified_goals),
                    },
                    super::goals::ObligationTarget {
                        obligation,
                        point: discharge_point,
                        goal,
                        unreached,
                    },
                    call_witnesses,
                    Some(&mut counterexamples),
                    seal_mode,
                )?;
                if let Some(seal) = maybe_seal {
                    reused_seals.push(seal);
                }
                Ok(discharged)
            };
            if let Proposition::DeclarationIdentity(clause) = &goal
                && !clause.is_float_meaning()
            {
                if let Some(carried) = carried
                    && matches!(row.kind, ObligationKind::RecordIndexCompatibility { .. })
                    && let Some(judgment) =
                        carried.index_identity(tables, &row.kind, clause, lowered, module)
                {
                    return Ok(judgment);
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
                        .map(|judgment| Discharged::Identity(std::sync::Arc::new(judgment)))
                    }
                    ObligationKind::Claim { .. }
                    | ObligationKind::Loan { .. }
                    | ObligationKind::RestorationWindow { .. }
                    | ObligationKind::DomainDebt { .. }
                    | ObligationKind::EstablishmentDebt { .. }
                    | ObligationKind::ExecutableMembership { .. }
                    | ObligationKind::IrrefutableCase { .. }
                    | ObligationKind::IntegerWidthPositive { .. }
                    | ObligationKind::RecordIndexCompatibility { .. }
                    | ObligationKind::TheoremRequirement { .. }
                    | ObligationKind::CallRequirement { .. }
                    | ObligationKind::CollectionRequirement { .. }
                    | ObligationKind::OperationSafety { .. }
                    | ObligationKind::AssemblyInstructionContract { .. }
                    | ObligationKind::DataDomain { .. }
                    | ObligationKind::ArrivalInvariant { .. }
                    | ObligationKind::PublishedGuarantee { .. }
                    | ObligationKind::CrashCoverage { .. }
                    | ObligationKind::WellFoundedness { .. }
                    | ObligationKind::RankComparison { .. } => equality::discharge(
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
                    .map(|judgment| Discharged::Identity(std::sync::Arc::new(judgment))),
                });
            }
            if matches!(goal, Proposition::Conjunction(_))
                && super::contains_non_integer_declaration_identity(&goal)
            {
                let (identity_clauses, mut other_parts) =
                    super::split_mixed_identity_conjunction(&goal);
                let mut proof_evidence = Vec::new();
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
                            .map(|judgment| Discharged::Identity(std::sync::Arc::new(judgment)))
                        }
                        ObligationKind::Claim { .. }
                        | ObligationKind::Loan { .. }
                        | ObligationKind::RestorationWindow { .. }
                        | ObligationKind::DomainDebt { .. }
                        | ObligationKind::EstablishmentDebt { .. }
                        | ObligationKind::ExecutableMembership { .. }
                        | ObligationKind::IrrefutableCase { .. }
                        | ObligationKind::IntegerWidthPositive { .. }
                        | ObligationKind::RecordIndexCompatibility { .. }
                        | ObligationKind::TheoremRequirement { .. }
                        | ObligationKind::CallRequirement { .. }
                        | ObligationKind::CollectionRequirement { .. }
                        | ObligationKind::OperationSafety { .. }
                        | ObligationKind::AssemblyInstructionContract { .. }
                        | ObligationKind::DataDomain { .. }
                        | ObligationKind::ArrivalInvariant { .. }
                        | ObligationKind::PublishedGuarantee { .. }
                        | ObligationKind::CrashCoverage { .. }
                        | ObligationKind::WellFoundedness { .. }
                        | ObligationKind::RankComparison { .. } => equality::discharge(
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
                        .map(|judgment| Discharged::Identity(std::sync::Arc::new(judgment))),
                    })?;
                    match discharged {
                        Discharged::Identity(judgment) => {
                            identities.push(std::sync::Arc::unwrap_or_clone(judgment));
                        }
                        Discharged::ProofEvidence(evidence) => {
                            proof_evidence.push(std::sync::Arc::unwrap_or_clone(evidence));
                        }
                        other @ Discharged::RetainedMembership
                        | other @ Discharged::SpecializedIndex(_)
                        | other @ Discharged::Identities(_)
                        | other @ Discharged::MixedConjunction(_)
                        | other @ Discharged::ConservedContent(_)
                        | other @ Discharged::Law(_)
                        | other @ Discharged::TargetCondition(_)
                        | other @ Discharged::EveryExit(_)
                        | other @ Discharged::Window(_)
                        | other @ Discharged::Preserved
                        | other @ Discharged::Lent
                        | other @ Discharged::FiniteIntegerRanking(_)
                        | other @ Discharged::Verified => return Ok(other),
                    }
                }
                if !other_parts.is_empty() {
                    let scalar_goal = if other_parts.len() == 1 {
                        other_parts.remove(0)
                    } else {
                        Proposition::Conjunction(other_parts)
                    };
                    if let Discharged::ProofEvidence(evidence) = certify(scalar_goal)? {
                        proof_evidence.push(std::sync::Arc::unwrap_or_clone(evidence));
                    }
                }
                return Ok(Discharged::MixedConjunction(std::sync::Arc::new(
                    crate::MixedConjunction {
                        proof_evidence: std::sync::Arc::from(proof_evidence),
                        identities: std::sync::Arc::from(identities),
                    },
                )));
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
                return Ok(Discharged::ProofEvidence(std::sync::Arc::new(evidence)));
            }
            // Map boolean results of user comparisons back to equality over the call
            // (`contracts.md#equality-bridges-and-comparison-facts`): `v` is `v == true`,
            // `!v` is `v == false`.
            let truth = match &goal {
                Proposition::Equal(left, right) => Some((left.clone(), right.clone())),
                Proposition::Implication {
                    premise,
                    conclusion,
                } if **conclusion == Proposition::Falsehood => match &**premise {
                    Proposition::Equal(left, ScalarTerm::Boolean(true)) => {
                        Some((left.clone(), ScalarTerm::Boolean(false)))
                    }
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::Equal(..)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_)
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => None,
                },
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => None,
            };
            let boolean = |term: ScalarTerm| ClauseValue {
                carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
                operand: ClauseOperand::Scalar(term),
            };
            // Built-in integer and `bool` equalities follow from operand identity
            // (`contracts.md`); synthesized record comparisons check each field in turn.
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
                // Two Booleans are equal iff they are identical.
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
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => None,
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
                    part @ Proposition::Truth
                    | part @ Proposition::Falsehood
                    | part @ Proposition::Atom(_)
                    | part @ Proposition::CpuSupports(_)
                    | part @ Proposition::Equal(..)
                    | part @ Proposition::LessThan(..)
                    | part @ Proposition::LessOrEqual(..)
                    | part @ Proposition::IntegerMathEqual(..)
                    | part @ Proposition::IntegerMathLessThan(..)
                    | part @ Proposition::IntegerMathLessOrEqual(..)
                    | part @ Proposition::IeeeFloatComparison { .. }
                    | part @ Proposition::ScalarIeeeFloatComparison { .. }
                    | part @ Proposition::StructuralCaseMembership { .. }
                    | part @ Proposition::Disjunction(_)
                    | part @ Proposition::Implication { .. }
                    | part @ Proposition::ContentConservation(_)
                    | part @ Proposition::FloatIntegerConversion(_)
                    | part @ Proposition::IeeeFloatIntegerExact { .. }
                    | part @ Proposition::IntegerIeeeFloatExact { .. }
                    | part @ Proposition::DeclarationIdentity(_)
                    | part @ Proposition::IsMere(_)
                    | part @ Proposition::Squash(_)
                    | part @ Proposition::Boxed(_)
                    | part @ Proposition::Universal { .. }
                    | part @ Proposition::PortWritten { .. }
                    | part @ Proposition::ModelSpecificWritten { .. } => {
                        identical_truth(part).into_iter().collect()
                    }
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
                            ObligationKind::Claim { .. }
                            | ObligationKind::Loan { .. }
                            | ObligationKind::RestorationWindow { .. }
                            | ObligationKind::DomainDebt { .. }
                            | ObligationKind::EstablishmentDebt { .. }
                            | ObligationKind::ExecutableMembership { .. }
                            | ObligationKind::IrrefutableCase { .. }
                            | ObligationKind::IntegerWidthPositive { .. }
                            | ObligationKind::RecordIndexCompatibility { .. }
                            | ObligationKind::TheoremRequirement { .. }
                            | ObligationKind::CallRequirement { .. }
                            | ObligationKind::CollectionRequirement { .. }
                            | ObligationKind::OperationSafety { .. }
                            | ObligationKind::AssemblyInstructionContract { .. }
                            | ObligationKind::DataDomain { .. }
                            | ObligationKind::ArrivalInvariant { .. }
                            | ObligationKind::PublishedGuarantee { .. }
                            | ObligationKind::CrashCoverage { .. }
                            | ObligationKind::WellFoundedness { .. }
                            | ObligationKind::RankComparison { .. } => equality::discharge(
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
                        Ok([identity]) => Discharged::Identity(std::sync::Arc::new(identity)),
                        Err(identities) => Discharged::Identities(std::sync::Arc::from(identities)),
                    })
                }
                decided => decided,
            }
        });
        decided[index] = Some(verdict);
    }
    let check_deferred = |item: DeferredObligation,
                          knowledge: &mut KnowledgeIndex,
                          activity: &mut ProofSearchActivity,
                          proof_hints: Option<super::MachineProofHints<'_>>,
                          counterexamples: &mut Vec<_>| {
        let verdict = decide_indexed_discharged(
            &mut super::goals::DecisionContext {
                context,
                graph,
                tables,
                knowledge,
                id,
                activity,
                proof_hints,
                verified_goals: Some(&verified_goals),
            },
            super::goals::ObligationTarget {
                obligation: item.obligation,
                point: item.point,
                goal: item.goal,
                unreached,
            },
            call_witnesses,
            Some(counterexamples),
            item.mode,
        );
        (item.index, verdict)
    };
    let mut record = |(index, verdict): DeferredVerdict| {
        decided[index] = Some(verdict.map(|(discharged, maybe_seal)| {
            if let Some(seal) = maybe_seal {
                reused_seals.push(seal);
            }
            discharged
        }));
    };
    // Sealed operations never read or populate the cache of verified-only
    // goals. Keep their hints, counterexamples and seals private until commit.
    let committed = if allow_nested_parallel
        && deferred.len() >= MIN_PARALLEL_OPERATIONS
        && deferred
            .iter()
            .all(|item| item.mode == SealHintMode::OperationSafety)
    {
        let shared = knowledge.shared_handle();
        check_operation_batches(
            &deferred,
            activity,
            |chunk, local| {
                let mut scratch = KnowledgeIndex::from_shared(shared.clone());
                let mut examples = Vec::new();
                let capture = Default::default();
                let hints = match proof_hints {
                    Some(super::MachineProofHints::Capture(_)) => {
                        Some(super::MachineProofHints::Capture(&capture))
                    }
                    other => other,
                };
                let results: Vec<_> = chunk
                    .iter()
                    .cloned()
                    .map(|item| check_deferred(item, &mut scratch, local, hints, &mut examples))
                    .collect();
                (
                    results,
                    examples,
                    capture
                        .into_inner()
                        .expect("private proof hints")
                        .proof_hints,
                )
            },
            |(results, examples, hints)| {
                counterexamples.extend(examples);
                if let Some(super::MachineProofHints::Capture(sink)) = proof_hints
                    && let Ok(mut guard) = sink.lock()
                {
                    guard.proof_hints.extend(hints);
                }
                results.into_iter().for_each(&mut record);
            },
        )
    } else {
        0
    };
    for item in deferred.into_iter().skip(committed) {
        record(check_deferred(
            item,
            &mut knowledge,
            activity,
            proof_hints,
            &mut counterexamples,
        ));
    }
    for (index, obligation, range) in deferred_target_ranges {
        if matches!(
            decided[index],
            Some(Err(ref refused)) if matches!(refused.reason, RefusalReason::Unproved(_))
        ) {
            counterexamples.retain(|(entry, _)| *entry != obligation);
            decided[index] = Some(Ok(Discharged::TargetCondition(std::sync::Arc::new(
                TargetCondition::Range(range),
            ))));
        }
    }
    let prior_rank_failures: Vec<(usize, ObligationId)> =
        if matches!(proof_hints, Some(super::MachineProofHints::Capture(_))) {
            tables
                .obligations
                .iter()
                .enumerate()
                .filter_map(|(index, (obligation, row))| {
                    (matches!(row.kind, ObligationKind::RankComparison { .. })
                        && matches!(&decided[index], Some(Err(_))))
                    .then_some((index, obligation))
                })
                .collect()
        } else {
            Vec::new()
        };
    rankings::settle_comparisons(
        lowered,
        ranking_bindings,
        &mut decided,
        |obligation, edge, goal| {
            decide_indexed(
                &mut super::goals::DecisionContext {
                    context,
                    graph,
                    tables,
                    knowledge: &mut knowledge,
                    id,
                    activity,
                    proof_hints,
                    verified_goals: Some(&verified_goals),
                },
                super::goals::ObligationTarget {
                    obligation,
                    point: ProgramPoint::Edge(edge),
                    goal,
                    unreached,
                },
                call_witnesses,
                Some(&mut counterexamples),
            )
        },
    )?;
    if !prior_rank_failures.is_empty()
        && let Some(super::MachineProofHints::Capture(sink)) = proof_hints
    {
        let mut settled: Vec<ObligationId> = prior_rank_failures
            .into_iter()
            .filter_map(|(index, obligation)| {
                matches!(&decided[index], Some(Ok(Discharged::ProofEvidence(_))))
                    .then_some(obligation)
            })
            .collect();
        if !settled.is_empty() {
            settled.sort_unstable();
            settled.dedup();
            if let Ok(mut guard) = sink.lock() {
                guard.settled_preserving = Some(std::sync::Arc::from(settled));
            }
        }
    }
    monitor.set_subphase("storage_checks", tables.knowledge.len());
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
                &mut super::goals::DecisionContext {
                    context,
                    graph,
                    tables,
                    knowledge: &mut knowledge,
                    id,
                    activity,
                    proof_hints,
                    verified_goals: Some(&verified_goals),
                },
                super::goals::ObligationTarget {
                    obligation,
                    point: row.created_at,
                    goal,
                    unreached,
                },
                call_witnesses,
                Some(&mut counterexamples),
            )
            .map(|_| ()),
            None => Err(refusal(
                RefusalReason::Unproved(terminal_check_tables::UnprovedCause::NoDerivation),
                id,
                Construct::Obligation(obligation),
                "mutable boolean representation view requires proof that the stored byte is 0 or 1",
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
            ObligationKind::Claim { .. }
            | ObligationKind::Loan { .. }
            | ObligationKind::RestorationWindow { .. }
            | ObligationKind::DomainDebt { .. }
            | ObligationKind::EstablishmentDebt { .. }
            | ObligationKind::ExecutableMembership { .. }
            | ObligationKind::IntegerWidthPositive { .. }
            | ObligationKind::RecordIndexCompatibility { .. }
            | ObligationKind::TheoremRequirement { .. }
            | ObligationKind::CallRequirement { .. }
            | ObligationKind::CollectionRequirement { .. }
            | ObligationKind::OperationSafety { .. }
            | ObligationKind::AssemblyInstructionContract { .. }
            | ObligationKind::DataDomain { .. }
            | ObligationKind::ArrivalInvariant { .. }
            | ObligationKind::NormalGuarantee { .. }
            | ObligationKind::PublishedGuarantee { .. }
            | ObligationKind::CrashCoverage { .. }
            | ObligationKind::WellFoundedness { .. }
            | ObligationKind::RankComparison { .. } => None,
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
                        RefusalReason::Unproved(terminal_check_tables::UnprovedCause::NoDerivation),
                        id,
                        concerns,
                        "the saved case test is not known to hold here",
                    ))
                }
            }
            Err(rejected) => Err(rejected),
        };
        decided[index] = Some(verdict);
    }
    // Any normal-return guarantee that could not be proved target-independently
    // because it depends on a target-varying scalar application (such as a
    // derived `size_of` constant) is deferred as a pending target condition.
    if !return_conditions.is_empty() {
        for (index, (_, row)) in tables.obligations.iter().enumerate() {
            if let ObligationKind::NormalGuarantee { exit, clause, .. } = row.kind
                && matches!(
                    decided[index],
                    Some(Err(ref refused)) if matches!(refused.reason, RefusalReason::Unproved(_))
                )
                && let Some((_, _, condition)) = return_conditions
                    .iter()
                    .find(|(edge, ordinal, _)| *edge == exit && *ordinal == clause)
            {
                decided[index] = Some(Ok(Discharged::TargetCondition(std::sync::Arc::new(
                    TargetCondition::Predicate(condition.clone()),
                ))));
            }
        }
    }
    // A return establishes a clause written over a closed member's call when
    // it establishes the same clause with the call unfolded to its body: a
    // total, pure call denotes its body (domains.md, "Total, pure machines may
    // appear as denotational terms inside propositions").
    if !tables.restated_ensures.is_empty() {
        let mut normal_by_clause = Vec::new();
        let mut normal_by_exit_clause = Vec::new();
        for (obligation_index, (_, row)) in tables.obligations.iter().enumerate() {
            if let ObligationKind::NormalGuarantee { exit, clause, .. } = row.kind {
                normal_by_clause.push((clause, exit, obligation_index));
                normal_by_exit_clause.push(((exit, clause), obligation_index));
            }
        }
        normal_by_clause
            .sort_unstable_by_key(|&(clause, _, obligation_index)| (clause, obligation_index));
        normal_by_exit_clause
            .sort_unstable_by_key(|&(key, obligation_index)| (key, obligation_index));
        normal_by_exit_clause.dedup_by_key(|(key, _)| *key);
        for &(written, unfolded) in &tables.restated_ensures {
            let start = normal_by_clause.partition_point(|&(clause, _, _)| clause < written);
            let mut cursor = start;
            while cursor < normal_by_clause.len() && normal_by_clause[cursor].0 == written {
                let (_, exit, obligation_index) = normal_by_clause[cursor];
                cursor += 1;
                if decided[obligation_index].is_some() {
                    continue;
                }
                let proved = normal_by_exit_clause
                    .binary_search_by_key(&(exit, unfolded), |&(key, _)| key)
                    .ok()
                    .map(|found_index| normal_by_exit_clause[found_index].1);
                decided[obligation_index] = proved.and_then(|proved| decided[proved].clone());
            }
        }
    }
    // Decide published guarantees from normal-return verdicts before moving results out.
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
    // Unproved stores, zeroed storage, and mutable literals open an invariant window
    // checked at each downstream consumption (`dependent_values.md`, "Invariant windows").
    let omission_transfers = storage.omission_transfers(tables)?;
    let mut windows: Vec<places::Window> = Vec::new();
    let mut restoring: Vec<(places::Owner, OperationId)> = Vec::new();
    let mut settled = IdTable::default();
    for ((obligation, row), verdict) in tables.obligations.iter().zip(decided) {
        let verdict = verdict.unwrap_or_else(|| {
            Err(refusal(
                RefusalReason::ForeignIdentity,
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
        } else if storage.zero_establishment(operation)? {
            WindowOrigin::RawStorage
        } else if storage.deferred_recast_establishment(operation)? {
            WindowOrigin::DeferredRecast
        } else {
            WindowOrigin::Mutation
        };
        settled.push(match verdict {
            // Construction and restoring writes prove owning default-domain clauses.
            Ok(verdict @ (Discharged::ProofEvidence(_) | Discharged::Verified)) if stores => {
                let owner = storage.owner(operation, clause, concerns)?;
                restoring.push((
                    storage.capture_owner(references, operation, owner, concerns)?,
                    operation,
                ));
                Ok(verdict)
            }
            Err(unproved)
                if matches!(unproved.reason, RefusalReason::Unproved(_))
                    && (stores || origin != WindowOrigin::Mutation) =>
            {
                let owner = storage.owner(operation, clause, concerns)?;
                if stores
                    && (storage.untouched(
                        references,
                        operation,
                        &owner,
                        concerns,
                        &mut super::goals::index_proof(
                            context,
                            graph,
                            tables,
                            &mut knowledge,
                            id,
                            concerns,
                            activity,
                        ),
                    )? || storage.preserves_fixed_byte_array_domain(
                        references,
                        tables,
                        operation,
                        &owner,
                        false,
                        concerns,
                        &mut |point, proposition| {
                            let mut decision_context = super::goals::DecisionContext {
                                context,
                                graph,
                                tables,
                                knowledge: &mut knowledge,
                                id,
                                activity,
                                proof_hints: None,
                                verified_goals: None,
                            };
                            super::goals::decide_storage_predicate(
                                &mut decision_context,
                                concerns,
                                point,
                                proposition,
                            )
                        },
                    )?)
                {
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
                    Ok(Discharged::Window(std::sync::Arc::new(unproved)))
                }
            }
            verdict => verdict,
        });
    }
    // A single-byte ASCII write into a fixed array declared `in Utf8 & Ascii`
    // preserves `ValidUtf8` when no `AsciiOnly` window is open on overlapping
    // storage anywhere in the machine.
    let mut keep_window = Vec::with_capacity(windows.len());
    for window in &windows {
        let mut preserved_utf8 = false;
        if window.origin == places::WindowOrigin::Mutation
            && storage.store(window.opened_by)?
            && let ObligationKind::DataDomain { operation, clause } = tables
                .obligations
                .get(window.obligation)
                .map(|row| row.kind)
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        Construct::Obligation(window.obligation),
                        "window names an absent obligation",
                    )
                })?
            && !storage.has_open_ascii_window_for(
                &windows,
                &window.backing,
                Construct::Obligation(window.obligation),
            )?
        {
            let concerns = Construct::Obligation(window.obligation);
            let owner = storage.owner(operation, clause, concerns)?;
            preserved_utf8 = storage.preserves_fixed_byte_array_domain(
                references,
                tables,
                operation,
                &owner,
                true,
                concerns,
                &mut |point, proposition| {
                    let mut decision_context = super::goals::DecisionContext {
                        context,
                        graph,
                        tables,
                        knowledge: &mut knowledge,
                        id,
                        activity,
                        proof_hints: None,
                        verified_goals: None,
                    };
                    super::goals::decide_storage_predicate(
                        &mut decision_context,
                        concerns,
                        point,
                        proposition,
                    )
                },
            )?;
        }
        if preserved_utf8 {
            if let Some(slot) = settled.get_mut(window.obligation) {
                *slot = Ok(Discharged::Preserved);
            }
            keep_window.push(false);
        } else {
            keep_window.push(true);
        }
    }
    let mut keep_iter = keep_window.into_iter();
    windows.retain(|_| keep_iter.next() == Some(true));
    let restored;
    if !windows.is_empty() && !restoring.is_empty() {
        restoring.sort_unstable_by(|(left, first), (right, second)| {
            left.key().cmp(&right.key()).then_with(|| first.cmp(second))
        });
        restored = restoring
            .iter()
            .map(|(_, operation)| *operation)
            .collect::<Vec<_>>();
        for window in &mut windows {
            let start = restoring.partition_point(|(owner, _)| owner.key() < window.owner.key());
            let count = restoring[start..].partition_point(|(owner, _)| owner == &window.owner);
            window.restored = &restored[start..start + count];
        }
    }
    drop(restoring);
    let windows = storage.independent_windows(references, tables, &windows)?;
    let (mut uses, case_goals) = storage.uses(
        references,
        tables,
        &omission_transfers,
        empty_contracts,
        inhabitation,
    )?;
    // Ordinary proved uses never need a lookup table. Build it at the first
    // producer verdict or failed case that actually needs to find a site.
    let mut use_index = None;
    let mut failed_cases = Vec::new();
    for goal in case_goals {
        let proved = decide_case_goal(context, graph, tables, &mut knowledge, id, &goal, activity)?;
        if !proved {
            failed_cases.push(goal.at);
        }
    }
    if !failed_cases.is_empty() {
        use_index
            .get_or_insert_with(|| StorageUseIndex::new(&uses))
            .reject_cases(&mut uses, id, &failed_cases);
    }
    // Check byte-domain establishments at their producer, even if the result is unused.
    for judged in storage.byte_predicate_establishments(analyses, references)? {
        let use_index = use_index.get_or_insert_with(|| StorageUseIndex::new(&uses));
        match use_index.find_first_at(&uses, judged.at) {
            Some(used_slot) if uses[used_slot].verdict.is_ok() => {
                uses[used_slot].verdict = judged.verdict;
            }
            Some(_) => {}
            None => {
                let new_slot = uses.len();
                uses.push(judged);
                use_index.record_pushed(&uses, new_slot);
            }
        }
    }
    let mut sparse_decision = super::goals::DecisionContext {
        context,
        graph,
        tables,
        knowledge: &mut knowledge,
        id,
        activity,
        proof_hints: None,
        verified_goals: None,
    };
    for judged in
        super::each_custody::check_sparse_each_custody(module, lowered, &mut sparse_decision)?
    {
        let use_index = use_index.get_or_insert_with(|| StorageUseIndex::new(&uses));
        match use_index.find_first_at(&uses, judged.at) {
            Some(used_slot) if uses[used_slot].verdict.is_ok() => {
                uses[used_slot].verdict = judged.verdict;
            }
            Some(_) => {}
            None => {
                let new_slot = uses.len();
                uses.push(judged);
                use_index.record_pushed(&uses, new_slot);
            }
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
                &mut super::goals::DecisionContext {
                    context,
                    graph,
                    tables,
                    knowledge: &mut knowledge,
                    id,
                    activity,
                    proof_hints,
                    verified_goals: Some(&verified_goals),
                },
                super::goals::ObligationTarget {
                    obligation: window.obligation,
                    point: consumption.point,
                    goal,
                    unreached,
                },
                call_witnesses,
                None,
            )
        });
        let verdict = match proved {
            // Observing zeroed gated storage before its requires hold is an unestablished use.
            Err(unproved)
                if matches!(
                    window.origin,
                    places::WindowOrigin::RawStorage | places::WindowOrigin::DeferredRecast
                ) && matches!(unproved.reason, RefusalReason::Unproved(_)) =>
            {
                let unestablished = Refusal {
                    reason: RefusalReason::Unestablished,
                    site: terminal_check_tables::RefusalSite::Machine(id, consumption.at),
                    source_span: None,
                    detail: if window.origin == places::WindowOrigin::DeferredRecast {
                        format!("unestablished recast target: {}", unproved.detail)
                    } else {
                        format!(
                            "zeroed storage of a gated type is used before its requires holds: {}",
                            unproved.detail
                        )
                    }
                    .into_boxed_str(),
                    obligation: Some(window.obligation),
                };
                let use_index = use_index.get_or_insert_with(|| StorageUseIndex::new(&uses));
                match use_index.find_first_at(&uses, consumption.at) {
                    Some(used_slot) if uses[used_slot].verdict.is_ok() => {
                        uses[used_slot].verdict = Err(unestablished.clone());
                    }
                    Some(_) => {}
                    None => {
                        let new_slot = uses.len();
                        uses.push(crate::StorageUse {
                            at: consumption.at,
                            verdict: Err(unestablished.clone()),
                        });
                        use_index.record_pushed(&uses, new_slot);
                    }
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
    activity.scratch.return_knowledge(knowledge);
    Ok(MachineDischarge {
        verdicts: settled,
        uses,
        windows: closures,
        #[cfg(any(test, feature = "test-support"))]
        weakened_joins: _weakened_joins,
        conflicts,
        counterexamples,
        branch_warnings: branch_warnings::Deferred::default(),
        reused_seals,
    })
}

/// Populates a machine's knowledge table from its lowered body: entry facts,
/// operation equations, field reads, branch conditions, and dispatch bindings.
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
    form_storage_facts(id, lowered, tables, (storage, references))?;
    form_scalar_op_facts(module, id, lowered, tables, types)
}

/// Populates knowledge rows that depend only on storage, non-scalar ops, CFG
/// edges, and type declarations (independent of pure scalar operation kinds).
pub(super) fn form_storage_facts<'a>(
    id: MachineId,
    lowered: &TerminalMachine,
    tables: &mut MachineTables,
    (storage, references): (
        &places::Storage<'a>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    ),
) -> Checked<()> {
    let _ = id;
    // A sum holds exactly one case at each point where its case is named.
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
    // Readable record formals of the machine or a loop head satisfy their type's `requires`.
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
            // Field reads produce fresh values whose equations come from the write log.
            if let Some(equation) = storage.read_equation(references, tables, operation)? {
                push_knowledge(
                    tables,
                    equation,
                    ProgramPoint::AfterOperation(operation.id),
                    Justification::OperationSemantics(operation.id),
                );
            }
            // Record storage constraints established on the versions observed or produced.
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
    }
    // Record excluded cases, payload equations, and payload type clauses on each dispatch edge.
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

/// Populates knowledge rows derived directly from individual operation kinds
/// (scalar equations, trapping bounds, feature/port/register facts).
pub(super) fn form_scalar_op_facts(
    module: &TerminalModule,
    id: MachineId,
    lowered: &TerminalMachine,
    tables: &mut MachineTables,
    types: &IdTable<ValueId, ScalarType>,
) -> Checked<()> {
    let edge_entries = owned_cleanup::edge_entry_points(lowered, tables)?;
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
            // A Trapping integer operation only reaches its normal successor
            // when its trap predicate does not trigger, so its completion
            // condition holds after the operation alongside its result equation.
            if let Some(semantics) =
                terminal_semantics::trapping_integer_semantics(operation, types)
                    .map_err(semantics_refusal(lowered.id, operation.id))?
            {
                let completes = semantics
                    .completes()
                    .kernel_proposition()
                    .map_err(semantics_refusal(lowered.id, operation.id))?;
                if !matches!(completes, Proposition::Truth) {
                    push_knowledge(
                        tables,
                        completes,
                        ProgramPoint::AfterOperation(operation.id),
                        Justification::OperationSemantics(operation.id),
                    );
                }
            }
            match operation.kind {
                terminal_psi::OperationKind::CpuSupports { feature } => {
                    let result = operation.result.expect_scalar();
                    for implied in feature.implied() {
                        push_knowledge(
                            tables,
                            Proposition::Implication {
                                premise: Box::new(Proposition::Equal(
                                    ScalarTerm::Value {
                                        id: result.id,
                                        scalar_type: ScalarType::Boolean,
                                    },
                                    ScalarTerm::Boolean(true),
                                )),
                                conclusion: Box::new(Proposition::CpuSupports(implied)),
                            },
                            ProgramPoint::AfterOperation(operation.id),
                            Justification::OperationSemantics(operation.id),
                        );
                    }
                }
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
                    event:
                        terminal_psi::RegisterAccessEvent::Read {
                            register:
                                terminal_psi::SystemRegister::Control(
                                    terminal_psi::ControlRegister::Cr3,
                                ),
                        },
                    ..
                } => {
                    if let Some(result) = operation.result.scalar_ref() {
                        for fact in super::assembly_obligations::cr3_read_facts(result.id) {
                            push_knowledge(
                                tables,
                                fact,
                                ProgramPoint::AfterOperation(operation.id),
                                Justification::OperationSemantics(operation.id),
                            );
                        }
                    }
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
                terminal_psi::OperationKind::IntegerBitOp {
                    operation:
                        semantic_vocabulary::ScalarBitOperation::TrailingZeros
                        | semantic_vocabulary::ScalarBitOperation::LeadingZeros
                        | semantic_vocabulary::ScalarBitOperation::CountOnes,
                    ..
                } => {
                    if let Some(result) = operation.result.scalar_ref()
                        && let ScalarType::Integer(int_ty) = result.scalar_type
                        && int_ty.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && let Some(bits) = int_ty.bits()
                        && let Ok(width_lit) = ScalarTerm::integer(
                            int_ty,
                            semantic_vocabulary::IntegerValue::Unsigned(u128::from(bits)),
                        )
                    {
                        push_knowledge(
                            tables,
                            Proposition::LessOrEqual(
                                ScalarTerm::value(result.id, result.scalar_type),
                                width_lit,
                            ),
                            ProgramPoint::AfterOperation(operation.id),
                            Justification::OperationSemantics(operation.id),
                        );
                    }
                }
                terminal_psi::OperationKind::ActivateTaskRegister { .. }
                | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                | terminal_psi::OperationKind::PackedFloatUnary { .. }
                | terminal_psi::OperationKind::PackedFloatBinary { .. }
                | terminal_psi::OperationKind::PackedFloatTernary { .. }
                | terminal_psi::OperationKind::ReadTaskRegister { .. }
                | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
                | terminal_psi::OperationKind::ReadSegmentSelector { .. }
                | terminal_psi::OperationKind::ReadScalarApplication { .. }
                | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                | terminal_psi::OperationKind::MachineAddress { .. }
                | terminal_psi::OperationKind::BorrowAt { .. }
                | terminal_psi::OperationKind::UpgradeMutability { .. }
                | terminal_psi::OperationKind::StorageAddress { .. }
                | terminal_psi::OperationKind::StorageAlignment { .. }
                | terminal_psi::OperationKind::FixedArrayLength { .. }
                | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
                | terminal_psi::OperationKind::FxState { .. }
                | terminal_psi::OperationKind::EstablishAccessReference { .. }
                | terminal_psi::OperationKind::EstablishReference { .. }
                | terminal_psi::OperationKind::ReleaseReference { .. }
                | terminal_psi::OperationKind::EstablishScalarArray { .. }
                | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                | terminal_psi::OperationKind::SplitActivationClaim { .. }
                | terminal_psi::OperationKind::MergeActivationClaim { .. }
                | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                | terminal_psi::OperationKind::StructuralByteSequenceFieldLength { .. }
                | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                | terminal_psi::OperationKind::ByteSequenceStore { .. }
                | terminal_psi::OperationKind::StructuralByteSequenceFieldStore { .. }
                | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. }
                | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. }
                | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                | terminal_psi::OperationKind::MoveStructuralField { .. }
                | terminal_psi::OperationKind::StoreStructuralField { .. }
                | terminal_psi::OperationKind::EstablishScalarCase { .. }
                | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                | terminal_psi::OperationKind::MoveStructuralValue { .. }
                | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                | terminal_psi::OperationKind::TransformContent { .. }
                | terminal_psi::OperationKind::StructuralLeafCopy { .. }
                | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                | terminal_psi::OperationKind::EstablishByteSequenceConcatenation { .. }
                | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
                | terminal_psi::OperationKind::ByteSequenceLength { .. }
                | terminal_psi::OperationKind::ByteSequenceRead { .. }
                | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                | terminal_psi::OperationKind::EstablishElementView { .. }
                | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                | terminal_psi::OperationKind::ElementViewLength { .. }
                | terminal_psi::OperationKind::ElementViewRead { .. }
                | terminal_psi::OperationKind::ElementViewSubslice { .. }
                | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                | terminal_psi::OperationKind::ElementViewWrite { .. }
                | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                | terminal_psi::OperationKind::EstablishRecord { .. }
                | terminal_psi::OperationKind::SelectMachine { .. }
                | terminal_psi::OperationKind::CallMachine { .. }
                | terminal_psi::OperationKind::Call { .. }
                | terminal_psi::OperationKind::CallUnit { .. }
                | terminal_psi::OperationKind::CallStructuralScalar { .. }
                | terminal_psi::OperationKind::CallStructural { .. }
                | terminal_psi::OperationKind::CallStructuralWithScalarArguments { .. }
                | terminal_psi::OperationKind::BoundaryCall { .. }
                | terminal_psi::OperationKind::RegisterAccess { .. }
                | terminal_psi::OperationKind::IntegerConstant { .. }
                | terminal_psi::OperationKind::BooleanConstant { .. }
                | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                | terminal_psi::OperationKind::FloatResultPolicy { .. }
                | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | terminal_psi::OperationKind::BooleanStructuralField { .. }
                | terminal_psi::OperationKind::ScalarStructuralField { .. }
                | terminal_psi::OperationKind::BooleanNot { .. }
                | terminal_psi::OperationKind::BooleanEqual { .. }
                | terminal_psi::OperationKind::IntegerEqual { .. }
                | terminal_psi::OperationKind::IntegerLessThan { .. }
                | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                | terminal_psi::OperationKind::IntegerBitOp { .. }
                | terminal_psi::OperationKind::IntegerWiden { .. }
                | terminal_psi::OperationKind::IntegerExactCast { .. }
                | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                | terminal_psi::OperationKind::ExactIntegerAdd { .. }
                | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
                | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                | terminal_psi::OperationKind::TrappingInteger { .. }
                | terminal_psi::OperationKind::AtomicAccess { .. }
                | terminal_psi::OperationKind::AtomicFence { .. } => {}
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
        }
        // Record branch conditions on true and false edges (`same_terminator_structure`
        // allows pure scalar optimization to replace `condition: ValueId`).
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
    Ok(())
}

/// Binds contract facts (entry `requires` and callee `ensures`) after fixed body facts.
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
        // Also state shared-input cell clauses on the input itself (`at_entry_over_shared_inputs`)
        // so calls with equal indices match the same term.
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
            if let Proposition::CpuSupports(feature) = stated {
                for implied in feature.implied().filter(|other| *other != feature) {
                    push_knowledge(
                        tables,
                        Proposition::CpuSupports(implied),
                        ProgramPoint::BlockEntry(lowered.entry),
                        Justification::EntryRequirement {
                            clause: position(clause, id)?,
                        },
                    );
                }
            }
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
            // Cleanup machines are Unit with Owned inputs; guarantees apply to captured inputs.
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
        // Non-returning calls never add normal-return guarantees (`calls_and_outcomes.md`).
        let operation = match row.site {
            InvocationSite::Operation(operation) => operation,
            InvocationSite::InvokeNoNormal(_)
            | InvocationSite::ExternalCompletion(_)
            | InvocationSite::Cleanup { .. } => continue,
        };
        let call = sites.invocation(module, lowered, tables, row)?;
        let contract = &call.contract;
        let mut erased = erased_actuals(module, contract, call.inputs, id, invocation)?;
        // Selected operation equations for this call (`AppliedOperation`).
        let applied = match row.callee {
            Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) => tables
                .applied_operations
                .iter()
                .filter(|applied| {
                    applied.callee == callee && !applied.site.is_some_and(|site| site != row.site)
                })
                .map(|applied| applied.statement.clone())
                .collect::<Vec<_>>(),
            Callee::Declared(_) | Callee::Selected { .. } => Vec::new(),
        };
        // Sibling implementation guarantees for this call (`RealizedGuarantee`).
        let realized = match row.callee {
            Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) => tables
                .realized_guarantees
                .iter()
                .filter(|realized| realized.callee == callee)
                .map(|realized| (realized.clause, realized.statement.clone()))
                .collect::<Vec<_>>(),
            Callee::Declared(_) | Callee::Selected { .. } => Vec::new(),
        };
        let mut ensures = contract.ensures.scalar_clauses().peekable();
        if ensures.peek().is_none() && applied.is_empty() && realized.is_empty() {
            continue;
        }
        if !erased.is_empty() {
            let concerns = Construct::Invocation(invocation);
            storage
                .at_call(
                    references,
                    tables,
                    &row.actuals,
                    call.structural_inputs(),
                    terminal_psi::CallSite::Operation(operation),
                    concerns,
                )?
                .freeze_erased_terms(&mut erased, |id| {
                    contract
                        .ensures
                        .scalar_clauses()
                        .any(|(_, clause)| clause.any_value_id(|value_id| value_id == id))
                        || applied
                            .iter()
                            .any(|clause| clause.any_value_id(|value_id| value_id == id))
                        || realized
                            .iter()
                            .any(|(_, clause)| clause.any_value_id(|value_id| value_id == id))
                })
                .map_err(|unbound| unbound.refusal(id, concerns))?;
        }
        // Identities in hand at this call: a call's result congruent with
        // one of their applications holds its construction.
        let mut stated_identities = Vec::new();
        if !applied.is_empty() {
            for (row, known) in tables.knowledge.iter() {
                if !storage.graph().dominates(
                    known.available_from,
                    ProgramPoint::AfterOperation(operation),
                )? {
                    continue;
                }
                if let Some(identity @ Proposition::DeclarationIdentity(_)) =
                    super::substitution::knowledge_proposition(tables, row)
                {
                    stated_identities.push((row, identity));
                }
            }
        }
        let mut returned = storage.after_call(
            references,
            tables,
            &row.actuals,
            &call,
            operation,
            Construct::Invocation(invocation),
        )?;
        // Resolve callee guarantees against call inputs and outputs before updating `tables`.
        let mut propositions = Vec::new();
        for (position, clause) in ensures {
            let clause = crate::static_contracts::forwarded_at_site(tables, row.site, clause);
            if let Some(bound) = returned_guarantee(
                &clause,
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
        // Skip statements whose arguments cannot be named here.
        let mut congruent = Vec::new();
        let applied = applied
            .iter()
            .filter_map(|statement| {
                let bound = substitute(
                    statement,
                    &mut ErasedTerms {
                        terms: &erased,
                        runtime: &mut returned,
                    },
                )
                .ok()?;
                congruent.extend(congruent_construction_facts(
                    module,
                    &stated_identities,
                    statement,
                    &bound,
                    &mut ErasedTerms {
                        terms: &erased,
                        runtime: &mut returned,
                    },
                ));
                Some(bound)
            })
            .collect::<Vec<_>>();
        // Skip clauses whose arguments cannot be named here.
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
        for (premise, proposition) in congruent {
            let proposition = tables.propositions.intern(proposition);
            tables
                .knowledge
                .push(terminal_check_tables::values::KnowledgeRow {
                    proposition,
                    available_from: ProgramPoint::AfterOperation(operation),
                    justification: Justification::CallCongruence { invocation },
                    premises: vec![premise],
                });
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

/// The case and fields a call's result holds when the call is congruent with
/// an application that an identity already in hand states equal to a
/// construction. contracts.md: "Repeated admitted pure calls to the same
/// operation with identical unchanged arguments evaluate to the same Boolean",
/// and domains.md: "Total, pure machines may appear as denotational terms
/// inside propositions". Each fact cites that identity as its premise.
/// `statement` is the call's congruence in the callee's names and `bound`
/// the same statement at this call.
fn congruent_construction_facts<
    B: super::substitution::Bindings<Error = super::substitution::Unbound> + ?Sized,
>(
    module: &TerminalModule,
    stated: &[(terminal_check_tables::KnowledgeId, Proposition)],
    statement: &Proposition,
    bound: &Proposition,
    returned: &mut B,
) -> Vec<(terminal_check_tables::KnowledgeId, Proposition)> {
    let (Proposition::DeclarationIdentity(callee), Proposition::DeclarationIdentity(caller)) =
        (statement, bound)
    else {
        return Vec::new();
    };
    if callee.values.len() != caller.values.len()
        || (callee.left, callee.right) != (caller.left, caller.right)
    {
        return Vec::new();
    }
    let mut facts = Vec::new();
    for (application, result) in [(caller.left, callee.right), (caller.right, callee.left)] {
        let (Some(application_value), Some(result_value)) = (
            caller.values.get(application as usize),
            callee.values.get(result as usize),
        ) else {
            continue;
        };
        let (ClauseOperand::Application { .. }, ClauseOperand::Input(subject)) =
            (&application_value.operand, &result_value.operand)
        else {
            continue;
        };
        for (row, known) in stated {
            let Proposition::DeclarationIdentity(identity) = known else {
                continue;
            };
            for (known_application, construction) in [
                (identity.left, identity.right),
                (identity.right, identity.left),
            ] {
                if !same_clause_value(identity, known_application, caller, application) {
                    continue;
                }
                let mut parts = Vec::new();
                let path = subject.path().to_vec();
                if construction_parts(
                    module,
                    identity,
                    construction,
                    (subject.root(), path),
                    returned,
                    &mut parts,
                )
                .is_some()
                    && !parts.is_empty()
                {
                    facts.extend(parts.into_iter().map(|part| (*row, part)));
                }
            }
        }
    }
    facts
}

/// Whether two clause values name the same term: the same operand over the
/// same arguments, compared through each identity's own value table.
fn same_clause_value(left: &ClauseIdentity, at: u32, right: &ClauseIdentity, other: u32) -> bool {
    let (Some(one), Some(two)) = (
        left.values.get(at as usize),
        right.values.get(other as usize),
    ) else {
        return false;
    };
    if one.carrier != two.carrier {
        return false;
    }
    let arguments = |first: &[u32], second: &[u32]| {
        first.len() == second.len()
            && first.iter().zip(second).all(|(&left_value, &right_value)| {
                same_clause_value(left, left_value, right, right_value)
            })
    };
    match (&one.operand, &two.operand) {
        (
            ClauseOperand::Application {
                declaration: first,
                arguments: first_arguments,
            },
            ClauseOperand::Application {
                declaration: second,
                arguments: second_arguments,
            },
        ) => first == second && arguments(first_arguments, second_arguments),
        (
            ClauseOperand::Construction {
                case: first,
                arguments: first_arguments,
            },
            ClauseOperand::Construction {
                case: second,
                arguments: second_arguments,
            },
        ) => first == second && arguments(first_arguments, second_arguments),
        (ClauseOperand::Application { .. } | ClauseOperand::Construction { .. }, _)
        | (_, ClauseOperand::Application { .. } | ClauseOperand::Construction { .. }) => false,
        (first, second) => first == second,
    }
}

/// The scalar facts a constructed value fixes at `path` of the result:
/// each case it is built in and each scalar it is built from. None when
/// part of it is not a construction of scalars, so no partial fact is kept.
fn construction_parts<
    B: super::substitution::Bindings<Error = super::substitution::Unbound> + ?Sized,
>(
    module: &TerminalModule,
    identity: &ClauseIdentity,
    at: u32,
    (root, path): (
        PlaceId,
        Vec<semantic_vocabulary::CanonicalStructuralPathSegment>,
    ),
    returned: &mut B,
    parts: &mut Vec<Proposition>,
) -> Option<()> {
    use semantic_vocabulary::CanonicalStructuralPathSegment as Segment;
    use terminal_psi::StructuralTypeShape;
    let value = identity.values.get(at as usize)?;
    match &value.operand {
        ClauseOperand::Scalar(term) => {
            let field = returned
                .field(
                    semantic_vocabulary::ContentPlaceVersion::Current,
                    root,
                    &path,
                    term.scalar_type(),
                )
                .ok()?;
            parts.push(Proposition::Equal(field, term.clone()));
            Some(())
        }
        ClauseOperand::Construction { case, arguments } => {
            let ClauseCarrier::Structural(record) = value.carrier else {
                return None;
            };
            let declaration = module.structural_type(record)?;
            let (fields, prefix) = match (case, &declaration.shape) {
                (None, StructuralTypeShape::Record { fields, .. }) => (fields, path),
                (Some(case), StructuralTypeShape::Sum { cases }) => {
                    let declared = cases.iter().find(|known| known.id == *case)?;
                    parts.push(returned.case(root, &path, *case).ok()?.proposition());
                    let mut prefix = path;
                    prefix.push(Segment::Case(*case));
                    (&declared.fields, prefix)
                }
                _ => return None,
            };
            if fields.len() != arguments.len() {
                return None;
            }
            for (field, &argument) in fields.iter().zip(arguments) {
                let mut inner = prefix.clone();
                inner.push(Segment::Field(field.id));
                construction_parts(module, identity, argument, (root, inner), returned, parts)?;
            }
            Some(())
        }
        ClauseOperand::Input(_)
        | ClauseOperand::ProjectedInput(_)
        | ClauseOperand::Formal(_)
        | ClauseOperand::Application { .. }
        | ClauseOperand::MathematicalApplication { .. }
        | ClauseOperand::FloatMeaning(_)
        | ClauseOperand::CaseTest { .. } => None,
    }
}

struct StorageUseIndex {
    slots: Vec<u32>, // Open-addressed table mapping Construct -> first index in uses; empty below INLINE_LIMIT.
    unique_count: usize, // Number of distinct Construct keys currently stored in slots.
}

impl StorageUseIndex {
    const INLINE_LIMIT: usize = 16;
    const EMPTY_SLOT: u32 = u32::MAX;

    fn hash_construct(at: Construct) -> usize {
        use arena::NumericId;
        let (tag, raw): (u64, u64) = match at {
            Construct::Machine => (1, 0),
            Construct::Block(id) => (2, id.get()),
            Construct::Operation(id) => (3, id.get()),
            Construct::Edge(id) => (4, id.get()),
            Construct::Value(id) => (5, id.get()),
            Construct::Place(id) => (6, id.get()),
            Construct::Obligation(id) => (7, id.get()),
            Construct::Invocation(id) => (8, id.get()),
        };
        let mixed =
            raw.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ tag.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 30)).wrapping_mul(0x94d0_49bb_1331_11eb) as usize
    }

    fn new(uses: &[crate::StorageUse]) -> Self {
        let mut index = Self {
            slots: Vec::new(),
            unique_count: 0,
        };
        if uses.len() > Self::INLINE_LIMIT {
            index.rebuild(uses);
        }
        index
    }

    fn rebuild(&mut self, uses: &[crate::StorageUse]) {
        let slot_capacity = ((uses.len() * 10) / 7 + 1).next_power_of_two().max(32);
        let mut next_slots: Vec<u32> = vec![Self::EMPTY_SLOT; slot_capacity];
        let slot_mask = slot_capacity - 1;
        let mut unique_count = 0usize;
        for (use_slot, entry) in uses.iter().enumerate() {
            let entry_slot = u32::try_from(use_slot).expect("storage use index exceeded u32 limit");
            assert!(
                entry_slot != Self::EMPTY_SLOT,
                "storage use index exceeded u32 limit"
            );
            let mut bucket = Self::hash_construct(entry.at) & slot_mask;
            loop {
                let existing_slot = next_slots[bucket];
                if existing_slot == Self::EMPTY_SLOT {
                    next_slots[bucket] = entry_slot;
                    unique_count += 1;
                    break;
                }
                if uses[existing_slot as usize].at == entry.at {
                    break;
                }
                bucket = (bucket + 1) & slot_mask;
            }
        }
        self.slots = next_slots;
        self.unique_count = unique_count;
    }

    fn find_first_at(&self, uses: &[crate::StorageUse], at: Construct) -> Option<usize> {
        if self.slots.is_empty() {
            return uses.iter().position(|entry| entry.at == at);
        }
        let slot_mask = self.slots.len() - 1;
        let mut bucket = Self::hash_construct(at) & slot_mask;
        loop {
            let use_slot = self.slots[bucket];
            if use_slot == Self::EMPTY_SLOT {
                return None;
            }
            let use_index = use_slot as usize;
            if uses[use_index].at == at {
                return Some(use_index);
            }
            bucket = (bucket + 1) & slot_mask;
        }
    }

    /// Each failed case rejects the first still-successful use at its site.
    /// Count by the first slot, then consume those counts in original use
    /// order. Earlier refusals keep their precise cause even at duplicate sites.
    fn reject_cases(
        &self,
        uses: &mut [crate::StorageUse],
        machine: MachineId,
        failures: &[Construct],
    ) {
        let mut remaining = vec![0usize; uses.len()];
        for &site in failures {
            if let Some(first) = self.find_first_at(uses, site) {
                remaining[first] += 1;
            }
        }
        for position in 0..uses.len() {
            let site = uses[position].at;
            if uses[position].verdict.is_ok() {
                let first = self.find_first_at(uses, site).expect("indexed storage use");
                if remaining[first] != 0 {
                    remaining[first] -= 1;
                    uses[position].verdict = Err(places::unproved_payload_case(machine, site));
                }
            }
        }
    }

    fn record_pushed(&mut self, uses: &[crate::StorageUse], new_slot: usize) {
        if self.slots.is_empty() {
            if uses.len() > Self::INLINE_LIMIT {
                self.rebuild(uses);
            }
            return;
        }
        if (self.unique_count + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild(uses);
            return;
        }
        let entry_slot = u32::try_from(new_slot).expect("storage use index exceeded u32 limit");
        assert!(
            entry_slot != Self::EMPTY_SLOT,
            "storage use index exceeded u32 limit"
        );
        let at = uses[new_slot].at;
        let slot_mask = self.slots.len() - 1;
        let mut bucket = Self::hash_construct(at) & slot_mask;
        loop {
            let existing_slot = self.slots[bucket];
            if existing_slot == Self::EMPTY_SLOT {
                self.slots[bucket] = entry_slot;
                self.unique_count += 1;
                return;
            }
            if uses[existing_slot as usize].at == at {
                return;
            }
            bucket = (bucket + 1) & slot_mask;
        }
    }
}

#[cfg(test)]
mod operation_batch_tests {
    use super::{OPERATIONS_PER_BATCH, ProofSearchActivity, check_operation_batches};
    use worker_budget::ExecutionBudget;

    #[test]
    fn exhaustions_leave_the_uncommitted_suffix_for_serial_search() {
        ExecutionBudget::with_workers(3).unwrap().run(|| {
            let operations: Vec<_> = (0..OPERATIONS_PER_BATCH * 16).collect();
            let mut activity = ProofSearchActivity::default();
            activity.set_index_expansion_terms(7);
            let mut published = Vec::new();
            let committed = check_operation_batches(
                &operations,
                &mut activity,
                |chunk, local| {
                    assert_eq!(local.index_expansion_terms(), 7);
                    assert_eq!(local.exhausted_steps(), 0);
                    if chunk.contains(&(OPERATIONS_PER_BATCH + 1)) {
                        local.set_exhausted_steps(1);
                    }
                    chunk.to_vec()
                },
                |results| published.extend(results),
            );
            assert_eq!(committed, 2 * OPERATIONS_PER_BATCH);
            assert_eq!(published, operations[..committed]);
            assert_eq!(activity.exhausted_steps(), 1);
            assert_eq!(
                check_operation_batches(
                    &operations[committed..],
                    &mut activity,
                    |_, _| panic!("budget already changed"),
                    |()| unreachable!()
                ),
                0
            );
        });
    }
}

#[cfg(test)]
mod storage_use_index_tests {
    use super::StorageUseIndex;
    use semantic_vocabulary::{MachineId, OperationId};
    use terminal_check_tables::{Construct, Refusal, RefusalReason, RefusalSite};

    fn make_refusal(op_raw: u64) -> Refusal {
        Refusal {
            reason: RefusalReason::Unestablished,
            site: RefusalSite::Machine(
                MachineId::new(1).unwrap(),
                Construct::Operation(OperationId::new(op_raw).unwrap()),
            ),
            source_span: None,
            detail: Box::from(""),
            obligation: None,
        }
    }

    #[test]
    fn storage_use_index_handles_unique_duplicates_and_pushes() {
        let make_at = |raw: u64| Construct::Operation(OperationId::new(raw).unwrap());
        let mut uses: Vec<crate::StorageUse> = (1u64..=24u64)
            .map(|raw| crate::StorageUse {
                at: make_at(raw),
                verdict: Ok(()),
            })
            .collect();
        // Make site 5 fail first, then add a duplicate site 5 with Ok(()).
        uses[4].verdict = Err(make_refusal(5));
        uses.push(crate::StorageUse {
            at: make_at(5),
            verdict: Ok(()),
        });

        let mut index = StorageUseIndex::new(&uses);
        assert!(!index.slots.is_empty());
        assert_eq!(index.find_first_at(&uses, make_at(5)), Some(4));
        index.reject_cases(&mut uses, MachineId::new(1).unwrap(), &[make_at(5)]);
        assert_eq!(uses[4].verdict, Err(make_refusal(5)));
        assert!(uses[24].verdict.is_err());
        assert_eq!(index.find_first_at(&uses, make_at(99)), None);

        // Push fresh sites past resize threshold and verify lookup.
        for raw in 25u64..=60u64 {
            let new_slot = uses.len();
            uses.push(crate::StorageUse {
                at: make_at(raw),
                verdict: Ok(()),
            });
            index.record_pushed(&uses, new_slot);
            assert_eq!(index.find_first_at(&uses, make_at(raw)), Some(new_slot));
        }
    }

    fn compare_failures(count: u64, repetitions: usize) {
        use std::hint::black_box;
        use std::time::Instant;

        let machine = MachineId::new(1).unwrap();
        let site = |raw| Construct::Operation(OperationId::new(raw).unwrap());
        let uses = (1..=count)
            .map(|raw| crate::StorageUse {
                at: site(raw.div_ceil(2)),
                verdict: if raw % 5 == 0 {
                    Err(make_refusal(raw))
                } else {
                    Ok(())
                },
            })
            .collect::<Vec<_>>();
        let failures = (1..=count)
            .rev()
            .filter(|raw| raw % 4 != 0)
            .map(|raw| site(raw.div_ceil(2)))
            .collect::<Vec<_>>();
        let mut trials = [Vec::new(), Vec::new()];
        for round in 0..repetitions {
            let mut results = [uses.clone(), uses.clone()];
            for offset in 0..2 {
                let mode = (round + offset) % 2;
                let result = black_box(&mut results[mode]);
                let started = Instant::now();
                if mode == 0 {
                    for &at in black_box(&failures) {
                        if let Some(entry) = result
                            .iter_mut()
                            .find(|entry| entry.at == at && entry.verdict.is_ok())
                        {
                            entry.verdict = Err(crate::places::unproved_payload_case(machine, at));
                        }
                    }
                } else {
                    StorageUseIndex::new(result).reject_cases(
                        result,
                        machine,
                        black_box(&failures),
                    );
                }
                let elapsed = started.elapsed().as_nanos();
                if round != 0 {
                    trials[mode].push(elapsed);
                }
            }
            assert_eq!(results[0], results[1]);
        }
        if repetitions > 1 {
            eprintln!(
                "uses={count} failures={} trials_ns [scan, indexed]={trials:?}",
                failures.len()
            );
        }
    }

    #[test]
    fn repeated_case_failures_preserve_prior_refusals_and_use_order() {
        for count in [0, 1, 16, 17, 129] {
            compare_failures(count, 1);
        }
    }

    #[test]
    fn duplicate_case_scaling() {
        for count in [5_000, 10_000] {
            compare_failures(count, 8);
        }
    }
}
