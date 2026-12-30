// Checks one prepared machine end to end: populates body and contract facts, discharges obligations, and tracks storage uses and invariant windows.

use super::goals::{
    BatchedObligationOutcome, EvidenceMode, decide_case_goal, decide_identity, decide_indexed,
    decide_indexed_discharged, decide_indexed_discharged_batched, goal, unproved_conservation,
};
use super::knowledge_index::KnowledgeIndex;
use super::preparation::{ModuleCheckContext, PreparedMachine, with_prepared_machine};
use super::substitution::{
    ErasedTerms, entry_snapshot_conjuncts, erased_actuals, position, published, push_knowledge,
    result_equation, returned_guarantee, semantics_refusal, substitute,
};
use super::{
    DischargeRetention, Discharged, Evidence, MachineDischarge, TargetCondition, WindowUse,
    refusal, terminal_machine,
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
    Checked, Construct, ExactPlaceId, KnowledgeId, MachineTables, ProgramPoint, Refusal,
    RefusalReason,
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
    mode: EvidenceMode,
}

fn commit_verified_goal(
    goals: &super::VerifiedGoalTable,
    id: MachineId,
    proof: super::PendingBatchProof,
) {
    if let Some(ledger) = goals.proofs() {
        if proof.from_certificate {
            ledger.record_hit();
        }
        // Serial discharge would hit the cache after the first closed proof.
        if ledger.records_output()
            && !(proof.assumptions.is_empty()
                && proof.axioms.is_empty()
                && goals.contains_empty(&proof.goal))
        {
            if let Some(seal) = proof.existing_seal {
                ledger.record_seal(seal);
            } else {
                ledger.record(
                    id,
                    proof.obligation,
                    &proof.goal,
                    &proof.assumptions,
                    &proof.axioms,
                    &proof.proof_evidence,
                );
            }
        }
    }
    goals.insert(
        proof.goal,
        proof.assumptions.into_vec(),
        proof.axioms.into_vec(),
    );
}

#[allow(clippy::too_many_arguments)]
fn settle_machine_ranks(
    lowered: &TerminalMachine,
    ranking_bindings: &rankings::Bindings,
    context: &semantic_vocabulary::PropositionContext,
    graph: &crate::Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex,
    verified_goals: &super::VerifiedGoalTable,
    activity: &mut ProofSearchActivity,
    unreached: &[ValueId],
    call_witnesses: &[prove::CallResultWitness],
    release_proofs: bool,
    rank_slots: &[usize],
    deferred_strict_ranks: &[DeferredObligation],
    decided: &mut [Option<Checked<Discharged>>],
    counterexamples: &mut Vec<(ObligationId, prove::OrderCounterexample)>,
) -> Checked<()> {
    let id = lowered.id;
    let settle_mode = if release_proofs {
        EvidenceMode::None
    } else {
        EvidenceMode::Retained
    };
    // Settlement depends on the committed machine verdicts. Keep preserving,
    // equality and strict retries in one transaction, including a second
    // settlement if strict search leaves a comparison unproved.
    let run = |decided: &mut [Option<Checked<Discharged>>],
               search: &mut ProofSearchActivity,
               counterexamples: &mut Vec<_>,
               mut pending: Option<&mut Vec<super::PendingBatchProof>>|
     -> Checked<()> {
        let mut certify = |obligation, point, goal, mode, counterexamples: &mut Vec<_>| {
            let mut decision = super::goals::DecisionContext {
                context,
                graph,
                tables,
                knowledge,
                id,
                activity: search,
                verified_goals: Some(verified_goals),
            };
            let target = super::goals::ObligationTarget {
                obligation,
                point,
                goal,
                unreached,
            };
            let Some(pending) = pending.as_mut() else {
                return decide_indexed_discharged(
                    &mut decision,
                    target,
                    call_witnesses,
                    Some(counterexamples),
                    mode,
                );
            };
            match decide_indexed_discharged_batched(
                &mut decision,
                target,
                call_witnesses,
                Some(counterexamples),
                mode,
            )? {
                BatchedObligationOutcome::Immediate(verdict) => Ok(verdict),
                BatchedObligationOutcome::Deferred { pending: proof, .. } => {
                    pending.push(*proof);
                    Ok(Discharged::Verified)
                }
            }
        };
        let mut strict = deferred_strict_ranks.iter();
        loop {
            rankings::settle_comparisons(
                lowered,
                ranking_bindings,
                decided,
                |obligation, edge, goal| {
                    certify(
                        obligation,
                        ProgramPoint::Edge(edge),
                        goal,
                        settle_mode,
                        counterexamples,
                    )
                },
            )?;
            let mut retry = false;
            for &DeferredObligation {
                index,
                obligation,
                point,
                ref goal,
                mode,
            } in strict.by_ref()
            {
                if matches!(decided[index], Some(Ok(_))) {
                    continue;
                }
                counterexamples.retain(|(entry, _)| *entry != obligation);
                let verdict = certify(obligation, point, goal.clone(), mode, counterexamples);
                retry |= verdict.is_err();
                decided[index] = Some(verdict);
            }
            if !retry {
                return Ok(());
            }
        }
    };
    settle_rank_batch(
        context,
        id,
        verified_goals,
        activity,
        rank_slots,
        decided,
        counterexamples,
        run,
    )
}

#[allow(clippy::too_many_arguments)]
fn settle_rank_batch(
    context: &semantic_vocabulary::PropositionContext,
    id: MachineId,
    verified_goals: &super::VerifiedGoalTable,
    activity: &mut ProofSearchActivity,
    rank_slots: &[usize],
    decided: &mut [Option<Checked<Discharged>>],
    counterexamples: &mut Vec<(ObligationId, prove::OrderCounterexample)>,
    mut run: impl FnMut(
        &mut [Option<Checked<Discharged>>],
        &mut ProofSearchActivity,
        &mut Vec<(ObligationId, prove::OrderCounterexample)>,
        Option<&mut Vec<super::PendingBatchProof>>,
    ) -> Checked<()>,
) -> Checked<()> {
    let batch = rank_slots
        .iter()
        .any(|&index| matches!(decided[index], Some(Err(_))));
    if batch {
        let saved = rank_slots
            .iter()
            .map(|&index| (index, decided[index].clone()))
            .collect::<Vec<_>>();
        let original = counterexamples.clone();
        let mut probe = activity.take_probe();
        let mut pending = Vec::new();
        let result = run(decided, &mut probe, counterexamples, Some(&mut pending));
        let accepted = result.is_ok()
            && (pending.is_empty()
                || super::verify_pending_batch(
                    context,
                    id,
                    &pending,
                    &mut probe.scratch.worker().batch_verify,
                )
                .iter()
                .all(Result::is_ok));
        activity.finish_probe(probe, accepted);
        if accepted {
            for proof in pending {
                commit_verified_goal(verified_goals, id, proof);
            }
        } else {
            for (index, verdict) in saved {
                decided[index] = verdict;
            }
            *counterexamples = original;
            run(decided, activity, counterexamples, None)?;
        }
    } else {
        run(decided, activity, counterexamples, None)?;
    }
    Ok(())
}

fn can_defer_obligations(
    tables: &MachineTables,
    activity: &ProofSearchActivity,
    has_carrier: bool,
) -> bool {
    !tables.obligations.is_empty() && activity.has_constant_search_budget() && !has_carrier
}

/// Select outstanding obligations for the indexed dominator walk.
#[allow(clippy::too_many_arguments)]
fn dispatch_trail(
    trail: &mut prove::dominator_trail::DominatorTrailState,
    items: &[DeferredObligation],
    context: &semantic_vocabulary::PropositionContext,
    graph: &crate::Graph,
    tables: &MachineTables,
    shared: &super::knowledge_index::SharedKnowledgeIndex,
    verified: &super::goals::VerifiedGoalTable,
    id: MachineId,
) -> Checked<Vec<Result<prove::dominator_trail::Verified, usize>>> {
    let mut selected = Vec::new();
    let records_output = verified.records_output();

    for (index, item) in items.iter().enumerate() {
        let mode_supported = matches!(
            item.mode,
            EvidenceMode::None | EvidenceMode::OperationSafety
        );
        if !mode_supported
            || matches!(
                item.point,
                ProgramPoint::BeforeCleanup { .. } | ProgramPoint::AfterCleanup { .. }
            )
            || !tables.obligations.get(item.obligation).is_some_and(|row| {
                !matches!(row.kind, ObligationKind::CollectionRequirement { .. })
            })
            || verified.proofs().is_some_and(|proofs| {
                proofs.candidate(id, item.obligation, &item.goal).is_some()
                    || proofs
                        .candidate_post_opt(id, item.obligation, &item.goal)
                        .is_some()
            })
            || (item.mode == EvidenceMode::None
                && verified
                    .lookup_direct(shared, graph, tables, item.point, &item.goal, false)
                    .is_some())
        {
            continue;
        }
        selected.push(index);
    }
    let results = shared.verify_trail_with_proof_requests(
        trail,
        context,
        graph,
        tables,
        selected
            .iter()
            .map(|&index| {
                let item = &items[index];
                let needs_proof = item.mode == EvidenceMode::OperationSafety || records_output;
                (item.point, &item.goal, None, needs_proof)
            })
            .collect(),
    )?;
    Ok(results
        .into_iter()
        .map(|result| {
            result
                .map(|mut hit| {
                    hit.index = selected[hit.index];
                    hit
                })
                .map_err(|index| selected[index])
        })
        .collect())
}
impl super::knowledge_index::SharedKnowledgeIndex {
    pub(crate) fn verify_trail(
        &self,
        trail: &mut prove::dominator_trail::DominatorTrailState,
        context: &semantic_vocabulary::PropositionContext,
        graph: &crate::Graph,
        tables: &MachineTables,
        items: Vec<(ProgramPoint, &Proposition, Option<usize>)>,
    ) -> Checked<Vec<Result<prove::dominator_trail::Verified, usize>>> {
        self.verify_trail_with_proof_requests(
            trail,
            context,
            graph,
            tables,
            items
                .into_iter()
                .map(|(point, goal, hint)| (point, goal, hint, false))
                .collect(),
        )
    }

    pub(crate) fn verify_trail_with_proof_requests(
        &self,
        trail: &mut prove::dominator_trail::DominatorTrailState,
        context: &semantic_vocabulary::PropositionContext,
        graph: &crate::Graph,
        tables: &MachineTables,
        items: Vec<(ProgramPoint, &Proposition, Option<usize>, bool)>,
    ) -> Checked<Vec<Result<prove::dominator_trail::Verified, usize>>> {
        let shared = self;
        if !self.can_verify_hint_directly(graph) {
            return Ok(Vec::new());
        }
        let slot = Self::block_slot;
        let mut queries = Vec::with_capacity(items.len());
        for (index, &(point, _, _, _)) in items.iter().enumerate() {
            let (block, position) = graph.locate(point)?;
            let edge = if let ProgramPoint::Edge(edge) = point {
                Some(edge)
            } else {
                None
            };
            queries.push((slot(block), position, edge, index));
        }
        if queries.is_empty() {
            return Ok(Vec::new());
        }
        queries.sort_unstable();
        trail.begin(tables.values.len());
        let csr = self.dom_tree_csr(graph)?;
        let mut stack: Vec<(usize, Option<prove::dominator_trail::TrailWatermark>)> =
            Vec::with_capacity(csr.roots.len() + 16);
        for &root in csr.roots.iter() {
            stack.push((root as usize, None));
        }
        let resolve = |index| shared.row_proposition(tables, index);
        let ingest = |trail: &mut prove::dominator_trail::DominatorTrailState, index| {
            trail.ingest(
                &tables.propositions,
                shared.row_fact(index),
                index,
                shared.row_is_axiom(index),
            )
        };
        while let Some((block, leave)) = stack.pop() {
            if let Some(mark) = leave {
                trail.pop_watermark(mark);
                continue;
            }
            stack.push((block, Some(trail.push_watermark())));
            let child_start = csr.offsets[block] as usize;
            let child_end = csr.offsets[block + 1] as usize;
            for &child in &csr.children[child_start..child_end] {
                stack.push((child as usize, None));
            }
            for &row in shared.edge_target_rows_of(block) {
                ingest(trail, row);
            }
            for row in shared.block_entry_extra_rows_of(block) {
                ingest(trail, row);
            }
            let mut rows = shared.block_rows_of(block).iter().peekable();
            for &(_, position, edge, index) in queries
                [queries.partition_point(|query| query.0 < block)..]
                .iter()
                .take_while(|query| query.0 == block)
            {
                while rows.peek().is_some_and(|row| row.position <= position) {
                    ingest(trail, rows.next().expect("peeked").row_idx);
                }
                let mark = edge.map(|edge| {
                    let mark = trail.push_watermark();
                    for row in shared.exact_edge_rows_of(edge) {
                        ingest(trail, row);
                    }
                    mark
                });
                trail.query_with_hint(
                    index,
                    items[index].1,
                    &tables.propositions,
                    context,
                    resolve,
                    items[index].2,
                );
                if let Some(mark) = mark {
                    trail.pop_watermark(mark);
                }
            }
            for row in rows {
                ingest(trail, row.row_idx);
            }
        }
        Ok(trail.batch.verify_with_proof_requests(
            context,
            tables.knowledge.len(),
            |index| items[index].1,
            |index, row| {
                graph
                    .dominates(shared.row_available_from(row), items[index].0)
                    .ok()?
                    .then(|| (shared.row_is_axiom(row), resolve(row)))
            },
            |index| items[index].3,
        ))
    }
}
type DeferredVerdict = (usize, Checked<BatchedObligationOutcome>);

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
    let mut lanes: Vec<_> = (0..workers)
        .map(|_| crate::CheckingScratch::default())
        .collect();
    for window in operations.chunks(window_size) {
        if activity.exhausted_steps() != 0 {
            break;
        }
        let mut batches: Vec<_> = lanes
            .par_iter_mut()
            .enumerate()
            .flat_map(|(worker, scratch)| {
                window
                    .chunks(OPERATIONS_PER_BATCH)
                    .enumerate()
                    .skip(worker)
                    .step_by(workers)
                    .map(|(index, chunk)| {
                        let mut local =
                            activity.independent_scope_with_scratch(std::mem::take(scratch));
                        let output = check(chunk, &mut local);
                        *scratch = std::mem::take(&mut local.scratch);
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

pub(super) type PassOneLoansClean = (
    Box<[ObligationId]>,
    Option<std::sync::Arc<[(EdgeId, PlaceId)]>>,
);

struct PreparedMachineOutcome {
    discharge: MachineDischarge,
    captured_joins: Option<super::PassOneJoinWitness>,
    captured_verified_goals: Option<super::CompressedPassOneVerifiedGoals>,
    captured_loans_clean: Option<PassOneLoansClean>,
    captured_storage_clean: bool,
    pass_one_verified_goal_hits: usize,
    needs_non_deferred_join_retry: bool,
}

pub(super) struct MachineCheckOutcome {
    pub(super) discharge: MachineDischarge,
    pub(super) captured_joins: Option<super::PassOneJoinWitness>,
    pub(super) captured_verified_goals: Option<super::CompressedPassOneVerifiedGoals>,
    pub(super) captured_prepared: Option<super::preparation::PassOnePreparedReuse>,
    pub(super) pass_one_verified_goal_hits: usize,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn machine(
    proofs: Option<std::sync::Arc<super::ledger::MachineProofs>>,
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
    claims_source: minted::MachineClaims<'_>,
    borrow_ends: Option<&[(EdgeId, PlaceId)]>,
    retention: DischargeRetention,
    allow_nested_parallel: bool,
    pass_one_joins: Option<&super::PassOneJoinWitness>,
    pass_one_verified_goals: Option<super::CompressedPassOneVerifiedGoals>,
    pass_one_prepared: Option<super::preparation::PassOnePreparedReuse>,
    pass_one_context: Option<&semantic_vocabulary::PropositionContext>,
    capture_join_witness: bool,
    activity: &mut ProofSearchActivity,
    monitor: &mut crate::reports::slow_check::MachineGuard,
) -> Checked<MachineCheckOutcome> {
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
    let pass_one_prepared_context = pass_one_prepared
        .as_ref()
        .map(|reused| std::sync::Arc::clone(&reused.context));
    let pass_one_loans_clean = pass_one_prepared
        .as_ref()
        .and_then(|reused| reused.loans_clean.clone());
    let pass_one_storage_clean = pass_one_prepared
        .as_ref()
        .is_some_and(|reused| reused.storage_clean);
    monitor.set_subphase("prepare_machine", 0);
    let (prepared, outcome, mut captured_prepared) = with_prepared_machine(
        formed,
        owned_formed,
        pass_one_prepared,
        None,
        capture_join_witness,
        id,
        tables,
        inhabitation,
        match claims_source {
            minted::MachineClaims::Streamed(claims) => minted::ClaimRows::Streamed {
                module_checks: summaries,
                claims,
            },
            minted::MachineClaims::PassOneVerified => minted::ClaimRows::PassOneVerified(summaries),
            minted::MachineClaims::Module => minted::ClaimRows::Module(summaries),
        },
        |prepared, tables| {
            let prepared_context_matches = pass_one_prepared_context
                .as_deref()
                .is_some_and(|p1_ctx| p1_ctx == prepared.context);
            check_prepared_machine(
                proofs.clone(),
                prepared,
                summaries.analyses,
                inhabitation,
                tables,
                unreached,
                call_witnesses,
                carried,
                branches,
                law_instances,
                proved,
                empty_contracts,
                borrow_ends,
                retention,
                allow_nested_parallel,
                pass_one_joins,
                pass_one_verified_goals,
                prepared_context_matches,
                pass_one_prepared_context.as_deref().or(pass_one_context),
                pass_one_loans_clean.as_ref(),
                pass_one_storage_clean,
                capture_join_witness,
                true,
                activity,
                monitor,
            )
        },
    )?;
    let PreparedMachineOutcome {
        mut discharge,
        captured_joins,
        captured_verified_goals,
        captured_loans_clean,
        captured_storage_clean,
        pass_one_verified_goal_hits,
        needs_non_deferred_join_retry,
    } = outcome;
    if needs_non_deferred_join_retry {
        tables.knowledge = Default::default();
        tables.propositions = Default::default();
        let (retry_prepared, retry_outcome, mut retry_captured_prepared) = with_prepared_machine(
            formed,
            None,
            None,
            None,
            capture_join_witness,
            id,
            tables,
            inhabitation,
            match claims_source {
                minted::MachineClaims::Streamed(claims) => minted::ClaimRows::Streamed {
                    module_checks: summaries,
                    claims,
                },
                minted::MachineClaims::PassOneVerified => {
                    minted::ClaimRows::PassOneVerified(summaries)
                }
                minted::MachineClaims::Module => minted::ClaimRows::Module(summaries),
            },
            |prepared, tables| {
                check_prepared_machine(
                    proofs,
                    prepared,
                    summaries.analyses,
                    inhabitation,
                    tables,
                    unreached,
                    call_witnesses,
                    carried,
                    branches,
                    law_instances,
                    proved,
                    empty_contracts,
                    borrow_ends,
                    retention,
                    allow_nested_parallel,
                    None,
                    None,
                    false,
                    None,
                    None,
                    false,
                    capture_join_witness,
                    false,
                    activity,
                    monitor,
                )
            },
        )?;
        let PreparedMachineOutcome {
            discharge: mut retry_discharge,
            captured_joins: retry_joins,
            captured_verified_goals: retry_verified_goals,
            captured_loans_clean: retry_loans_clean,
            captured_storage_clean: retry_storage_clean,
            pass_one_verified_goal_hits: retry_goal_hits,
            ..
        } = retry_outcome;
        if let Some(ref mut prep) = retry_captured_prepared {
            prep.loans_clean = retry_loans_clean;
            prep.storage_clean = retry_storage_clean;
        }
        if !branches.is_empty()
            && retention.retains_branch_warnings()
            && !retry_discharge.branch_warnings.is_materialized()
        {
            retry_discharge.branch_warnings =
                branch_warnings::Deferred::new(retry_prepared.branch_inputs.clone());
        }
        return Ok(MachineCheckOutcome {
            discharge: retry_discharge,
            captured_joins: retry_joins,
            captured_verified_goals: retry_verified_goals,
            captured_prepared: retry_captured_prepared,
            pass_one_verified_goal_hits: retry_goal_hits,
        });
    }
    if let Some(ref mut prep) = captured_prepared {
        prep.loans_clean = captured_loans_clean;
        prep.storage_clean = captured_storage_clean;
    }
    if !branches.is_empty()
        && retention.retains_branch_warnings()
        && !discharge.branch_warnings.is_materialized()
    {
        discharge.branch_warnings = branch_warnings::Deferred::new(prepared.branch_inputs.clone());
    }
    Ok(MachineCheckOutcome {
        discharge,
        captured_joins,
        captured_verified_goals,
        captured_prepared,
        pass_one_verified_goal_hits,
    })
}

/// `analyses` belongs to `prepared`'s module (`finish_discharge` verifies this),
/// so checks below reuse the module's shared descriptor analyses.
#[allow(clippy::too_many_arguments)]
fn check_prepared_machine(
    proofs: Option<std::sync::Arc<super::ledger::MachineProofs>>,
    mut prepared: PreparedMachine<'_, '_>,
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    tables: &mut MachineTables,
    unreached: &[ValueId],
    call_witnesses: &[prove::CallResultWitness],
    carried: Option<&Carried<'_>>,
    branches: &[terminal_check_tables::program::Branch],
    law_instances: equality::LawScope<'_>,
    proved: &[(MachineId, &laws::LawJudgment)],
    empty_contracts: &terminal_semantics::inhabitation::TerminalContracts<'_>,
    borrow_ends: Option<&[(EdgeId, PlaceId)]>,
    retention: DischargeRetention,
    allow_nested_parallel: bool,
    pass_one_joins: Option<&super::PassOneJoinWitness>,
    pass_one_verified_goals: Option<super::CompressedPassOneVerifiedGoals>,
    reused_pass_one_prepared: bool,
    pass_one_context: Option<&semantic_vocabulary::PropositionContext>,
    pass_one_loans_clean: Option<&PassOneLoansClean>,
    pass_one_storage_clean: bool,
    capture_join_witness: bool,
    defer_join_batch: bool,
    activity: &mut ProofSearchActivity,
    monitor: &mut crate::reports::slow_check::MachineGuard,
) -> Checked<PreparedMachineOutcome> {
    fn evidence_mode(
        retention: DischargeRetention,
        tables: &MachineTables,
        obligation: ObligationId,
        kind: &ObligationKind,
    ) -> EvidenceMode {
        match retention {
            DischargeRetention::RetainAll => EvidenceMode::Retained,
            DischargeRetention::ReleaseProofEvidence {
                fact_accounting: crate::FactAccountingMode::AccountPublicationBoundary,
                ..
            } => EvidenceMode::Retained,
            DischargeRetention::ReleaseProofEvidence {
                seal_operations: false,
                ..
            } => EvidenceMode::None,
            DischargeRetention::ReleaseProofEvidence {
                seal_operations: true,
                fact_accounting: crate::FactAccountingMode::Disabled,
                ..
            } => match kind {
                ObligationKind::OperationSafety { .. } => EvidenceMode::OperationSafety,
                ObligationKind::CollectionRequirement { contract, .. } => {
                    if tables
                        .collection_contracts
                        .get(*contract)
                        .is_some_and(|row| row.terminal_obligation == Some(obligation))
                    {
                        EvidenceMode::CollectionRequirement
                    } else {
                        EvidenceMode::None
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
                | ObligationKind::RankComparison { .. } => EvidenceMode::None,
            },
        }
    }

    let mut decided: Vec<Option<Checked<Discharged>>> =
        (0..tables.obligations.len()).map(|_| None).collect();
    let pass_one_context_identical = reused_pass_one_prepared
        || pass_one_context.is_some_and(|p1_ctx| p1_ctx == prepared.context);
    let seed_verified_goals = if pass_one_context_identical
        && activity.mode() != crate::AutomaticDischargeMode::FloorOnly
    {
        pass_one_verified_goals
    } else {
        None
    };
    let mut verified_goals = super::goals::VerifiedGoalTable::new(
        proofs.clone(),
        pass_one_context_identical,
        seed_verified_goals,
    );
    let (module, id) = (prepared.module, prepared.id);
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
    let (_weakened_joins, reusable_knowledge, mut captured_join_witness, deferred_join_batch) =
        prepared.check_joins(
            tables,
            Some(super::preparation::JoinDecisions {
                verdicts: &mut decided,
                release_proofs,
            }),
            Some(&mut counterexamples),
            unreached,
            law_instances,
            allow_nested_parallel,
            Some(&verified_goals),
            pass_one_joins,
            reused_pass_one_prepared,
            capture_join_witness,
            defer_join_batch && release_proofs,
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
    let layout_call_conditions = if has_call_requirements {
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
    let return_conditions = if lowered.contract.ensures.is_empty() {
        Vec::new()
    } else {
        terminal_semantics::layout_return_conditions_in(analyses, lowered).map_err(|detail| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                detail,
            )
        })?
    };
    let content_returns = if lowered
        .contract
        .ensures
        .iter()
        .any(|clause| matches!(clause.proposition, Proposition::ContentConservation(_)))
    {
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
        })?
    } else {
        Vec::new()
    };
    let mut layout_conditions = layout_call_conditions.iter().peekable();
    let mut target_ranges = if module.scalars.scalar_applications.declarations().is_empty() {
        Vec::new()
    } else {
        terminal_semantics::target_scalar_ranges_in(analyses, lowered, types).map_err(|detail| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                detail,
            )
        })?
    }
    .into_iter()
    .peekable();
    let mut knowledge = match reusable_knowledge {
        Some(index) => index,
        None => KnowledgeIndex::checkout_from(&mut activity.scratch, graph, tables)?,
    };
    let mut captured_loans_clean: Option<(
        Box<[ObligationId]>,
        Option<std::sync::Arc<[(EdgeId, PlaceId)]>>,
    )> = None;
    let can_reuse_pass_one_loans =
        pass_one_loans_clean.is_some_and(|(expected_loans, expected_ends)| {
            let ends_match = match (borrow_ends, expected_ends.as_deref()) {
                (None, None) => true,
                (Some(actual), Some(expected)) => actual == expected,
                _ => false,
            };
            if !ends_match {
                return false;
            }
            let mut live_count = 0usize;
            for (obligation, row) in tables.obligations.iter() {
                if matches!(row.kind, ObligationKind::Loan { .. }) {
                    if expected_loans.get(live_count) != Some(&obligation) {
                        return false;
                    }
                    live_count += 1;
                }
            }
            live_count == expected_loans.len()
        });
    // Loan checking can use index proofs here; lifetime, access, and backing stay structural.
    let (lent, conflicts) =
        if can_reuse_pass_one_loans && let Some((expected_loans, _)) = pass_one_loans_clean {
            (
                expected_loans
                    .iter()
                    .map(|&obligation| (obligation, Ok(())))
                    .collect(),
                Vec::new(),
            )
        } else {
            let mut oracle = super::goals::StorageIndexOracle::new(
                super::goals::DecisionContext {
                    context,
                    graph,
                    tables,
                    knowledge: &mut knowledge,
                    id,
                    activity,
                    verified_goals: Some(&verified_goals),
                },
                Construct::Machine,
            );
            let (lent, conflicts) = storage.loans_with_index_proof(
                references,
                analyses,
                tables,
                borrow_ends,
                &mut oracle,
            )?;
            if capture_join_witness
                && conflicts.is_empty()
                && !oracle.queried_any()
                && lent.iter().all(|(_, verdict)| verdict.is_ok())
            {
                let mut lent_ids: Vec<ObligationId> =
                    lent.iter().map(|&(obligation, _)| obligation).collect();
                if lent_ids.len() > 1 && !lent_ids.is_sorted() {
                    lent_ids.sort_unstable();
                }
                captured_loans_clean = Some((
                    lent_ids.into_boxed_slice(),
                    borrow_ends.map(std::sync::Arc::from),
                ));
            }
            (lent, conflicts)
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
    // serially so independent obligations can be batch-verified by tier.
    // Dependent goals must still be decided as they are formed.
    let can_defer = can_defer_obligations(tables, activity, carrier.is_some());
    let identity_comparisons = |goal: &Proposition| {
        // Map boolean results of user comparisons back to equality over the call
        // (`contracts.md#equality-bridges-and-comparison-facts`): `v` is `v == true`,
        // `!v` is `v == false`.
        let boolean = |term: ScalarTerm| ClauseValue {
            carrier: ClauseCarrier::Scalar(term.scalar_type()),
            operand: ClauseOperand::Scalar(term),
        };
        // Built-in integer and `bool` equalities follow from operand identity
        // (`contracts.md`); synthesized record comparisons check each field in turn.
        let comparison = |left, right| ClauseIdentity {
            values: vec![boolean(left), boolean(right)],
            left: 0,
            right: 1,
        };
        let identical_truth = |part: &Proposition| {
            let Proposition::Equal(left, right) = part else {
                return None;
            };
            if left.scalar_type() != right.scalar_type() {
                return None;
            }
            if matches!(left.scalar_type(), ScalarType::BooleanBits(_)) {
                return Some(comparison(left.clone(), right.clone()));
            }
            let ScalarType::Integer(scalar_type) = left.scalar_type() else {
                return None;
            };
            if scalar_type.is_address() {
                return None;
            }
            Some(comparison(
                ScalarTerm::IntegerEqual {
                    scalar_type,
                    left: Box::new(left.clone()),
                    right: Box::new(right.clone()),
                },
                ScalarTerm::Boolean(true),
            ))
        };
        if has_call_congruence
            && let Proposition::Implication {
                premise,
                conclusion,
            } = goal
            && **conclusion == Proposition::Falsehood
            && let Proposition::Equal(left, ScalarTerm::Boolean(true)) = &**premise
            // Unlike a truth proposition, a declaration identity requires
            // the two operands to have exactly the same carrier.
            && left.scalar_type() == ScalarTerm::Boolean(false).scalar_type()
        {
            return vec![comparison(left.clone(), ScalarTerm::Boolean(false))];
        }
        if !identity_known && !has_call_congruence {
            return Vec::new();
        }
        if let Proposition::Conjunction(parts) = goal {
            return parts
                .iter()
                .map(identical_truth)
                .collect::<Option<Vec<_>>>()
                .unwrap_or_default();
        }
        identical_truth(goal).into_iter().collect()
    };
    let discharge_identities = |references: &mut _,
                                obligation: ObligationId,
                                comparisons: Vec<ClauseIdentity>,
                                unproved: Refusal|
     -> Checked<Discharged> {
        let row = tables
            .obligations
            .get(obligation)
            .expect("indexed obligation");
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
    };
    let mut deferred_identity_fallbacks = Vec::new();
    let mut deferred = Vec::new();
    let mut deferred_target_ranges: Vec<(
        usize,
        ObligationId,
        terminal_semantics::TargetScalarRange,
    )> = Vec::new();
    let mut rank_slots = Vec::new();
    let mut deferred_strict_ranks = Vec::new();
    monitor.set_subphase("obligations", tables.knowledge.len());
    for (index, (obligation, row)) in tables.obligations.iter().enumerate() {
        if release_proofs
            && matches!(
                row.kind,
                ObligationKind::RankComparison { .. } | ObligationKind::WellFoundedness { .. }
            )
        {
            rank_slots.push(index);
        }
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
            decided[index] = Some(Ok(Discharged::ConservedContent(std::sync::Arc::from(
                content_returns[index_in_returns].1.as_slice(),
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
                        if evidence_mode(retention, tables, obligation, &row.kind)
                            != EvidenceMode::None
                        {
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
                if evidence_mode(retention, tables, obligation, &row.kind) != EvidenceMode::None {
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
        // If a clean prior proof ledger already holds a `Preserving` certificate
        // for a `Strict` rank comparison edge, defer it to `settle_comparisons`
        // so we kernel-verify `Preserving` + acyclicity first instead of running
        // a doomed `Strict` proof search. If `settle_comparisons` does not accept
        // it, we fail closed below by discharging the original `Strict` goal.
        if let ObligationKind::RankComparison { component, edge } = row.kind
            && let Ok(strict_goal) = &formed_goal
            && let Some(machine_proofs) = verified_goals.proofs()
            && rankings::edge_is_strict(lowered, ranking_bindings, obligation, component, edge)
            && machine_proofs
                .candidate(id, obligation, strict_goal)
                .is_none()
            && let Ok(preserving_goal) = rankings::goal(
                lowered,
                ranking_bindings,
                obligation,
                component,
                edge,
                rankings::Comparison::Preserving,
            )
            && machine_proofs
                .candidate(id, obligation, &preserving_goal)
                .is_some()
        {
            deferred_strict_ranks.push(DeferredObligation {
                index,
                obligation,
                point: discharge_point,
                goal: strict_goal.clone(),
                mode: evidence_mode(retention, tables, obligation, &row.kind),
            });
            decided[index] = Some(Err(refusal(
                RefusalReason::Unproved(terminal_check_tables::UnprovedCause::NoDerivation),
                id,
                Construct::Obligation(obligation),
                "deferred strict rank comparison to preserving certificate check",
            )));
            continue;
        }
        if let (ObligationKind::RankComparison { component, edge }, Ok(goal_prop)) =
            (&row.kind, &formed_goal)
            && rankings::claims_strict(lowered, *edge) == Some(true)
            && let Ok(equal_goal) = rankings::goal(
                lowered,
                ranking_bindings,
                obligation,
                *component,
                *edge,
                rankings::Comparison::Equal,
            )
            && super::goals::strict_rank_is_refuted_by_model(
                context,
                graph,
                tables,
                &mut knowledge,
                id,
                obligation,
                discharge_point,
                goal_prop,
                &equal_goal,
                activity,
            )
        {
            decided[index] = Some(Err(refusal(
                RefusalReason::Unproved(terminal_check_tables::UnprovedCause::NoDerivation),
                id,
                Construct::Obligation(obligation),
                "strict rank decrease is refuted by a reachable scalar model",
            )));
            continue;
        }
        let formed_goal = match formed_goal {
            Ok(goal)
                if can_defer
                    && !matches!(&goal, Proposition::DeclarationIdentity(_))
                    && !super::contains_non_integer_declaration_identity(&goal) =>
            {
                if has_call_congruence || identity_known {
                    let comparisons = identity_comparisons(&goal);
                    if !comparisons.is_empty() {
                        deferred_identity_fallbacks.push((index, obligation, comparisons));
                    }
                }
                deferred.push(DeferredObligation {
                    index,
                    obligation,
                    point: discharge_point,
                    goal,
                    mode: evidence_mode(retention, tables, obligation, &row.kind),
                });
                continue;
            }
            other => other,
        };
        let verdict = formed_goal.and_then(|goal| {
            let expansion_terms = activity.index_expansion_terms();
            let seal_mode = evidence_mode(retention, tables, obligation, &row.kind);
            let mut certify = |goal| {
                decide_indexed_discharged(
                    &mut super::goals::DecisionContext {
                        context,
                        graph,
                        tables,
                        knowledge: &mut knowledge,
                        id,
                        activity,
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
                )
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
                        | other @ Discharged::OperationSeal(_)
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
            let comparisons = identity_comparisons(&goal);
            match certify(goal) {
                Err(unproved)
                    if matches!(unproved.reason, RefusalReason::Unproved(_))
                        && !comparisons.is_empty() =>
                {
                    discharge_identities(references, obligation, comparisons, unproved)
                }
                verdict => verdict,
            }
        });
        decided[index] = Some(verdict);
    }
    let mut deferred_unique: Vec<DeferredObligation> = Vec::with_capacity(deferred.len());
    let mut deferred_dups: Vec<(DeferredObligation, usize)> = Vec::new();
    if deferred.len() >= 2 {
        use std::hash::{BuildHasher as _, Hash as _, Hasher as _};
        let slot_cap = (deferred.len() * 2).next_power_of_two().max(16);
        let mut slots = vec![u32::MAX; slot_cap];
        let mask = slot_cap - 1;
        let mut unique_hashes: Vec<u64> = Vec::with_capacity(deferred.len());
        for item in deferred {
            let mut hasher = arena::BuildIndexHasher.build_hasher();
            item.point.hash(&mut hasher);
            item.goal.hash(&mut hasher);
            let hash = hasher.finish();
            let mut probe = (hash as usize) & mask;
            let mut matched_decided_index: Option<usize> = None;
            loop {
                let entry = slots[probe];
                if entry == u32::MAX {
                    break;
                }
                let pos = entry as usize;
                if unique_hashes[pos] == hash
                    && deferred_unique[pos].point == item.point
                    && deferred_unique[pos].goal == item.goal
                {
                    matched_decided_index = Some(deferred_unique[pos].index);
                    break;
                }
                probe = (probe + 1) & mask;
            }
            if matches!(item.mode, EvidenceMode::None)
                && let Some(canonical_index) = matched_decided_index
            {
                deferred_dups.push((item, canonical_index));
            } else {
                let pos = deferred_unique.len();
                deferred_unique.push(item);
                unique_hashes.push(hash);
                if matched_decided_index.is_none() {
                    slots[probe] = pos as u32;
                }
            }
        }
    } else {
        deferred_unique = deferred;
    }
    let shared = knowledge.shared_handle();
    let mut deferred_verified_inserts: Vec<(Proposition, Vec<Proposition>, Vec<Proposition>)> =
        Vec::new();
    if !deferred_unique.is_empty()
        && prove::dominator_trail::eligible(graph, activity.mode())
        && shared.can_verify_hint_directly(graph)
    {
        let trail = &mut activity.scratch.worker().dominator_trail;
        let mut results = dispatch_trail(
            trail,
            &deferred_unique,
            context,
            graph,
            tables,
            &shared,
            &verified_goals,
            id,
        )?;
        let mut trail_ok = vec![false; deferred_unique.len()];
        for hit in results.iter().flatten() {
            trail_ok[hit.index] = true;
        }
        results.sort_unstable_by_key(|result| match result {
            Ok(hit) => deferred_unique[hit.index].index,
            Err(index) => deferred_unique[*index].index,
        });
        let proofs_ref = verified_goals.proofs();
        for result in results {
            match result {
                Ok(hit) => {
                    let item = &deferred_unique[hit.index];
                    match item.mode {
                        EvidenceMode::None => {
                            if let Some(proofs) = proofs_ref
                                && proofs.records_output()
                            {
                                let earlier_pending_same_goal = deferred_unique[..hit.index]
                                    .iter()
                                    .enumerate()
                                    .any(|(prior_pos, prior)| {
                                        prior.mode == EvidenceMode::None
                                            && prior.goal == item.goal
                                            && !trail_ok[prior_pos]
                                    });
                                if earlier_pending_same_goal {
                                    continue;
                                }
                                if verified_goals.contains_empty(&item.goal) {
                                    decided[item.index] = Some(Ok(Discharged::Verified));
                                    continue;
                                }
                                let Some(proof_node) = hit.proof else {
                                    continue;
                                };
                                let Some(identity) = semantic_vocabulary::EvidenceIdentity::new(
                                    item.obligation.get(),
                                ) else {
                                    continue;
                                };
                                let envelope = proof_admission::ProofEvidenceEnvelope {
                                    identity,
                                    proof_system_marker:
                                        proof_admission::ProofSystemMarker::CURRENT,
                                    proof: proof_node,
                                };
                                proofs.search();
                                proofs.record(
                                    id,
                                    item.obligation,
                                    &item.goal,
                                    &hit.assumptions,
                                    &hit.axioms,
                                    &envelope,
                                );
                                if hit.assumptions.is_empty() && hit.axioms.is_empty() {
                                    verified_goals.insert(
                                        item.goal.clone(),
                                        hit.assumptions,
                                        hit.axioms,
                                    );
                                } else {
                                    deferred_verified_inserts.push((
                                        item.goal.clone(),
                                        hit.assumptions,
                                        hit.axioms,
                                    ));
                                }
                                decided[item.index] = Some(Ok(Discharged::Verified));
                            } else {
                                verified_goals.insert(
                                    item.goal.clone(),
                                    hit.assumptions,
                                    hit.axioms,
                                );
                                decided[item.index] = Some(Ok(Discharged::Verified));
                            }
                        }
                        EvidenceMode::OperationSafety => {
                            let Some(proof_node) = hit.proof else {
                                continue;
                            };
                            let Some(identity) =
                                semantic_vocabulary::EvidenceIdentity::new(item.obligation.get())
                            else {
                                continue;
                            };
                            let envelope = proof_admission::ProofEvidenceEnvelope {
                                identity,
                                proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
                                proof: proof_node,
                            };
                            if let Some(proofs) = proofs_ref {
                                proofs.search();
                            }
                            let observed = super::knowledge_index::formed_observation_axioms(
                                &item.goal,
                                &hit.axioms,
                            );
                            let encoding_refusal = |error| Refusal {
                                reason: RefusalReason::ForeignIdentity,
                                site: terminal_check_tables::RefusalSite::Machine(
                                    id,
                                    Construct::Obligation(item.obligation),
                                ),
                                source_span: None,
                                detail: format!("evidence encoding {error:?}").into_boxed_str(),
                                obligation: None,
                            };
                            let sealed = match observed {
                                std::borrow::Cow::Borrowed(_) => {
                                    terminal_codec::ObligationEvidenceSeal::seal(
                                        id,
                                        item.obligation,
                                        &item.goal,
                                        &hit.assumptions,
                                        &hit.axioms,
                                        &envelope,
                                    )
                                    .map_err(encoding_refusal)
                                    .map(|seal| {
                                        if let Some(proofs) = proofs_ref {
                                            proofs.record_seal(seal.clone());
                                        }
                                        Discharged::OperationSeal(std::sync::Arc::new(seal))
                                    })
                                }
                                std::borrow::Cow::Owned(observed_axioms) => {
                                    if let Some(proofs) = proofs_ref {
                                        proofs.record(
                                            id,
                                            item.obligation,
                                            &item.goal,
                                            &hit.assumptions,
                                            &hit.axioms,
                                            &envelope,
                                        );
                                    }
                                    terminal_codec::ObligationEvidenceSeal::seal(
                                        id,
                                        item.obligation,
                                        &item.goal,
                                        &hit.assumptions,
                                        &observed_axioms,
                                        &envelope,
                                    )
                                    .map_err(encoding_refusal)
                                    .map(|seal| {
                                        Discharged::OperationSeal(std::sync::Arc::new(seal))
                                    })
                                }
                            };
                            decided[item.index] = Some(sealed);
                        }
                        EvidenceMode::CollectionRequirement | EvidenceMode::Retained => {
                            unreachable!("dispatch_trail only selects None and OperationSafety")
                        }
                    }
                }
                // Leave misses undecided for the general prover batch.
                Err(index) => debug_assert!(decided[deferred_unique[index].index].is_none()),
            }
        }
        deferred_unique.retain(|item| decided[item.index].is_none());
    }
    drop(shared);
    let general_prover_queue = deferred_unique;
    let check_deferred = |item: DeferredObligation,
                          knowledge: &mut KnowledgeIndex,
                          activity: &mut ProofSearchActivity,
                          counterexamples: &mut Vec<_>| {
        let verdict = decide_indexed_discharged_batched(
            &mut super::goals::DecisionContext {
                context,
                graph,
                tables,
                knowledge,
                id,
                activity,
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
    let mut pending_meta: Vec<(usize, EvidenceMode)> = Vec::new();
    let mut pending_proofs: Vec<super::PendingBatchProof> = Vec::new();
    let mut record =
        |(index, verdict): DeferredVerdict,
         pending_proofs: &mut Vec<super::PendingBatchProof>,
         pending_meta: &mut Vec<(usize, EvidenceMode)>| match verdict {
            Ok(BatchedObligationOutcome::Immediate(discharged)) => {
                decided[index] = Some(Ok(discharged));
            }
            Ok(BatchedObligationOutcome::Deferred { pending, mode }) => {
                pending_meta.push((index, mode));
                pending_proofs.push(*pending);
            }
            Err(refused) => {
                decided[index] = Some(Err(refused));
            }
        };
    // Sealed operations never read or populate the cache of verified-only
    // goals. Keep counterexamples private until commit.
    use std::hash::BuildHasher as _;
    let shared = knowledge.shared_handle();
    let direct = shared.can_verify_hint_directly(graph);
    let committed = if allow_nested_parallel
        && worker_budget::current_workers() > 1
        && general_prover_queue.len() >= MIN_PARALLEL_OPERATIONS
        && general_prover_queue
            .iter()
            .all(|item| item.mode == EvidenceMode::OperationSafety)
    {
        // Parallelize only the independent prefix. Later repeats can then
        // use a committed proof without reordering budget consumption.
        let mut seen = arena::InlineProbeTable::<usize>::new();
        let independent = if !direct {
            general_prover_queue.len()
        } else {
            general_prover_queue
                .iter()
                .enumerate()
                .take_while(|&(index, item)| {
                    seen.insert_unique(
                        arena::BuildIndexHasher.hash_one(&item.goal),
                        |&prior| general_prover_queue[prior].goal == item.goal,
                        index,
                    )
                })
                .count()
        };
        check_operation_batches(
            &general_prover_queue[..independent],
            activity,
            |chunk, local| {
                let mut scratch = local
                    .scratch
                    .take_knowledge()
                    .unwrap_or_else(|| KnowledgeIndex::from_shared(shared.clone()));
                let mut examples = Vec::new();
                let results: Vec<_> = chunk
                    .iter()
                    .cloned()
                    .map(|item| check_deferred(item, &mut scratch, local, &mut examples))
                    .collect();
                local.scratch.return_knowledge(scratch);
                (results, examples)
            },
            |(results, examples)| {
                counterexamples.extend(examples);
                results
                    .into_iter()
                    .for_each(|result| record(result, &mut pending_proofs, &mut pending_meta));
            },
        )
    } else {
        0
    };
    // Pending proofs are hints only. Rebind all cited rows at the new point
    // and give each reuse its own verdict in the combined kernel batch.
    let mut hints = arena::InlineProbeTable::new();
    let mut hashes = Vec::new();
    let hint_entry =
        |position: usize, prior: &super::verification::PendingBatchProof, hashes: &mut Vec<u64>| {
            let start = hashes.len();
            hashes.extend(
                prior
                    .assumptions
                    .iter()
                    .chain(&prior.axioms)
                    .map(|row| arena::BuildIndexHasher.hash_one(row) | 1),
            );
            (position, start)
        };
    let can_reuse =
        committed < general_prover_queue.len() && general_prover_queue.len() > 1 && direct;
    if can_reuse {
        for (position, prior) in pending_proofs.iter().enumerate() {
            hints.push_unchecked(
                arena::BuildIndexHasher.hash_one(&prior.goal),
                hint_entry(position, prior, &mut hashes),
            );
        }
    }
    for item in general_prover_queue.into_iter().skip(committed) {
        let hash = can_reuse.then(|| arena::BuildIndexHasher.hash_one(&item.goal));
        let mut rebound = None;
        if let Some(hash) = hash {
            hints.get(hash, |&(position, start)| {
                let prior = &pending_proofs[position];
                if prior.goal != item.goal {
                    return false;
                }
                let split = start + prior.assumptions.len();
                let Ok(Some(selected)) = shared.verify_hint_directly(
                    graph,
                    tables,
                    item.point,
                    &prior.assumptions,
                    &hashes[start..split],
                    &prior.axioms,
                    &hashes[split..split + prior.axioms.len()],
                ) else {
                    return false;
                };
                rebound = Some((position, selected));
                true
            });
        }
        if let Some((position, selected)) = rebound {
            let mut evidence = pending_proofs[position].proof_evidence.clone();
            evidence.identity = semantic_vocabulary::EvidenceIdentity::new(item.obligation.get())
                .expect("nonzero obligation");
            pending_meta.push((item.index, item.mode));
            let mut reused = super::verification::prepare_pending_batch_proof(
                item.obligation,
                item.point,
                item.goal,
                selected,
                evidence,
            );
            // A rejected certificate must still trigger ordinary search at
            // each new site. Never copy an obligation-specific seal.
            reused.from_certificate = pending_proofs[position].from_certificate;
            reused.speculative_graft = pending_proofs[position].speculative_graft;
            pending_proofs.push(reused);
            continue;
        }
        let result = check_deferred(item, &mut knowledge, activity, &mut counterexamples);
        let position = pending_proofs.len();
        record(result, &mut pending_proofs, &mut pending_meta);
        if let Some(hash) = hash
            && let Some(prior) = pending_proofs.get(position)
        {
            hints.push_unchecked(hash, hint_entry(position, prior, &mut hashes));
        }
    }
    drop(shared);
    let join_batch_len = match &deferred_join_batch {
        Some(crate::control_flow::joins::DeferredJoinBatch::Seeded { proofs, .. }) => proofs.len(),
        Some(crate::control_flow::joins::DeferredJoinBatch::Normal { proofs, .. }) => proofs.len(),
        None => 0,
    };
    let mut needs_non_deferred_join_retry = false;
    if join_batch_len > 0 || !pending_proofs.is_empty() {
        let combined_proofs: Vec<super::PendingBatchProof>;
        let (join_meta_box, ob_proofs_offset) = match deferred_join_batch {
            Some(crate::control_flow::joins::DeferredJoinBatch::Seeded {
                entries,
                mut proofs,
            }) => {
                let offset = proofs.len();
                proofs.append(&mut pending_proofs);
                combined_proofs = proofs;
                (Some(Err(entries)), offset)
            }
            Some(crate::control_flow::joins::DeferredJoinBatch::Normal {
                meta,
                mut proofs,
                captured_certificates,
                settled_predicates,
                all_slots_proved_if_ok,
            }) => {
                let offset = proofs.len();
                proofs.append(&mut pending_proofs);
                combined_proofs = proofs;
                (
                    Some(Ok((
                        meta,
                        captured_certificates,
                        settled_predicates,
                        all_slots_proved_if_ok,
                    ))),
                    offset,
                )
            }
            None => {
                combined_proofs = pending_proofs;
                (None, 0)
            }
        };
        let batch_results = super::verify_pending_batch(
            context,
            id,
            &combined_proofs,
            &mut activity.scratch.worker().batch_verify,
        );
        let mut combined_iter = combined_proofs.into_iter().zip(batch_results);
        if let Some(join_kind) = join_meta_box {
            match join_kind {
                Err(entries) => {
                    for ((slot, index, obligation, point), (pending, batch_res)) in entries
                        .into_iter()
                        .zip(combined_iter.by_ref().take(ob_proofs_offset))
                    {
                        if batch_res.is_ok() {
                            verified_goals.insert(
                                pending.goal,
                                pending.assumptions.into_vec(),
                                pending.axioms.into_vec(),
                            );
                        } else {
                            let mut local_activity = activity.take_probe();
                            let retry = crate::decide_indexed_with_arrivals(
                                &mut super::goals::DecisionContext {
                                    context,
                                    graph,
                                    tables,
                                    knowledge: &mut knowledge,
                                    id,
                                    activity: &mut local_activity,
                                    verified_goals: Some(&verified_goals),
                                },
                                super::goals::ObligationTarget {
                                    obligation,
                                    point,
                                    goal: pending.goal,
                                    unreached,
                                },
                                super::goals::ArrivalSlot {
                                    verified_arrivals: &prepared.join_plan.verified_arrivals,
                                    slot,
                                    disposition: crate::ArrivalDisposition::VerifyOnly {
                                        cache: false,
                                    },
                                    diagnose: false,
                                    pass_one_arrivals: None,
                                    capture_certificate: None,
                                    capture_used_rows: None,
                                    defer_verify: false,
                                    edge_not_absurd: None,
                                    disjunct_hint: None,
                                },
                                None,
                            );
                            activity.finish_probe(local_activity, retry.is_ok());
                            match retry {
                                Ok(crate::ArrivalOutcome::Verified) => {
                                    decided[index] = Some(Ok(Discharged::Verified));
                                }
                                Ok(crate::ArrivalOutcome::Pending { entry, share_goal }) => {
                                    entry.publish(
                                        &prepared.join_plan.verified_arrivals[slot],
                                        if share_goal {
                                            Some(&verified_goals)
                                        } else {
                                            None
                                        },
                                    );
                                    decided[index] = Some(Ok(Discharged::Verified));
                                }
                                Ok(crate::ArrivalOutcome::Evidence(evidence)) => {
                                    decided[index] = Some(Ok(Discharged::ProofEvidence(
                                        std::sync::Arc::new(evidence),
                                    )));
                                }
                                Ok(
                                    crate::ArrivalOutcome::Cached { .. }
                                    | crate::ArrivalOutcome::DeferredVerify { .. },
                                ) => {
                                    decided[index] = Some(Err(refusal(
                                        RefusalReason::Unproved(
                                            terminal_check_tables::UnprovedCause::NoDerivation,
                                        ),
                                        id,
                                        Construct::Obligation(obligation),
                                        "seeded join arrival retry returned unexpected cached state",
                                    )));
                                }
                                Err(refused) => {
                                    decided[index] = Some(Err(refused));
                                }
                            }
                        }
                    }
                }
                Ok((
                    meta_list,
                    mut captured_certificates,
                    settled_predicates,
                    all_slots_proved_if_ok,
                )) => {
                    let mut all_ok = true;
                    for (meta, (pending, batch_res)) in meta_list
                        .into_iter()
                        .zip(combined_iter.by_ref().take(ob_proofs_offset))
                    {
                        match batch_res {
                            Ok(_) => {
                                if let Some(slots) = captured_certificates.as_mut()
                                    && let Some(cert_slot) = slots.get_mut(meta.slot)
                                {
                                    let concerns = Construct::Obligation(meta.obligation);
                                    let (edge_scalar_arguments, has_erased_arguments) = match (
                                        storage.arrival(meta.edge, concerns),
                                        storage.arrival_erased(meta.edge, concerns),
                                    ) {
                                        (Ok((_, args, _)), Ok(erased)) => {
                                            (args.to_vec().into_boxed_slice(), !erased.is_empty())
                                        }
                                        _ => (Box::default(), true),
                                    };
                                    *cert_slot = Some(super::PassOneArrivalCertificate {
                                        obligation: meta.obligation,
                                        edge_scalar_arguments,
                                        has_erased_arguments,
                                        goal: pending.goal.clone(),
                                        assumptions: std::sync::Arc::from(
                                            pending.assumptions.as_ref(),
                                        ),
                                        axioms: std::sync::Arc::from(pending.axioms.as_ref()),
                                        proof_evidence: pending.proof_evidence,
                                    });
                                }
                                verified_goals.insert(
                                    pending.goal,
                                    pending.assumptions.into_vec(),
                                    pending.axioms.into_vec(),
                                );
                            }
                            Err(refused) => {
                                all_ok = false;
                                if meta.target_can_weaken {
                                    needs_non_deferred_join_retry = true;
                                }
                                decided[meta.index] = Some(Err(refused));
                            }
                        }
                    }
                    if all_ok
                        && all_slots_proved_if_ok
                        && let Some(certs) = captured_certificates
                    {
                        let mut arrival_certificates: Vec<_> =
                            certs.into_iter().flatten().collect();
                        arrival_certificates.sort_unstable_by_key(|cert| cert.obligation);
                        if !settled_predicates.is_empty() || !arrival_certificates.is_empty() {
                            captured_join_witness = Some(super::PassOneJoinWitness {
                                settled_predicates: std::sync::Arc::from(settled_predicates),
                                arrival_certificates: std::sync::Arc::from(arrival_certificates),
                            });
                        }
                    }
                }
            }
        }
        let proofs_ref = verified_goals.proofs();
        for ((index, mode), (pending, batch_res)) in pending_meta.into_iter().zip(combined_iter) {
            match batch_res {
                Ok(route) => {
                    if mode == EvidenceMode::None {
                        commit_verified_goal(&verified_goals, id, pending);
                        decided[index] = Some(Ok(Discharged::Verified));
                        continue;
                    }
                    if pending.from_certificate
                        && let Some(proofs) = proofs_ref
                    {
                        proofs.record_hit();
                    }
                    let used_assumptions = pending.assumptions.into_vec();
                    let used_axioms = pending.axioms.into_vec();
                    verified_goals.insert(
                        pending.goal.clone(),
                        used_assumptions.clone(),
                        used_axioms.clone(),
                    );
                    match mode {
                        EvidenceMode::None => unreachable!("committed above"),
                        EvidenceMode::OperationSafety => {
                            if let Some(existing_seal) = pending.existing_seal {
                                if let Some(proofs) = proofs_ref
                                    && proofs.records_output()
                                {
                                    proofs.record_seal(existing_seal.clone());
                                }
                                decided[index] = Some(Ok(Discharged::OperationSeal(
                                    std::sync::Arc::new(existing_seal),
                                )));
                                continue;
                            }
                            let observed = super::knowledge_index::formed_observation_axioms(
                                &pending.goal,
                                &used_axioms,
                            );
                            let encoding_refusal = |error| Refusal {
                                reason: RefusalReason::ForeignIdentity,
                                site: terminal_check_tables::RefusalSite::Machine(
                                    id,
                                    Construct::Obligation(pending.obligation),
                                ),
                                source_span: None,
                                detail: format!("evidence encoding {error:?}").into_boxed_str(),
                                obligation: None,
                            };
                            let sealed = match observed {
                                std::borrow::Cow::Borrowed(_) => {
                                    terminal_codec::ObligationEvidenceSeal::seal(
                                        id,
                                        pending.obligation,
                                        &pending.goal,
                                        &used_assumptions,
                                        &used_axioms,
                                        &pending.proof_evidence,
                                    )
                                    .map_err(encoding_refusal)
                                    .map(|seal| {
                                        if let Some(proofs) = proofs_ref {
                                            proofs.record_seal(seal.clone());
                                        }
                                        Discharged::OperationSeal(std::sync::Arc::new(seal))
                                    })
                                }
                                std::borrow::Cow::Owned(observed_axioms) => {
                                    if let Some(proofs) = proofs_ref {
                                        proofs.record(
                                            id,
                                            pending.obligation,
                                            &pending.goal,
                                            &used_assumptions,
                                            &used_axioms,
                                            &pending.proof_evidence,
                                        );
                                    }
                                    terminal_codec::ObligationEvidenceSeal::seal(
                                        id,
                                        pending.obligation,
                                        &pending.goal,
                                        &used_assumptions,
                                        &observed_axioms,
                                        &pending.proof_evidence,
                                    )
                                    .map_err(encoding_refusal)
                                    .map(|seal| {
                                        Discharged::OperationSeal(std::sync::Arc::new(seal))
                                    })
                                }
                            };
                            decided[index] = Some(sealed);
                        }
                        EvidenceMode::CollectionRequirement => {
                            if let Some(proofs) = proofs_ref {
                                proofs.record(
                                    id,
                                    pending.obligation,
                                    &pending.goal,
                                    &used_assumptions,
                                    &used_axioms,
                                    &pending.proof_evidence,
                                );
                            }
                            let proposition = pending.goal.clone();
                            let evidence = Evidence {
                                goal: pending.goal,
                                assumptions: std::sync::Arc::from(
                                    pending.assumption_rows.into_vec(),
                                ),
                                axioms: std::sync::Arc::from(pending.axiom_rows.into_vec()),
                                proof_evidence: pending.proof_evidence,
                                fact: proof_admission::AcceptedFact {
                                    obligation: pending.obligation,
                                    proposition,
                                    route,
                                },
                            };
                            decided[index] =
                                Some(Ok(Discharged::ProofEvidence(std::sync::Arc::new(evidence))));
                        }
                        EvidenceMode::Retained => {
                            unreachable!("EvidenceMode::Retained is never deferred for batching")
                        }
                    }
                }
                Err(refused) => {
                    if pending.from_certificate {
                        let fallback = decide_indexed_discharged(
                            &mut super::goals::DecisionContext {
                                context,
                                graph,
                                tables,
                                knowledge: &mut knowledge,
                                id,
                                activity,
                                verified_goals: Some(&verified_goals),
                            },
                            super::goals::ObligationTarget {
                                obligation: pending.obligation,
                                point: pending.point,
                                goal: pending.goal,
                                unreached,
                            },
                            call_witnesses,
                            Some(&mut counterexamples),
                            mode,
                        );
                        decided[index] = Some(fallback);
                    } else {
                        decided[index] = Some(Err(refused));
                    }
                }
            }
        }
    }
    for (goal, assumptions, axioms) in deferred_verified_inserts {
        verified_goals.insert(goal, assumptions, axioms);
    }
    for (dup_item, canonical_index) in deferred_dups {
        if matches!(decided[canonical_index], Some(Ok(_))) {
            decided[dup_item.index] = Some(Ok(Discharged::Verified));
        } else {
            let verdict = decide_indexed_discharged(
                &mut super::goals::DecisionContext {
                    context,
                    graph,
                    tables,
                    knowledge: &mut knowledge,
                    id,
                    activity,
                    verified_goals: Some(&verified_goals),
                },
                super::goals::ObligationTarget {
                    obligation: dup_item.obligation,
                    point: dup_item.point,
                    goal: dup_item.goal,
                    unreached,
                },
                call_witnesses,
                Some(&mut counterexamples),
                dup_item.mode,
            );
            decided[dup_item.index] = Some(verdict);
        }
    }
    // Resolve duplicates first so every identity proof belongs to its own obligation.
    for (index, obligation, comparisons) in deferred_identity_fallbacks {
        if let Some(Err(unproved)) = &decided[index]
            && matches!(unproved.reason, RefusalReason::Unproved(_))
        {
            let verdict =
                discharge_identities(references, obligation, comparisons, unproved.clone());
            if verdict.is_ok() {
                counterexamples.retain(|(entry, _)| *entry != obligation);
            }
            decided[index] = Some(verdict);
        }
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
    settle_machine_ranks(
        lowered,
        ranking_bindings,
        context,
        graph,
        tables,
        &mut knowledge,
        &verified_goals,
        activity,
        unreached,
        call_witnesses,
        release_proofs,
        &rank_slots,
        &deferred_strict_ranks,
        &mut decided,
        &mut counterexamples,
    )?;
    monitor.set_subphase("storage_checks", tables.knowledge.len());
    let mut had_proof_gated_bool_goals = false;
    if !(pass_one_storage_clean && release_proofs) {
        let bool_view_goals = storage.proof_gated_boolean_view_goals(references, tables)?;
        had_proof_gated_bool_goals = !bool_view_goals.is_empty();
        if !bool_view_goals.is_empty() {
            let mut loan_obligations: Vec<((ProgramPoint, ExactPlaceId), (usize, ObligationId))> =
                tables
                    .obligations
                    .iter()
                    .enumerate()
                    .filter_map(|(obligation_index, (obligation, row))| match row.kind {
                        ObligationKind::Loan {
                            captured,
                            access:
                                language_core::ReferenceAccess::Shared
                                | language_core::ReferenceAccess::Mutable,
                            ..
                        } => Some(((row.created_at, captured), (obligation_index, obligation))),
                        ObligationKind::Loan {
                            access: language_core::ReferenceAccess::WriteOnly,
                            ..
                        }
                        | ObligationKind::Claim { .. }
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
                        | ObligationKind::RankComparison { .. } => None,
                    })
                    .collect();
            loan_obligations
                .sort_unstable_by_key(|&(key, (obligation_index, _))| (key, obligation_index));
            loan_obligations.dedup_by_key(|(key, _)| *key);
            for (created_at, captured, operation_id, maybe_goal) in bool_view_goals {
                let Ok(found_slot) =
                    loan_obligations.binary_search_by_key(&(created_at, captured), |&(key, _)| key)
                else {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        Construct::Operation(operation_id),
                        "proof-gated boolean representation view has no loan obligation",
                    ));
                };
                let (index, obligation) = loan_obligations[found_slot].1;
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
                            verified_goals: Some(&verified_goals),
                        },
                        super::goals::ObligationTarget {
                            obligation,
                            point: created_at,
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
    let had_irrefutable_cases = !irrefutable_cases.is_empty();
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
    let has_data_domain = tables
        .obligations
        .iter()
        .any(|(_, row)| matches!(row.kind, ObligationKind::DataDomain { .. }));
    let reuse_clean_storage =
        pass_one_storage_clean && release_proofs && !has_data_domain && !had_irrefutable_cases;
    let mut settled = IdTable::default();
    let mut uses: Vec<crate::StorageUse> = Vec::new();
    let mut closures: Vec<WindowUse> = Vec::new();
    let mut captured_storage_clean = false;
    if reuse_clean_storage {
        for ((obligation, _), verdict) in tables.obligations.iter().zip(decided) {
            settled.push(verdict.unwrap_or_else(|| {
                Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Obligation(obligation),
                    "obligation left undecided",
                ))
            }));
        }
        let mut use_index = None;
        let mut sparse_decision = super::goals::DecisionContext {
            context,
            graph,
            tables,
            knowledge: &mut knowledge,
            id,
            activity,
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
    } else {
        let omission_transfers = storage.omission_transfers(tables)?;
        let mut windows: Vec<places::Window> = Vec::new();
        let mut restoring: Vec<(places::Owner, OperationId)> = Vec::new();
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
                let start =
                    restoring.partition_point(|(owner, _)| owner.key() < window.owner.key());
                let count = restoring[start..].partition_point(|(owner, _)| owner == &window.owner);
                window.restored = &restored[start..start + count];
            }
        }
        drop(restoring);
        let windows = storage.independent_windows(references, tables, &windows)?;
        let (built_uses, case_goals) = storage.uses(
            references,
            tables,
            &omission_transfers,
            empty_contracts,
            inhabitation,
        )?;
        uses = built_uses;
        let had_case_goals = !case_goals.is_empty();
        // Ordinary proved uses never need a lookup table. Build it at the first
        // producer verdict or failed case that actually needs to find a site.
        let mut use_index = None;
        let mut failed_cases = Vec::new();
        for goal in case_goals {
            let proved =
                decide_case_goal(context, graph, tables, &mut knowledge, id, &goal, activity)?;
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
        let byte_establishments = storage.byte_predicate_establishments(analyses, references)?;
        let had_byte_establishments = !byte_establishments.is_empty();
        for judged in byte_establishments {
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
        if capture_join_witness
            && !had_proof_gated_bool_goals
            && !had_irrefutable_cases
            && !has_data_domain
            && !had_case_goals
            && !had_byte_establishments
            && windows.is_empty()
            && closures.is_empty()
            && uses.iter().all(|used| used.verdict.is_ok())
        {
            captured_storage_clean = true;
        }
    }
    let all_ok = settled.values().all(Result::is_ok)
        && uses.iter().all(|used| used.verdict.is_ok())
        && closures.iter().all(|window| window.verdict.is_ok())
        && conflicts.is_empty();
    let eager_warnings = matches!(
        retention,
        DischargeRetention::ReleaseProofEvidence {
            advisories: crate::AdvisoryRequest::Eager,
            ..
        }
    ) && !branches.is_empty()
        && all_ok;
    let materialized_warnings = if eager_warnings {
        // Materialize advisories right here against the warm `KnowledgeIndex`
        // and recycled worker scratch while isolating advisory step counters.
        let mut advisory_activity = ProofSearchActivity::default();
        std::mem::swap(&mut advisory_activity.scratch, &mut activity.scratch);
        monitor.set_subphase("branch_warnings", branches.len());
        let impossible = branch_warnings::Analysis::new(context, graph, tables, lowered, id)
            .run_with_knowledge(branches, Some(&mut knowledge), &mut advisory_activity);
        std::mem::swap(&mut advisory_activity.scratch, &mut activity.scratch);
        branch_warnings::Deferred::from_materialized(impossible)
    } else {
        branch_warnings::Deferred::default()
    };
    let records_output = proofs
        .as_ref()
        .is_some_and(|machine_proofs| machine_proofs.records_output());
    let captured_verified_goals = if capture_join_witness && !records_output && all_ok {
        verified_goals.snapshot_compressed()
    } else {
        None
    };
    let pass_one_verified_goal_hits = verified_goals.pass_one_hits();
    activity.scratch.return_knowledge(knowledge);
    Ok(PreparedMachineOutcome {
        discharge: MachineDischarge {
            verdicts: settled,
            uses,
            windows: closures,
            #[cfg(any(test, feature = "test-support"))]
            weakened_joins: _weakened_joins,
            conflicts,
            counterexamples,
            branch_warnings: materialized_warnings,
            reused_seals: Vec::new(),
        },
        captured_joins: captured_join_witness,
        captured_verified_goals,
        captured_loans_clean,
        captured_storage_clean,
        pass_one_verified_goal_hits,
        needs_non_deferred_join_retry,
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

#[inline]
fn operation_may_emit_storage_facts(kind: &terminal_psi::OperationKind) -> bool {
    use terminal_psi::OperationKind;
    match kind {
        // Pure scalar operations never emit storage read equations, read premises,
        // returned type premises, or subslice predicate premises.
        OperationKind::CpuSupports { .. }
        | OperationKind::ActivateTaskRegister { .. }
        | OperationKind::PackedIntegerUnary { .. }
        | OperationKind::PackedIntegerBinary { .. }
        | OperationKind::PackedIntegerTernary { .. }
        | OperationKind::PackedFloatUnary { .. }
        | OperationKind::PackedFloatBinary { .. }
        | OperationKind::PackedFloatTernary { .. }
        | OperationKind::ReadTaskRegister { .. }
        | OperationKind::ReloadSegmentDescriptors { .. }
        | OperationKind::ReadSegmentSelector { .. }
        | OperationKind::ReadScalarApplication { .. }
        | OperationKind::EstablishNativeCodeLayout { .. }
        | OperationKind::MachineAddress { .. }
        | OperationKind::BorrowAt { .. }
        | OperationKind::UpgradeMutability { .. }
        | OperationKind::StorageAddress { .. }
        | OperationKind::GlobalDescriptorTable { .. }
        | OperationKind::FxState { .. }
        | OperationKind::EstablishAccessReference { .. }
        | OperationKind::EstablishReference { .. }
        | OperationKind::ReleaseReference { .. }
        | OperationKind::EstablishScalarArray { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::ReleaseActivationClaim { .. }
        | OperationKind::SplitActivationClaim { .. }
        | OperationKind::MergeActivationClaim { .. }
        | OperationKind::EstablishStructuralArray { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::EstablishStructuralLocal { .. }
        | OperationKind::EstablishPrimitiveLocal { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::WriteOnlyPrimitiveStore { .. }
        | OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldStore { .. }
        | OperationKind::StructuralByteViewFieldStore { .. }
        | OperationKind::StructuralScalarFieldStore { .. }
        | OperationKind::MoveStructuralField { .. }
        | OperationKind::StoreStructuralField { .. }
        | OperationKind::EstablishScalarCase { .. }
        | OperationKind::EstablishStructuralCase { .. }
        | OperationKind::MoveStructuralValue { .. }
        | OperationKind::DecomposeStructuralValue { .. }
        | OperationKind::TransformContent { .. }
        | OperationKind::EstablishByteSequenceConcatenation { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::ByteSequenceWrite { .. }
        | OperationKind::ByteSequenceEqual { .. }
        | OperationKind::EstablishElementView { .. }
        | OperationKind::EstablishMutableElementView { .. }
        | OperationKind::ElementViewSubslice { .. }
        | OperationKind::ElementViewFixedArray { .. }
        | OperationKind::ElementViewWrite { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::EstablishRecord { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | OperationKind::BooleanNot { .. }
        | OperationKind::BooleanEqual { .. }
        | OperationKind::IntegerEqual { .. }
        | OperationKind::IntegerLessThan { .. }
        | OperationKind::IntegerLessOrEqual { .. }
        | OperationKind::IntegerBitwiseNot { .. }
        | OperationKind::IntegerBitOp { .. }
        | OperationKind::IntegerWiden { .. }
        | OperationKind::IntegerExactCast { .. }
        | OperationKind::IntegerBitwiseAnd { .. }
        | OperationKind::IntegerBitwiseOr { .. }
        | OperationKind::IntegerBitwiseXor { .. }
        | OperationKind::WrappingIntegerShiftLeft { .. }
        | OperationKind::WrappingIntegerShiftRight { .. }
        | OperationKind::ExactIntegerShiftLeft { .. }
        | OperationKind::ExactIntegerShiftRight { .. }
        | OperationKind::ExactIntegerAdd { .. }
        | OperationKind::ExactIntegerSubtract { .. }
        | OperationKind::ExactIntegerMultiply { .. }
        | OperationKind::ExactIntegerDivide { .. }
        | OperationKind::ExactIntegerRemainder { .. }
        | OperationKind::WrappingIntegerDivide { .. }
        | OperationKind::WrappingIntegerRemainder { .. }
        | OperationKind::SaturatingIntegerDivide { .. }
        | OperationKind::SaturatingIntegerRemainder { .. }
        | OperationKind::WrappingIntegerAdd { .. }
        | OperationKind::SaturatingIntegerAdd { .. }
        | OperationKind::WrappingIntegerSubtract { .. }
        | OperationKind::SaturatingIntegerSubtract { .. }
        | OperationKind::WrappingIntegerMultiply { .. }
        | OperationKind::SaturatingIntegerMultiply { .. }
        | OperationKind::TrappingInteger { .. }
        | OperationKind::AtomicFence { .. } => false,
        OperationKind::StorageAlignment { .. }
        | OperationKind::FixedArrayLength { .. }
        | OperationKind::PrimitiveScalarRead { .. }
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldRead { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | OperationKind::StructuralLeafCopy { .. }
        | OperationKind::StructuralCaseLeafCopy { .. }
        | OperationKind::ByteSequenceLength { .. }
        | OperationKind::ByteSequenceRead { .. }
        | OperationKind::ByteSequenceSubslice { .. }
        | OperationKind::ByteSequencePredicate { .. }
        | OperationKind::ElementViewLength { .. }
        | OperationKind::ElementViewRead { .. }
        | OperationKind::CallMachine { .. }
        | OperationKind::Call { .. }
        | OperationKind::CallUnit { .. }
        | OperationKind::CallStructuralScalar { .. }
        | OperationKind::CallStructural { .. }
        | OperationKind::CallStructuralWithScalarArguments { .. }
        | OperationKind::BoundaryCall { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::AtomicAccess { .. } => true,
    }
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
    let mut reaching_pool = places::ReachingPool::default();
    let mut place_shapes = places::PlaceShapeTable::default();
    // Readable record formals of the machine or a loop head satisfy their type's `requires`.
    for (block, premise) in storage.entry_type_premises_reusing(
        references,
        tables,
        &mut reaching_pool,
        &mut place_shapes,
    )? {
        push_knowledge(
            tables,
            premise,
            ProgramPoint::BlockEntry(block),
            Justification::FormalType,
        );
    }
    let has_clauses = storage.has_type_clauses_or_domains();
    for block in &lowered.blocks {
        for operation in &block.operations {
            if !operation_may_emit_storage_facts(&operation.kind) {
                continue;
            }
            let (equation, read_premises) = storage.read_equation_and_premises(
                references,
                tables,
                operation,
                &mut reaching_pool,
            )?;
            if let Some(equation) = equation {
                push_knowledge(
                    tables,
                    equation,
                    ProgramPoint::AfterOperation(operation.id),
                    Justification::OperationSemantics(operation.id),
                );
            }
            for premise in read_premises {
                push_knowledge(
                    tables,
                    premise,
                    ProgramPoint::AfterOperation(operation.id),
                    Justification::OperationSemantics(operation.id),
                );
            }
            if has_clauses
                && matches!(
                    operation.kind,
                    terminal_psi::OperationKind::CallMachine { .. }
                        | terminal_psi::OperationKind::Call { .. }
                        | terminal_psi::OperationKind::CallUnit { .. }
                        | terminal_psi::OperationKind::CallStructuralScalar { .. }
                        | terminal_psi::OperationKind::CallStructural { .. }
                        | terminal_psi::OperationKind::CallStructuralWithScalarArguments { .. }
                        | terminal_psi::OperationKind::BoundaryCall { .. }
                )
            {
                for premise in storage.returned_type_premises(
                    references,
                    tables,
                    operation,
                    &mut place_shapes,
                )? {
                    push_knowledge(
                        tables,
                        premise,
                        ProgramPoint::AfterOperation(operation.id),
                        Justification::OperationSemantics(operation.id),
                    );
                }
            }
            if matches!(
                operation.kind,
                terminal_psi::OperationKind::ByteSequenceSubslice { .. }
            ) {
                for premise in storage.subslice_predicate_premises(references, tables, operation)? {
                    push_knowledge(
                        tables,
                        premise,
                        ProgramPoint::AfterOperation(operation.id),
                        Justification::OperationSemantics(operation.id),
                    );
                }
            }
        }
    }
    // Record excluded cases, payload equations, and payload type clauses on each dispatch edge.
    for block in &lowered.blocks {
        if !matches!(block.terminator, Terminator::StructuralCase { .. }) {
            continue;
        }
        let (excluded, case_names) =
            storage.dispatch_case_facts_reusing(references, tables, block, &mut reaching_pool)?;
        for (edge, selected) in excluded {
            push_knowledge(
                tables,
                Proposition::Falsehood,
                ProgramPoint::Edge(edge),
                Justification::ExcludedDispatchCase { edge, selected },
            );
        }
        let bound_payloads = storage.bound_payloads(block)?;
        let equations = storage
            .payload_equations_for_reusing(
                references,
                tables,
                block,
                &bound_payloads,
                &mut reaching_pool,
            )?
            .into_iter()
            .chain(case_names);
        let premises = storage.payload_premises_for(references, tables, block, &bound_payloads)?;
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
                    let result = operation
                        .result
                        .scalar_ref()
                        .filter(|result| matches!(result.scalar_type, ScalarType::BooleanBits(_)))
                        .ok_or_else(|| {
                            refusal(
                                RefusalReason::ForeignIdentity,
                                id,
                                Construct::Operation(operation.id),
                                "CPU feature test has no declared Boolean result",
                            )
                        })?;
                    for implied in feature.implied() {
                        push_knowledge(
                            tables,
                            Proposition::Implication {
                                premise: Box::new(Proposition::Equal(
                                    ScalarTerm::value(result.id, result.scalar_type),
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
            let condition_type = types
                .get(*condition)
                .copied()
                .filter(|ty| matches!(ty, ScalarType::BooleanBits(_)))
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        Construct::Value(*condition),
                        "branch condition has no declared Boolean type",
                    )
                })?;
            for (edge, holds) in [(when_true.edge, true), (when_false.edge, false)] {
                push_knowledge(
                    tables,
                    Proposition::Equal(
                        ScalarTerm::value(*condition, condition_type),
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
    let mut applied_by_callee: arena::FlatFnvMap<u64, Vec<usize>> = arena::FlatFnvMap::new();
    for (slot, applied) in tables.applied_operations.iter().enumerate() {
        let key = applied.callee.get();
        if let Some(bucket) = applied_by_callee.get_mut(key) {
            bucket.push(slot);
        } else {
            applied_by_callee.insert(key, vec![slot]);
        }
    }
    let mut realized_by_callee: arena::FlatFnvMap<u64, Vec<usize>> = arena::FlatFnvMap::new();
    for (slot, realized) in tables.realized_guarantees.iter().enumerate() {
        let key = realized.callee.get();
        if let Some(bucket) = realized_by_callee.get_mut(key) {
            bucket.push(slot);
        } else {
            realized_by_callee.insert(key, vec![slot]);
        }
    }
    let mut scanned_knowledge_len = 0usize;
    let mut known_identities: Vec<(KnowledgeId, ProgramPoint, Proposition)> = Vec::new();
    let invocation_count = tables.invocations.len();
    for invocation_slot in 0..invocation_count {
        let Some(invocation) = tables.invocations.identity_at(invocation_slot) else {
            continue;
        };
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
            Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) => {
                applied_by_callee
                    .get(callee.get())
                    .map(|slots| {
                        slots
                            .iter()
                            .filter_map(|&slot| {
                                let applied = &tables.applied_operations[slot];
                                (!applied.site.is_some_and(|site| site != row.site))
                                    .then(|| applied.statement.clone())
                            })
                            .collect::<Vec<_>>()
                    })
                    .unwrap_or_default()
            }
            Callee::Declared(_) | Callee::Selected { .. } => Vec::new(),
        };
        // Sibling implementation guarantees for this call (`RealizedGuarantee`).
        let realized = match row.callee {
            Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) => {
                realized_by_callee
                    .get(callee.get())
                    .map(|slots| {
                        slots
                            .iter()
                            .map(|&slot| {
                                let realized = &tables.realized_guarantees[slot];
                                (realized.clause, realized.statement.clone())
                            })
                            .collect::<Vec<_>>()
                    })
                    .unwrap_or_default()
            }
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
            let total_knowledge = tables.knowledge.len();
            if scanned_knowledge_len < total_knowledge {
                for (knowledge_id, known) in tables.knowledge.iter().skip(scanned_knowledge_len) {
                    if tables
                        .propositions
                        .is_declaration_identity(known.proposition)
                        && let Some(identity @ Proposition::DeclarationIdentity(_)) =
                            super::substitution::knowledge_proposition(tables, knowledge_id)
                    {
                        known_identities.push((knowledge_id, known.available_from, identity));
                    }
                }
                scanned_knowledge_len = total_knowledge;
            }
            for (knowledge_id, available_from, identity) in &known_identities {
                if storage
                    .graph()
                    .dominates(*available_from, ProgramPoint::AfterOperation(operation))?
                {
                    stated_identities.push((*knowledge_id, identity.clone()));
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

#[test]
fn pure_calls_defer_arithmetic_and_require_identity_for_equal_results() {
    let source = r#"
machine opaque(value: u64) -> u64 reaches none { value }
machine same(left: u64, right: u64) -> u64 requires left == right { left }
machine entry(value: u64) -> u64 requires value < 100u64 {
    let next: u64 = value + 1u64;
    let after: u64 = next + 1u64;
    let left: u64 = opaque(next);
    let right: u64 = opaque(next);
    same(left, right)
}
"#;
    for valid in [true, false] {
        let source = if valid {
            source.to_owned()
        } else {
            source.replace("right: u64 = opaque(next)", "right: u64 = opaque(after)")
        };
        let lower = || {
            let mut input = crate::test_pipeline::lower_entry_with_core(&source);
            // Supply the selected pure operation equation at the Stage 06 boundary.
            let callee = input
                .module
                .machines
                .iter()
                .find(|body| body.parameters.len() == 1 && body.requires.is_empty())
                .unwrap();
            let caller = input
                .module
                .machines
                .iter()
                .find(|body| body.parameters.len() == 1 && !body.requires.is_empty())
                .unwrap();
            let argument = callee.parameters[0];
            let result = callee.result.scalar().unwrap();
            let carrier = ClauseCarrier::Scalar(argument.scalar_type);
            let statement = Proposition::DeclarationIdentity(ClauseIdentity {
                values: vec![
                    ClauseValue {
                        carrier,
                        operand: ClauseOperand::Scalar(ScalarTerm::value(
                            argument.id,
                            argument.scalar_type,
                        )),
                    },
                    ClauseValue {
                        carrier,
                        operand: ClauseOperand::Application {
                            declaration: semantic_vocabulary::ClauseDeclaration::Source {
                                supplier: None,
                                member: (1, 1),
                            },
                            arguments: vec![0],
                        },
                    },
                    ClauseValue {
                        carrier,
                        operand: ClauseOperand::Scalar(ScalarTerm::value(
                            result.id,
                            result.scalar_type,
                        )),
                    },
                ],
                left: 1,
                right: 2,
            });
            input
                .tables
                .machines
                .get_mut(caller.id)
                .unwrap()
                .applied_operations
                .push(terminal_check_tables::AppliedOperation {
                    callee: callee.id,
                    site: None,
                    statement,
                });
            input
        };
        let mut input = lower();
        let mut activity = ProofSearchActivity::default();
        let result = crate::discharge(&mut input, &mut activity).unwrap();
        let (id, tables) = input
            .tables
            .machines
            .iter()
            .find(|(_, tables)| {
                tables.knowledge.iter().any(|(_, row)| {
                    matches!(row.justification, Justification::CallCongruence { .. })
                })
            })
            .expect("pure calls");
        assert!(can_defer_obligations(tables, &activity, false));
        let verdicts = &result.machines.get(id).unwrap().verdicts;
        let mut arithmetic = Vec::new();
        let mut comparisons = 0;
        for (obligation, row) in tables.obligations.iter() {
            let verdict = verdicts.get(obligation).unwrap();
            if matches!(row.kind, ObligationKind::CallRequirement { .. }) {
                comparisons += 1;
                if valid {
                    assert!(
                        matches!(verdict, Ok(Discharged::Identity(_))),
                        "{verdict:?}"
                    );
                } else {
                    let refusal = verdict.as_ref().unwrap_err();
                    assert!(matches!(refusal.reason, RefusalReason::Unproved(_)));
                    assert_eq!(
                        refusal.site.in_machine(),
                        Some((id, Construct::Obligation(obligation)))
                    );
                }
            } else {
                assert!(verdict.is_ok(), "{verdict:?}");
                if matches!(row.kind, ObligationKind::OperationSafety { .. }) {
                    let Ok(Discharged::ProofEvidence(evidence)) = verdict else {
                        panic!("missing arithmetic evidence")
                    };
                    arithmetic.push(DeferredObligation {
                        index: arithmetic.len(),
                        obligation,
                        point: row.created_at,
                        goal: evidence.goal.clone(),
                        mode: EvidenceMode::OperationSafety,
                    });
                }
            }
        }
        assert!(arithmetic.len() >= 2);
        let graph = crate::Graph::new(id, input.module.machine(id).unwrap(), tables).unwrap();
        let mut knowledge = KnowledgeIndex::new(&graph, tables).unwrap();
        let context = semantic_vocabulary::PropositionContext::from_value_types(
            tables.values.iter().map(|(id, row)| (id, row.scalar_type)),
        )
        .unwrap();
        // These wide overflow checks need the general prover. Exercise the
        // same release-mode batch as publication with the retained goals.
        let mut pending = Vec::new();
        for item in arithmetic {
            let outcome = decide_indexed_discharged_batched(
                &mut super::goals::DecisionContext {
                    context: &context,
                    graph: &graph,
                    tables,
                    knowledge: &mut knowledge,
                    id,
                    activity: &mut activity,
                    verified_goals: None,
                },
                super::goals::ObligationTarget {
                    obligation: item.obligation,
                    point: item.point,
                    goal: item.goal,
                    unreached: &[],
                },
                &[],
                None,
                item.mode,
            )
            .unwrap();
            let BatchedObligationOutcome::Deferred { pending: proof, .. } = outcome else {
                panic!("overflow proof must enter the verification batch")
            };
            pending.push(*proof);
        }
        let verified = super::verify_pending_batch(&context, id, &pending, &mut Default::default());
        assert_eq!(verified.len(), pending.len());
        assert!(verified.iter().all(Result::is_ok));
        assert_eq!(comparisons, 1);
        assert_eq!(
            matches!(
                crate::judge(Ok(lower())).unwrap(),
                crate::RouteVerdict::Accepted(_)
            ),
            valid
        );
    }
}

#[cfg(test)]
mod kernel_batch_tests {
    use super::*;
    use crate::discharge::{
        VerifiedGoalTable,
        ledger::{Batch, ProofSession},
    };
    use artifacts::compile_timings::counters::compile_work_counters;
    use semantic_vocabulary::PropositionContext;

    fn isolated(name: &str) -> bool {
        const CHILD: &str = "OMEGA_MACHINE_BATCH_TEST";
        if std::env::var_os(CHILD).is_some() {
            return true;
        }
        assert!(
            std::process::Command::new(std::env::current_exe().unwrap())
                .arg(name)
                .env(CHILD, "1")
                .status()
                .unwrap()
                .success()
        );
        false
    }

    #[test]
    fn closed_goals_record_identical_pass_two_seals() {
        if !isolated("closed_goals_record_identical_pass_two_seals") {
            return;
        }
        let input = crate::test_pipeline::lower_entry_with_core(
            "machine entry(value: u64) -> u64 { value }",
        );
        let machine = &input.module.machines[0];
        let id = machine.id;
        let tables = input.tables.machines.get(id).unwrap();
        let graph = crate::control_flow::graph::Graph::new(id, machine, tables).unwrap();
        let context = PropositionContext::default();
        let run = |batching: bool| {
            let mut activity = ProofSearchActivity::default();
            let session = ProofSession::new([1; 32], None);
            let batch =
                Batch::prepare_pass_one(&session, &input.module, &input.tables, &activity).unwrap();
            assert!(batch.machines[0].records_output());
            let goals = VerifiedGoalTable::new(Some(batch.machines[0].clone()), false, None);
            let mut knowledge = KnowledgeIndex::new(&graph, tables).unwrap();
            let mut pending = Vec::new();
            let before = compile_work_counters().kernel_verifications;
            let targets = [
                Proposition::Truth,
                Proposition::Equal(ScalarTerm::Boolean(true), ScalarTerm::Boolean(true)),
            ];
            // The serial cache omits the repeated closed goal from output.
            for (index, goal) in targets
                .iter()
                .cloned()
                .chain([Proposition::Truth])
                .enumerate()
            {
                let mut decision = super::super::goals::DecisionContext {
                    context: &context,
                    graph: &graph,
                    tables,
                    knowledge: &mut knowledge,
                    id,
                    activity: &mut activity,
                    verified_goals: Some(&goals),
                };
                let target = super::super::goals::ObligationTarget {
                    obligation: ObligationId::new(index as u64 + 1).unwrap(),
                    point: ProgramPoint::BlockEntry(machine.blocks[0].id),
                    goal,
                    unreached: &[],
                };
                if batching {
                    let BatchedObligationOutcome::Deferred { pending: proof, .. } =
                        decide_indexed_discharged_batched(
                            &mut decision,
                            target,
                            &[],
                            None,
                            EvidenceMode::None,
                        )
                        .unwrap()
                    else {
                        panic!("closed proof verified eagerly")
                    };
                    assert!(proof.assumptions.is_empty() && proof.axioms.is_empty());
                    pending.push(*proof);
                } else {
                    decide_indexed_discharged(&mut decision, target, &[], None, EvidenceMode::None)
                        .unwrap();
                }
            }
            if batching {
                assert!(
                    super::super::verify_pending_batch(
                        &context,
                        id,
                        &pending,
                        &mut Default::default()
                    )
                    .iter()
                    .all(Result::is_ok)
                );
                for proof in pending {
                    commit_verified_goal(&goals, id, proof);
                }
                assert_eq!(compile_work_counters().kernel_verifications - before, 1);
            }
            batch.finish();
            let pass_two = Batch::prepare_pass_two(&session, &input.module, &activity).unwrap();
            let before = compile_work_counters().kernel_verifications;
            for (index, goal) in targets.iter().enumerate() {
                let obligation = ObligationId::new(index as u64 + 1).unwrap();
                let proofs = &pass_two.machines[0];
                let seal = proofs.candidate(id, obligation, goal).unwrap();
                assert!(matches!(
                    proofs.try_reuse_pass_one_empty_candidate(
                        id,
                        obligation,
                        goal,
                        seal,
                        EvidenceMode::None
                    ),
                    Some(Discharged::Verified)
                ));
            }
            assert_eq!(compile_work_counters().kernel_verifications, before);
            drop(pass_two);
            let seals = session
                .take_output()
                .unwrap()
                .decode_machine_seals(0)
                .unwrap();
            assert_eq!(seals.len(), 2);
            seals
        };
        assert_eq!(run(false), run(true));
    }

    #[test]
    fn multi_edge_rank_settlement_and_strict_retries_share_one_check() {
        if !isolated("multi_edge_rank_settlement_and_strict_retries_share_one_check") {
            return;
        }
        let mut input = crate::test_pipeline::lower_entry_with_core(
            r#"
machine entry(value: u64) -> u64 terminates by value {
    transition value == 0u64 {
        true -> entry(value),
        false -> entry(value)
    }
}
"#,
        );
        // Lowering recognizes unchanged transfers as preserving. Claim strict
        // descent on the same edges to exercise the checker's equality diagnosis.
        let Some(terminal_psi::TerminalRankedScc::Natural(cycles)) =
            &mut input.module.machines[0].ranked_scc
        else {
            panic!("expected natural rank")
        };
        for cycle in cycles {
            for edge in &mut cycle.edges {
                edge.comparison = terminal_psi::TerminalNaturalRankComparison::Strict;
            }
        }
        let id = input.module.machines[0].id;
        let formed = formation::FormedModule::new(
            &input.module,
            &input.nominal_calls,
            &input.static_schemas,
        );
        let inhabitation = crate::discharge::prepare_inhabitation(&input.module, id).unwrap();
        let tables = input.tables.machines.get_mut(id).unwrap();
        with_prepared_machine(
            formed,
            None,
            None,
            None,
            false,
            id,
            tables,
            &inhabitation,
            minted::ClaimRows::Alone,
            |prepared, tables| {
                let mut initial = vec![None; tables.obligations.len()];
                let mut slots = Vec::new();
                let mut strict = Vec::new();
                for (index, (obligation, row)) in tables.obligations.iter().enumerate() {
                    if let ObligationKind::WellFoundedness { component } = row.kind {
                        slots.push(index);
                        let relation = rankings::well_founded(
                            prepared.lowered,
                            prepared.ranking_bindings,
                            obligation,
                            component,
                        )?;
                        initial[index] = Some(Ok(Discharged::FiniteIntegerRanking(
                            std::sync::Arc::new(relation),
                        )));
                    } else if let ObligationKind::RankComparison { component, edge } = row.kind {
                        slots.push(index);
                        let goal = rankings::goal(
                            prepared.lowered,
                            prepared.ranking_bindings,
                            obligation,
                            component,
                            edge,
                            rankings::Comparison::Claimed,
                        )?;
                        strict.push(DeferredObligation {
                            index,
                            obligation,
                            point: ProgramPoint::Edge(edge),
                            goal,
                            mode: EvidenceMode::None,
                        });
                        initial[index] = Some(Err(refusal(
                            RefusalReason::Unproved(
                                terminal_check_tables::UnprovedCause::NoDerivation,
                            ),
                            id,
                            Construct::Obligation(obligation),
                            "deferred strict rank",
                        )));
                    }
                }
                assert!(strict.len() >= 2);
                let run = |rank_slots: &[usize]| {
                    let mut decided = initial.clone();
                    let mut knowledge = KnowledgeIndex::new(prepared.graph, tables).unwrap();
                    let before = compile_work_counters().kernel_verifications;
                    settle_machine_ranks(
                        prepared.lowered,
                        prepared.ranking_bindings,
                        prepared.context,
                        prepared.graph,
                        tables,
                        &mut knowledge,
                        &VerifiedGoalTable::default(),
                        &mut ProofSearchActivity::default(),
                        &[],
                        &[],
                        true,
                        rank_slots,
                        &strict,
                        &mut decided,
                        &mut Vec::new(),
                    )
                    .unwrap();
                    let count = compile_work_counters().kernel_verifications - before;
                    let errors = strict
                        .iter()
                        .map(|item| {
                            let error = decided[item.index].as_ref().unwrap().as_ref().unwrap_err();
                            assert!(error.detail.contains("provably equal"), "{error:?}");
                            (error.site, error.reason, error.detail.clone())
                        })
                        .collect::<Vec<_>>();
                    (count, errors)
                };
                let (_, serial) = run(&[]);
                let (count, batched) = run(&slots);
                assert_eq!(serial, batched);
                assert_eq!(count, 1);
                Ok(())
            },
        )
        .unwrap();
    }

    #[test]
    fn rank_batch_checks_edges_together_and_restores_rejected_slots() {
        if !isolated("rank_batch_checks_edges_together_and_restores_rejected_slots") {
            return;
        }
        use proof_admission::{
            PrimitiveJudgment, ProofEvidenceEnvelope, ProofNode, ProofRule, ProofSystemMarker,
        };
        let id = MachineId::new(1).unwrap();
        let obligation = ObligationId::new(2).unwrap();
        let refusal = refusal(
            RefusalReason::Unproved(terminal_check_tables::UnprovedCause::NoDerivation),
            id,
            Construct::Obligation(obligation),
            "strict comparison refused",
        );
        for reject in [false, true] {
            let mut decided = [Some(Err(refusal.clone())), Some(Err(refusal.clone()))];
            let before = compile_work_counters().kernel_verifications;
            let result = settle_rank_batch(
                &PropositionContext::default(),
                id,
                &VerifiedGoalTable::default(),
                &mut ProofSearchActivity::default(),
                &[0, 1],
                &mut decided,
                &mut Vec::new(),
                |slots, _, _, pending| {
                    let Some(pending) = pending else {
                        assert!(slots.iter().all(
                            |slot| matches!(slot,Some(Err(error)) if error.detail == refusal.detail)
                        ));
                        return Err(refusal.clone());
                    };
                    for (index, slot) in slots.iter_mut().enumerate() {
                        let raw = index as u64 + 1;
                        let goal = if reject && index == 1 {
                            Proposition::Falsehood
                        } else {
                            Proposition::Truth
                        };
                        pending.push(
                            super::super::verification::prepare_pending_certificate_proof(
                                ObligationId::new(raw).unwrap(),
                                ProgramPoint::Edge(EdgeId::new(raw).unwrap()),
                                goal.clone(),
                                vec![],
                                vec![],
                                vec![],
                                vec![],
                                ProofEvidenceEnvelope {
                                    identity: semantic_vocabulary::EvidenceIdentity::new(raw)
                                        .unwrap(),
                                    proof_system_marker: ProofSystemMarker::CURRENT,
                                    proof: ProofNode {
                                        conclusion: goal,
                                        rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
                                    },
                                },
                                None,
                                false,
                                false,
                            ),
                        );
                        *slot = Some(Ok(Discharged::Verified));
                    }
                    Ok(())
                },
            );
            if reject {
                let error = result.unwrap_err();
                assert_eq!(error.site, refusal.site);
                assert_eq!(error.detail, refusal.detail);
            } else {
                result.unwrap();
                assert_eq!(compile_work_counters().kernel_verifications - before, 1);
            }
        }
    }
}
