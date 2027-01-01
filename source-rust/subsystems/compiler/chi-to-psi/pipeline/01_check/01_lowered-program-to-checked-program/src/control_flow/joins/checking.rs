// Runs the wave-based fixed-point loop that checks arrival obligations and weakens failed inferred join predicates.

use arena::NumericId;
use semantic_vocabulary::{BlockId, ObligationId, Proposition};
use terminal_check_tables::values::Justification;
use terminal_check_tables::{Checked, Construct, MachineTables, ProgramPoint, RefusalReason};

use super::inference::prepare;
use super::scope::{block_position, for_each_machine_invariant, has_machine_invariants};
use super::{BlockPredicates, CheckedJoinFacts, Machine, SavedJoinVerdict};
use crate::storage::places::InlineBitset;
use crate::{Discharged, refusal};

const PARALLEL_ARRIVAL_THRESHOLD: usize = 32;
const PARALLEL_ARRIVAL_CHUNK: usize = 8;

struct PendingArrivalMeta {
    slot: usize,
    index: usize,
    obligation: ObligationId,
    target: BlockId,
    target_can_weaken: bool,
    cache: bool,
}

type UsedRows = Option<Box<[terminal_check_tables::KnowledgeId]>>;

#[inline]
fn knowledge_row_bit(row: terminal_check_tables::KnowledgeId) -> usize {
    usize::try_from(row.get() - 1).unwrap_or(usize::MAX)
}

fn cited_rows_unchanged(rows: &UsedRows, weakened: &InlineBitset) -> bool {
    rows.as_deref().is_some_and(|rows| {
        !rows
            .iter()
            .any(|&row| weakened.contains(knowledge_row_bit(row)))
    })
}

// Arrival formation has already renamed each scalar parameter to its live argument.
// A matching equality only orders search. The kernel still checks the whole arm.
fn structural_arm(
    graph: &crate::Graph,
    lowered: &terminal_psi::TerminalMachine,
    tables: &MachineTables,
    goal: &Proposition,
    arguments: &[semantic_vocabulary::ValueId],
) -> Option<usize> {
    use semantic_vocabulary::ScalarTerm;
    let Proposition::Disjunction(arms) = conjuncts(goal)
        .iter()
        .find(|part| matches!(part, Proposition::Disjunction(_)))?
    else {
        return None;
    };
    let matches_actual = |subject: &ScalarTerm, actual: &ScalarTerm| {
        let ScalarTerm::Value { id, .. } = subject else {
            return false;
        };
        if !arguments.contains(id) {
            return false;
        }
        if subject == actual {
            return true;
        }
        if !matches!(actual, ScalarTerm::Integer { .. } | ScalarTerm::Boolean(_)) {
            return false;
        }
        let Some(row) = tables.values.get(*id) else {
            return false;
        };
        let terminal_check_tables::values::ValueOrigin::Operation(operation) = row.origin else {
            return false;
        };
        let Ok((block, position)) = graph.locate(ProgramPoint::AfterOperation(operation)) else {
            return false;
        };
        let Some(source) = lowered
            .blocks
            .get(block_position(block))
            .and_then(|block| block.operations.get(position.checked_sub(1)?))
        else {
            return false;
        };
        if source.id != operation {
            return false;
        }
        if let (
            terminal_psi::OperationKind::IntegerConstant { value },
            ScalarTerm::Integer { value: literal, .. },
        ) = (&source.kind, actual)
        {
            return value == literal;
        }
        matches!((&source.kind, actual),
            (terminal_psi::OperationKind::BooleanConstant { value }, ScalarTerm::Boolean(literal))
                if value == literal)
    };
    let mut matching = arms.iter().enumerate().filter(|(_, arm)| {
        conjuncts(arm).iter().any(|part| {
            let Proposition::Equal(left, right) = part else {
                return false;
            };
            matches_actual(left, right) || matches_actual(right, left)
        })
    });
    let (index, _) = matching.next()?;
    matching.next().is_none().then_some(index)
}

#[derive(Clone, Copy)]
struct ArrivalTrail<'a> {
    graph: &'a crate::Graph,
    context: &'a semantic_vocabulary::PropositionContext,
    verified_goals: Option<&'a crate::discharge::VerifiedGoalTable>,
}

fn verify_arrivals<'goal>(
    machine: ArrivalTrail<'_>,
    tables: &MachineTables,
    knowledge: &mut Option<crate::KnowledgeIndex>,
    activity: &mut crate::ProofSearchActivity,
    items: impl Iterator<Item = (usize, ProgramPoint, &'goal Proposition, Option<usize>)>,
    slot_used_rows: &mut [UsedRows],
) -> Checked<InlineBitset> {
    let mut settled = InlineBitset::new();
    let Some(verified) = machine.verified_goals else {
        return Ok(settled);
    };
    if !crate::prove::dominator_trail::eligible(machine.graph, activity.mode()) {
        return Ok(settled);
    }
    let mut shared = knowledge.as_ref().map(crate::KnowledgeIndex::shared_handle);
    let mut arrivals = Vec::new();
    let mut slots = Vec::new();
    for (slot, point, goal, hint) in items {
        if matches!(goal, Proposition::Truth) || !matches!(point, ProgramPoint::Edge(_)) {
            continue;
        }
        if shared.is_none() && verified.contains_empty(goal) {
            slot_used_rows[slot] = Some(Box::default());
            settled.insert(slot);
            continue;
        }
        let index = match &shared {
            Some(index) => index,
            None => {
                let built = knowledge.insert(crate::KnowledgeIndex::checkout_from(
                    &mut activity.scratch,
                    machine.graph,
                    tables,
                )?);
                shared.insert(built.shared_handle())
            }
        };
        if let Some((rows, _)) =
            verified.lookup_direct_with_rows(index, machine.graph, tables, point, goal, false)
        {
            slot_used_rows[slot] = Some(rows.into_boxed_slice());
            settled.insert(slot);
            continue;
        }
        slots.push((slot, point, goal));
        arrivals.push((point, goal, hint));
    }
    if arrivals.is_empty() {
        return Ok(settled);
    }
    verify_arrival_trail(
        machine,
        tables,
        knowledge.as_ref().expect("arrival knowledge"),
        activity,
        &slots,
        arrivals,
        slot_used_rows,
        settled,
    )
}

fn verify_arrival_trail(
    machine: ArrivalTrail<'_>,
    tables: &MachineTables,
    knowledge: &crate::KnowledgeIndex,
    activity: &mut crate::ProofSearchActivity,
    slots: &[(usize, ProgramPoint, &Proposition)],
    arrivals: Vec<(ProgramPoint, &Proposition, Option<usize>)>,
    slot_used_rows: &mut [UsedRows],
    mut settled: InlineBitset,
) -> Checked<InlineBitset> {
    let verified = machine.verified_goals.expect("verified arrival goals");
    let shared = knowledge.shared_handle();
    let trail = &mut activity.scratch.worker().dominator_trail;
    let recording = verified.records_output();
    let hits = if recording {
        shared.verify_trail_with_proof_requests(
            trail,
            machine.context,
            machine.graph,
            tables,
            arrivals
                .into_iter()
                .map(|(point, goal, hint)| (point, goal, hint, recording))
                .collect(),
        )?
    } else {
        shared.verify_trail(trail, machine.context, machine.graph, tables, arrivals)?
    };

    for hit in hits.into_iter().flatten() {
        if recording && hit.proof.is_none() {
            continue;
        }
        let (slot, point, goal) = slots[hit.index];
        let used_rows = crate::discharge::resolve_certificate_rows_directly(
            &shared,
            machine.graph,
            tables,
            point,
            &hit.assumptions,
            &hit.axioms,
            true,
        )?;
        verified.insert(goal.clone(), hit.assumptions, hit.axioms);
        if let Some((assumption_rows, _)) = used_rows {
            slot_used_rows[slot] = Some(assumption_rows.into_boxed_slice());
            settled.insert(slot);
        }
    }
    Ok(settled)
}

/// Admits the declared join predicates and infers the others (`prepare`),
/// then decides every `ArrivalInvariant` obligation into `decided`. A failed
/// arrival weakens the inferred predicate before giving up its last facts.
/// Its original declared predicate, when present, remains mandatory. Then
/// revisit arrivals whose goal changed or whose available premises include a
/// weakened block. All other arrivals have the same goal and proof inputs.
/// Each round weakens at least one predicate, so this ends.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check<'a>(
    machine: &Machine<'_, 'a>,
    tables: &mut MachineTables,
    release_proofs: bool,
    mut decided: Option<&mut [Option<Checked<Discharged>>]>,
    mut counterexamples: Option<&mut Vec<(ObligationId, crate::prove::OrderCounterexample)>>,
    activity: &mut crate::ProofSearchActivity,
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
) -> Checked<(Vec<BlockId>, Option<crate::KnowledgeIndex>)> {
    // Keep the producer's original predicates separate from inferred facts.
    // An inference can be discarded; a failed declared claim still rejects.
    let prior_len = tables.knowledge.contract_and_join_rows().map(<[_]>::len);
    let has_work = machine.plan.has_work();
    let reuse = machine.formed_body_facts && prior_len.is_some() && has_work;
    let invariants = &machine.module.proofs.scalar_block_invariants;
    // No rows can be inferred or checked without candidates or arrivals.
    // Authored invariants still need admission even on a straight-line body.
    if !has_work && !has_machine_invariants(invariants, machine.id) {
        if decided.is_some() {
            machine.plan.release_caches();
        }
        return Ok((Vec::new(), None));
    }
    let block_count = if has_work {
        machine.lowered.blocks.len()
    } else {
        0
    };
    let mut predicates = BlockPredicates::new(block_count, tables);
    let mut prepared_knowledge: Option<crate::KnowledgeIndex> = None;
    let mut slot_used_rows: Vec<UsedRows> = vec![None; machine.plan.obligations.len()];
    let restored = if reuse {
        let mut checked = machine.plan.checked.lock().expect("join facts");
        if decided.is_some() {
            if checked
                .as_ref()
                .is_some_and(|facts| facts.restore(tables, machine.unreached, &mut predicates))
            {
                let facts = checked.take().expect("checked present");
                let materialized = facts.verdicts.and_then(|saved| {
                    let mut out = Vec::with_capacity(saved.len());
                    for (index, item) in saved {
                        let discharged = match item {
                            SavedJoinVerdict::Cached {
                                slot,
                                assumptions,
                                axioms,
                            } => {
                                let cached = machine
                                    .plan
                                    .verified_arrivals
                                    .get(slot)?
                                    .lock()
                                    .expect("verified arrival")
                                    .take()?;
                                Discharged::ProofEvidence(std::sync::Arc::new(
                                    cached.into_evidence(assumptions, axioms)?,
                                ))
                            }
                            SavedJoinVerdict::Inline(discharged) => discharged,
                        };
                        out.push((index, discharged));
                    }
                    Some(out)
                });
                Some((facts.weakened, materialized))
            } else {
                None
            }
        } else {
            checked.as_ref().and_then(|facts| {
                facts
                    .restore(tables, machine.unreached, &mut predicates)
                    .then(|| (facts.weakened.clone(), None))
            })
        }
    } else {
        None
    };
    if let Some((cached_weakened, cached_verdicts)) = restored {
        if decided.is_none() {
            return Ok((cached_weakened, None));
        }
        if let (Some(verdicts), Some(cached)) = (decided.as_deref_mut(), cached_verdicts) {
            for (index, discharged) in cached {
                let slot = verdicts.get_mut(index).ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        machine.id,
                        Construct::Machine,
                        "cached join verdict is past the end of the verdicts",
                    )
                })?;
                *slot = Some(Ok(discharged));
            }
            machine.plan.release_caches();
            return Ok((cached_weakened, None));
        }
        // Final discharge must issue identity verdicts in the final law scope.
        for_each_machine_invariant(invariants, machine.id, |invariant| {
            predicates.record_authored(invariant);
            Ok(())
        })?;
    } else {
        artifacts::compile_timings::counters::record_join_prepare();
        prepared_knowledge = prepare(
            machine.plan,
            machine.lowered,
            machine.id,
            tables,
            machine.graph,
            machine.context,
            invariants,
            machine.storage,
            references,
            machine.allow_nested_parallel,
            activity,
            &mut predicates,
        )?;
    }
    let mut slot_proved = InlineBitset::new();
    let mut weakened_rows = InlineBitset::new();
    let mut failed_targets = InlineBitset::new();
    let mut will_weaken = InlineBitset::new();
    let mut weakened = Vec::new();
    let mut changed_since = 0;

    let mut prepared_targets: Vec<Option<super::inference::PreparedTargetPredicate>> =
        (0..block_count).map(|_| None).collect();
    let save_verdicts = reuse && decided.is_none();
    let mut saved_verdicts: Option<Vec<Option<(usize, SavedJoinVerdict)>>> =
        save_verdicts.then(|| (0..machine.plan.obligations.len()).map(|_| None).collect());
    enum JoinVerdict {
        Discharged(Discharged),
        Cached {
            slot: usize,
            assumptions: Vec<terminal_check_tables::KnowledgeId>,
            axioms: Vec<terminal_check_tables::KnowledgeId>,
        },
        DeferredVerify {
            pending: Box<crate::discharge::PendingBatchProof>,
            cache: bool,
        },
    }
    let mut edge_not_absurd = crate::places::InlineBitset::new();
    let verified_arrivals = &machine.plan.verified_arrivals;
    let verified_goals = machine.verified_goals;
    let from_outcome = |slot: usize, outcome: crate::ArrivalOutcome| match outcome {
        crate::ArrivalOutcome::Pending { entry, share_goal } => {
            entry.publish(
                &verified_arrivals[slot],
                if share_goal { verified_goals } else { None },
            );
            JoinVerdict::Discharged(Discharged::Verified)
        }
        crate::ArrivalOutcome::Verified => JoinVerdict::Discharged(Discharged::Verified),
        crate::ArrivalOutcome::Evidence(evidence) => {
            JoinVerdict::Discharged(Discharged::ProofEvidence(std::sync::Arc::new(evidence)))
        }
        crate::ArrivalOutcome::Cached {
            slot,
            assumptions,
            axioms,
        } => JoinVerdict::Cached {
            slot,
            assumptions,
            axioms,
        },
        crate::ArrivalOutcome::DeferredVerify { pending, cache } => {
            JoinVerdict::DeferredVerify { pending, cache }
        }
    };
    let save_verdict =
        |slot: usize,
         index: usize,
         verdict: Checked<JoinVerdict>,
         saved_verdicts: &mut Option<Vec<Option<(usize, SavedJoinVerdict)>>>| {
            let Some(saved) = saved_verdicts.as_mut() else {
                return;
            };
            match verdict {
                Ok(JoinVerdict::Cached {
                    slot: cached_slot,
                    assumptions,
                    axioms,
                }) => {
                    saved[slot] = Some((
                        index,
                        SavedJoinVerdict::Cached {
                            slot: cached_slot,
                            assumptions,
                            axioms,
                        },
                    ));
                }
                Ok(JoinVerdict::Discharged(Discharged::ProofEvidence(evidence))) => {
                    saved[slot] = Some((
                        index,
                        SavedJoinVerdict::Inline(Discharged::ProofEvidence(evidence)),
                    ));
                }
                Err(_) => {
                    saved[slot] = None;
                }
                Ok(_) => {
                    *saved_verdicts = None;
                }
            }
        };
    loop {
        // An arrival wave reads one set of predicates. A failed arrival can change
        // a predicate only after all arrivals in this wave have been decided.
        // A weakened block changes its own incoming goals and every premise
        // in its dominance subtree. DFS intervals are nested or disjoint, so
        // one predecessor search replaces a walk over all changed blocks.
        let changes = &weakened[changed_since..];
        let changed_premises = machine.graph.entry_dominance(changes)?;
        will_weaken.clear_dirty();
        for &block in changes {
            will_weaken.insert(block_position(block));
        }
        let mut failed = Vec::new();
        failed_targets.clear_dirty();
        let want_diagnose = decided.is_some();

        struct PendingArrival {
            slot: usize,
            index: usize,
            obligation: ObligationId,
            target: BlockId,
            point: ProgramPoint,
            is_identity: bool,
            target_can_weaken: bool,
            is_backedge: bool,
            disjunct_hint: Option<usize>,
        }

        let mut sequential_items = Vec::new();
        let mut parallel_items = Vec::new();
        let mut any_weakenable = false;
        let mut reaching_pool = crate::places::ReachingPool::default();
        for (slot, &(index, obligation, edge, point)) in machine.plan.obligations.iter().enumerate()
        {
            let (target, arguments, _) = machine
                .storage
                .arrival(edge, Construct::Obligation(obligation))?;
            if !changes.is_empty() {
                let target_changed = changes.contains(&target);
                // If this arrival was already proved in an earlier wave, its
                // target invariant did not change, and none of the exact
                // assumption rows cited by its verified proof were weakened,
                // that proof remains identically valid without re-checking.
                if !target_changed
                    && slot_proved.contains(slot)
                    && cited_rows_unchanged(&slot_used_rows[slot], &weakened_rows)
                {
                    continue;
                }
                if !target_changed && !changed_premises(point)? {
                    continue;
                }
            }
            let formed = super::inference::arrival_goal_reusing(
                machine.lowered,
                machine.id,
                obligation,
                edge,
                tables,
                machine.storage,
                invariants,
                references,
                Some(&predicates),
                &mut prepared_targets,
                &mut reaching_pool,
            );
            let target_can_weaken = predicates.can_weaken(tables, target);
            any_weakenable |= target_can_weaken;
            let is_backedge = target_can_weaken
                && machine
                    .graph
                    .dominates(ProgramPoint::BlockEntry(target), point)?;
            let is_identity = match &formed {
                Ok(Proposition::DeclarationIdentity(clause))
                    if !clause.is_float_meaning() && !clause.is_byte_contents() =>
                {
                    true
                }
                Ok(goal) => crate::discharge::contains_non_integer_declaration_identity(goal),
                Err(_) => false,
            };
            let disjunct_hint = if is_identity {
                None
            } else {
                predicates.edge_arm_hint(edge).or_else(|| {
                    formed.as_ref().ok().and_then(|goal| {
                        structural_arm(machine.graph, machine.lowered, tables, goal, arguments)
                    })
                })
            };
            let item = PendingArrival {
                slot,
                index,
                obligation,
                target,
                point,
                is_identity,
                target_can_weaken,
                is_backedge,
                disjunct_hint,
            };
            if is_identity {
                sequential_items.push((item, formed));
            } else {
                parallel_items.push((item, formed));
            }
        }
        will_weaken.clear_dirty();
        let disposition = if !want_diagnose {
            crate::ArrivalDisposition::CacheOnly
        } else if any_weakenable {
            crate::ArrivalDisposition::ReturnAndCache
        } else {
            crate::ArrivalDisposition::ReturnOnce
        };

        // A later round can fall below the parallel threshold. Retain the
        // same scalar dependencies in both paths. Mixed identity verdicts
        // still need each proof until the whole conjunction succeeds.
        let scalar_disposition = if release_proofs {
            crate::ArrivalDisposition::VerifyOnly {
                cache: any_weakenable,
            }
        } else {
            disposition
        };

        let mut record_outcome = |slot: usize,
                                  index: usize,
                                  obligation: ObligationId,
                                  target: BlockId,
                                  target_can_weaken: bool,
                                  verdict: Checked<JoinVerdict>,
                                  will_weaken: &mut InlineBitset|
         -> Checked<()> {
            let refuse = |detail: &str| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine.id,
                    Construct::Obligation(obligation),
                    detail,
                )
            };
            slot_proved.set(slot, verdict.is_ok());
            if verdict.is_err()
                && let Some(row) = predicates.row(target)
                // Each target has one stable row throughout the wave.
                && failed_targets.insert(block_position(target))
            {
                if target_can_weaken {
                    will_weaken.insert(block_position(target));
                }
                failed.push((target, row, slot));
            }
            if let Some(verdicts) = decided.as_deref_mut() {
                let verdict = verdict.map(|join_verdict| match join_verdict {
                    JoinVerdict::Discharged(discharged) => discharged,
                    JoinVerdict::Cached { .. } => {
                        unreachable!("CacheOnly is not used when decided is Some")
                    }
                    JoinVerdict::DeferredVerify { .. } => {
                        unreachable!("deferred arrivals are batch-verified before recording")
                    }
                });
                *verdicts.get_mut(index).ok_or_else(|| {
                    refuse("internal compiler error: proof check index out of bounds for verdicts")
                })? = Some(verdict);
            } else {
                save_verdict(slot, index, verdict, &mut saved_verdicts);
            }
            Ok(())
        };

        let _ = (release_proofs, block_count);
        let mut pending_arrival_meta: Vec<PendingArrivalMeta> = Vec::new();
        let mut pending_arrival_proofs: Vec<crate::discharge::PendingBatchProof> = Vec::new();
        let allow_defer_verify = matches!(
            scalar_disposition,
            crate::ArrivalDisposition::VerifyOnly { .. }
        );
        let mut sequential_knowledge: Option<crate::KnowledgeIndex> = prepared_knowledge.take();

        // Check weakenable backedges before forward entries so loop invariants
        // that fail on backedges mark `will_weaken` immediately and skip proving
        // or verifying forward entry edges on doomed waves.
        if any_weakenable && parallel_items.len() > 1 {
            parallel_items.sort_by_key(|(item, _)| !item.is_backedge);
        }

        // First settle scalar arrivals through the L1d dominator trail pass.
        if allow_defer_verify && !parallel_items.is_empty() {
            let settled = verify_arrivals(
                ArrivalTrail {
                    graph: machine.graph,
                    context: machine.context,
                    verified_goals: machine.verified_goals,
                },
                tables,
                &mut sequential_knowledge,
                activity,
                parallel_items.iter().filter_map(|(item, formed)| {
                    Some((
                        item.slot,
                        item.point,
                        formed.as_ref().ok()?,
                        item.disjunct_hint,
                    ))
                }),
                &mut slot_used_rows,
            )?;
            if !settled.is_empty() {
                for (item, _) in &parallel_items {
                    if settled.contains(item.slot) {
                        record_outcome(
                            item.slot,
                            item.index,
                            item.obligation,
                            item.target,
                            item.target_can_weaken,
                            Ok(JoinVerdict::Discharged(Discharged::Verified)),
                            &mut will_weaken,
                        )?;
                    }
                }
                parallel_items.retain(|(item, _)| !settled.contains(item.slot));
            }
        }

        // Parallelize remaining non-identity arrivals inside giant machines ove
        // one read-only `SharedKnowledgeIndex` with thread-local scratch and
        // deterministic slot-order commit through the same `decide_indexed_with_arrivals`
        // core (zero dual paths).
        let run_parallel_arrivals = machine.allow_nested_parallel
            && worker_budget::current_workers() > 1
            && parallel_items.len() >= PARALLEL_ARRIVAL_THRESHOLD
            && activity.has_constant_search_budget();
        if run_parallel_arrivals {
            use worker_budget::prelude::*;

            // Build the shared read-only knowledge index once before fanning out.
            let shared_knowledge = match &sequential_knowledge {
                Some(index) => index.shared_handle(),
                None => {
                    let built = sequential_knowledge.insert(crate::KnowledgeIndex::checkout_from(
                        &mut activity.scratch,
                        machine.graph,
                        tables,
                    )?);
                    built.shared_handle()
                }
            };
            let knowledge_is_clean = sequential_knowledge
                .as_ref()
                .is_some_and(crate::KnowledgeIndex::is_clean);

            // Group weakenable arrivals by join target in flat CSR arrays so each
            // target's backedge-first order and early-exit on weakening stay
            // deterministic regardless of thread scheduling; non-weakenable items
            // stay 1-per-unit with zero inner heap allocations.
            let mut unit_items: Vec<usize> = Vec::with_capacity(parallel_items.len());
            let mut unit_ranges: Vec<(usize, usize)> = Vec::with_capacity(parallel_items.len());
            if any_weakenable {
                let mut head_by_target = vec![usize::MAX; block_count];
                let mut tail_by_target = vec![usize::MAX; block_count];
                let mut next_in_target = vec![usize::MAX; parallel_items.len()];
                for (item_pos, (item, _)) in parallel_items.iter().enumerate() {
                    if item.target_can_weaken {
                        let target_slot = block_position(item.target);
                        let tail = tail_by_target[target_slot];
                        if tail == usize::MAX {
                            head_by_target[target_slot] = item_pos;
                        } else {
                            next_in_target[tail] = item_pos;
                        }
                        tail_by_target[target_slot] = item_pos;
                    }
                }
                for (item_pos, (item, _)) in parallel_items.iter().enumerate() {
                    if item.target_can_weaken {
                        let target_slot = block_position(item.target);
                        if head_by_target[target_slot] == item_pos {
                            let start = unit_items.len();
                            let mut cursor = item_pos;
                            while cursor != usize::MAX {
                                unit_items.push(cursor);
                                cursor = next_in_target[cursor];
                            }
                            unit_ranges.push((start, unit_items.len() - start));
                        }
                    } else {
                        let start = unit_items.len();
                        unit_items.push(item_pos);
                        unit_ranges.push((start, 1));
                    }
                }
            } else {
                for item_pos in 0..parallel_items.len() {
                    unit_items.push(item_pos);
                    unit_ranges.push((item_pos, 1));
                }
            }

            let workers = worker_budget::current_workers().min(4);
            let want_counterexamples = counterexamples.is_some();
            let context = machine.context;
            let graph = machine.graph;
            let machine_id = machine.id;
            let unreached = machine.unreached;
            let base_activity = activity.continuation();
            let initial_exhausted = base_activity.exhausted_steps();

            struct ParallelArrivalOutcome {
                item_pos: usize,
                verdict: Checked<JoinVerdict>,
                used_rows: UsedRows,
                local_activity: crate::ProofSearchActivity,
                counterexample_count: usize,
            }

            let mut lanes: Vec<_> = (0..workers)
                .map(|_| crate::CheckingScratch::default())
                .collect();
            let mut chunk_results: Vec<(
                usize,
                Vec<ParallelArrivalOutcome>,
                Vec<(ObligationId, crate::prove::OrderCounterexample)>,
                InlineBitset,
            )> = lanes
                .par_iter_mut()
                .enumerate()
                .flat_map(|(worker, lane_scratch)| {
                    let mut knowledge =
                        crate::KnowledgeIndex::from_shared(shared_knowledge.clone());
                    let mut local_not_absurd = edge_not_absurd.clone();
                    let mut local_batches = Vec::new();
                    for (chunk_idx, chunk) in unit_ranges
                        .chunks(PARALLEL_ARRIVAL_CHUNK)
                        .enumerate()
                        .skip(worker)
                        .step_by(workers)
                    {
                        let mut outcomes = Vec::with_capacity(chunk.len());
                        let mut batch_counterexamples = Vec::new();
                        let mut run_one = |item_pos: usize| -> ParallelArrivalOutcome {
                            let (item, formed) = &parallel_items[item_pos];
                            let mut local_activity = base_activity
                                .independent_scope_with_scratch(std::mem::take(lane_scratch));
                            local_activity.set_exhausted_steps(initial_exhausted);
                            let ce_before = batch_counterexamples.len();
                            let mut used_rows_slot: UsedRows = None;
                            let verdict = if matches!(formed, Ok(Proposition::Truth))
                                && allow_defer_verify
                                && knowledge_is_clean
                                && graph.locate_with_dominance_info(item.point).is_ok()
                            {
                                used_rows_slot = Some(Box::default());
                                Ok(JoinVerdict::Discharged(Discharged::Verified))
                            } else {
                                formed.clone().and_then(|goal| {
                                    crate::decide_indexed_with_arrivals(
                                        &mut crate::discharge::DecisionContext {
                                            context,
                                            graph,
                                            tables,
                                            knowledge: &mut knowledge,
                                            id: machine_id,
                                            activity: &mut local_activity,
                                            verified_goals,
                                        },
                                        crate::discharge::ObligationTarget {
                                            obligation: item.obligation,
                                            point: item.point,
                                            goal,
                                            unreached,
                                        },
                                        crate::discharge::ArrivalSlot {
                                            verified_arrivals,
                                            slot: item.slot,
                                            disposition: scalar_disposition,
                                            diagnose: want_diagnose && !item.target_can_weaken,
                                            capture_used_rows: Some(&mut used_rows_slot),
                                            defer_verify: allow_defer_verify,
                                            edge_not_absurd: Some(&mut local_not_absurd),
                                            disjunct_hint: item.disjunct_hint,
                                        },
                                        want_counterexamples.then_some(&mut batch_counterexamples),
                                    )
                                    .map(|outcome| from_outcome(item.slot, outcome))
                                })
                            };
                            *lane_scratch = std::mem::take(&mut local_activity.scratch);
                            ParallelArrivalOutcome {
                                item_pos,
                                verdict,
                                used_rows: used_rows_slot,
                                local_activity,
                                counterexample_count: batch_counterexamples.len() - ce_before,
                            }
                        };
                        for &(start, len) in chunk {
                            for &item_pos in &unit_items[start..start + len] {
                                let outcome = run_one(item_pos);
                                let item_weakened = outcome.verdict.is_err()
                                    && parallel_items[item_pos].0.target_can_weaken;
                                outcomes.push(outcome);
                                if item_weakened {
                                    break;
                                }
                            }
                        }
                        local_batches.push((
                            chunk_idx,
                            outcomes,
                            batch_counterexamples,
                            InlineBitset::new(),
                        ));
                    }
                    if let Some(last) = local_batches.last_mut() {
                        last.3 = local_not_absurd;
                    }
                    local_batches
                })
                .collect();

            chunk_results.sort_unstable_by_key(|(chunk_idx, _, _, _)| *chunk_idx);
            let mut committed_items = InlineBitset::new();
            let mut budget_transitioned = false;
            for (_, outcomes, batch_counterexamples, lane_not_absurd) in chunk_results {
                for bit in lane_not_absurd.iter_ones() {
                    edge_not_absurd.insert(bit);
                }
                let mut ce_iter = batch_counterexamples.into_iter();
                for mut outcome in outcomes {
                    let (item, _) = &parallel_items[outcome.item_pos];
                    if budget_transitioned {
                        activity.record_continuation_work(&mut outcome.local_activity);
                        for _ in 0..outcome.counterexample_count {
                            let _ = ce_iter.next();
                        }
                        continue;
                    }
                    if item.target_can_weaken && will_weaken.contains(block_position(item.target)) {
                        activity.record_continuation_work(&mut outcome.local_activity);
                        committed_items.insert(outcome.item_pos);
                        for _ in 0..outcome.counterexample_count {
                            let _ = ce_iter.next();
                        }
                        continue;
                    }
                    if initial_exhausted > 0 {
                        let delta = outcome
                            .local_activity
                            .exhausted_steps()
                            .saturating_sub(initial_exhausted);
                        outcome.local_activity.set_exhausted_steps(delta);
                    }
                    let was_constant = activity.has_constant_search_budget();
                    if item.target_can_weaken && outcome.verdict.is_err() {
                        activity.record_continuation_work(&mut outcome.local_activity);
                    } else {
                        activity.merge(outcome.local_activity);
                    }
                    if was_constant && !activity.has_constant_search_budget() {
                        budget_transitioned = true;
                    }
                    committed_items.insert(outcome.item_pos);
                    if let Some(ce) = counterexamples.as_deref_mut() {
                        ce.extend(ce_iter.by_ref().take(outcome.counterexample_count));
                    } else {
                        for _ in 0..outcome.counterexample_count {
                            let _ = ce_iter.next();
                        }
                    }
                    if let Ok(JoinVerdict::DeferredVerify { pending, cache }) = outcome.verdict {
                        pending_arrival_meta.push(PendingArrivalMeta {
                            slot: item.slot,
                            index: item.index,
                            obligation: item.obligation,
                            target: item.target,
                            target_can_weaken: item.target_can_weaken,
                            cache,
                        });
                        pending_arrival_proofs.push(*pending);
                    } else {
                        if outcome.verdict.is_ok() {
                            slot_used_rows[item.slot] = outcome.used_rows;
                        } else {
                            slot_used_rows[item.slot] = None;
                        }
                        record_outcome(
                            item.slot,
                            item.index,
                            item.obligation,
                            item.target,
                            item.target_can_weaken,
                            outcome.verdict,
                            &mut will_weaken,
                        )?;
                    }
                }
            }
            if budget_transitioned {
                for (item_pos, entry) in parallel_items.into_iter().enumerate() {
                    if !committed_items.contains(item_pos) {
                        sequential_items.push(entry);
                    }
                }
                if any_weakenable && sequential_items.len() > 1 {
                    sequential_items.sort_by_key(|(item, _)| !item.is_backedge);
                }
            }
        } else {
            sequential_items.extend(parallel_items);
            if any_weakenable && sequential_items.len() > 1 {
                sequential_items.sort_by_key(|(item, _)| !item.is_backedge);
            }
        }

        if !sequential_items.is_empty() {
            let mut knowledge_verified_clean: Option<bool> = sequential_knowledge
                .as_ref()
                .map(crate::KnowledgeIndex::is_clean);
            for (item, formed) in sequential_items {
                if item.target_can_weaken && will_weaken.contains(block_position(item.target)) {
                    continue;
                }
                if matches!(formed, Ok(Proposition::Truth))
                    && allow_defer_verify
                    && !item.is_identity
                {
                    let clean = *knowledge_verified_clean.get_or_insert_with(|| {
                        tables.knowledge.iter().all(|(_, knowledge_row)| {
                            let valid_inputs = tables
                                .propositions
                                .value_inputs(knowledge_row.proposition)
                                .is_some_and(|(values, _)| {
                                    !values.iter().any(|value| {
                                        tables
                                            .values
                                            .get(*value)
                                            .is_some_and(|row| row.rigid.is_some())
                                    })
                                });
                            let valid_point = match knowledge_row.available_from {
                                ProgramPoint::BlockEntry(_) | ProgramPoint::AfterOperation(_) => {
                                    machine
                                        .graph
                                        .locate_with_dominance_info(knowledge_row.available_from)
                                        .is_ok()
                                }
                                ProgramPoint::Edge(edge) => {
                                    machine.graph.edge_dominator(edge).is_ok()
                                }
                                ProgramPoint::BeforeCleanup { .. }
                                | ProgramPoint::AfterCleanup { .. } => true,
                            };
                            valid_inputs && valid_point
                        })
                    });
                    if clean && machine.graph.locate_with_dominance_info(item.point).is_ok() {
                        slot_used_rows[item.slot] = Some(Box::default());
                        record_outcome(
                            item.slot,
                            item.index,
                            item.obligation,
                            item.target,
                            item.target_can_weaken,
                            Ok(JoinVerdict::Discharged(Discharged::Verified)),
                            &mut will_weaken,
                        )?;
                        continue;
                    }
                }
                let mut local_activity = item.target_can_weaken.then(|| activity.take_probe());
                let mut used_rows_slot: Option<Box<[terminal_check_tables::KnowledgeId]>> = None;
                let verdict = formed.and_then(|goal| {
                    let mut certify = |goal| {
                        let knowledge = match &mut sequential_knowledge {
                            Some(index) => index,
                            None => {
                                sequential_knowledge.insert(crate::KnowledgeIndex::checkout_from(
                                    &mut activity.scratch,
                                    machine.graph,
                                    tables,
                                )?)
                            }
                        };
                        let search_activity = local_activity.as_mut().unwrap_or(activity);
                        crate::decide_indexed_with_arrivals(
                            &mut crate::discharge::DecisionContext {
                                context: machine.context,
                                graph: machine.graph,
                                tables,
                                knowledge,
                                id: machine.id,
                                activity: search_activity,
                                verified_goals: machine.verified_goals,
                            },
                            crate::discharge::ObligationTarget {
                                obligation: item.obligation,
                                point: item.point,
                                goal,
                                unreached: machine.unreached,
                            },
                            crate::discharge::ArrivalSlot {
                                verified_arrivals: &machine.plan.verified_arrivals,
                                slot: item.slot,
                                disposition: if item.is_identity {
                                    disposition
                                } else {
                                    scalar_disposition
                                },
                                diagnose: want_diagnose && !item.target_can_weaken,
                                capture_used_rows: (!item.is_identity)
                                    .then_some(&mut used_rows_slot),
                                defer_verify: allow_defer_verify && !item.is_identity,
                                edge_not_absurd: Some(&mut edge_not_absurd),
                                disjunct_hint: item.disjunct_hint,
                            },
                            counterexamples.as_deref_mut(),
                        )
                        .map(|outcome| from_outcome(item.slot, outcome))
                    };
                    if let Proposition::DeclarationIdentity(clause) = &goal
                        && !clause.is_float_meaning()
                        && !clause.is_byte_contents()
                    {
                        return crate::decide_identity(clause, certify, || {
                            crate::equality::discharge(
                                machine.module,
                                machine.lowered,
                                tables,
                                machine.graph,
                                machine.storage,
                                item.point,
                                item.obligation,
                                clause,
                                machine.law_instances.instances,
                                machine.law_instances.identities,
                                None,
                                &mut machine.storage.at_entry(references, tables),
                            )
                            .map(|identity| {
                                JoinVerdict::Discharged(Discharged::Identity(std::sync::Arc::new(
                                    identity,
                                )))
                            })
                        });
                    }
                    if matches!(goal, Proposition::Conjunction(_))
                        && crate::discharge::contains_non_integer_declaration_identity(&goal)
                    {
                        let (identity_clauses, mut other_parts) =
                            crate::discharge::split_mixed_identity_conjunction(&goal);
                        let mut proof_evidence = Vec::new();
                        let mut identities = Vec::with_capacity(identity_clauses.len());
                        for clause in identity_clauses {
                            let discharged = crate::decide_identity(clause, &mut certify, || {
                                crate::equality::discharge(
                                    machine.module,
                                    machine.lowered,
                                    tables,
                                    machine.graph,
                                    machine.storage,
                                    item.point,
                                    item.obligation,
                                    clause,
                                    machine.law_instances.instances,
                                    machine.law_instances.identities,
                                    None,
                                    &mut machine.storage.at_entry(references, tables),
                                )
                                .map(|identity| {
                                    JoinVerdict::Discharged(Discharged::Identity(
                                        std::sync::Arc::new(identity),
                                    ))
                                })
                            })?;
                            match discharged {
                                JoinVerdict::Discharged(Discharged::Identity(judgment)) => {
                                    identities.push(std::sync::Arc::unwrap_or_clone(judgment));
                                }
                                JoinVerdict::Discharged(Discharged::ProofEvidence(evidence)) => {
                                    proof_evidence.push(std::sync::Arc::unwrap_or_clone(evidence));
                                }
                                JoinVerdict::Cached { .. } => {}
                                other @ JoinVerdict::Discharged(_)
                                | other @ JoinVerdict::DeferredVerify { .. } => return Ok(other),
                            }
                        }
                        if !other_parts.is_empty() {
                            let scalar_goal = if other_parts.len() == 1 {
                                other_parts.remove(0)
                            } else {
                                Proposition::Conjunction(other_parts)
                            };
                            if let JoinVerdict::Discharged(Discharged::ProofEvidence(evidence)) =
                                certify(scalar_goal)?
                            {
                                proof_evidence.push(std::sync::Arc::unwrap_or_clone(evidence));
                            }
                        }
                        return Ok(JoinVerdict::Discharged(Discharged::MixedConjunction(
                            std::sync::Arc::new(crate::MixedConjunction {
                                proof_evidence: std::sync::Arc::from(proof_evidence),
                                identities: std::sync::Arc::from(identities),
                            }),
                        )));
                    }
                    certify(goal)
                });
                if let Some(searched) = local_activity {
                    activity.finish_probe(searched, verdict.is_ok());
                }
                if let Ok(JoinVerdict::DeferredVerify { pending, cache }) = verdict {
                    pending_arrival_meta.push(PendingArrivalMeta {
                        slot: item.slot,
                        index: item.index,
                        obligation: item.obligation,
                        target: item.target,
                        target_can_weaken: item.target_can_weaken,
                        cache,
                    });
                    pending_arrival_proofs.push(*pending);
                } else {
                    if verdict.is_ok() {
                        slot_used_rows[item.slot] = used_rows_slot;
                    } else {
                        slot_used_rows[item.slot] = None;
                    }
                    record_outcome(
                        item.slot,
                        item.index,
                        item.obligation,
                        item.target,
                        item.target_can_weaken,
                        verdict,
                        &mut will_weaken,
                    )?;
                }
            }
        }
        if !pending_arrival_proofs.is_empty() {
            let mut active_meta = Vec::with_capacity(pending_arrival_meta.len());
            let mut active_proofs = Vec::with_capacity(pending_arrival_proofs.len());
            for (meta, proof) in pending_arrival_meta.into_iter().zip(pending_arrival_proofs) {
                if meta.target_can_weaken && will_weaken.contains(block_position(meta.target)) {
                    continue;
                }
                active_meta.push(meta);
                active_proofs.push(proof);
            }
            if !active_proofs.is_empty() {
                let batch_results = crate::discharge::verify_pending_batch(
                    machine.context,
                    machine.id,
                    &active_proofs,
                    &mut activity.scratch.worker().batch_verify,
                );
                for ((meta, pending), batch_res) in active_meta
                    .into_iter()
                    .zip(active_proofs)
                    .zip(batch_results)
                {
                    let verdict = match batch_res {
                        Ok(_) => {
                            slot_used_rows[meta.slot] = Some(pending.assumption_rows);
                            let used_assumptions = pending.assumptions.into_vec();
                            let used_axioms = pending.axioms.into_vec();
                            if let Some(verified_goals) = machine.verified_goals {
                                verified_goals.insert(
                                    pending.goal.clone(),
                                    used_assumptions.clone(),
                                    used_axioms.clone(),
                                );
                            }
                            if meta.cache
                                && let Some(entry) = machine.plan.verified_arrivals.get(meta.slot)
                            {
                                let mut cell = entry.lock().expect("verified arrival");
                                *cell = Some(crate::discharge::VerifiedArrivalEvidence::verified(
                                    used_assumptions,
                                    used_axioms,
                                    pending.goal,
                                ));
                            }
                            Ok(JoinVerdict::Discharged(Discharged::Verified))
                        }
                        Err(refused) => {
                            slot_used_rows[meta.slot] = None;
                            Err(refused)
                        }
                    };
                    record_outcome(
                        meta.slot,
                        meta.index,
                        meta.obligation,
                        meta.target,
                        meta.target_can_weaken,
                        verdict,
                        &mut will_weaken,
                    )?;
                }
            }
        }
        changed_since = weakened.len();
        if failed.len() > 1 {
            failed.sort_unstable_by_key(|&(target, _, _)| block_position(target));
        }
        for (target, row, failing_slot) in failed {
            let predicate = tables
                .knowledge
                .get(row)
                .map(|row| row.proposition)
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        machine.id,
                        Construct::Block(target),
                        "a join predicate row has no proposition",
                    )
                })?;
            let required = predicates.required(target);
            // A failed order trial must never discard pre-trial inferred
            // invariants. If multiple candidate bounds were proposed, keep
            // only those proved on this failing edge and recheck all arrivals
            // on the next wave; otherwise restore the exact pre-trial row.
            let id = if let Some(next_id) = weaken_recurrence_trial(
                machine,
                tables,
                &mut predicates,
                target,
                predicate,
                failing_slot,
                &mut sequential_knowledge,
                activity,
            ) {
                next_id
            } else {
                let fallback = tables.propositions.get(predicate).and_then(|current| {
                    let required = tables
                        .propositions
                        .get(required)
                        .expect("required predicate interned in this check");
                    direct_arrival_fallback(&current, &required)
                        .or_else(|| {
                            single_arrival_identity_fallback(machine, target, &current, &required)
                        })
                        .or_else(|| {
                            multi_arrival_parameter_fallback(
                                machine,
                                target,
                                &current,
                                &required,
                                ArrivalFacts::ScalarObservations,
                            )
                        })
                        .or_else(|| {
                            multi_arrival_parameter_fallback(
                                machine,
                                target,
                                &current,
                                &required,
                                ArrivalFacts::ParametersAndGuards,
                            )
                        })
                        .or_else(|| {
                            multi_arrival_core_fallback(machine, target, &current, &required)
                        })
                        .or_else(|| non_disjunction_fallback(&current, &required))
                        .or_else(|| {
                            conjunct_survival_fallback(
                                machine,
                                tables,
                                target,
                                failing_slot,
                                &current,
                                &required,
                                &mut sequential_knowledge,
                                activity,
                            )
                        })
                });
                fallback.map_or(required, |fallback| tables.propositions.intern(fallback))
            };
            if predicate != id {
                tables
                    .knowledge
                    .get_mut(row)
                    .expect("read the knowledge row above")
                    .proposition = id;
                predicates.clear_edge_arm_hints_for_block(target);
                weakened.push(target);
                weakened_rows.insert(knowledge_row_bit(row));
            }
        }
        if weakened.len() == changed_since {
            if reuse
                && decided.is_none()
                && slot_proved.all_set(machine.plan.obligations.len())
                && let Some(rows) = tables.knowledge.contract_and_join_rows()
            {
                let (prior, added) = rows.split_at(prior_len.expect("shared body"));
                let retain = |rows: &[terminal_check_tables::values::KnowledgeRow]| {
                    rows.iter()
                        .map(|row| Some((row.clone(), tables.propositions.get(row.proposition)?)))
                        .collect::<Option<Vec<_>>>()
                };
                // A phase that already contained a block invariant could have
                // had that row strengthened in place rather than appended.
                if !prior
                    .iter()
                    .any(|row| matches!(row.justification, Justification::BlockInvariant { .. }))
                    && let (Some(premises), Some(additions)) = (retain(prior), retain(added))
                {
                    let verdicts = saved_verdicts
                        .and_then(|slots| slots.into_iter().collect::<Option<Vec<_>>>());
                    *machine.plan.checked.lock().expect("join facts") = Some(CheckedJoinFacts {
                        unreached: machine.unreached.to_vec(),
                        premises,
                        additions,
                        declared: predicates.declarations(tables),
                        weakened: weakened.clone(),
                        verdicts,
                    });
                }
            }
            if decided.is_some() {
                machine.plan.release_caches();
            }
            let reusable_knowledge = sequential_knowledge;
            return Ok((weakened, reusable_knowledge));
        }
        // Return the worker's knowledge index before the next weakening wave so
        // `KnowledgeIndex::checkout_from` reuses its backing allocations in place.
        if let Some(knowledge) = sequential_knowledge.take() {
            activity.scratch.return_knowledge(knowledge);
        }
    }
}

fn conjuncts(proposition: &Proposition) -> &[Proposition] {
    use Proposition::*;
    match proposition {
        Conjunction(parts) => parts,
        Truth
        | Falsehood
        | Atom(_)
        | CpuSupports(_)
        | Equal(..)
        | LessThan(..)
        | LessOrEqual(..)
        | IntegerMathEqual(..)
        | IntegerMathLessThan(..)
        | IntegerMathLessOrEqual(..)
        | IeeeFloatComparison { .. }
        | ScalarIeeeFloatComparison { .. }
        | StructuralCaseMembership { .. }
        | Disjunction(_)
        | Implication { .. }
        | ContentConservation(_)
        | FloatIntegerConversion(_)
        | IeeeFloatIntegerExact { .. }
        | IntegerIeeeFloatExact { .. }
        | DeclarationIdentity(_)
        | IsMere(_)
        | Squash(_)
        | Boxed(_)
        | Universal { .. }
        | PortWritten { .. }
        | ModelSpecificWritten { .. } => std::slice::from_ref(proposition),
    }
}

/// A path may carry its own case split, such as one alternative per array
/// element. If that split defeats the arrival check, keep the direct facts
/// on *every* path. Omitting an entire path would strengthen the predicate.
/// The next round checks all arrivals again before using the weaker result.
pub(super) fn direct_arrival_fallback(
    current: &Proposition,
    required: &Proposition,
) -> Option<Proposition> {
    use super::scope::connective;
    use Proposition::*;

    // Inference flattens like connectives. Only a disjunction inside one
    // arrival's conjunction is a nested choice. Keep the outer alternatives.
    let mut changed = false;
    let mut clauses = Vec::new();
    for clause in conjuncts(current) {
        let Disjunction(paths) = clause else {
            clauses.push(clause.clone());
            continue;
        };
        // Never derive a weaker copy of a declared clause. It would be
        // added back after the identity fallback had removed that copy.
        if conjuncts(required).contains(clause) {
            continue;
        }
        let mut arrivals = Vec::with_capacity(paths.len());
        for path in paths {
            let mut direct = Vec::new();
            for fact in conjuncts(path) {
                if matches!(fact, Disjunction(_)) {
                    changed = true;
                } else {
                    direct.push(fact.clone());
                }
            }
            arrivals.push(connective(direct, true));
        }
        clauses.push(connective(arrivals, false));
    }
    if !changed {
        return None;
    }
    clauses.push(required.clone());
    let next = connective(clauses, true);
    // On a short-circuit join, the nested alternatives may be the only
    // bounds on a value when the result is true. If dropping them would
    // erase the entire predicate, retain the necessary literal choices.
    // A comparison result implies its equality only on the true path.
    // Project forgets every other atom and every arrival is checked again.
    if next == Proposition::Truth && *required == Proposition::Truth {
        use semantic_vocabulary::ScalarTerm::{Boolean, Integer, IntegerEqual};
        let choices = super::scope::project(current.clone(), &mut |atom| match &atom {
            Proposition::Equal(_, Boolean(false) | Integer { .. }) => Some(atom),
            Proposition::Equal(guard, IntegerEqual { left, right, .. })
                if matches!(right.as_ref(), Integer { .. }) =>
            {
                Some(Disjunction(vec![
                    Proposition::Equal(guard.clone(), Boolean(false)),
                    Proposition::Equal(*left.clone(), *right.clone()),
                ]))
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
        });
        return (choices != *current && choices != Proposition::Truth).then_some(choices);
    }
    (next != *current && next != *required).then_some(next)
}

/// When a single-arrival block (such as a domain-drop `as -D` edge) fails its
/// inferred predicate after a predecessor join weakens, drop the unproved
/// inherited conjuncts while keeping its direct parameter-to-argument
/// identities (`param == arg`) that were already in scope. If those identities
/// themselves fail on the next round, weakening falls back to `required`.
fn single_arrival_identity_fallback(
    machine: &Machine<'_, '_>,
    target: BlockId,
    current: &Proposition,
    required: &Proposition,
) -> Option<Proposition> {
    let candidate = machine
        .plan
        .candidates
        .iter()
        .find(|candidate| machine.lowered.blocks[candidate.position].id == target)?;
    let incoming = &machine.plan.incoming[candidate.edges.clone()];
    let &[(edge, source)] = incoming else {
        return None;
    };
    let join = &machine.lowered.blocks[candidate.position];
    let (_, arguments) = super::scope::arrival(&machine.lowered.blocks[source].terminator, edge)?;
    if arguments.len() != join.parameters.len() {
        return None;
    }
    let Proposition::Conjunction(parts) = current else {
        return None;
    };
    let mut kept = Vec::new();
    if *required != Proposition::Truth {
        kept.push(required.clone());
    }
    for part in parts {
        if let Proposition::Equal(
            semantic_vocabulary::ScalarTerm::Value { id: param, .. },
            semantic_vocabulary::ScalarTerm::Value { id: arg, .. },
        ) = part
            && join
                .parameters
                .iter()
                .zip(arguments)
                .any(|(formal, actual)| formal.id == *param && actual == arg)
        {
            kept.push(part.clone());
        }
    }
    let fallback = super::scope::connective(kept, true);
    (fallback != *current && fallback != *required).then_some(fallback)
}

enum ArrivalFacts {
    ScalarObservations,
    ParametersAndGuards,
    DirectEqualities,
}

/// Try only direct parameter equalities inside each arm if derived bounds
/// exceed the proof budget. The next wave verifies every incoming edge.
fn multi_arrival_core_fallback(
    machine: &Machine<'_, '_>,
    target: BlockId,
    current: &Proposition,
    required: &Proposition,
) -> Option<Proposition> {
    multi_arrival_parameter_fallback(
        machine,
        target,
        current,
        required,
        ArrivalFacts::DirectEqualities,
    )
}

/// When a multi-arrival join fails its inferred predicate even after nested
/// disjunctions are stripped, keep each arrival arm's direct facts about this
/// join's own parameters and scalar literal guards (`flag == true` / `false`)
/// instead of dropping the entire join predicate to `required`. Every arrival
/// is re-checked against the weaker fallback on the next wave.
fn multi_arrival_parameter_fallback(
    machine: &Machine<'_, '_>,
    target: BlockId,
    current: &Proposition,
    required: &Proposition,
    facts: ArrivalFacts,
) -> Option<Proposition> {
    use super::scope::connective;
    use semantic_vocabulary::ScalarTerm;

    let candidate = machine
        .plan
        .candidates
        .iter()
        .find(|candidate| machine.lowered.blocks[candidate.position].id == target)?;
    let incoming = &machine.plan.incoming[candidate.edges.clone()];
    if incoming.len() < 2 {
        return None;
    }
    let join = &machine.lowered.blocks[candidate.position];
    if join.parameters.is_empty() {
        return None;
    }
    let mentions_join_parameter = |proposition: &Proposition| {
        proposition.any_value_id(|value| join.parameters.iter().any(|formal| formal.id == value))
    };
    let is_literal_guard = |proposition: &Proposition| {
        matches!(
            proposition,
            Proposition::Equal(
                ScalarTerm::Value { .. },
                ScalarTerm::Boolean(_) | ScalarTerm::Integer { .. }
            ) | Proposition::Equal(
                ScalarTerm::Boolean(_) | ScalarTerm::Integer { .. },
                ScalarTerm::Value { .. }
            )
        )
    };
    let top_clauses = conjuncts(current);
    let required_clauses = conjuncts(required);
    let mut kept_clauses = Vec::new();
    let mut weakened_any = false;
    for clause in top_clauses {
        if required_clauses.contains(clause) {
            kept_clauses.push(clause.clone());
            continue;
        }
        let Proposition::Disjunction(arms) = clause else {
            if mentions_join_parameter(clause) {
                kept_clauses.push(clause.clone());
            } else {
                weakened_any = true;
            }
            continue;
        };
        let mut kept_arms = Vec::with_capacity(arms.len());
        let mut arm_emptied = false;
        for arm in arms {
            let arm_parts = conjuncts(arm);
            let mut kept_parts = Vec::new();
            for part in arm_parts {
                let retain = match facts {
                    // A storage observation may not survive substitution on every
                    // arrival. Keep independent scalar constraints in the same
                    // arm, including ranges not mentioning the Boolean result.
                    // As for every inferred predicate, recheck ALL incoming edges.
                    ArrivalFacts::ScalarObservations => {
                        let mut observes_storage = false;
                        part.visit_scalar_terms(|term| {
                            observes_storage |= matches!(
                                term,
                                ScalarTerm::StructuralRead { .. }
                                    | ScalarTerm::BooleanField { .. }
                                    | ScalarTerm::IntegerField { .. }
                                    | ScalarTerm::IeeeFloatField { .. }
                                    | ScalarTerm::ViewExtent { .. }
                                    | ScalarTerm::ByteSequencePredicate { .. }
                            );
                        });
                        !observes_storage
                    }
                    ArrivalFacts::ParametersAndGuards => {
                        mentions_join_parameter(part) || is_literal_guard(part)
                    }
                    ArrivalFacts::DirectEqualities => {
                        mentions_join_parameter(part)
                            && (is_literal_guard(part)
                                || matches!(
                                    part,
                                    Proposition::Equal(
                                        ScalarTerm::Value { .. },
                                        ScalarTerm::Value { .. }
                                    )
                                ))
                    }
                };
                if retain {
                    kept_parts.push(part.clone());
                } else {
                    weakened_any = true;
                }
            }
            if kept_parts.is_empty() {
                arm_emptied = true;
                break;
            }
            kept_arms.push(connective(kept_parts, true));
        }
        if arm_emptied {
            weakened_any = true;
        } else {
            kept_clauses.push(connective(kept_arms, false));
        }
    }
    if !weakened_any {
        return None;
    }
    if *required != Proposition::Truth {
        kept_clauses.push(required.clone());
    }
    let fallback = connective(kept_clauses, true);
    (fallback != *current && fallback != *required && fallback != Proposition::Truth)
        .then_some(fallback)
}

/// Final inferred-predicate fallback before dropping to `required`: when a join
/// carries both an arrival disjunction and top-level non-disjunction conclusions
/// (such as `common_parameter_literal_bounds`, `monotone_bounds`, `view_extents`,
/// or `byte_predicates`), drop the unproved disjunctions and retain only the
/// top-level non-disjunction facts. Every arrival re-checks the weakened
/// predicate on the next wave; if any top-level fact also fails, the next wave
/// drops to `required`.
pub(super) fn non_disjunction_fallback(
    current: &Proposition,
    required: &Proposition,
) -> Option<Proposition> {
    use super::scope::connective;

    let Proposition::Conjunction(parts) = current else {
        return None;
    };
    let required_clauses: &[Proposition] = match required {
        Proposition::Conjunction(clauses) => clauses,
        other @ Proposition::Truth
        | other @ Proposition::Falsehood
        | other @ Proposition::Atom(_)
        | other @ Proposition::CpuSupports(_)
        | other @ Proposition::Equal(..)
        | other @ Proposition::LessThan(..)
        | other @ Proposition::LessOrEqual(..)
        | other @ Proposition::IntegerMathEqual(..)
        | other @ Proposition::IntegerMathLessThan(..)
        | other @ Proposition::IntegerMathLessOrEqual(..)
        | other @ Proposition::IeeeFloatComparison { .. }
        | other @ Proposition::ScalarIeeeFloatComparison { .. }
        | other @ Proposition::StructuralCaseMembership { .. }
        | other @ Proposition::Disjunction(_)
        | other @ Proposition::Implication { .. }
        | other @ Proposition::ContentConservation(_)
        | other @ Proposition::FloatIntegerConversion(_)
        | other @ Proposition::IeeeFloatIntegerExact { .. }
        | other @ Proposition::IntegerIeeeFloatExact { .. }
        | other @ Proposition::DeclarationIdentity(_)
        | other @ Proposition::IsMere(_)
        | other @ Proposition::Squash(_)
        | other @ Proposition::Boxed(_)
        | other @ Proposition::Universal { .. }
        | other @ Proposition::PortWritten { .. }
        | other @ Proposition::ModelSpecificWritten { .. } => std::slice::from_ref(other),
    };
    let mut dropped_disjunction = false;
    let mut kept = Vec::new();
    for part in parts {
        if matches!(part, Proposition::Disjunction(_)) && !required_clauses.contains(part) {
            dropped_disjunction = true;
        } else {
            kept.push(part.clone());
        }
    }
    if !dropped_disjunction {
        return None;
    }
    if *required != Proposition::Truth {
        kept.push(required.clone());
    }
    let fallback = connective(kept, true);
    (fallback != *current && fallback != *required && fallback != Proposition::Truth)
        .then_some(fallback)
}

const MAX_CONJUNCT_PROBES: usize = 16;

/// Probes each pure-scalar conjunct independently on `failing_slot`, returning
/// the subset proved at that edge. Every surviving conjunct is still re-verified
/// on every incoming edge on the next wave.
#[allow(clippy::too_many_arguments)]
fn probe_surviving_scalar_conjuncts(
    machine: &Machine<'_, '_>,
    tables: &MachineTables,
    target: BlockId,
    failing_slot: usize,
    candidates: &[&Proposition],
    sequential_knowledge: &mut Option<crate::KnowledgeIndex>,
    activity: &mut crate::ProofSearchActivity,
) -> Option<Vec<Proposition>> {
    use super::scope::rename;

    if candidates.len() < 2 || candidates.len() > MAX_CONJUNCT_PROBES {
        return None;
    }
    let join = machine.lowered.blocks.get(block_position(target))?;
    let &(_, obligation, edge, point) = machine.plan.obligations.get(failing_slot)?;
    let concerns = Construct::Obligation(obligation);
    let (arrival_target, arguments, _) = machine.storage.arrival(edge, concerns).ok()?;
    if arrival_target != target || join.parameters.len() != arguments.len() {
        return None;
    }
    let actual: Vec<(semantic_vocabulary::ValueId, semantic_vocabulary::ValueId)> = join
        .parameters
        .iter()
        .zip(arguments)
        .map(|(formal, &argument)| (formal.id, argument))
        .collect();
    let knowledge = match sequential_knowledge.as_mut() {
        Some(existing) => existing,
        None => {
            let built =
                crate::KnowledgeIndex::checkout_from(&mut activity.scratch, machine.graph, tables)
                    .ok()?;
            sequential_knowledge.insert(built)
        }
    };
    let mut renamed_goals: Vec<(usize, Proposition)> = Vec::with_capacity(candidates.len());
    let mut proved_mask = InlineBitset::new();
    for (candidate_index, &part) in candidates.iter().enumerate() {
        if !super::inference::is_pure_scalar_renameable(part, &join.structural_parameters, tables) {
            continue;
        }
        let Ok(goal) = rename(part.clone(), |value| {
            actual
                .iter()
                .find_map(|&(formal, arg)| (formal == value).then_some(arg))
                .unwrap_or(value)
        }) else {
            continue;
        };
        if goal == Proposition::Truth {
            proved_mask.insert(candidate_index);
            continue;
        }
        renamed_goals.push((candidate_index, goal));
    }

    // Batch-prove surviving conjuncts in one dominator-trail pass before
    // invoking the full Prover on any remaining undecided conjuncts.
    if !renamed_goals.is_empty()
        && crate::prove::dominator_trail::eligible(machine.graph, activity.mode())
    {
        let shared = knowledge.shared_handle();
        let trail = &mut activity.scratch.worker().dominator_trail;
        let trail_items: Vec<(ProgramPoint, &Proposition, Option<usize>)> = renamed_goals
            .iter()
            .map(|(_, goal)| (point, goal, None))
            .collect();
        if let Ok(hits) =
            shared.verify_trail(trail, machine.context, machine.graph, tables, trail_items)
        {
            for hit in hits.into_iter().flatten() {
                let (candidate_index, _) = &renamed_goals[hit.index];
                proved_mask.insert(*candidate_index);
            }
        }
    }

    for (candidate_index, goal) in renamed_goals {
        if proved_mask.contains(candidate_index) {
            continue;
        }
        let Ok(available) =
            knowledge.narrowed_or_full(machine.graph, tables, machine.id, concerns, point, &goal)
        else {
            continue;
        };
        let hyps = match &available {
            crate::discharge::NarrowedKnowledge::Narrowed(rows)
            | crate::discharge::NarrowedKnowledge::All(rows) => rows,
        };
        let mut probe = activity.continuation();
        let proved = crate::discharge::search_proof_evidence_speculative_status(
            machine.context,
            &tables.values,
            machine.id,
            obligation,
            &goal,
            crate::prove::PropositionSlice::Borrowed(&hyps.assumptions),
            hyps.axioms_for(&goal).slice(),
            machine.unreached,
            &mut probe,
        )
        .is_ok();
        activity.record_continuation_work(&mut probe);
        if proved {
            proved_mask.insert(candidate_index);
        }
    }

    let mut kept = Vec::new();
    for (candidate_index, &part) in candidates.iter().enumerate() {
        if proved_mask.contains(candidate_index) {
            kept.push(part.clone());
        }
    }
    Some(kept)
}

#[allow(clippy::too_many_arguments)]
fn weaken_recurrence_trial(
    machine: &Machine<'_, '_>,
    tables: &mut MachineTables,
    predicates: &mut BlockPredicates<'_>,
    target: BlockId,
    predicate: terminal_check_tables::PropId,
    failing_slot: usize,
    sequential_knowledge: &mut Option<crate::KnowledgeIndex>,
    activity: &mut crate::ProofSearchActivity,
) -> Option<terminal_check_tables::PropId> {
    let (previous, trial_bounds) = predicates.recurrence_trial_info(target, predicate)?;
    if trial_bounds.len() >= 2 && trial_bounds.len() <= MAX_CONJUNCT_PROBES {
        let candidate_bounds = trial_bounds.to_vec();
        let candidate_refs: Vec<&Proposition> = candidate_bounds.iter().collect();
        if let Some(kept) = probe_surviving_scalar_conjuncts(
            machine,
            tables,
            target,
            failing_slot,
            &candidate_refs,
            sequential_knowledge,
            activity,
        ) && !kept.is_empty()
            && kept.len() < candidate_bounds.len()
            && let Some(narrowed) =
                predicates.narrow_recurrence_trial(tables, target, previous, kept)
            && narrowed != predicate
        {
            return Some(narrowed);
        }
    }
    Some(previous)
}

/// When an inferred conjunction of pure-scalar facts fails on a specific
/// failing arrival edge, drop only the unprovable conjuncts instead of
/// discarding the entire conjunction to `required`. Every surviving conjunct is
/// still re-verified on every incoming edge on the next wave.
#[allow(clippy::too_many_arguments)]
fn conjunct_survival_fallback(
    machine: &Machine<'_, '_>,
    tables: &MachineTables,
    target: BlockId,
    failing_slot: usize,
    current: &Proposition,
    required: &Proposition,
    sequential_knowledge: &mut Option<crate::KnowledgeIndex>,
    activity: &mut crate::ProofSearchActivity,
) -> Option<Proposition> {
    use super::scope::connective;

    let Proposition::Conjunction(parts) = current else {
        return None;
    };
    let required_clauses: &[Proposition] = match required {
        Proposition::Conjunction(clauses) => clauses,
        other @ Proposition::Truth
        | other @ Proposition::Falsehood
        | other @ Proposition::Atom(_)
        | other @ Proposition::CpuSupports(_)
        | other @ Proposition::Equal(..)
        | other @ Proposition::LessThan(..)
        | other @ Proposition::LessOrEqual(..)
        | other @ Proposition::IntegerMathEqual(..)
        | other @ Proposition::IntegerMathLessThan(..)
        | other @ Proposition::IntegerMathLessOrEqual(..)
        | other @ Proposition::IeeeFloatComparison { .. }
        | other @ Proposition::ScalarIeeeFloatComparison { .. }
        | other @ Proposition::StructuralCaseMembership { .. }
        | other @ Proposition::Disjunction(_)
        | other @ Proposition::Implication { .. }
        | other @ Proposition::ContentConservation(_)
        | other @ Proposition::FloatIntegerConversion(_)
        | other @ Proposition::IeeeFloatIntegerExact { .. }
        | other @ Proposition::IntegerIeeeFloatExact { .. }
        | other @ Proposition::DeclarationIdentity(_)
        | other @ Proposition::IsMere(_)
        | other @ Proposition::Squash(_)
        | other @ Proposition::Boxed(_)
        | other @ Proposition::Universal { .. }
        | other @ Proposition::PortWritten { .. }
        | other @ Proposition::ModelSpecificWritten { .. } => std::slice::from_ref(other),
    };
    let inferred_parts: Vec<&Proposition> = parts
        .iter()
        .filter(|part| !required_clauses.contains(*part))
        .collect();
    let mut kept_inferred = probe_surviving_scalar_conjuncts(
        machine,
        tables,
        target,
        failing_slot,
        &inferred_parts,
        sequential_knowledge,
        activity,
    )?;
    if kept_inferred.is_empty() || kept_inferred.len() == inferred_parts.len() {
        return None;
    }
    if *required != Proposition::Truth {
        kept_inferred.push(required.clone());
    }
    let fallback = connective(kept_inferred, true);
    (fallback != *current && fallback != *required && fallback != Proposition::Truth)
        .then_some(fallback)
}

#[cfg(test)]
mod wave_tests {
    use crate::verdict::{
        CompilationJudgmentOptions, CompilationJudgmentRequest, OptimizationChanges, Recheck,
        judge_compilation_judgment, rejudge_optimized_closure,
    };
    use crate::{AdvisoryRequest, FactAccountingMode, ProofSession, ProofWorkPolicy, RouteVerdict};
    use semantic_vocabulary::IntegerValue;

    const SOURCE: &str = "machine entry(flag: bool8) -> u64 ensures result < 10u64 {
        let first: u64 = 1u64;
        let second: u64 = 1u64;
        let bad: u64 = 11u64;
        let selected: u64 = match flag { true -> first, false -> 2u64 };
        selected + 1u64
    }";

    fn request(session: Option<&ProofSession>) -> CompilationJudgmentRequest<'_> {
        let mut request = CompilationJudgmentRequest::new(
            ProofWorkPolicy::default(),
            CompilationJudgmentOptions::production(
                AdvisoryRequest::Discard,
                FactAccountingMode::Disabled,
            ),
        );
        request.retain_reuse = true;
        request.proof_session = session;
        request
    }

    #[test]
    fn structural_arm_requires_a_unique_argument_or_literal() {
        use super::*;
        use semantic_vocabulary::{BooleanWidth, ScalarTerm, ScalarType};
        let terminal_check_tables::TerminalCompilation::Prepared(prepared) =
            crate::test_pipeline::prepare_source_with_core(
                "machine entry() -> bool8 { true }",
                Some("entry"),
            );
        let input = prepared.closure.unwrap();
        let (id, tables, argument) = input
            .tables
            .machines
            .iter()
            .find_map(|(id, tables)| {
                tables
                    .values
                    .iter()
                    .find(|(_, row)| {
                        row.scalar_type == ScalarType::BooleanBits(BooleanWidth::BYTE)
                            && matches!(
                                row.origin,
                                terminal_check_tables::values::ValueOrigin::Operation(_)
                            )
                    })
                    .map(|(argument, _)| (id, tables, argument))
            })
            .unwrap();
        let lowered = input.module.machine(id).unwrap();
        let graph = crate::Graph::new(id, lowered, tables).unwrap();
        let value = ScalarTerm::value(argument, ScalarType::BooleanBits(BooleanWidth::BYTE));
        for actual in [value.clone(), ScalarTerm::Boolean(true)] {
            let equality = Proposition::Equal(value.clone(), actual);
            let hint = |arms| {
                structural_arm(
                    &graph,
                    lowered,
                    tables,
                    &Proposition::Disjunction(arms),
                    &[argument],
                )
            };
            assert_eq!(
                hint(vec![Proposition::Falsehood, equality.clone()]),
                Some(1)
            );
            assert_eq!(
                hint(vec![equality.clone(), Proposition::Falsehood, equality]),
                None
            );
        }
    }

    #[test]
    fn trail_arrival_records_cited_rows_and_only_cited_weakening_invalidates_it() {
        use super::*;
        use semantic_vocabulary::{PropositionContext, ScalarTerm, ScalarType};
        let terminal_check_tables::TerminalCompilation::Prepared(prepared) =
            crate::test_pipeline::prepare_source_with_core(
                "machine entry(flag: bool8) -> bool8 { flag }",
                Some("entry"),
            );
        let mut input = prepared.closure.unwrap();
        let (id, flag) = input
            .tables
            .machines
            .iter()
            .find_map(|(id, tables)| {
                tables
                    .values
                    .iter()
                    .find(|(_, row)| {
                        row.scalar_type
                            == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                    })
                    .map(|(flag, _)| (id, flag))
            })
            .unwrap();
        let lowered = input.module.machine(id).unwrap();
        let tables = input.tables.machines.get_mut(id).unwrap();
        let edge = tables.edges.iter().next().unwrap().0;
        let point = ProgramPoint::Edge(edge);
        let premise = Proposition::Equal(
            ScalarTerm::value(
                flag,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(true),
        );
        let mut predicates = BlockPredicates::new(lowered.blocks.len(), tables);
        let fact = tables.propositions.intern(premise.clone());
        let cited = predicates.append(tables, lowered.entry, fact);
        let unrelated_fact = tables.propositions.intern(Proposition::Equal(
            ScalarTerm::Boolean(true),
            ScalarTerm::Boolean(true),
        ));
        let unrelated = predicates.append(tables, lowered.entry, unrelated_fact);
        let goal = Proposition::Disjunction(vec![Proposition::Falsehood, premise.clone()]);
        let graph = crate::Graph::new(id, lowered, tables).unwrap();
        let context = PropositionContext::from_value_types(
            tables.values.iter().map(|(id, row)| (id, row.scalar_type)),
        )
        .unwrap();
        let verified = crate::discharge::VerifiedGoalTable::default();
        let machine = ArrivalTrail {
            graph: &graph,
            context: &context,
            verified_goals: Some(&verified),
        };
        let mut knowledge = None;
        let mut rows = [None, None];
        let mut activity = crate::ProofSearchActivity::default();
        let unconditional =
            Proposition::Equal(ScalarTerm::Boolean(false), ScalarTerm::Boolean(false));
        verified.insert(unconditional.clone(), Vec::new(), Vec::new());
        let hits = verify_arrivals(
            machine,
            tables,
            &mut knowledge,
            &mut activity,
            [(0, point, &goal, Some(1)), (1, point, &unconditional, None)].into_iter(),
            &mut rows,
        )
        .unwrap();
        assert!(hits.contains(0) && hits.contains(1));
        assert_eq!(rows[0].as_deref(), Some([cited].as_slice()));
        assert_eq!(rows[1].as_deref(), Some([].as_slice()));
        tables.knowledge.get_mut(unrelated).unwrap().proposition =
            tables.propositions.intern(Proposition::Truth);
        let mut weakened_unrelated = InlineBitset::new();
        weakened_unrelated.insert(knowledge_row_bit(unrelated));
        let mut weakened_cited = InlineBitset::new();
        weakened_cited.insert(knowledge_row_bit(cited));
        assert!(cited_rows_unchanged(&rows[0], &weakened_unrelated));
        assert!(!cited_rows_unchanged(&rows[0], &weakened_cited));
        assert!(!cited_rows_unchanged(&None, &weakened_unrelated));
        tables.knowledge.get_mut(cited).unwrap().proposition =
            tables.propositions.intern(Proposition::Truth);
        let after_weaken = verify_arrivals(
            machine,
            tables,
            &mut None,
            &mut crate::ProofSearchActivity::default(),
            std::iter::once((0, point, &goal, Some(1))),
            &mut [None],
        )
        .unwrap();
        assert!(!after_weaken.contains(0));
    }

    #[test]
    fn recording_join_arrivals_preserves_ordered_proof_bytes() {
        let record = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let session = ProofSession::new([17; 32], None);
                    let outcome = judge_compilation_judgment(
                        crate::test_pipeline::prepare_source_with_core(SOURCE, Some("entry")),
                        request(Some(&session)),
                    );
                    assert!(
                        matches!(
                            outcome.judgment.verdicts.first(),
                            Some(Ok(RouteVerdict::Accepted(_)))
                        ),
                        "{:?}",
                        outcome.judgment.verdicts
                    );
                    drop(outcome);
                    let ledger = session.take_output().expect("recorded proofs");
                    let seals = ledger.decode_all_seals().unwrap();
                    assert!(seals.iter().any(|machine| !machine.is_empty()));
                    seals
                        .iter()
                        .enumerate()
                        .map(|(slot, machine)| {
                            terminal_codec::proof_ledger::encode_machine_seals_blob(slot, machine)
                                .unwrap()
                        })
                        .collect::<Vec<_>>()
                })
        };
        assert_eq!(record(1), record(2));
    }

    #[test]
    fn pass_two_join_arrival_rechecks_changed_argument_and_rejects_stale_bound() {
        for broken in [false, true] {
            let outcome = judge_compilation_judgment(
                crate::test_pipeline::prepare_source_with_core(SOURCE, Some("entry")),
                request(None),
            );
            let reuse = outcome.reuse.unwrap();
            let Ok(RouteVerdict::Accepted(accepted)) =
                outcome.judgment.verdicts.into_iter().next().unwrap()
            else {
                panic!("valid first pass")
            };
            let mut accepted = std::sync::Arc::try_unwrap(accepted).unwrap();
            reuse.restore_lowered_inputs(&mut accepted.elaboration.tables.machines);
            let machines = &mut accepted.elaboration.module.machines;
            let mut changed = false;
            for machine in machines.iter_mut() {
                let constants = machine
                    .blocks
                    .iter()
                    .flat_map(|block| block.operations.iter())
                    .filter_map(|operation| {
                        if let terminal_psi::OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(number),
                        } = operation.kind
                        {
                            Some((number, operation.result.expect_scalar().id))
                        } else {
                            None
                        }
                    })
                    .collect::<Vec<_>>();
                for block in machine.blocks.iter_mut() {
                    if let terminal_psi::Terminator::Jump { arguments, .. } = &mut block.terminator
                        && let Some(argument) = arguments.first_mut()
                        && constants.contains(&(1, *argument))
                    {
                        *argument = constants
                            .iter()
                            .find(|&&(number, value)| {
                                number == if broken { 11 } else { 1 } && value != *argument
                            })
                            .unwrap()
                            .1;
                        changed = true;
                    }
                }
            }
            assert!(changed);
            let changes = OptimizationChanges::from_rechecks(vec![Recheck::Body; machines.len()]);
            let (checked, _) = rejudge_optimized_closure(
                accepted,
                &mut [],
                reuse,
                changes,
                ProofWorkPolicy::default(),
                FactAccountingMode::Disabled,
                None,
            );
            if broken {
                assert!(
                    matches!(checked.verdicts.first(), Some(Ok(RouteVerdict::Rejected {unproved,..})) if !unproved.is_empty()),
                    "{:?}",
                    checked.verdicts
                );
            } else {
                assert!(
                    matches!(
                        checked.verdicts.first(),
                        Some(Ok(RouteVerdict::Accepted(_)))
                    ),
                    "{:?}",
                    checked.verdicts
                );
            }
        }
    }

    #[test]
    fn machine_invariants_lookup_handles_canonical_and_unsorted_tables() {
        use super::super::scope::{
            find_machine_invariant, for_each_machine_invariant, has_machine_invariants,
        };
        use semantic_vocabulary::{BlockId, MachineId, Proposition};
        use terminal_psi::ScalarBlockInvariant;

        let make = |machine: u64, header: u64| ScalarBlockInvariant {
            machine: MachineId::new(machine).unwrap(),
            header: BlockId::new(header).unwrap(),
            predicate: Proposition::Truth,
            arrivals: Vec::new(),
        };
        let canonical = vec![make(2, 1), make(2, 3), make(5, 2), make(9, 4)];
        assert!(!has_machine_invariants(
            &canonical,
            MachineId::new(1).unwrap()
        ));
        assert!(has_machine_invariants(
            &canonical,
            MachineId::new(2).unwrap()
        ));
        assert!(!has_machine_invariants(
            &canonical,
            MachineId::new(4).unwrap()
        ));
        assert!(has_machine_invariants(
            &canonical,
            MachineId::new(9).unwrap()
        ));
        assert!(!has_machine_invariants(
            &canonical,
            MachineId::new(10).unwrap()
        ));

        let mut visited = Vec::new();
        for_each_machine_invariant(&canonical, MachineId::new(2).unwrap(), |row| {
            visited.push(row.header.get());
            Ok(())
        })
        .unwrap();
        assert_eq!(visited, vec![1, 3]);
        assert!(
            find_machine_invariant(
                &canonical,
                MachineId::new(2).unwrap(),
                BlockId::new(3).unwrap()
            )
            .is_some()
        );
        assert!(
            find_machine_invariant(
                &canonical,
                MachineId::new(2).unwrap(),
                BlockId::new(2).unwrap()
            )
            .is_none()
        );

        let unsorted = vec![make(9, 1), make(2, 4), make(5, 2)];
        assert!(has_machine_invariants(
            &unsorted,
            MachineId::new(2).unwrap()
        ));
        assert!(has_machine_invariants(
            &unsorted,
            MachineId::new(9).unwrap()
        ));
        assert!(!has_machine_invariants(
            &unsorted,
            MachineId::new(7).unwrap()
        ));

        let interior_unsorted = vec![make(1, 1), make(3, 1), make(2, 1), make(4, 1)];
        assert!(has_machine_invariants(
            &interior_unsorted,
            MachineId::new(2).unwrap()
        ));
        assert_eq!(
            find_machine_invariant(
                &interior_unsorted,
                MachineId::new(2).unwrap(),
                BlockId::new(1).unwrap()
            )
            .map(|row| row.machine.get()),
            Some(2)
        );
    }

    #[test]
    fn batched_scalar_conjunct_probing_preserves_surviving_facts_with_negative_twin() {
        let build_loop = |postcondition: &str| {
            format!(
                "public machine shrink_bounded(n: u64, bound: u64, flag: bool8) -> u64
                    requires n <= bound
                    requires bound <= 1000u64
                    ensures {postcondition}
                    terminates by n
                {{
                    let step: u64 = match flag {{
                        true -> n,
                        false -> 0u64
                    }};
                    transition step > 0u64 {{
                        true -> shrink_bounded(step - 1u64, bound, false),
                        false -> bound
                    }}
                }}"
            )
        };
        let judge = |source: &str| {
            let outcome = judge_compilation_judgment(
                crate::test_pipeline::prepare_source_with_core(source, Some("shrink_bounded")),
                request(None),
            );
            outcome
                .judgment
                .verdicts
                .into_iter()
                .map(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_))))
                .collect::<Vec<_>>()
        };
        assert_eq!(judge(&build_loop("result <= 1000u64")), vec![true]);
        assert_eq!(judge(&build_loop("result <= 999u64")), vec![false]);
    }

    #[test]
    fn wide_join_wave_parallel_matches_serial_with_negative_twin() {
        let mut arms = String::new();
        for index in 0..40u64 {
            arms.push_str(&format!(
                "{index}u64 -> {index}u64,
"
            ));
        }
        let build_source = |limit: u64| {
            format!(
                "public machine wide_match(tag: u64) -> u64 ensures result <= {limit}u64 {{
                    let chosen: u64 = match tag {{
                        {arms}
                        _ -> 0u64
                    }};
                    chosen
                }}"
            )
        };
        let judge = |source: &str, workers: usize| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let outcome = judge_compilation_judgment(
                        crate::test_pipeline::prepare_source_with_core(source, Some("wide_match")),
                        request(None),
                    );
                    outcome
                        .judgment
                        .verdicts
                        .into_iter()
                        .map(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_))))
                        .collect::<Vec<_>>()
                })
        };
        let positive = build_source(39);
        let negative = build_source(38);
        assert_eq!(judge(&positive, 1), vec![true]);
        assert_eq!(judge(&positive, 4), vec![true]);
        assert_eq!(judge(&negative, 1), vec![false]);
        assert_eq!(judge(&negative, 4), vec![false]);

        let record_seals = |workers: usize| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let session = ProofSession::new([29; 32], None);
                    let outcome = judge_compilation_judgment(
                        crate::test_pipeline::prepare_source_with_core(
                            &positive,
                            Some("wide_match"),
                        ),
                        request(Some(&session)),
                    );
                    assert!(matches!(
                        outcome.judgment.verdicts.first(),
                        Some(Ok(RouteVerdict::Accepted(_)))
                    ));
                    drop(outcome);
                    let ledger = session.take_output().expect("recorded wide-join proofs");
                    let seals = ledger.decode_all_seals().unwrap();
                    seals
                        .iter()
                        .enumerate()
                        .map(|(slot, machine)| {
                            terminal_codec::proof_ledger::encode_machine_seals_blob(slot, machine)
                                .unwrap()
                        })
                        .collect::<Vec<_>>()
                })
        };
        assert_eq!(record_seals(1), record_seals(4));
    }
}
