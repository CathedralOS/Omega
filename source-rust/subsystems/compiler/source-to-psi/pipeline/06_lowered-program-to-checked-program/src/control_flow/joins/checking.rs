//! Fixed-point arrival checking and weakening for inferred and declared join predicates.

use semantic_vocabulary::{BlockId, EdgeId, ObligationId, Proposition};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::values::Justification;
use terminal_check_tables::{Checked, Construct, MachineTables, ProgramPoint, RefusalReason};

use super::inference::prepare;
use super::scope::predicate_row;
use super::{CheckedJoinFacts, Machine, SavedJoinVerdict};
use crate::{Discharged, goal, refusal};

/// Admits the declared join predicates and infers the others (`prepare`),
/// then decides every `ArrivalInvariant` obligation into `decided`. An inferred
/// join any of whose arrivals is not proved loses its inferred predicate.
/// Its original declared predicate, when present, remains mandatory. Then
/// revisit arrivals whose goal changed or whose available premises include a
/// weakened block. All other arrivals have the same goal and proof inputs.
/// Each round weakens at least one predicate, so this ends.
pub(crate) fn check<'a>(
    machine: &Machine<'_, 'a>,
    tables: &mut MachineTables,
    mut decided: Option<&mut [Option<Checked<Discharged>>]>,
    mut counterexamples: Option<&mut Vec<(ObligationId, crate::prove::OrderCounterexample)>>,
    activity: &mut crate::ProofSearchActivity,
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
) -> Checked<Vec<BlockId>> {
    // Keep the producer's original predicates separate from inferred facts.
    // An inference can be discarded; a failed declared claim still rejects.
    let prior_len = tables.knowledge.contract_and_join_rows().map(<[_]>::len);
    let reuse = machine.formed_body_facts && prior_len.is_some() && machine.plan.has_work();
    let restored = if reuse {
        let mut checked = machine.plan.checked.lock().expect("join facts");
        if decided.is_some() {
            if checked
                .as_ref()
                .is_some_and(|facts| facts.restore(tables, machine.unreached))
            {
                let facts = checked.take().expect("checked present");
                let materialized = facts.verdicts.and_then(|saved| {
                    let mut arrivals = machine
                        .plan
                        .verified_arrivals
                        .lock()
                        .expect("verified arrivals");
                    let mut out = Vec::with_capacity(saved.len());
                    for (index, item) in saved {
                        let discharged = match item {
                            SavedJoinVerdict::Cached {
                                slot,
                                assumptions,
                                axioms,
                            } => {
                                let cached = arrivals.get_mut(slot)?.take()?;
                                Discharged::Certificate(cached.into_evidence(assumptions, axioms))
                            }
                            SavedJoinVerdict::Inline(discharged) => discharged,
                        };
                        out.push((index, discharged));
                    }
                    Some(out)
                });
                Some((facts.declared, facts.weakened, materialized))
            } else {
                None
            }
        } else {
            checked.as_ref().and_then(|facts| {
                facts
                    .restore(tables, machine.unreached)
                    .then(|| (facts.declared.clone(), facts.weakened.clone(), None))
            })
        }
    } else {
        None
    };
    let declared = if let Some((declared, cached_weakened, cached_verdicts)) = restored {
        if decided.is_none() {
            return Ok(cached_weakened);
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
            return Ok(cached_weakened);
        }
        // Final discharge must issue identity verdicts in the final law scope.
        declared
    } else {
        artifacts::compile_timings::counters::record_join_prepare();
        prepare(
            machine.plan,
            machine.lowered,
            machine.id,
            tables,
            machine.graph,
            machine.context,
            &machine.module.proofs.scalar_block_invariants,
            machine.storage,
            references,
            activity,
        )?
    };
    let mut slot_proved = vec![false; machine.plan.obligations.len()];
    let mut weakened = Vec::new();
    let mut changed_since = 0;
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
    }
    let from_outcome = |outcome: crate::ArrivalOutcome| match outcome {
        crate::ArrivalOutcome::Evidence(evidence) => {
            JoinVerdict::Discharged(Discharged::Certificate(evidence))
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
                Ok(JoinVerdict::Discharged(Discharged::Certificate(evidence))) => {
                    saved[slot] = Some((
                        index,
                        SavedJoinVerdict::Inline(Discharged::Certificate(evidence)),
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
        let mut knowledge = None;
        let changes = &weakened[changed_since..];
        let mut failed = Vec::new();
        let mut will_weaken: Vec<BlockId> = Vec::new();
        let try_parallel = worker_budget::current_workers() > 1
            && activity.has_constant_search_budget()
            && machine.plan.obligations.len() >= 4;
        let mut parallel_groups: Vec<(
            BlockId,
            bool,
            Vec<(
                usize,
                usize,
                ObligationId,
                EdgeId,
                ProgramPoint,
                Proposition,
            )>,
        )> = Vec::new();
        let mut parallel_count = 0usize;
        let mut sequential_slots = Vec::new();
        if try_parallel {
            for (slot, &(index, obligation, edge, point)) in
                machine.plan.obligations.iter().enumerate()
            {
                let (target, _, _) = machine
                    .storage
                    .arrival(edge, Construct::Obligation(obligation))?;
                if !changes.is_empty() {
                    let mut affected = changes.contains(&target);
                    for &block in changes {
                        if affected {
                            break;
                        }
                        affected = machine
                            .graph
                            .dominates(ProgramPoint::BlockEntry(block), point)?;
                    }
                    if !affected {
                        continue;
                    }
                }
                let kind = ObligationKind::ArrivalInvariant { edge };
                let formed = goal(
                    machine.module,
                    machine.lowered,
                    (machine.storage, references),
                    machine.id,
                    obligation,
                    &kind,
                    tables,
                    machine.types,
                    machine.ranking_bindings,
                );
                match formed {
                    Ok(prop) if !matches!(prop, Proposition::DeclarationIdentity(ref clause) if !clause.is_float_meaning()) =>
                    {
                        parallel_count += 1;
                        if let Some(group) =
                            parallel_groups.iter_mut().find(|(t, _, _)| *t == target)
                        {
                            group.2.push((slot, index, obligation, edge, point, prop));
                        } else {
                            let can_weaken = predicate_row(tables, target).is_some_and(|row| {
                                let required = declared
                                    .iter()
                                    .find(|(block, _)| *block == target)
                                    .map_or(&Proposition::Truth, |(_, predicate)| predicate);
                                tables
                                    .knowledge
                                    .get(row)
                                    .and_then(|entry| tables.propositions.get(entry.proposition))
                                    .is_some_and(|current| current != *required)
                            });
                            parallel_groups.push((
                                target,
                                can_weaken,
                                vec![(slot, index, obligation, edge, point, prop)],
                            ));
                        }
                    }
                    other => {
                        sequential_slots.push((slot, index, obligation, edge, point, Some(other)));
                    }
                }
            }
            if parallel_count < 4 {
                // Below parallel threshold: hand all collected items to sequential path.
                for (_, _, items) in parallel_groups.drain(..) {
                    for (slot, index, obligation, edge, point, prop) in items {
                        sequential_slots.push((
                            slot,
                            index,
                            obligation,
                            edge,
                            point,
                            Some(Ok(prop)),
                        ));
                    }
                }
                sequential_slots.sort_unstable_by_key(|(slot, ..)| *slot);
            }
        } else {
            for (slot, &(index, obligation, edge, point)) in
                machine.plan.obligations.iter().enumerate()
            {
                sequential_slots.push((slot, index, obligation, edge, point, None));
            }
        }
        if !parallel_groups.is_empty() {
            use rayon::prelude::*;
            use std::sync::atomic::{AtomicBool, Ordering};
            let record_counterexamples = counterexamples.is_some();
            let want_diagnose = decided.is_some();
            let any_weakenable = parallel_groups.iter().any(|(_, can_weaken, _)| *can_weaken);
            let disposition = if !want_diagnose {
                crate::ArrivalDisposition::CacheOnly
            } else if any_weakenable {
                crate::ArrivalDisposition::ReturnAndCache
            } else {
                crate::ArrivalDisposition::ReturnOnce
            };
            let context = machine.context;
            let graph = machine.graph;
            let id = machine.id;
            let unreached = machine.unreached;
            let verified_arrivals = &machine.plan.verified_arrivals;
            let tables_ref: &MachineTables = tables;
            let group_count = parallel_groups.len();
            let group_failed: Vec<AtomicBool> =
                (0..group_count).map(|_| AtomicBool::new(false)).collect();
            let mut flat_items = Vec::with_capacity(parallel_count);
            for (group_idx, (target, can_weaken, items)) in parallel_groups.into_iter().enumerate()
            {
                for (slot, index, obligation, edge, point, prop) in items {
                    flat_items.push((
                        group_idx, target, can_weaken, slot, index, obligation, edge, point, prop,
                    ));
                }
            }
            let group_failed_ref = &group_failed;
            let mut item_results: Vec<_> = flat_items
                .into_par_iter()
                .with_max_len(1)
                .map_init(
                    || crate::KnowledgeIndex::new(graph, tables_ref),
                    |knowledge,
                     (
                        group_idx,
                        target,
                        can_weaken,
                        slot,
                        index,
                        obligation,
                        edge,
                        point,
                        prop,
                    )| {
                        if can_weaken && group_failed_ref[group_idx].load(Ordering::Relaxed) {
                            return None;
                        }
                        let mut local_activity = activity.continuation();
                        let mut local_ce = Vec::new();
                        let verdict = match knowledge {
                            Ok(knowledge) => crate::decide_indexed_with_arrivals(
                                context,
                                graph,
                                tables_ref,
                                knowledge,
                                id,
                                obligation,
                                point,
                                prop,
                                unreached,
                                verified_arrivals,
                                slot,
                                disposition,
                                &mut local_activity,
                                record_counterexamples.then_some(&mut local_ce),
                                want_diagnose && !can_weaken,
                            )
                            .map(from_outcome),
                            Err(refused) => Err(refused.clone()),
                        };
                        if verdict.is_err() && can_weaken {
                            group_failed_ref[group_idx].store(true, Ordering::Relaxed);
                        }
                        Some((
                            group_idx,
                            target,
                            can_weaken,
                            slot,
                            index,
                            obligation,
                            edge,
                            verdict,
                            local_activity,
                            local_ce,
                        ))
                    },
                )
                .collect();
            for item in item_results.iter_mut().flatten() {
                activity.record_continuation_work(&mut item.8);
            }
            let mut group_seen_err = vec![false; group_count];
            for item in item_results.into_iter().flatten() {
                let (
                    group_idx,
                    target,
                    can_weaken,
                    slot,
                    index,
                    obligation,
                    _edge,
                    verdict,
                    local_activity,
                    local_ce,
                ) = item;
                activity.finish_continuation(local_activity);
                if can_weaken && group_seen_err[group_idx] {
                    continue;
                }
                if let Some(ce_out) = counterexamples.as_deref_mut() {
                    ce_out.extend(local_ce);
                }
                let refuse = |detail: &str| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        machine.id,
                        Construct::Obligation(obligation),
                        detail,
                    )
                };
                slot_proved[slot] = verdict.is_ok();
                if verdict.is_err() {
                    if can_weaken {
                        group_seen_err[group_idx] = true;
                    }
                    if let Some(row) = predicate_row(tables, target)
                        && !failed.contains(&(target, row))
                    {
                        let required = declared
                            .iter()
                            .find(|(block, _)| *block == target)
                            .map_or(&Proposition::Truth, |(_, predicate)| predicate);
                        if tables
                            .knowledge
                            .get(row)
                            .and_then(|entry| tables.propositions.get(entry.proposition))
                            .is_some_and(|current| current != *required)
                        {
                            will_weaken.push(target);
                        }
                        failed.push((target, row));
                    }
                }
                if let Some(verdicts_out) = decided.as_deref_mut() {
                    let verdict = verdict.map(|v| match v {
                        JoinVerdict::Discharged(discharged) => discharged,
                        JoinVerdict::Cached { .. } => {
                            unreachable!("CacheOnly is not used when decided is Some")
                        }
                    });
                    *verdicts_out.get_mut(index).ok_or_else(|| {
                        refuse("the obligation is past the end of the verdicts")
                    })? = Some(verdict);
                } else {
                    save_verdict(slot, index, verdict, &mut saved_verdicts);
                }
            }
        }
        for (slot, index, obligation, edge, point, precomputed_goal) in sequential_slots {
            if precomputed_goal.is_none() && (!changes.is_empty() || !will_weaken.is_empty()) {
                let (target, _, _) = machine
                    .storage
                    .arrival(edge, Construct::Obligation(obligation))?;
                // Another arrival to `target` already failed and will weaken
                // `target`'s predicate before the next wave re-checks all of
                // its arrivals, so proving more arrivals to `target` now is
                // discarded work.
                if will_weaken.contains(&target) {
                    continue;
                }
                if !changes.is_empty() {
                    let mut affected = changes.contains(&target);
                    for &block in changes {
                        if affected {
                            break;
                        }
                        affected = machine
                            .graph
                            .dominates(ProgramPoint::BlockEntry(block), point)?;
                    }
                    if !affected {
                        continue;
                    }
                }
            } else if precomputed_goal.is_some() && !will_weaken.is_empty() {
                let (target, _, _) = machine
                    .storage
                    .arrival(edge, Construct::Obligation(obligation))?;
                if will_weaken.contains(&target) {
                    continue;
                }
            }
            let kind = ObligationKind::ArrivalInvariant { edge };
            let formed = match precomputed_goal {
                Some(formed) => formed,
                None => goal(
                    machine.module,
                    machine.lowered,
                    (machine.storage, references),
                    machine.id,
                    obligation,
                    &kind,
                    tables,
                    machine.types,
                    machine.ranking_bindings,
                ),
            };
            let seq_disposition = if decided.is_none() {
                crate::ArrivalDisposition::CacheOnly
            } else {
                crate::ArrivalDisposition::ReturnAndCache
            };
            let verdict = formed.and_then(|goal| {
                let mut certify = |goal| {
                    let knowledge = match &mut knowledge {
                        Some(index) => index,
                        None => {
                            knowledge.insert(crate::KnowledgeIndex::new(machine.graph, tables)?)
                        }
                    };
                    crate::decide_indexed_with_arrivals(
                        machine.context,
                        machine.graph,
                        tables,
                        knowledge,
                        machine.id,
                        obligation,
                        point,
                        goal,
                        machine.unreached,
                        &machine.plan.verified_arrivals,
                        slot,
                        seq_disposition,
                        activity,
                        counterexamples.as_deref_mut(),
                        decided.is_some(),
                    )
                    .map(from_outcome)
                };
                if let Proposition::DeclarationIdentity(clause) = &goal
                    && !clause.is_float_meaning()
                {
                    return crate::decide_identity(clause, certify, || {
                        crate::equality::discharge(
                            machine.module,
                            machine.lowered,
                            tables,
                            machine.graph,
                            machine.storage,
                            point,
                            obligation,
                            clause,
                            machine.law_instances.instances,
                            machine.law_instances.identities,
                            &mut machine.storage.at_entry(references, tables),
                        )
                        .map(|identity| JoinVerdict::Discharged(Discharged::Identity(identity)))
                    });
                }
                certify(goal)
            });
            let refuse = |detail: &str| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine.id,
                    Construct::Obligation(obligation),
                    detail,
                )
            };
            slot_proved[slot] = verdict.is_ok();
            if verdict.is_err() {
                let (target, _, _) = machine
                    .storage
                    .arrival(edge, Construct::Obligation(obligation))?;
                if let Some(row) = predicate_row(tables, target)
                    && !failed.contains(&(target, row))
                {
                    let required = declared
                        .iter()
                        .find(|(block, _)| *block == target)
                        .map_or(&Proposition::Truth, |(_, predicate)| predicate);
                    if tables
                        .knowledge
                        .get(row)
                        .and_then(|entry| tables.propositions.get(entry.proposition))
                        .is_some_and(|current| current != *required)
                    {
                        will_weaken.push(target);
                    }
                    failed.push((target, row));
                }
            }
            if let Some(verdicts) = decided.as_deref_mut() {
                let verdict = verdict.map(|v| match v {
                    JoinVerdict::Discharged(discharged) => discharged,
                    JoinVerdict::Cached { .. } => {
                        unreachable!("CacheOnly is not used when decided is Some")
                    }
                });
                *verdicts
                    .get_mut(index)
                    .ok_or_else(|| refuse("the obligation is past the end of the verdicts"))? =
                    Some(verdict);
            } else {
                save_verdict(slot, index, verdict, &mut saved_verdicts);
            }
        }
        changed_since = weakened.len();
        for (target, row) in failed {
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
            let required = declared
                .iter()
                .find(|(block, _)| *block == target)
                .map_or(Proposition::Truth, |(_, predicate)| predicate.clone());
            let id = tables.propositions.intern(required);
            if predicate != id {
                tables
                    .knowledge
                    .get_mut(row)
                    .expect("read the knowledge row above")
                    .proposition = id;
                weakened.push(target);
            }
        }
        if weakened.len() == changed_since {
            if reuse
                && decided.is_none()
                && slot_proved.iter().all(|&ok| ok)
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
                        declared,
                        weakened: weakened.clone(),
                        verdicts,
                    });
                }
            }
            if decided.is_some() {
                machine.plan.release_caches();
            }
            return Ok(weakened);
        }
    }
}
