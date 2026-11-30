//! Fixed-point arrival checking and weakening for inferred and declared join predicates.

use semantic_vocabulary::{BlockId, ObligationId, Proposition};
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
        // Outer machine waves (`entry_inputs`, `recursive`, `result_summaries`,
        // `machine_batch`) already run machines in parallel across the Rayon pool,
        // so checking one machine's joins runs sequentially here and reuses a
        // single `KnowledgeIndex` for the wave.
        let mut knowledge = None;
        let changes = &weakened[changed_since..];
        let mut failed = Vec::new();
        let mut will_weaken: Vec<BlockId> = Vec::new();
        let want_diagnose = decided.is_some();
        let can_weaken_target = |tables: &MachineTables, target: BlockId| {
            predicate_row(tables, target).is_some_and(|row| {
                let required = declared
                    .iter()
                    .find(|(block, _)| *block == target)
                    .map_or(&Proposition::Truth, |(_, predicate)| predicate);
                tables
                    .knowledge
                    .get(row)
                    .and_then(|entry| tables.propositions.get(entry.proposition))
                    .is_some_and(|current| current != *required)
            })
        };
        let any_weakenable = want_diagnose
            && machine
                .plan
                .obligations
                .iter()
                .any(|&(_, obligation, edge, _)| {
                    machine
                        .storage
                        .arrival(edge, Construct::Obligation(obligation))
                        .map(|(target, _, _)| can_weaken_target(tables, target))
                        .unwrap_or(true)
                });
        let disposition = if !want_diagnose {
            crate::ArrivalDisposition::CacheOnly
        } else if any_weakenable {
            crate::ArrivalDisposition::ReturnAndCache
        } else {
            crate::ArrivalDisposition::ReturnOnce
        };
        for (slot, &(index, obligation, edge, point)) in machine.plan.obligations.iter().enumerate()
        {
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
            let target_can_weaken = can_weaken_target(tables, target);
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
                        disposition,
                        activity,
                        counterexamples.as_deref_mut(),
                        want_diagnose && !target_can_weaken,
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
            if verdict.is_err()
                && let Some(row) = predicate_row(tables, target)
                && !failed.contains(&(target, row))
            {
                if target_can_weaken {
                    will_weaken.push(target);
                }
                failed.push((target, row));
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
