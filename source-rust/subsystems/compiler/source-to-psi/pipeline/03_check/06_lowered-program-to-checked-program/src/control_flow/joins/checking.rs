// Runs the wave-based fixed-point loop that checks arrival obligations and weakens failed inferred join predicates.

use semantic_vocabulary::{BlockId, ObligationId, Proposition};
use terminal_check_tables::values::Justification;
use terminal_check_tables::{Checked, Construct, MachineTables, ProgramPoint, RefusalReason};

use super::inference::prepare;
use super::scope::block_position;
use super::{BlockPredicates, CheckedJoinFacts, Machine, SavedJoinVerdict};
use crate::storage::places::InlineBitset;
use crate::{Discharged, refusal};

/// Admits the declared join predicates and infers the others (`prepare`),
/// then decides every `ArrivalInvariant` obligation into `decided`. A failed
/// arrival weakens the inferred predicate before giving up its last facts.
/// Its original declared predicate, when present, remains mandatory. Then
/// revisit arrivals whose goal changed or whose available premises include a
/// weakened block. All other arrivals have the same goal and proof inputs.
/// Each round weakens at least one predicate, so this ends.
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
    if !has_work && !invariants.iter().any(|row| row.machine == machine.id) {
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
        for invariant in invariants.iter().filter(|row| row.machine == machine.id) {
            predicates.record_authored(invariant);
        }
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
    }
    let from_outcome = |slot: usize, outcome: crate::ArrivalOutcome| match outcome {
        crate::ArrivalOutcome::Pending { entry, share_goal } => {
            entry.publish(
                &machine.plan.verified_arrivals[slot],
                if share_goal {
                    machine.verified_goals
                } else {
                    None
                },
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
        }

        let mut sequential_items = Vec::new();
        let mut parallel_items = Vec::new();
        let mut any_weakenable = false;
        for (slot, &(index, obligation, edge, point)) in machine.plan.obligations.iter().enumerate()
        {
            let (target, _, _) = machine
                .storage
                .arrival(edge, Construct::Obligation(obligation))?;
            if !changes.is_empty()
                && !will_weaken.contains(block_position(target))
                && !changed_premises(point)?
            {
                continue;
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
            );
            let target_can_weaken = predicates.can_weaken(tables, target);
            any_weakenable |= target_can_weaken;
            let is_identity = match &formed {
                Ok(Proposition::DeclarationIdentity(clause)) if !clause.is_float_meaning() => true,
                Ok(goal) => crate::discharge::contains_non_integer_declaration_identity(goal),
                Err(_) => false,
            };
            let item = PendingArrival {
                slot,
                index,
                obligation,
                target,
                point,
                is_identity,
                target_can_weaken,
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

        let mut record_outcome = |item: &PendingArrival,
                                  verdict: Checked<JoinVerdict>,
                                  will_weaken: &mut InlineBitset|
         -> Checked<()> {
            let PendingArrival {
                slot,
                index,
                obligation,
                target,
                target_can_weaken,
                ..
            } = *item;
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
                failed.push((target, row));
            }
            if let Some(verdicts) = decided.as_deref_mut() {
                let verdict = verdict.map(|join_verdict| match join_verdict {
                    JoinVerdict::Discharged(discharged) => discharged,
                    JoinVerdict::Cached { .. } => {
                        unreachable!("CacheOnly is not used when decided is Some")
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

        sequential_items.extend(parallel_items);

        let (context, graph, id, verified_goals, unreached, verified_arrivals) = (
            machine.context,
            machine.graph,
            machine.id,
            machine.verified_goals,
            machine.unreached,
            &machine.plan.verified_arrivals,
        );
        let decide = |item: &PendingArrival,
                      goal: Proposition,
                      knowledge: &mut crate::KnowledgeIndex,
                      search_activity: &mut crate::ProofSearchActivity,
                      counterexamples: Option<
            &mut Vec<(ObligationId, crate::prove::OrderCounterexample)>,
        >| {
            crate::decide_indexed_with_arrivals(
                &mut crate::discharge::DecisionContext {
                    context,
                    graph,
                    tables,
                    knowledge,
                    id,
                    activity: search_activity,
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
                    disposition: if item.is_identity {
                        disposition
                    } else {
                        scalar_disposition
                    },
                    diagnose: want_diagnose && !item.target_can_weaken,
                },
                counterexamples,
            )
        };
        let mut sequential_knowledge: Option<crate::KnowledgeIndex> = prepared_knowledge.take();
        if !sequential_items.is_empty() {
            let workers = worker_budget::current_workers().min(3);
            let mut pending = sequential_items.into_iter();
            let mut ready = std::collections::VecDeque::new();
            while let Some((item, formed)) = pending.next() {
                let skipped =
                    item.target_can_weaken && will_weaken.contains(block_position(item.target));
                // Only independent, verdict-only probes may run ahead. Every
                // compound goal in this window is distinct, so a lookup cannot
                // depend on a new proof from an earlier arrival in the window.
                if !skipped
                    && ready.is_empty()
                    && block_count >= 128
                    && workers > 1
                    && matches!(
                        scalar_disposition,
                        crate::ArrivalDisposition::VerifyOnly { cache: true }
                    )
                    && !item.is_identity
                    && item.target_can_weaken
                    && activity.exhausted_steps() == 0
                    && matches!(
                        &formed,
                        Ok(Proposition::Conjunction(_) | Proposition::Disjunction(_))
                    )
                    && let Some(index) = sequential_knowledge.as_ref()
                {
                    let mut batch: Vec<(&PendingArrival, &Proposition)> = Vec::with_capacity(16);
                    let next = pending
                        .as_slice()
                        .iter()
                        .map(|(candidate, formed)| (candidate, formed));
                    for (candidate, formed) in
                        std::iter::once((&item, &formed)).chain(next).take(32)
                    {
                        let Ok(goal @ (Proposition::Conjunction(_) | Proposition::Disjunction(_))) =
                            formed
                        else {
                            continue;
                        };
                        if !candidate.target_can_weaken
                            || batch.iter().any(|(_, prior)| *prior == goal)
                        {
                            break;
                        }
                        if !will_weaken.contains(block_position(candidate.target)) {
                            batch.push((candidate, goal));
                        }
                        if batch.len() == 16 {
                            break;
                        }
                    }
                    // Keep consecutive arrivals of each target on one lane.
                    // A refusal cancels its siblings before their search starts.
                    let groups: Vec<_> = batch
                        .chunk_by(|left, right| left.0.target == right.0.target)
                        .collect();
                    if groups.len() >= 4 {
                        let shared = index.shared_handle();
                        ready.extend(
                            worker_budget::run_units(
                                &groups,
                                workers,
                                || {
                                    (
                                        crate::KnowledgeIndex::from_shared(shared.clone()),
                                        crate::CheckingScratch::default(),
                                    )
                                },
                                |(knowledge, scratch), _, &group| {
                                    let mut answers = Vec::with_capacity(group.len());
                                    for &(candidate, goal) in group {
                                        let mut probe = activity.independent_scope_with_scratch(
                                            std::mem::take(scratch),
                                        );
                                        let answer = decide(
                                            candidate,
                                            goal.clone(),
                                            knowledge,
                                            &mut probe,
                                            None,
                                        );
                                        *scratch = std::mem::take(&mut probe.scratch);
                                        let refused = answer.is_err();
                                        answers.push((candidate.slot, probe, answer));
                                        if refused {
                                            break;
                                        }
                                    }
                                    answers
                                },
                            )
                            .into_iter()
                            .flatten(),
                        );
                    }
                }
                if let Some((_, mut probe, answer)) =
                    ready.pop_front_if(|(slot, ..)| *slot == item.slot)
                {
                    if !skipped && activity.exhausted_steps() == 0 {
                        let verdict = answer.map(|outcome| from_outcome(item.slot, outcome));
                        if verdict.is_err() {
                            probe.set_exhausted_steps(0);
                        }
                        activity.merge(probe);
                        record_outcome(&item, verdict, &mut will_weaken)?;
                        continue;
                    }
                    // An earlier failure may have superseded the target, or
                    // an earlier success may have changed the search budget.
                    activity.record_continuation_work(&mut probe);
                }
                if skipped {
                    continue;
                }
                let mut local_activity = item.target_can_weaken.then(|| activity.take_probe());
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
                        decide(
                            &item,
                            goal,
                            knowledge,
                            search_activity,
                            counterexamples.as_deref_mut(),
                        )
                        .map(|outcome| from_outcome(item.slot, outcome))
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
                                other => return Ok(other),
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
                record_outcome(&item, verdict, &mut will_weaken)?;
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
            let required = predicates.required(target);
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
                        multi_arrival_parameter_fallback(machine, target, &current, &required)
                    })
            });
            let id = fallback.map_or(required, |fallback| tables.propositions.intern(fallback));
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
            return Ok((weakened, sequential_knowledge));
        }
        // Return the worker's knowledge index before the next weakening wave so
        // `KnowledgeIndex::checkout_from` reuses its backing allocations in place.
        if let Some(knowledge) = sequential_knowledge.take() {
            activity.scratch.return_knowledge(knowledge);
        }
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

    fn conjuncts(proposition: &Proposition) -> &[Proposition] {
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
    let top_clauses: &[Proposition] = match current {
        Proposition::Conjunction(parts) => parts,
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
    let required_clauses: &[Proposition] = match required {
        Proposition::Conjunction(parts) => parts,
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
            let arm_parts: &[Proposition] = match arm {
                Proposition::Conjunction(parts) => parts,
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
            let mut kept_parts = Vec::new();
            for part in arm_parts {
                if mentions_join_parameter(part) || is_literal_guard(part) {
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
