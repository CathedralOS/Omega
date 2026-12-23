// Runs the wave-based fixed-point loop that checks arrival obligations and weakens failed inferred join predicates.

use semantic_vocabulary::{BlockId, ObligationId, Proposition};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::values::Justification;
use terminal_check_tables::{Checked, Construct, MachineTables, ProgramPoint, RefusalReason};
use worker_budget::prelude::*;

const PARALLEL_JOIN_THRESHOLD: usize = 4;
const NESTED_PARALLEL_JOIN_THRESHOLD: usize = 32;

use super::inference::{admit_authored, install_settled_inferred, prepare};
use super::scope::block_position;
use super::{BlockPredicates, CheckedJoinFacts, Machine, SavedJoinVerdict};
use crate::storage::places::InlineBitset;
use crate::{Discharged, goal, refusal};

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
                                Discharged::ProofEvidence(Box::new(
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
        let settled_proposal = match machine.proof_hints {
            Some(crate::discharge::MachineProofHints::Reuse {
                hints,
                use_settled_joins: true,
                ..
            }) => hints.settled_joins.as_deref(),
            Some(
                crate::discharge::MachineProofHints::Capture(_)
                | crate::discharge::MachineProofHints::Reuse {
                    use_settled_joins: false,
                    ..
                },
            )
            | None => None,
        };
        let mut used_proposal = false;
        if let Some(settled) = settled_proposal {
            admit_authored(
                machine.lowered,
                machine.id,
                tables,
                machine.graph,
                invariants,
                machine.storage,
                references,
                &mut predicates,
            )?;
            if install_settled_inferred(machine.lowered, tables, settled, &mut predicates) {
                used_proposal = true;
            }
        }
        if !used_proposal {
            artifacts::compile_timings::counters::record_join_prepare();
            prepare(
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
    }
    let mut slot_proved = InlineBitset::new();
    let mut failed_targets = InlineBitset::new();
    let mut will_weaken = InlineBitset::new();
    let mut group_by_target = Vec::new();
    let mut weakened = Vec::new();
    let mut changed_since = 0;
    let mut prior_pool: Option<crate::KnowledgeIndexPool> = None;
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
        crate::ArrivalOutcome::Verified => JoinVerdict::Discharged(Discharged::Verified),
        crate::ArrivalOutcome::Evidence(evidence) => {
            JoinVerdict::Discharged(Discharged::ProofEvidence(Box::new(evidence)))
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
        // Small waves stay sequential with one `KnowledgeIndex`; large waves
        // (such as wide dispatch machines on a single outer thread) fan out
        // across at most `MAX_JOIN_CHUNKS` chunks so memory stays bounded to
        // O(MAX_JOIN_CHUNKS) `KnowledgeIndex` instances instead of O(arrivals).
        let changes = &weakened[changed_since..];
        let mut failed = Vec::new();
        failed_targets.clear_dirty();
        will_weaken.clear_dirty();
        let want_diagnose = decided.is_some();

        struct PendingArrival {
            slot: usize,
            index: usize,
            obligation: ObligationId,
            target: BlockId,
            point: ProgramPoint,
            formed: Checked<Proposition>,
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
            let formed = {
                let mut goal_ctx = crate::discharge::GoalBuildContext {
                    module: machine.module,
                    lowered: machine.lowered,
                    storage: machine.storage,
                    references,
                    id: machine.id,
                    tables,
                    types: machine.types,
                    ranking_bindings: machine.ranking_bindings,
                    join_predicates: Some(&predicates),
                };
                goal(&mut goal_ctx, obligation, &kind)
            };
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
                formed,
                is_identity,
                target_can_weaken,
            };
            if is_identity {
                sequential_items.push(item);
            } else {
                parallel_items.push(item);
            }
        }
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
                failed.push((target, row));
            }
            if let Some(verdicts) = decided.as_deref_mut() {
                let verdict = verdict.map(|v| match v {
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

        let mut shared_pool: Option<crate::KnowledgeIndexPool> = None;
        let reusing_hints = release_proofs
            && matches!(
                machine.proof_hints,
                Some(crate::discharge::MachineProofHints::Reuse { .. })
            );
        let parallel_threshold =
            if machine.allow_nested_parallel || (!reusing_hints && tables.knowledge.len() >= 512) {
                PARALLEL_JOIN_THRESHOLD
            } else {
                NESTED_PARALLEL_JOIN_THRESHOLD
            };
        if worker_budget::current_workers() > 1 && parallel_items.len() >= parallel_threshold {
            enum JoinWorkUnit<T> {
                Single(T),
                Group(Vec<T>),
            }
            enum JoinUnitOutcomes<T> {
                Single(T),
                Group(Vec<T>),
            }
            // Group weakenable arrivals by join target so each target's
            // early-exit on weakening is deterministic regardless of thread
            // scheduling; non-weakenable items stay 1-per-unit without
            // allocating an inner Vec.
            let mut work_units: Vec<JoinWorkUnit<_>> = Vec::with_capacity(parallel_items.len());
            if any_weakenable {
                group_by_target.resize(block_count, usize::MAX);
                group_by_target.fill(usize::MAX);
            }
            for item in parallel_items {
                if item.target_can_weaken {
                    // can_weaken requires a row in the dense block table.
                    let group = &mut group_by_target[block_position(item.target)];
                    let unit_idx = *group;
                    if unit_idx != usize::MAX {
                        match &mut work_units[unit_idx] {
                            JoinWorkUnit::Group(group) => group.push(item),
                            slot @ JoinWorkUnit::Single(_) => {
                                let JoinWorkUnit::Single(first) =
                                    std::mem::replace(slot, JoinWorkUnit::Group(Vec::new()))
                                else {
                                    unreachable!();
                                };
                                *slot = JoinWorkUnit::Group(vec![first, item]);
                            }
                        }
                    } else {
                        *group = work_units.len();
                        work_units.push(JoinWorkUnit::Single(item));
                    }
                } else {
                    work_units.push(JoinWorkUnit::Single(item));
                }
            }
            let want_counterexamples = counterexamples.is_some();
            let context = machine.context;
            let graph = machine.graph;
            let machine_id = machine.id;
            let unreached = machine.unreached;
            let proof_hints = machine.proof_hints;
            let verified_goals = machine.verified_goals;
            let verified_arrivals = &machine.plan.verified_arrivals;
            let pool = shared_pool.insert(crate::KnowledgeIndexPool::new_reusing(
                prior_pool.take(),
                graph,
                tables,
            )?);
            type ItemOutcome = (
                usize,
                usize,
                ObligationId,
                BlockId,
                bool,
                Checked<JoinVerdict>,
                crate::ProofSearchActivity,
                Vec<(ObligationId, crate::prove::OrderCounterexample)>,
            );
            // Later arrivals in a chain carry the predicates of the earlier
            // joins. Start those units first so a long suffix does not leave
            // most workers idle. Keep each target in arrival order and apply
            // the outcomes in the original order below.
            work_units.reverse();
            let unit_results: Vec<JoinUnitOutcomes<ItemOutcome>> = work_units
                .into_par_iter()
                .with_max_len(1)
                .map_init(
                    || pool.checkout(),
                    |knowledge, unit| {
                        let run_one = |item: PendingArrival, knowledge: &mut _| -> ItemOutcome {
                            let mut local_activity = activity.continuation();
                            let mut local_counterexamples = Vec::new();
                            let verdict = item.formed.and_then(|goal| {
                                crate::decide_indexed_with_arrivals(
                                    &mut crate::discharge::DecisionContext {
                                        context,
                                        graph,
                                        tables,
                                        knowledge,
                                        id: machine_id,
                                        activity: &mut local_activity,
                                        proof_hints,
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
                                    },
                                    want_counterexamples.then_some(&mut local_counterexamples),
                                )
                                .map(from_outcome)
                            });
                            (
                                item.slot,
                                item.index,
                                item.obligation,
                                item.target,
                                item.target_can_weaken,
                                verdict,
                                local_activity,
                                local_counterexamples,
                            )
                        };
                        match unit {
                            JoinWorkUnit::Single(item) => {
                                JoinUnitOutcomes::Single(run_one(item, knowledge))
                            }
                            JoinWorkUnit::Group(group) => {
                                let mut outcomes = Vec::with_capacity(group.len());
                                for item in group {
                                    let outcome = run_one(item, knowledge);
                                    let weakened = outcome.5.is_err() && outcome.4;
                                    outcomes.push(outcome);
                                    if weakened {
                                        break;
                                    }
                                }
                                JoinUnitOutcomes::Group(outcomes)
                            }
                        }
                    },
                )
                .collect();
            let mut apply_outcome = |(
                slot,
                index,
                obligation,
                target,
                target_can_weaken,
                verdict,
                mut local_activity,
                local_counterexamples,
            ): ItemOutcome|
             -> Checked<()> {
                if verdict.is_err() && target_can_weaken {
                    activity.record_continuation_work(&mut local_activity);
                } else {
                    activity.merge(local_activity);
                }
                if let Some(ce) = counterexamples.as_deref_mut() {
                    ce.extend(local_counterexamples);
                }
                record_outcome(
                    slot,
                    index,
                    obligation,
                    target,
                    target_can_weaken,
                    verdict,
                    &mut will_weaken,
                )
            };
            for unit in unit_results.into_iter().rev() {
                match unit {
                    JoinUnitOutcomes::Single(outcome) => apply_outcome(outcome)?,
                    JoinUnitOutcomes::Group(outcomes) => {
                        for outcome in outcomes {
                            apply_outcome(outcome)?;
                        }
                    }
                }
            }
        } else {
            sequential_items.extend(parallel_items);
        }

        let mut sequential_knowledge: Option<crate::KnowledgeIndex> = None;
        if !sequential_items.is_empty() {
            for item in sequential_items {
                if item.target_can_weaken && will_weaken.contains(block_position(item.target)) {
                    continue;
                }
                let mut local_activity = item.target_can_weaken.then(|| activity.continuation());
                let verdict = item.formed.and_then(|goal| {
                    let mut certify = |goal| {
                        let knowledge = match &mut sequential_knowledge {
                            Some(index) => index,
                            None => match &shared_pool {
                                Some(pool) => sequential_knowledge.insert(pool.checkout_owned()),
                                None => sequential_knowledge
                                    .insert(crate::KnowledgeIndex::new(machine.graph, tables)?),
                            },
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
                                proof_hints: machine.proof_hints,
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
                            },
                            counterexamples.as_deref_mut(),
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
                                item.point,
                                item.obligation,
                                clause,
                                machine.law_instances.instances,
                                machine.law_instances.identities,
                                None,
                                &mut machine.storage.at_entry(references, tables),
                            )
                            .map(|identity| {
                                JoinVerdict::Discharged(Discharged::Identity(Box::new(identity)))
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
                                    JoinVerdict::Discharged(Discharged::Identity(Box::new(
                                        identity,
                                    )))
                                })
                            })?;
                            match discharged {
                                JoinVerdict::Discharged(Discharged::Identity(judgment)) => {
                                    identities.push(*judgment);
                                }
                                JoinVerdict::Discharged(Discharged::ProofEvidence(evidence)) => {
                                    proof_evidence.push(*evidence);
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
                                proof_evidence.push(*evidence);
                            }
                        }
                        return Ok(JoinVerdict::Discharged(Discharged::MixedConjunction(
                            Box::new(crate::MixedConjunction {
                                proof_evidence,
                                identities,
                            }),
                        )));
                    }
                    certify(goal)
                });
                if let Some(mut searched) = local_activity {
                    if verdict.is_err() {
                        activity.record_continuation_work(&mut searched);
                    } else {
                        activity.merge(searched);
                    }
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
        if let Some(pool) = shared_pool.take() {
            prior_pool = Some(pool);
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
                direct_arrival_fallback(&current, &required).or_else(|| {
                    single_arrival_identity_fallback(machine, target, &current, &required)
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
            if let Some(crate::discharge::MachineProofHints::Capture(sink)) = machine.proof_hints
                && decided.is_some()
            {
                let mut settled = Vec::new();
                for block in &machine.lowered.blocks {
                    if let Some(row) = predicates.row(block.id)
                        && let Some(entry) = tables.knowledge.get(row)
                        && entry.proposition != predicates.required(block.id)
                        && let Some(prop) = tables.propositions.get(entry.proposition)
                        && prop != Proposition::Truth
                    {
                        settled.push((block.id, prop));
                    }
                }
                let mut arrival_hints = Vec::new();
                for (slot, &(_, obligation, _, created_at)) in
                    machine.plan.obligations.iter().enumerate()
                {
                    if let Some(entry) = machine.plan.verified_arrivals.get(slot)
                        && let Ok(mut cell) = entry.lock()
                        && let Some(cached) = cell.take()
                    {
                        arrival_hints.push((obligation, created_at, cached.into_pass_one_hint()));
                    }
                }
                if let Ok(mut guard) = sink.lock() {
                    guard.settled_joins = Some(settled);
                    guard.proof_hints.extend(arrival_hints);
                }
            }
            if decided.is_some() {
                machine.plan.release_caches();
            }
            let reusable_knowledge = sequential_knowledge
                .or_else(|| shared_pool.map(crate::KnowledgeIndexPool::into_index));
            return Ok((weakened, reusable_knowledge));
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

    fn conjuncts(p: &Proposition) -> &[Proposition] {
        match p {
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
            | ModelSpecificWritten { .. } => std::slice::from_ref(p),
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
