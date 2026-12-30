// Runs the wave-based fixed-point loop that checks arrival obligations and weakens failed inferred join predicates.

use semantic_vocabulary::{BlockId, ObligationId, Proposition};
use terminal_check_tables::values::Justification;
use terminal_check_tables::{Checked, Construct, MachineTables, ProgramPoint, RefusalReason};

use super::inference::prepare;
use super::scope::block_position;
use super::{BlockPredicates, CheckedJoinFacts, Machine, SavedJoinVerdict};
use crate::storage::places::InlineBitset;
use crate::{Discharged, refusal};

pub(crate) struct DeferredJoinArrivalMeta {
    pub(crate) slot: usize,
    pub(crate) index: usize,
    pub(crate) obligation: ObligationId,
    pub(crate) edge: semantic_vocabulary::EdgeId,
    pub(crate) target: BlockId,
    pub(crate) target_can_weaken: bool,
    pub(crate) cache: bool,
}

pub(crate) enum DeferredJoinBatch {
    Seeded {
        entries: Vec<(usize, usize, ObligationId, ProgramPoint)>,
        proofs: Vec<crate::discharge::PendingBatchProof>,
    },
    Normal {
        meta: Vec<DeferredJoinArrivalMeta>,
        proofs: Vec<crate::discharge::PendingBatchProof>,
        captured_certificates: Option<Vec<Option<crate::discharge::PassOneArrivalCertificate>>>,
        settled_predicates: Vec<(BlockId, Proposition)>,
        all_slots_proved_if_ok: bool,
    },
}

type UsedRows = Option<Box<[terminal_check_tables::KnowledgeId]>>;

fn cited_rows_unchanged(rows: &UsedRows, weakened: &[terminal_check_tables::KnowledgeId]) -> bool {
    rows.as_deref()
        .is_some_and(|rows| !rows.iter().any(|row| weakened.contains(row)))
}

fn certificate_arm(
    cert: &crate::discharge::PassOneArrivalCertificate,
    goal: &Proposition,
) -> Option<usize> {
    if &cert.goal != goal {
        return None;
    }
    use proof_admission::ProofRule;
    let rule = &cert.proof_evidence.proof.rule;
    if let ProofRule::DisjunctionIntroduction { index, .. } = rule {
        return Some(*index);
    }
    if let ProofRule::ConjunctionIntroduction(parts) = rule {
        for part in parts {
            if let ProofRule::DisjunctionIntroduction { index, .. } = part.rule {
                return Some(index);
            }
        }
    }
    None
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
    seeded: bool,
}

// Certificates name propositions, not row IDs. Index only their live owners,
// without expanding facts or building the prover's dependency graph.
fn certificate_rows(
    machine: ArrivalTrail<'_>,
    tables: &MachineTables,
    point: ProgramPoint,
    cert: &crate::discharge::PassOneArrivalCertificate,
    owners: &mut Option<Vec<(usize, terminal_check_tables::KnowledgeId)>>,
) -> UsedRows {
    let mut resolve = |wanted: &Proposition, axiom: bool| {
        let fact = tables.propositions.lookup_existing(wanted)?;
        let (values, _, _) = tables.propositions.dependency_inputs(fact)?;
        if values.iter().any(|id| {
            tables
                .values
                .get(*id)
                .is_some_and(|row| row.rigid.is_some())
        }) {
            return None;
        }
        let owners = owners.get_or_insert_with(|| {
            let mut rows: Vec<_> = tables
                .knowledge
                .iter()
                .map(|(id, row)| (row.proposition.offset(), id))
                .collect();
            rows.sort_unstable();
            rows
        });
        let start = owners.partition_point(|&(offset, _)| offset < fact.offset());
        for &(offset, id) in &owners[start..] {
            if offset != fact.offset() {
                break;
            }
            let row = tables.knowledge.get(id)?;
            let definition = match row.justification {
                Justification::OperationSemantics(_) => true,
                Justification::CalleeGuarantee { invocation, .. } => matches!(
                    (
                        tables.invocations.get(invocation).map(|entry| entry.site),
                        tables.propositions.defined_value(fact)
                            .and_then(|value| tables.values.get(value))
                            .map(|value| value.origin),
                    ),
                    (Some(semantic_vocabulary::InvocationSite::Operation(call)),
                     Some(terminal_check_tables::values::ValueOrigin::Operation(origin))) if origin == call
                ),
                Justification::EntryRequirement { .. }
                | Justification::FormalType
                | Justification::TheoremGuarantee { .. }
                | Justification::CallCongruence { .. }
                | Justification::RealizationGuarantee { .. }
                | Justification::BranchCondition { .. }
                | Justification::DispatchBinding { .. }
                | Justification::ExcludedDispatchCase { .. }
                | Justification::BlockInvariant { .. }
                | Justification::Derived { .. } => false,
            };
            if definition == axiom && machine.graph.dominates(row.available_from, point).ok()? {
                return Some(id);
            }
        }
        None
    };
    let rows = cert
        .assumptions
        .iter()
        .map(|premise| resolve(premise, false))
        .collect::<Option<Box<[_]>>>()?;
    for premise in cert.axioms.iter() {
        resolve(premise, true)?;
    }
    let observed = crate::discharge::formed_observation_axioms(&cert.goal, cert.axioms.as_ref());
    if !machine.verified_goals?.pass_one_context_identical() || observed.len() != cert.axioms.len()
    {
        artifacts::compile_timings::counters::record_kernel_verification();
        proof_admission::verify_proof_evidence_borrowed(
            machine.context,
            &cert.goal,
            &cert.assumptions,
            &observed,
            cert.proof_evidence.as_ref(),
        )
        .ok()?;
    }
    Some(rows)
}

fn verify_arrivals<'goal>(
    machine: ArrivalTrail<'_>,
    tables: &MachineTables,
    knowledge: &mut Option<crate::KnowledgeIndex>,
    activity: &mut crate::ProofSearchActivity,
    items: impl Iterator<
        Item = (
            usize,
            ProgramPoint,
            &'goal Proposition,
            Option<usize>,
            Option<&'goal crate::discharge::PassOneArrivalCertificate>,
        ),
    >,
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
    let mut owners = None;
    let mut arrivals = Vec::new();
    let mut slots = Vec::new();
    for (slot, point, goal, hint, certificate) in items {
        if matches!(goal, Proposition::Truth) || !matches!(point, ProgramPoint::Edge(_)) {
            continue;
        }
        if machine.seeded {
            let cached = if let Some(index) = &shared {
                verified
                    .lookup_direct_with_rows(index, machine.graph, tables, point, goal, false)
                    .map(|(rows, _)| rows.into_boxed_slice())
            } else {
                verified.contains_empty(goal).then(Box::default)
            };
            if let Some(rows) = cached.or_else(|| {
                certificate
                    .filter(|cert| &cert.goal == goal)
                    .and_then(|cert| certificate_rows(machine, tables, point, cert, &mut owners))
            }) {
                slot_used_rows[slot] = Some(rows);
                settled.insert(slot);
                continue;
            }
        }
        // Only the first miss needs checkout. Recheck it against compressed
        // proofs whose premises require indexed dominance and type checks.
        if shared.is_none() {
            let built = knowledge.insert(crate::KnowledgeIndex::checkout_from(
                &mut activity.scratch,
                machine.graph,
                tables,
            )?);
            let index = shared.insert(built.shared_handle());
            if machine.seeded
                && let Some((rows, _)) = verified.lookup_direct_with_rows(
                    index,
                    machine.graph,
                    tables,
                    point,
                    goal,
                    false,
                )
            {
                slot_used_rows[slot] = Some(rows.into_boxed_slice());
                settled.insert(slot);
                continue;
            }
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
        verified.insert(goal.clone(), hit.assumptions, hit.axioms);
        if let Some((rows, _)) =
            verified.lookup_direct_with_rows(&shared, machine.graph, tables, point, goal, false)
        {
            slot_used_rows[slot] = Some(rows.into_boxed_slice());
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
    defer_batch: bool,
    activity: &mut crate::ProofSearchActivity,
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
) -> Checked<(
    Vec<BlockId>,
    Option<crate::KnowledgeIndex>,
    Option<crate::discharge::PassOneJoinWitness>,
    Option<DeferredJoinBatch>,
)> {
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
        return Ok((Vec::new(), None, None, None));
    }
    let block_count = if has_work {
        machine.lowered.blocks.len()
    } else {
        0
    };
    let mut predicates = BlockPredicates::new(block_count, tables);
    let mut prepared_knowledge: Option<crate::KnowledgeIndex> = None;
    // Seed candidates only. The live arrival checks below establish each row,
    // including blocks whose Pass 1 names no longer exist.
    let mut seeded = false;
    let mut slot_used_rows: Vec<UsedRows> = vec![None; machine.plan.obligations.len()];
    let mut seeded_verdicts = InlineBitset::new();
    if !reuse
        && has_work
        && decided.is_some()
        && let Some(witness) = machine.pass_one_joins
    {
        seeded = true;
        super::inference::admit_authored(
            machine.lowered,
            machine.id,
            tables,
            machine.graph,
            invariants,
            machine.storage,
            references,
            &mut predicates,
        )?;
        let predicates_exact_match = !invariants.iter().any(|row| row.machine == machine.id);
        let mut repair = InlineBitset::new();
        let mut live_targets = InlineBitset::new();
        for &(_, obligation, edge, _) in &machine.plan.obligations {
            let (target, _, _) = machine
                .storage
                .arrival(edge, Construct::Obligation(obligation))?;
            live_targets.insert(block_position(target));
        }
        for (block, predicate) in witness.settled_predicates.iter() {
            if block_position(*block) >= block_count
                || !live_targets.contains(block_position(*block))
            {
                continue;
            }
            let mut valid_ids = true;
            predicate.visit_value_ids(|value| {
                valid_ids &= (value.get() as usize) <= tables.values.len();
            });
            if valid_ids {
                predicate.visit_scalar_terms(|term| {
                    if !valid_ids {
                        return;
                    }
                    if let semantic_vocabulary::scalar_term_predicate_quint_pattern!(root, ..)
                    | semantic_vocabulary::ScalarTerm::StructuralRead { root, .. } = term
                    {
                        valid_ids =
                            (root.get() as usize) <= machine.lowered.structural_places.len();
                    }
                });
            }
            if !valid_ids
                || proof_admission::check_predicate_evaluation_size(std::iter::once(predicate))
                    .is_err()
            {
                repair.insert(block_position(*block));
                continue;
            }
            if let Some(row) = predicates.row(*block) {
                let required = predicates.required(*block);
                let Some(required_prop) = tables.propositions.get(required) else {
                    repair.insert(block_position(*block));
                    continue;
                };
                if !crate::discharge::contract_covers_goal(predicate, &required_prop) {
                    repair.insert(block_position(*block));
                    continue;
                }
                if predicate != &required_prop {
                    let interned = tables.propositions.intern(predicate.clone());
                    tables
                        .knowledge
                        .get_mut(row)
                        .expect("read the knowledge row above")
                        .proposition = interned;
                }
            } else if *predicate != Proposition::Truth {
                let interned = tables.propositions.intern(predicate.clone());
                predicates.append(tables, *block, interned);
            }
        }
        if !repair.is_empty() {
            prepared_knowledge = super::inference::infer(
                machine.plan,
                machine.lowered,
                machine.id,
                tables,
                machine.graph,
                machine.context,
                machine.storage,
                references,
                activity,
                &mut predicates,
                Some(&repair),
            )?;
        }
        {
            let mut seeded_hints = Vec::new();
            let mut formed_slots = Vec::with_capacity(machine.plan.obligations.len());
            let mut prepared_targets: Vec<Option<super::inference::PreparedTargetPredicate>> =
                (0..block_count).map(|_| None).collect();
            let mut sequential_knowledge = prepared_knowledge.take();
            let disposition = if release_proofs {
                crate::ArrivalDisposition::VerifyOnly { cache: false }
            } else {
                crate::ArrivalDisposition::ReturnOnce
            };
            let mut reaching_pool = crate::places::ReachingPool::default();
            let mut verified_slots: Vec<(usize, Discharged)> =
                Vec::with_capacity(machine.plan.obligations.len());
            let mut pending_seeded_slots: Vec<usize> = Vec::new();
            let mut pending_seeded_proofs: Vec<crate::discharge::PendingBatchProof> = Vec::new();
            let mut retry_arrivals = false;
            let can_reuse_arrival_goal =
                machine.reused_pass_one_prepared && predicates_exact_match && repair.is_empty();
            for (slot, &(index, obligation, edge, _point)) in
                machine.plan.obligations.iter().enumerate()
            {
                let certificate = witness
                    .arrival_certificates
                    .binary_search_by_key(&obligation, |cert| cert.obligation)
                    .ok()
                    .map(|position| &witness.arrival_certificates[position]);
                let reused_goal = if can_reuse_arrival_goal
                    && let Some(cert) = certificate
                    && !cert.has_erased_arguments
                    && let Ok((_, live_args, _)) = machine
                        .storage
                        .arrival(edge, Construct::Obligation(obligation))
                    && let Ok(live_erased) = machine
                        .storage
                        .arrival_erased(edge, Construct::Obligation(obligation))
                    && live_erased.is_empty()
                    && live_args == cert.edge_scalar_arguments.as_ref()
                {
                    Some(cert.goal.clone())
                } else {
                    None
                };
                let formed = match reused_goal {
                    Some(goal) => Ok(goal),
                    None => super::inference::arrival_goal_reusing(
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
                    ),
                };
                let Ok(goal) = formed else {
                    retry_arrivals = true;
                    continue;
                };
                if release_proofs && goal == Proposition::Truth {
                    slot_used_rows[slot] = Some(Box::default());
                    verified_slots.push((index, Discharged::Verified));
                    continue;
                }
                let is_identity = if let Proposition::DeclarationIdentity(clause) = &goal
                    && !clause.is_float_meaning()
                {
                    true
                } else {
                    crate::discharge::contains_non_integer_declaration_identity(&goal)
                };
                if is_identity {
                    retry_arrivals = true;
                    continue;
                }

                let (target, arguments, _) = machine
                    .storage
                    .arrival(edge, Construct::Obligation(obligation))?;
                if conjuncts(&goal)
                    .iter()
                    .any(|part| matches!(part, Proposition::Disjunction(_)))
                    && predicates.edge_arm_hint(edge).is_none()
                    && let Some(hint) = certificate
                        .and_then(|cert| certificate_arm(cert, &goal))
                        .or_else(|| {
                            structural_arm(machine.graph, machine.lowered, tables, &goal, arguments)
                        })
                        .and_then(|index| u32::try_from(index).ok())
                {
                    seeded_hints.push((edge, target, hint));
                }
                formed_slots.push((slot, goal, certificate));
            }
            for (edge, target, hint) in seeded_hints {
                predicates.record_edge_arm_hint(edge, target, hint);
            }
            predicates.finalize_edge_arm_hints();
            if release_proofs {
                let settled = verify_arrivals(
                    ArrivalTrail {
                        graph: machine.graph,
                        context: machine.context,
                        verified_goals: machine.verified_goals,
                        seeded,
                    },
                    tables,
                    &mut sequential_knowledge,
                    activity,
                    formed_slots.iter().map(|(slot, goal, certificate)| {
                        let (_, _, edge, point) = machine.plan.obligations[*slot];
                        (
                            *slot,
                            point,
                            goal,
                            predicates.edge_arm_hint(edge),
                            *certificate,
                        )
                    }),
                    &mut slot_used_rows,
                )?;
                formed_slots.retain(|(slot, ..)| {
                    if settled.contains(*slot) {
                        verified_slots
                            .push((machine.plan.obligations[*slot].0, Discharged::Verified));
                        return false;
                    }
                    true
                });
            }
            let mut deferred = None;
            // Retry rejected grafts together, without consulting certificates again.
            for use_certificates in [true, false] {
                if formed_slots.is_empty() {
                    break;
                }
                for (slot, goal, _) in formed_slots.drain(..) {
                    let (index, obligation, edge, point) = machine.plan.obligations[slot];
                    let mut local_activity = activity.take_probe();
                    let knowledge = match &mut sequential_knowledge {
                        Some(index) => index,
                        None => {
                            let built = crate::KnowledgeIndex::checkout_from(
                                &mut local_activity.scratch,
                                machine.graph,
                                tables,
                            )?;
                            sequential_knowledge.insert(built)
                        }
                    };
                    let verdict = crate::decide_indexed_with_arrivals(
                        &mut crate::discharge::DecisionContext {
                            context: machine.context,
                            graph: machine.graph,
                            tables,
                            knowledge,
                            id: machine.id,
                            activity: &mut local_activity,
                            verified_goals: machine.verified_goals,
                        },
                        crate::discharge::ObligationTarget {
                            obligation,
                            point,
                            goal,
                            unreached: machine.unreached,
                        },
                        crate::discharge::ArrivalSlot {
                            verified_arrivals: &machine.plan.verified_arrivals,
                            slot,
                            disposition,
                            diagnose: false,
                            pass_one_arrivals: use_certificates
                                .then_some(witness.arrival_certificates.as_ref()),
                            capture_certificate: None,
                            capture_used_rows: Some(&mut slot_used_rows[slot]),
                            defer_verify: release_proofs,
                            edge_not_absurd: None,
                            disjunct_hint: predicates.edge_arm_hint(edge),
                        },
                        None,
                    );
                    activity.finish_probe(local_activity, verdict.is_ok());
                    match verdict {
                        Ok(crate::ArrivalOutcome::Verified) => {
                            verified_slots.push((index, Discharged::Verified));
                        }
                        Ok(crate::ArrivalOutcome::Pending { entry, share_goal }) => {
                            entry.publish(
                                &machine.plan.verified_arrivals[slot],
                                if share_goal {
                                    machine.verified_goals
                                } else {
                                    None
                                },
                            );
                            verified_slots.push((index, Discharged::Verified));
                        }
                        Ok(crate::ArrivalOutcome::DeferredVerify { pending, .. }) => {
                            pending_seeded_slots.push(slot);
                            pending_seeded_proofs.push(*pending);
                        }
                        Ok(crate::ArrivalOutcome::Evidence(evidence)) => {
                            slot_used_rows[slot] =
                                Some(evidence.assumptions.to_vec().into_boxed_slice());
                            verified_slots.push((
                                index,
                                Discharged::ProofEvidence(std::sync::Arc::new(evidence)),
                            ));
                        }
                        Ok(crate::ArrivalOutcome::Cached { .. }) | Err(_) => {
                            retry_arrivals = true;
                        }
                    }
                }
                if !retry_arrivals && !pending_seeded_proofs.is_empty() && defer_batch {
                    // Even when repair ran, each pending proof now carries its
                    // live goal. The machine batch checks it before publication.
                    let mut entries = Vec::with_capacity(pending_seeded_slots.len());
                    for slot in pending_seeded_slots {
                        let (index, obligation, _, point) = machine.plan.obligations[slot];
                        entries.push((slot, index, obligation, point));
                        verified_slots.push((index, Discharged::Verified));
                    }
                    deferred = Some(DeferredJoinBatch::Seeded {
                        entries,
                        proofs: pending_seeded_proofs,
                    });
                    break;
                }
                if !pending_seeded_proofs.is_empty() {
                    let batch_results = crate::discharge::verify_pending_batch(
                        machine.context,
                        machine.id,
                        &pending_seeded_proofs,
                        &mut activity.scratch.worker().batch_verify,
                    );
                    for ((slot, pending), batch_res) in pending_seeded_slots
                        .drain(..)
                        .zip(pending_seeded_proofs.drain(..))
                        .zip(batch_results)
                    {
                        let (index, _, _, point) = machine.plan.obligations[slot];
                        if batch_res.is_err() {
                            if use_certificates {
                                formed_slots.push((slot, pending.goal, None));
                            } else {
                                retry_arrivals = true;
                            }
                            continue;
                        }
                        // Verdict-only certificate resolution can omit row IDs even
                        // when the proof cites premises. Never treat those as empty.
                        let complete = pending.assumption_rows.len() == pending.assumptions.len();
                        slot_used_rows[slot] = complete.then_some(pending.assumption_rows);
                        if let Some(verified) = machine.verified_goals {
                            let unresolved = (!complete && (retry_arrivals || !defer_batch))
                                .then(|| pending.goal.clone());
                            verified.insert(
                                pending.goal,
                                pending.assumptions.into_vec(),
                                pending.axioms.into_vec(),
                            );
                            if let Some(goal) = unresolved {
                                let shared = sequential_knowledge
                                    .as_ref()
                                    .expect("arrival knowledge")
                                    .shared_handle();
                                slot_used_rows[slot] = verified
                                    .lookup_direct_with_rows(
                                        &shared,
                                        machine.graph,
                                        tables,
                                        point,
                                        &goal,
                                        false,
                                    )
                                    .map(|(rows, _)| rows.into_boxed_slice());
                            }
                        }
                        verified_slots.push((index, Discharged::Verified));
                    }
                }
            }
            if let Some(verdicts) = decided.as_deref_mut() {
                for (index, discharged) in verified_slots {
                    let slot = verdicts.get_mut(index).ok_or_else(|| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            machine.id,
                            Construct::Machine,
                            "seeded join verdict is past the end of the verdicts",
                        )
                    })?;
                    *slot = Some(Ok(discharged));
                    if retry_arrivals {
                        seeded_verdicts.insert(index);
                    }
                }
            }
            if !retry_arrivals {
                machine.plan.release_caches();
                return Ok((Vec::new(), sequential_knowledge, None, deferred));
            }
            // Identity goals require the final law scope. Retry misses in
            // the ordinary wave, retaining every already verified arrival.
            for (slot, &(index, obligation, _, point)) in
                machine.plan.obligations.iter().enumerate()
            {
                if !seeded_verdicts.contains(index) || slot_used_rows[slot].is_some() {
                    continue;
                }
                let Some(knowledge) = sequential_knowledge.as_mut() else {
                    continue;
                };
                // If the cache cannot identify a particular proof, any live
                // assumption could have contributed. Never infer an empty citation.
                slot_used_rows[slot] = knowledge
                    .full_borrowed(
                        machine.graph,
                        tables,
                        machine.id,
                        Construct::Obligation(obligation),
                        point,
                    )
                    .ok()
                    .map(|live| live.assumption_rows.into_boxed_slice());
            }
            prepared_knowledge = sequential_knowledge;
        }
    }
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
            return Ok((cached_weakened, None, None, None));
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
            return Ok((cached_weakened, None, None, None));
        }
        // Final discharge must issue identity verdicts in the final law scope.
        for invariant in invariants.iter().filter(|row| row.machine == machine.id) {
            predicates.record_authored(invariant);
        }
    } else if !seeded {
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
    let mut weakened_rows: Vec<terminal_check_tables::KnowledgeId> = Vec::new();
    let mut failed_targets = InlineBitset::new();
    let mut will_weaken = InlineBitset::new();
    let mut weakened = Vec::new();
    let mut changed_since = 0;

    let mut prepared_targets: Vec<Option<super::inference::PreparedTargetPredicate>> =
        (0..block_count).map(|_| None).collect();
    let mut captured_certificates: Option<
        Vec<Option<crate::discharge::PassOneArrivalCertificate>>,
    > = (machine.capture_join_witness && decided.is_some() && has_work)
        .then(|| (0..machine.plan.obligations.len()).map(|_| None).collect());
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
            if changes.is_empty() && seeded_verdicts.contains(index) {
                slot_proved.set(slot, true);
                continue;
            }
            let (target, _, _) = machine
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
                Ok(Proposition::DeclarationIdentity(clause)) if !clause.is_float_meaning() => true,
                Ok(goal) => crate::discharge::contains_non_integer_declaration_identity(goal),
                Err(_) => false,
            };
            let disjunct_hint = if is_identity {
                None
            } else {
                predicates.edge_arm_hint(edge)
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

        let has_decided = decided.is_some();
        let mut non_deferred_failed = false;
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

        let _ = (release_proofs, any_weakenable, block_count);
        // Check weakenable backedges before forward entries so loop invariants
        // that fail on backedges mark `will_weaken` immediately and skip proving
        // or verifying forward entry edges on doomed waves.
        if any_weakenable {
            sequential_items.extend(parallel_items);
            sequential_items.sort_by_key(|(item, _)| !item.is_backedge);
        } else {
            sequential_items.extend(parallel_items);
        }

        let mut pending_arrival_meta: Vec<DeferredJoinArrivalMeta> = Vec::new();
        let mut pending_arrival_proofs: Vec<crate::discharge::PendingBatchProof> = Vec::new();
        let allow_defer_verify = matches!(
            scalar_disposition,
            crate::ArrivalDisposition::VerifyOnly { .. }
        );
        let mut sequential_knowledge: Option<crate::KnowledgeIndex> = prepared_knowledge.take();
        if !sequential_items.is_empty() {
            if allow_defer_verify {
                let settled = verify_arrivals(
                    ArrivalTrail {
                        graph: machine.graph,
                        context: machine.context,
                        verified_goals: machine.verified_goals,
                        seeded,
                    },
                    tables,
                    &mut sequential_knowledge,
                    activity,
                    sequential_items
                        .iter()
                        .filter(|(item, _)| !item.is_identity)
                        .filter_map(|(item, formed)| {
                            Some((
                                item.slot,
                                item.point,
                                formed.as_ref().ok()?,
                                item.disjunct_hint,
                                None,
                            ))
                        }),
                    &mut slot_used_rows,
                )?;
                for (item, _) in &sequential_items {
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
                sequential_items.retain(|(item, _)| !settled.contains(item.slot));
            }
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
                        let capture_slot = if !item.is_identity {
                            captured_certificates
                                .as_mut()
                                .and_then(|slots| slots.get_mut(item.slot))
                        } else {
                            None
                        };
                        let arr_res = crate::decide_indexed_with_arrivals(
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
                                // This wave retries misses against the live goal. A
                                // rejected graft must not be offered a second time.
                                pass_one_arrivals: if seeded {
                                    None
                                } else {
                                    machine
                                        .pass_one_joins
                                        .map(|witness| witness.arrival_certificates.as_ref())
                                },
                                capture_certificate: capture_slot,
                                capture_used_rows: (!item.is_identity)
                                    .then_some(&mut used_rows_slot),
                                defer_verify: allow_defer_verify && !item.is_identity,
                                edge_not_absurd: Some(&mut edge_not_absurd),
                                disjunct_hint: item.disjunct_hint,
                            },
                            counterexamples.as_deref_mut(),
                        )
                        .map(|outcome| from_outcome(item.slot, outcome));
                        if let Some(slots) = captured_certificates.as_mut()
                            && let Some(Some(cert)) = slots.get_mut(item.slot)
                        {
                            let (_, _, edge, _) = machine.plan.obligations[item.slot];
                            let concerns = Construct::Obligation(item.obligation);
                            match (
                                machine.storage.arrival(edge, concerns),
                                machine.storage.arrival_erased(edge, concerns),
                            ) {
                                (Ok((_, args, _)), Ok(erased)) => {
                                    cert.edge_scalar_arguments = args.to_vec().into_boxed_slice();
                                    cert.has_erased_arguments = !erased.is_empty();
                                }
                                _ => {
                                    cert.has_erased_arguments = true;
                                }
                            }
                        }
                        arr_res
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
                    let (_, _, edge, _) = machine.plan.obligations[item.slot];
                    pending_arrival_meta.push(DeferredJoinArrivalMeta {
                        slot: item.slot,
                        index: item.index,
                        obligation: item.obligation,
                        edge,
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
                        non_deferred_failed = true;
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
            if !active_proofs.is_empty()
                && defer_batch
                && !non_deferred_failed
                && will_weaken.is_empty()
                && has_decided
            {
                drop(record_outcome);
                if let Some(verdicts) = decided.as_deref_mut() {
                    for meta in &active_meta {
                        slot_proved.set(meta.slot, true);
                        let slot = verdicts.get_mut(meta.index).ok_or_else(|| {
                            refusal(
                                RefusalReason::ForeignIdentity,
                                machine.id,
                                Construct::Obligation(meta.obligation),
                                "internal compiler error: proof check index out of bounds for verdicts",
                            )
                        })?;
                        *slot = Some(Ok(Discharged::Verified));
                    }
                }
                let all_slots_proved_if_ok = slot_proved.all_set(machine.plan.obligations.len());
                let captured_certs = if all_slots_proved_if_ok {
                    captured_certificates.take()
                } else {
                    None
                };
                let settled_predicates = if captured_certs.is_some() {
                    predicates.settled_predicates(tables)
                } else {
                    Vec::new()
                };
                machine.plan.release_caches();
                let reusable_knowledge = sequential_knowledge;
                return Ok((
                    weakened,
                    reusable_knowledge,
                    None,
                    Some(DeferredJoinBatch::Normal {
                        meta: active_meta,
                        proofs: active_proofs,
                        captured_certificates: captured_certs,
                        settled_predicates,
                        all_slots_proved_if_ok,
                    }),
                ));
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
                            if let Some(slots) = captured_certificates.as_mut()
                                && let Some(cert_slot) = slots.get_mut(meta.slot)
                            {
                                let concerns = Construct::Obligation(meta.obligation);
                                let (edge_scalar_arguments, has_erased_arguments) = match (
                                    machine.storage.arrival(meta.edge, concerns),
                                    machine.storage.arrival_erased(meta.edge, concerns),
                                ) {
                                    (Ok((_, args, _)), Ok(erased)) => {
                                        (args.to_vec().into_boxed_slice(), !erased.is_empty())
                                    }
                                    _ => (Box::default(), true),
                                };
                                *cert_slot = Some(crate::discharge::PassOneArrivalCertificate {
                                    obligation: meta.obligation,
                                    edge_scalar_arguments,
                                    has_erased_arguments,
                                    goal: pending.goal.clone(),
                                    assumptions: std::sync::Arc::from(pending.assumptions.as_ref()),
                                    axioms: std::sync::Arc::from(pending.axioms.as_ref()),
                                    proof_evidence: pending.proof_evidence,
                                });
                            }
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
            let fallback = tables.propositions.get(predicate).and_then(|current| {
                // A failed order trial must not discard other inferred
                // invariants. Recheck the original row in the next wave.
                if let Some(previous) = predicates.before_recurrence_bounds(target, predicate) {
                    return tables.propositions.get(previous);
                }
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
                            ArrivalFacts::ParametersAndGuards,
                        )
                    })
                    .or_else(|| multi_arrival_core_fallback(machine, target, &current, &required))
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
            let id = fallback.map_or(required, |fallback| tables.propositions.intern(fallback));
            if predicate != id {
                tables
                    .knowledge
                    .get_mut(row)
                    .expect("read the knowledge row above")
                    .proposition = id;
                predicates.clear_edge_arm_hints_for_block(target);
                weakened.push(target);
                weakened_rows.push(row);
            }
        }
        if weakened.len() == changed_since {
            let captured_witness = if slot_proved.all_set(machine.plan.obligations.len())
                && let Some(certs) = captured_certificates.take()
            {
                let mut arrival_certificates: Vec<_> = certs.into_iter().flatten().collect();
                arrival_certificates.sort_unstable_by_key(|cert| cert.obligation);
                let settled_predicates = predicates.settled_predicates(tables);
                if settled_predicates.is_empty() && arrival_certificates.is_empty() {
                    None
                } else {
                    Some(crate::discharge::PassOneJoinWitness {
                        settled_predicates: std::sync::Arc::from(settled_predicates),
                        arrival_certificates: std::sync::Arc::from(arrival_certificates),
                    })
                }
            } else {
                None
            };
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
            return Ok((weakened, reusable_knowledge, captured_witness, None));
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

/// Per-conjunct survival fallback for a failed flat conjunction: when an
/// upstream join weakens (e.g., relaxing a lower bound) while sibling top-level
/// inferred conjuncts (e.g., an upper bound `v <= u32::MAX`) still hold on the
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
    use super::scope::{connective, rename};

    const MAX_CONJUNCT_PROBES: usize = 16;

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
    if inferred_parts.len() < 2 || inferred_parts.len() > MAX_CONJUNCT_PROBES {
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
    let mut kept_inferred = Vec::new();
    for &part in &inferred_parts {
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
            kept_inferred.push(part.clone());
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
            kept_inferred.push(part.clone());
        }
    }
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
            )
        else {
            panic!("prepared")
        };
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
    fn seeded_certificate_precedes_trail_and_only_cited_weakening_invalidates_it() {
        use super::*;
        use proof_admission::{ProofEvidenceEnvelope, ProofNode, ProofRule, ProofSystemMarker};
        use semantic_vocabulary::{EvidenceIdentity, PropositionContext, ScalarTerm, ScalarType};
        let terminal_check_tables::TerminalCompilation::Prepared(prepared) =
            crate::test_pipeline::prepare_source_with_core(
                "machine entry(flag: bool8) -> bool8 { flag }",
                Some("entry"),
            )
        else {
            panic!("prepared")
        };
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
        let cert = crate::discharge::PassOneArrivalCertificate {
            obligation: ObligationId::new(1).unwrap(),
            edge_scalar_arguments: Box::default(),
            has_erased_arguments: false,
            assumptions: [premise.clone()].into(),
            axioms: Default::default(),
            goal: goal.clone(),
            proof_evidence: ProofEvidenceEnvelope {
                identity: EvidenceIdentity::new(1).unwrap(),
                proof_system_marker: ProofSystemMarker::CURRENT,
                proof: ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::DisjunctionIntroduction {
                        index: 1,
                        disjunct: ProofNode {
                            conclusion: premise.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }
                        .into(),
                    },
                },
            },
        };
        let hint = certificate_arm(&cert, &goal);
        assert_eq!(certificate_arm(&cert, &premise), None);
        assert_eq!(hint, Some(1));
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
            seeded: true,
        };
        let mut knowledge = None;
        let mut rows = [None, None];
        let mut activity = crate::ProofSearchActivity::default();
        let certified = (0, point, &goal, hint, Some(&cert));
        let unconditional =
            Proposition::Equal(ScalarTerm::Boolean(false), ScalarTerm::Boolean(false));
        verified.insert(unconditional.clone(), Vec::new(), Vec::new());
        let hits = verify_arrivals(
            machine,
            tables,
            &mut knowledge,
            &mut activity,
            [certified, (1, point, &unconditional, None, None)].into_iter(),
            &mut rows,
        )
        .unwrap();
        assert!(hits.contains(0) && hits.contains(1));
        assert_eq!(rows[1].as_deref(), Some([].as_slice()));
        assert!(knowledge.is_none());
        assert_eq!(rows[0].as_deref(), Some([cited].as_slice()));
        let hits = verify_arrivals(
            machine,
            tables,
            &mut knowledge,
            &mut activity,
            [certified, (1, point, &premise, None, None)].into_iter(),
            &mut rows,
        )
        .unwrap();
        assert!(hits.contains(0) && hits.contains(1));
        assert!(knowledge.is_some());
        assert_eq!(rows[1].as_deref(), Some([cited].as_slice()));
        let check_seed = |tables: &MachineTables, rows: &mut [UsedRows]| {
            verify_arrivals(
                machine,
                tables,
                &mut None,
                &mut crate::ProofSearchActivity::default(),
                std::iter::once((0, point, &goal, hint, Some(&cert))),
                rows,
            )
            .unwrap()
        };
        assert_eq!(rows[0].as_deref(), Some([cited].as_slice()));
        tables.knowledge.get_mut(unrelated).unwrap().proposition =
            tables.propositions.intern(Proposition::Truth);
        assert!(cited_rows_unchanged(&rows[0], &[unrelated]));
        assert!(!cited_rows_unchanged(&rows[0], &[cited]));
        assert!(!cited_rows_unchanged(&None, &[unrelated]));
        tables.knowledge.get_mut(cited).unwrap().proposition =
            tables.propositions.intern(Proposition::Truth);
        assert!(!check_seed(tables, &mut [None]).contains(0));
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
    fn seeded_arrival_rechecks_changed_argument_and_rejects_stale_bound() {
        for broken in [false, true] {
            let outcome = judge_compilation_judgment(
                crate::test_pipeline::prepare_source_with_core(SOURCE, Some("entry")),
                request(None),
            );
            let reuse = outcome.reuse.unwrap();
            assert!(
                reuse
                    .snapshots
                    .as_ref()
                    .unwrap()
                    .slots
                    .iter()
                    .any(|slot| slot.join_witness.is_some())
            );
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
            let before =
                artifacts::compile_timings::counters::compile_work_counters().join_prepares;
            let (checked, _) = rejudge_optimized_closure(
                accepted,
                &mut [],
                reuse,
                changes,
                ProofWorkPolicy::default(),
                FactAccountingMode::Disabled,
                None,
            );
            // The counters are process-wide. Check the valid edit in a serial
            // harness. Discharge independently retries rejected machines.
            if !broken && std::env::var("RUST_TEST_THREADS").as_deref() == Ok("1") {
                assert_eq!(
                    before,
                    artifacts::compile_timings::counters::compile_work_counters().join_prepares
                );
            }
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
}
