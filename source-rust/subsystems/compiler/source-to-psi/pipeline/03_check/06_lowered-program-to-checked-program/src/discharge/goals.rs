// Forms concrete proof goals for each obligation kind, dispatches identity and storage/case checks, and caches verified join arrivals.

use super::knowledge_index::{
    KnowledgeIndex, NarrowedKnowledge, search_proof_evidence, search_proof_evidence_with_witnesses,
};
use super::substitution::{CollectionContractBindings, at_call_actuals, substitute_goal};
use super::verification::{Hypotheses, verify_compacted, verify_compacted_only, verify_indexed};
use super::{Evidence, refusal};
use crate::ProofSearchActivity;
use crate::calls::call_contracts;
use crate::control_flow::{graph::Graph, joins, rankings};
use crate::effects::crashes;
use crate::proofs::{prove, theorems};
use crate::storage::places;
use arena::IdTable;
use proof_admission::{AcceptedFact, ProofEvidenceEnvelope};
use semantic_vocabulary::{
    ClauseIdentity, MachineId, ObligationId, Proposition, PropositionContext, ScalarTerm,
    ScalarType, ValueId,
};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::{
    Checked, Construct, MachineTables, ProgramPoint, Refusal, RefusalReason, UnprovedCause,
};
use terminal_psi::{TerminalMachine, TerminalModule};
use terminal_semantics::plain_affine::IndexSelector;

/// Shared module, machine, storage, and table context for building obligation goals.
pub(crate) struct GoalBuildContext<'a, 'b> {
    pub(crate) module: &'b TerminalModule,
    pub(crate) lowered: &'b TerminalMachine,
    pub(crate) storage: &'b places::Storage<'a>,
    pub(crate) references: &'b mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    pub(crate) id: MachineId,
    pub(crate) tables: &'b MachineTables,
    pub(crate) types: &'b IdTable<ValueId, ScalarType>,
    pub(crate) ranking_bindings: &'b rankings::Bindings,
    pub(crate) join_predicates: Option<&'b joins::BlockPredicates<'b>>,
}

/// Shared machine facts, CFG, knowledge index, and proof-search activity for goal discharge.
pub(crate) struct DecisionContext<'a, 'b> {
    pub(crate) context: &'a PropositionContext,
    pub(crate) graph: &'a Graph,
    pub(crate) tables: &'a MachineTables,
    pub(crate) knowledge: &'b mut KnowledgeIndex,
    pub(crate) id: MachineId,
    pub(crate) activity: &'b mut ProofSearchActivity,
}

/// One obligation goal to discharge at a program point, with its unreached-value set.
pub(crate) struct ObligationTarget<'a> {
    pub(crate) obligation: ObligationId,
    pub(crate) point: ProgramPoint,
    pub(crate) goal: Proposition,
    pub(crate) unreached: &'a [ValueId],
}

/// Shared verified-arrival table slot and diagnostic policy for join-arrival discharge.
pub(crate) struct ArrivalSlot<'a> {
    pub(crate) verified_arrivals: &'a [std::sync::Mutex<Option<VerifiedArrivalEvidence>>],
    pub(crate) slot: usize,
    pub(crate) disposition: ArrivalDisposition,
    pub(crate) diagnose: bool,
}

/// Builds the concrete proof goal for one obligation in this machine.
pub(crate) fn goal(
    ctx: &mut GoalBuildContext<'_, '_>,
    obligation: ObligationId,
    kind: &ObligationKind,
) -> Checked<Proposition> {
    let goal = stated_goal(ctx, obligation, kind)?;
    concrete(ctx.tables, ctx.id, Construct::Obligation(obligation), &goal)?;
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

/// Refuses any proposition that mentions a value of a rigid type parameter.
///
/// Generic check forms give those values a stand-in type (`RigidType::DECLARED_AS`),
/// so no proof rule may inspect them. Both `goal` and `hypotheses` enforce this.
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

/// True if `clause` directly implies `target` by equality or conjunction
/// elimination (including `Truth`), matching `discharge::project_proof`.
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

pub(crate) fn stated_goal(
    ctx: &mut GoalBuildContext<'_, '_>,
    obligation: ObligationId,
    kind: &ObligationKind,
) -> Checked<Proposition> {
    let GoalBuildContext {
        module,
        lowered,
        storage,
        references,
        id,
        tables,
        types,
        ranking_bindings,
        join_predicates,
    } = ctx;
    let (module, lowered, storage, id, tables, types, ranking_bindings) = (
        *module,
        *lowered,
        *storage,
        *id,
        *tables,
        *types,
        *ranking_bindings,
    );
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
        ObligationKind::AssemblyInstructionContract { site, check } => {
            super::assembly_obligations::goal(
                lowered,
                (storage, references),
                id,
                obligation,
                site,
                check,
                tables,
            )
        }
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
                &crate::static_contracts::forwarded_at_site(tables, row.site, clause),
                |clause, bindings| substitute_goal(clause, bindings),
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
            RefusalReason::ForeignIdentity,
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
            *join_predicates,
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
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "internal compiler error: unexpected proof requirement kind for this route",
        )),
    }
}

/// Checks a declaration identity: tries `certify` first for integer subjects,
/// or falls back to `certify` on portable value-only identities after `derive`.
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
        RefusalReason::Unproved(UnprovedCause::NoDerivation | UnprovedCause::OrderCounterexample)
    ) || !clause.is_portable()
    {
        return Err(refused);
    }
    let goal = Proposition::DeclarationIdentity(clause.clone());
    // Bail out if any operand depends directly on storage.
    if !goal.visit_value_ids(|_| {}) {
        return Err(refused);
    }
    match certify(goal) {
        Err(error)
            if matches!(
                error.reason,
                RefusalReason::Unproved(
                    UnprovedCause::NoDerivation
                        | UnprovedCause::OrderCounterexample
                        | UnprovedCause::NoRuleForGoalForm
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
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => false,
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
            | other @ Proposition::ModelSpecificWritten { .. } => others.push(other.clone()),
        }
    }
    let mut identities = Vec::new();
    let mut others = Vec::new();
    collect(proposition, &mut identities, &mut others);
    (identities, others)
}

pub(crate) struct VerifiedArrivalEvidence {
    used_assumptions: Vec<Proposition>, // Compacted assumption propositions required for cache hit.
    used_axioms: Vec<Proposition>,      // Compacted axiom propositions required for cache hit.
    proof: ArrivalProof,
}

enum ArrivalProof {
    Retained {
        proof_evidence: ProofEvidenceEnvelope,
        fact: AcceptedFact,
    },
    // A final pass may revisit an arrival when its premises weaken. Keep the
    // exact judgment for that lookup, but never expose it as replayable evidence.
    Verified(Proposition),
}

/// Controls how `decide_indexed_with_arrivals` returns and caches a verified
/// join arrival.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ArrivalDisposition {
    /// Move the proof into `verified_arrivals[slot]` and return only its
    /// matched premise row indices.
    CacheOnly,
    /// Return full `Evidence` and keep a copy in `verified_arrivals[slot]`
    /// for later weakening passes.
    ReturnAndCache,
    /// Return full `Evidence` without caching it back, moving out any cached
    /// hit.
    ReturnOnce,
    /// Final scalar verdict only. Retain the exact dependencies if another round is possible.
    VerifyOnly { cache: bool },
}

/// Result of proving a join arrival check.
pub(crate) enum ArrivalOutcome {
    Verified,
    Evidence(Evidence),
    Cached {
        slot: usize,
        assumptions: Vec<terminal_check_tables::KnowledgeId>,
        axioms: Vec<terminal_check_tables::KnowledgeId>,
    },
}

const ARRIVAL_HYPOTHESIS_INLINE_THRESHOLD: usize = 16;

fn resolve_hypothesis_rows<Available: std::borrow::Borrow<Proposition>>(
    needed_propositions: &[Proposition],
    available_propositions: &[Available],
    available_rows: &[terminal_check_tables::KnowledgeId],
) -> Option<Vec<terminal_check_tables::KnowledgeId>> {
    use std::hash::BuildHasher;

    let mut resolved = Vec::with_capacity(needed_propositions.len());
    if available_propositions.len() <= ARRIVAL_HYPOTHESIS_INLINE_THRESHOLD
        || needed_propositions.len() <= 2
    {
        for needed in needed_propositions {
            let hypothesis_index = available_propositions
                .iter()
                .position(|available| available.borrow() == needed)?;
            resolved.push(available_rows[hypothesis_index]);
        }
        return Some(resolved);
    }
    const EMPTY_SLOT: u32 = u32::MAX;
    let capacity = available_propositions
        .len()
        .saturating_mul(2)
        .max(ARRIVAL_HYPOTHESIS_INLINE_THRESHOLD * 2)
        .next_power_of_two();
    let mask = capacity - 1;
    let mut slots: Vec<u32> = vec![EMPTY_SLOT; capacity];
    let hasher = arena::BuildIndexHasher;
    for (hypothesis_index, proposition) in available_propositions.iter().enumerate() {
        let proposition = proposition.borrow();
        let hypothesis_slot =
            u32::try_from(hypothesis_index).expect("hypothesis lookup exceeded u32 limit");
        assert!(
            hypothesis_slot != EMPTY_SLOT,
            "hypothesis lookup exceeded u32 limit"
        );
        let mut slot_position = (hasher.hash_one(proposition) as usize) & mask;
        loop {
            let existing_slot = slots[slot_position];
            if existing_slot == EMPTY_SLOT {
                slots[slot_position] = hypothesis_slot;
                break;
            }
            if available_propositions[existing_slot as usize].borrow() == proposition {
                break;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }
    for needed in needed_propositions {
        let mut slot_position = (hasher.hash_one(needed) as usize) & mask;
        let mut matched_index = None;
        loop {
            let existing_slot = slots[slot_position];
            if existing_slot == EMPTY_SLOT {
                break;
            }
            let existing_index = existing_slot as usize;
            if available_propositions[existing_index].borrow() == needed {
                matched_index = Some(existing_index);
                break;
            }
            slot_position = (slot_position + 1) & mask;
        }
        let hypothesis_index = matched_index?;
        resolved.push(available_rows[hypothesis_index]);
    }
    Some(resolved)
}

impl VerifiedArrivalEvidence {
    fn resolve_rows(
        &self,
        goal: &Proposition,
        hypotheses: &Hypotheses<impl std::borrow::Borrow<Proposition>>,
    ) -> Option<(
        Vec<terminal_check_tables::KnowledgeId>,
        Vec<terminal_check_tables::KnowledgeId>,
    )> {
        let conclusion = match &self.proof {
            ArrivalProof::Retained { fact, .. } => &fact.proposition,
            ArrivalProof::Verified(conclusion) => conclusion,
        };
        if conclusion != goal {
            return None;
        }
        let assumption_rows = resolve_hypothesis_rows(
            &self.used_assumptions,
            &hypotheses.assumptions,
            &hypotheses.assumption_rows,
        )?;
        let axiom_rows = resolve_hypothesis_rows(
            &self.used_axioms,
            &hypotheses.axioms,
            &hypotheses.axiom_rows,
        )?;
        Some((assumption_rows, axiom_rows))
    }

    pub(crate) fn into_evidence(
        self,
        assumptions: Vec<terminal_check_tables::KnowledgeId>,
        axioms: Vec<terminal_check_tables::KnowledgeId>,
    ) -> Option<Evidence> {
        let ArrivalProof::Retained {
            proof_evidence,
            fact,
        } = self.proof
        else {
            return None;
        };
        Some(Evidence {
            goal: fact.proposition.clone(),
            assumptions,
            axioms,
            proof_evidence,
            fact,
        })
    }
}

/// A small arrival often depends only on the edge guard and operation
/// equations. Large predicates on earlier joins may share a single value
/// with it, pulling whole disjunctions into the connected component.
/// Try the same goal on a subsequence of the available assumptions first.
/// Keep the full hypotheses untouched until there is a proof to check.
fn compact_arrival_assumptions<'a>(
    goal: &Proposition,
    hypotheses: &Hypotheses<&'a Proposition>,
) -> Option<(
    Vec<terminal_check_tables::KnowledgeId>,
    Vec<&'a Proposition>,
)> {
    // These thresholds control search order only. Count syntax nodes with
    // a bounded walk so measuring a large premise cannot dominate the probe.
    const SMALL_NODES: usize = 256;
    const MIN_LARGE_PREMISES: usize = 3;
    let small = |predicate: &Proposition| {
        let mut remaining = SMALL_NODES;
        predicate
            .visit_value_ids_bounded(&mut remaining, |_| {})
            .is_some()
    };
    if hypotheses.assumptions.len() < 12 || !small(goal) {
        return None;
    }
    let first = hypotheses
        .assumptions
        .iter()
        .position(|premise| !small(premise))?;
    let mut rows = hypotheses.assumption_rows[..first].to_vec();
    let mut assumptions = hypotheses.assumptions[..first].to_vec();
    for (position, &premise) in hypotheses.assumptions.iter().enumerate().skip(first + 1) {
        if small(premise) {
            assumptions.push(premise);
            rows.push(hypotheses.assumption_rows[position]);
        }
    }
    (assumptions.len() + MIN_LARGE_PREMISES <= hypotheses.assumptions.len())
        .then_some((rows, assumptions))
}

pub(crate) fn decide_indexed_with_arrivals(
    ctx: &mut DecisionContext<'_, '_>,
    target: ObligationTarget<'_>,
    arrival: ArrivalSlot<'_>,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
) -> Checked<ArrivalOutcome> {
    // Preserve full premise ordinals for callers retaining truth evidence.
    // Verdict-only rounds can reuse the same checked arrival as other goals.
    if target.goal == Proposition::Truth
        && !matches!(arrival.disposition, ArrivalDisposition::VerifyOnly { .. })
    {
        return decide_indexed(ctx, target, &[], counterexamples).map(ArrivalOutcome::Evidence);
    }
    let DecisionContext {
        context,
        graph,
        tables,
        knowledge,
        id,
        activity,
    } = ctx;
    let (context, graph, tables, id) = (*context, *graph, *tables, *id);
    let ObligationTarget {
        obligation,
        point,
        goal,
        unreached,
    } = target;
    let ArrivalSlot {
        verified_arrivals,
        slot,
        disposition,
        diagnose,
    } = arrival;
    let lookup =
        |goal: &Proposition, hypotheses: &Hypotheses<&Proposition>| -> Option<ArrivalOutcome> {
            let mut cell = verified_arrivals
                .get(slot)?
                .lock()
                .expect("verified arrival");
            let (assumptions, axioms) = cell.as_ref()?.resolve_rows(goal, hypotheses)?;
            if let ArrivalDisposition::VerifyOnly { cache } = disposition {
                if !cache {
                    cell.take();
                }
                return Some(ArrivalOutcome::Verified);
            }
            let ArrivalProof::Retained {
                proof_evidence,
                fact,
            } = &cell.as_ref()?.proof
            else {
                return None;
            };
            match disposition {
                ArrivalDisposition::VerifyOnly { .. } => unreachable!(),
                ArrivalDisposition::CacheOnly => Some(ArrivalOutcome::Cached {
                    slot,
                    assumptions,
                    axioms,
                }),
                ArrivalDisposition::ReturnOnce => {
                    let entry = cell.take()?;
                    Some(ArrivalOutcome::Evidence(
                        entry.into_evidence(assumptions, axioms)?,
                    ))
                }
                ArrivalDisposition::ReturnAndCache => Some(ArrivalOutcome::Evidence(Evidence {
                    goal: goal.clone(),
                    assumptions,
                    axioms,
                    proof_evidence: proof_evidence.clone(),
                    fact: fact.clone(),
                })),
            }
        };
    let finish = |evidence: Evidence,
                  used_assumptions: Vec<Proposition>,
                  used_axioms: Vec<Proposition>|
     -> ArrivalOutcome {
        match disposition {
            ArrivalDisposition::VerifyOnly { cache } => {
                if cache && let Some(entry) = verified_arrivals.get(slot) {
                    let mut cell = entry.lock().expect("verified arrival");
                    *cell = Some(VerifiedArrivalEvidence {
                        used_assumptions,
                        used_axioms,
                        proof: ArrivalProof::Verified(evidence.goal),
                    });
                }
                ArrivalOutcome::Verified
            }
            ArrivalDisposition::CacheOnly => {
                if let Some(entry) = verified_arrivals.get(slot) {
                    let mut cell = entry.lock().expect("verified arrival");
                    let Evidence {
                        assumptions,
                        axioms,
                        proof_evidence,
                        fact,
                        ..
                    } = evidence;
                    *cell = Some(VerifiedArrivalEvidence {
                        used_assumptions,
                        used_axioms,
                        proof: ArrivalProof::Retained {
                            proof_evidence,
                            fact,
                        },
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
                if let Some(entry) = verified_arrivals.get(slot) {
                    let mut cell = entry.lock().expect("verified arrival");
                    *cell = Some(VerifiedArrivalEvidence {
                        used_assumptions,
                        used_axioms,
                        proof: ArrivalProof::Retained {
                            proof_evidence: evidence.proof_evidence.clone(),
                            fact: evidence.fact.clone(),
                        },
                    });
                }
                ArrivalOutcome::Evidence(evidence)
            }
            ArrivalDisposition::ReturnOnce => ArrivalOutcome::Evidence(evidence),
        }
    };
    let verify_and_finish = |goal: Proposition,
                             selected: Hypotheses<&Proposition>,
                             proof: ProofEvidenceEnvelope|
     -> Checked<ArrivalOutcome> {
        let outcome = if let ArrivalDisposition::VerifyOnly { cache } = disposition {
            let (used_assumptions, used_axioms) =
                verify_compacted_only(context, id, obligation, &goal, selected, proof)?;
            if cache && let Some(entry) = verified_arrivals.get(slot) {
                let mut cell = entry.lock().expect("verified arrival");
                *cell = Some(VerifiedArrivalEvidence {
                    used_assumptions,
                    used_axioms,
                    proof: ArrivalProof::Verified(goal),
                });
            }
            ArrivalOutcome::Verified
        } else {
            let (evidence, used_assumptions, used_axioms) =
                verify_compacted(context, id, obligation, goal, selected, proof)?;
            finish(evidence, used_assumptions, used_axioms)
        };
        Ok(outcome)
    };
    let concerns = Construct::Obligation(obligation);
    let available = knowledge.narrowed_or_full(graph, tables, id, concerns, point, &goal)?;
    let hypotheses = match &available {
        NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
    };
    if let Some(outcome) = lookup(&goal, hypotheses) {
        return Ok(outcome);
    }
    if let Some((assumption_rows, assumptions)) = compact_arrival_assumptions(&goal, hypotheses) {
        let mut probe = activity.continuation();
        let result = search_proof_evidence(
            context,
            &tables.values,
            id,
            obligation,
            &goal,
            prove::PropositionSlice::Borrowed(&assumptions),
            &hypotheses.axioms_for(&goal),
            unreached,
            &mut probe,
            None,
            false,
        );
        activity.record_continuation_work(&mut probe);
        if let Ok(proof) = result {
            let (NarrowedKnowledge::Narrowed(original) | NarrowedKnowledge::All(original)) =
                available;
            let selected = Hypotheses {
                assumption_rows,
                assumptions,
                ..original
            };
            return verify_and_finish(goal, selected, proof);
        }
    }
    match available {
        NarrowedKnowledge::Narrowed(narrowed) => {
            let mut narrowed_activity = activity.continuation();
            let narrowed_result = search_proof_evidence(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                prove::PropositionSlice::Borrowed(&narrowed.assumptions),
                &narrowed.axioms_for(&goal),
                unreached,
                &mut narrowed_activity,
                None,
                false,
            );
            activity.record_continuation_work(&mut narrowed_activity);
            if let Ok(proof_evidence) = narrowed_result {
                return verify_and_finish(goal, narrowed, proof_evidence);
            }
            // Every row excluded by `narrowed_or_full` is variable-disjoint from
            // `goal` and `narrowed` when the machine has no incomplete rows.
            // Disjoint premises can prove `goal` only by contradicting each other
            // (`Falsehood` -> `ex_falso`), avoiding a redundant full search over
            // the same connected component on weakenable join arrivals.
            if let Some(disconnected) = knowledge.disconnected_from_last_narrow(graph, point)? {
                let mut disjoint_activity = activity.continuation();
                let disjoint_absurd = search_proof_evidence(
                    context,
                    &tables.values,
                    id,
                    obligation,
                    &Proposition::Falsehood,
                    prove::PropositionSlice::Borrowed(&disconnected.assumptions),
                    &disconnected.axioms,
                    unreached,
                    &mut disjoint_activity,
                    None,
                    false,
                );
                activity.record_continuation_work(&mut disjoint_activity);
                if let Ok(mut absurd) = disjoint_absurd {
                    let both = proof_admission::ProofNode {
                        conclusion: Proposition::Conjunction(vec![
                            Proposition::Falsehood,
                            goal.clone(),
                        ]),
                        rule: proof_admission::ProofRule::PredicateDenotation {
                            premise: std::sync::Arc::new(absurd.proof),
                        },
                    };
                    absurd.proof = proof_admission::ProofNode {
                        conclusion: goal.clone(),
                        rule: proof_admission::ProofRule::ConjunctionElimination {
                            conjunction: std::sync::Arc::new(both),
                            conjunct: 1,
                        },
                    };
                    let (evidence, used_assumptions, used_axioms) =
                        verify_compacted(context, id, obligation, goal, disconnected, absurd)?;
                    return Ok(finish(evidence, used_assumptions, used_axioms));
                }
                if !diagnose {
                    return Err(narrowed_result.expect_err("checked Ok above"));
                }
            }
            let full = knowledge.full_borrowed(graph, tables, id, concerns, point)?;
            if let Some(outcome) = lookup(&goal, &full) {
                return Ok(outcome);
            }
            let proof_evidence = search_proof_evidence(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                prove::PropositionSlice::Borrowed(&full.assumptions),
                &full.axioms_for(&goal),
                unreached,
                activity,
                counterexamples,
                diagnose,
            )?;
            verify_and_finish(goal, full, proof_evidence)
        }
        NarrowedKnowledge::All(hypotheses) => {
            let proof_evidence = search_proof_evidence(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                prove::PropositionSlice::Borrowed(&hypotheses.assumptions),
                &hypotheses.axioms_for(&goal),
                unreached,
                activity,
                counterexamples,
                diagnose,
            )?;
            verify_and_finish(goal, hypotheses, proof_evidence)
        }
    }
}

pub(crate) fn decide_indexed(
    ctx: &mut DecisionContext<'_, '_>,
    target: ObligationTarget<'_>,
    call_witnesses: &[prove::CallResultWitness],
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
) -> Checked<Evidence> {
    let DecisionContext {
        context,
        graph,
        tables,
        knowledge,
        id,
        activity,
    } = ctx;
    let (context, graph, tables, id) = (*context, *graph, *tables, *id);
    let ObligationTarget {
        obligation,
        point,
        goal,
        unreached,
    } = target;
    let concerns = Construct::Obligation(obligation);
    match knowledge.borrowed_cone(graph, tables, id, concerns, point, &goal)? {
        NarrowedKnowledge::Narrowed(narrowed) => {
            let mut narrowed_activity = activity.continuation();
            let narrowed_result = search_proof_evidence(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                prove::PropositionSlice::Borrowed(&narrowed.assumptions),
                &narrowed.axioms_for(&goal),
                unreached,
                &mut narrowed_activity,
                None,
                false,
            );
            activity.record_continuation_work(&mut narrowed_activity);
            if let Ok(proof_evidence) = narrowed_result {
                return verify_indexed(context, id, obligation, goal, narrowed, proof_evidence);
            }
            let full = knowledge.full_borrowed(graph, tables, id, concerns, point)?;
            let proof_evidence = search_proof_evidence_with_witnesses(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                prove::PropositionSlice::Borrowed(&full.assumptions),
                &full.axioms_for(&goal),
                unreached,
                call_witnesses,
                activity,
                counterexamples,
                true,
            )?;
            verify_indexed(context, id, obligation, goal, full, proof_evidence)
        }
        NarrowedKnowledge::All(hypotheses) => {
            let proof_evidence = search_proof_evidence_with_witnesses(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                prove::PropositionSlice::Borrowed(&hypotheses.assumptions),
                &hypotheses.axioms_for(&goal),
                unreached,
                call_witnesses,
                activity,
                counterexamples,
                true,
            )?;
            verify_indexed(context, id, obligation, goal, hypotheses, proof_evidence)
        }
    }
}

/// Proves every case-tag flag required by a payload access (`places::CaseGoal`)
/// via the kernel without keeping a proof evidence record. `Err` signals a table defect.
pub(crate) fn decide_case_goal(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex,
    id: MachineId,
    goal: &places::CaseGoal,
    activity: &mut ProofSearchActivity,
) -> Checked<bool> {
    for name in &goal.names {
        let statement = Proposition::Equal(
            ScalarTerm::value(*name, ScalarType::Boolean),
            ScalarTerm::Boolean(true),
        );
        let mut decision = DecisionContext {
            context,
            graph,
            tables,
            knowledge,
            id,
            activity,
        };
        let proved = decide_storage_predicate(&mut decision, goal.at, goal.point, &statement)?;
        if !proved {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Proves a storage relation with the kernel from facts available at `point`.
pub(super) fn decide_storage_predicate(
    ctx: &mut DecisionContext<'_, '_>,
    at: Construct,
    point: ProgramPoint,
    statement: &Proposition,
) -> Checked<bool> {
    let DecisionContext {
        context,
        graph,
        tables,
        knowledge,
        id,
        activity,
    } = ctx;
    let (context, graph, tables, id) = (*context, *graph, *tables, *id);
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
            proof_admission::accept_proof_evidence(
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
        match knowledge.narrowed_cone(graph, tables, id, at, point, statement)? {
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

const EMPTY_ORACLE_BUCKET: u32 = u32::MAX;

struct FlatOracleTable<Key, Value> {
    entries: Vec<(Key, Value)>, // Dense key-value store indexed by buckets.
    buckets: Vec<u32>, // Power-of-two open-addressed index table (EMPTY_ORACLE_BUCKET when vacant); resized at >70% load.
}

impl<Key, Value> Default for FlatOracleTable<Key, Value> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }
}

impl<Key: Eq + std::hash::Hash, Value: Copy> FlatOracleTable<Key, Value> {
    fn hash_key(key: &Key) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(key) as usize
    }

    fn get(&self, key: &Key) -> Option<Value> {
        if self.buckets.is_empty() {
            return None;
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_key(key) & bucket_mask;
        for _ in 0..self.buckets.len() {
            let entry_slot = self.buckets[bucket_index];
            if entry_slot == EMPTY_ORACLE_BUCKET {
                return None;
            }
            let (entry_key, entry_value) = &self.entries[entry_slot as usize];
            if entry_key == key {
                return Some(*entry_value);
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
        None
    }

    fn insert(&mut self, key: Key, value: Value) {
        let next_entry_count = self.entries.len() + 1;
        if self.buckets.is_empty() || next_entry_count * 10 > self.buckets.len() * 7 {
            let next_capacity = if self.buckets.is_empty() {
                16
            } else {
                self.buckets.len() * 2
            };
            let mut next_buckets = vec![EMPTY_ORACLE_BUCKET; next_capacity];
            let bucket_mask = next_capacity - 1;
            for (entry_index, (entry_key, _)) in self.entries.iter().enumerate() {
                let mut bucket_index = Self::hash_key(entry_key) & bucket_mask;
                while next_buckets[bucket_index] != EMPTY_ORACLE_BUCKET {
                    bucket_index = (bucket_index + 1) & bucket_mask;
                }
                next_buckets[bucket_index] =
                    u32::try_from(entry_index).expect("FlatOracleTable index overflow");
            }
            self.buckets = next_buckets;
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_key(&key) & bucket_mask;
        loop {
            let entry_slot = self.buckets[bucket_index];
            if entry_slot == EMPTY_ORACLE_BUCKET {
                let next_entry_slot =
                    u32::try_from(self.entries.len()).expect("FlatOracleTable entry overflow");
                self.entries.push((key, value));
                self.buckets[bucket_index] = next_entry_slot;
                return;
            }
            let (entry_key, entry_value) = &mut self.entries[entry_slot as usize];
            if *entry_key == key {
                *entry_value = value;
                return;
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
    }
}

/// Loan checking queries both pairwise index relations and fixed-array store
/// indices against the same checked facts, memoized per program point.
pub(super) struct StorageIndexOracle<'a, 'b> {
    context: &'a PropositionContext,
    graph: &'a Graph,
    tables: &'a MachineTables,
    knowledge: &'b mut KnowledgeIndex,
    machine: MachineId,
    concerns: Construct,
    activity: &'b mut ProofSearchActivity,
    relations: FlatOracleTable<
        (
            ProgramPoint,
            places::IndexRelation,
            IndexSelector,
            IndexSelector,
        ),
        bool,
    >,
    fixed_indices: FlatOracleTable<(ProgramPoint, ValueId), Option<u64>>,
}

impl<'a, 'b> StorageIndexOracle<'a, 'b> {
    pub(super) fn new(ctx: DecisionContext<'a, 'b>, concerns: Construct) -> Self {
        Self {
            context: ctx.context,
            graph: ctx.graph,
            tables: ctx.tables,
            knowledge: ctx.knowledge,
            machine: ctx.id,
            concerns,
            activity: ctx.activity,
            relations: FlatOracleTable::default(),
            fixed_indices: FlatOracleTable::default(),
        }
    }
}

impl places::IndexOracle for StorageIndexOracle<'_, '_> {
    fn prove_relation(
        &mut self,
        point: ProgramPoint,
        relation: places::IndexRelation,
        left: IndexSelector,
        right: IndexSelector,
    ) -> Checked<bool> {
        let key = (point, relation, left, right);
        if let Some(recorded) = self.relations.get(&key) {
            return Ok(recorded);
        }
        let result = match index_relation(self.tables, self.graph, relation, left, right)? {
            Some(statement) => {
                let mut ctx = DecisionContext {
                    context: self.context,
                    graph: self.graph,
                    tables: self.tables,
                    knowledge: self.knowledge,
                    id: self.machine,
                    activity: self.activity,
                };
                decide_storage_predicate(&mut ctx, self.concerns, point, &statement)?
            }
            None => false,
        };
        self.relations.insert(key, result);
        Ok(result)
    }

    fn prove_fixed_index(
        &mut self,
        point: ProgramPoint,
        index: ValueId,
        extent: u64,
    ) -> Checked<Option<u64>> {
        if extent == 0 {
            return Ok(None);
        }
        let key = (point, index);
        if let Some(recorded) = self.fixed_indices.get(&key) {
            return Ok(recorded.filter(|&k| k < extent));
        }
        let resolved = (|| -> Checked<Option<u64>> {
            let Some(row) = self.tables.values.get(index) else {
                return Ok(None);
            };
            if row.rigid.is_some() || row.scalar_type.as_integer().is_none() {
                return Ok(None);
            }
            let hypotheses =
                self.knowledge
                    .full(self.graph, self.tables, self.machine, self.concerns, point)?;
            let mut prover = prove::Prover::new(
                self.context,
                &hypotheses.assumptions,
                &hypotheses.axioms,
                &self.tables.values,
                self.activity,
            );
            let Some(candidate) = prover.proved_constant_u64(index, u64::MAX) else {
                return Ok(None);
            };
            let Some(statement) = index_relation(
                self.tables,
                self.graph,
                places::IndexRelation::Equal,
                IndexSelector::Runtime(index),
                IndexSelector::Fixed(candidate),
            )?
            else {
                return Ok(None);
            };
            let accepted = prover.prove(&statement).is_ok_and(|proof| {
                proof_admission::accept_proof_evidence(
                    self.context,
                    &statement,
                    &hypotheses.assumptions,
                    &hypotheses.axioms,
                    &proof,
                )
                .is_ok()
            });
            Ok(accepted.then_some(candidate))
        })()?;
        self.fixed_indices.insert(key, resolved);
        Ok(resolved.filter(|&k| k < extent))
    }
}

/// Loan conflicts and invariant preservation compare addresses using the
/// same checked facts available at the operation.
pub(super) fn index_proof(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex,
    machine: MachineId,
    concerns: Construct,
    activity: &mut ProofSearchActivity,
) -> impl FnMut(ProgramPoint, places::IndexRelation, IndexSelector, IndexSelector) -> Checked<bool>
{
    move |point, relation, left, right| {
        let Some(statement) = index_relation(tables, graph, relation, left, right)? else {
            return Ok(false);
        };
        let mut ctx = DecisionContext {
            context,
            graph,
            tables,
            knowledge,
            id: machine,
            activity,
        };
        decide_storage_predicate(&mut ctx, concerns, point, &statement)
    }
}

/// Use a representable index literal in the other operand's carrier. An
/// earlier capture can name a runtime value only if it cannot be redefined
/// by a loop between capture and comparison.
fn index_relation(
    tables: &MachineTables,
    graph: &Graph,
    relation: places::IndexRelation,
    left: IndexSelector,
    right: IndexSelector,
) -> Checked<Option<Proposition>> {
    use places::IndexRelation;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    use terminal_check_tables::values::ValueOrigin;
    if relation != IndexRelation::Equal {
        for selector in [left, right] {
            let IndexSelector::Runtime(id) = selector else {
                continue;
            };
            let Some(row) = tables.values.get(id) else {
                return Ok(None);
            };
            let block = match row.origin {
                ValueOrigin::MachineParameter { .. } => continue,
                ValueOrigin::BlockParameter { block, .. } => block,
                ValueOrigin::Operation(op) => graph.locate(ProgramPoint::AfterOperation(op))?.0,
                ValueOrigin::MachineResult
                | ValueOrigin::StorageContent { .. }
                | ValueOrigin::StorageCase { .. } => return Ok(None),
            };
            if graph.in_cycle(block)? {
                return Ok(None);
            }
        }
    }
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is a supported carrier");
    let fixed_term = |ty: IntegerType, index: u64| {
        let value = match ty.sign() {
            IntegerSign::Unsigned => IntegerValue::Unsigned(u128::from(index)),
            IntegerSign::Signed => IntegerValue::Signed(i128::from(index)),
        };
        ScalarTerm::integer(ty, value).ok()
    };
    let fixed_with = |ty, index| {
        fixed_term(ty, index).or_else(|| {
            (relation != IndexRelation::Equal)
                .then(|| fixed_term(u64_ty, index))
                .flatten()
        })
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
    let terms = || {
        Some(match (left, right) {
            (IndexSelector::Fixed(a), IndexSelector::Fixed(b)) => {
                (fixed_term(u64_ty, a)?, fixed_term(u64_ty, b)?)
            }
            (IndexSelector::Runtime(v), IndexSelector::Fixed(k)) => {
                let (ty, a) = runtime_term(v)?;
                (a, fixed_with(ty, k)?)
            }
            (IndexSelector::Fixed(k), IndexSelector::Runtime(v)) => {
                let (ty, b) = runtime_term(v)?;
                (fixed_with(ty, k)?, b)
            }
            (IndexSelector::Runtime(l), IndexSelector::Runtime(r)) => {
                let (lty, a) = runtime_term(l)?;
                let (rty, b) = runtime_term(r)?;
                if relation == IndexRelation::Equal && lty != rty {
                    return None;
                }
                (a, b)
            }
        })
    };
    let Some((a, b)) = terms() else {
        return Ok(None);
    };
    Ok(Some(match relation {
        IndexRelation::Equal => Proposition::Equal(a, b),
        IndexRelation::Distinct => Proposition::Disjunction(vec![
            Proposition::LessThan(a.clone(), b.clone()),
            Proposition::LessThan(b, a),
        ]),
        IndexRelation::LessThan => Proposition::LessThan(a, b),
        IndexRelation::LessOrEqual => Proposition::LessOrEqual(a, b),
    }))
}

#[cfg(test)]
mod arrival_resolution_tests {
    use super::resolve_hypothesis_rows;
    use arena::NumericId;
    use semantic_vocabulary::{Proposition, PropositionId};
    use terminal_check_tables::KnowledgeId;

    fn atom(raw: u64) -> Proposition {
        Proposition::Atom(PropositionId::new(raw).expect("nonzero proposition id"))
    }

    fn knowledge(raw: u64) -> KnowledgeId {
        KnowledgeId::new(raw).expect("nonzero knowledge id")
    }

    #[test]
    fn compact_search_keeps_original_rows_and_skips_large_goals() {
        let large = Proposition::Disjunction((1..400).map(atom).collect());
        let first = atom(401);
        let second = atom(402);
        let mut assumptions = vec![&large; 12];
        assumptions[3] = &first;
        assumptions[10] = &second;
        let hypotheses = super::Hypotheses {
            assumptions,
            assumption_rows: (1..=12).map(knowledge).collect(),
            axioms: vec![],
            axiom_rows: vec![],
        };
        assert_eq!(
            super::compact_arrival_assumptions(&second, &hypotheses),
            Some((vec![knowledge(4), knowledge(11)], vec![&first, &second]))
        );
        assert!(super::compact_arrival_assumptions(&large, &hypotheses).is_none());
    }

    #[test]
    fn verified_arrival_needs_exact_goal_and_both_premise_sets_and_cannot_supply_evidence() {
        let arrival = super::VerifiedArrivalEvidence {
            used_assumptions: vec![atom(1)],
            used_axioms: vec![atom(2)],
            proof: super::ArrivalProof::Verified(atom(3)),
        };
        let mut hypotheses = super::Hypotheses {
            assumptions: vec![atom(4), atom(1)],
            assumption_rows: vec![knowledge(8), knowledge(9)],
            axioms: vec![atom(2)],
            axiom_rows: vec![knowledge(10)],
        };
        let (assumptions, axioms) = arrival
            .resolve_rows(&atom(3), &hypotheses)
            .expect("exact judgment survives a premise reorder");
        assert_eq!(assumptions, vec![knowledge(9)]);
        assert_eq!(axioms, vec![knowledge(10)]);
        assert!(arrival.resolve_rows(&atom(4), &hypotheses).is_none());
        hypotheses.assumptions[1] = atom(2);
        assert!(arrival.resolve_rows(&atom(3), &hypotheses).is_none());
        hypotheses.assumptions[1] = atom(1);
        hypotheses.axioms[0] = atom(1);
        assert!(arrival.resolve_rows(&atom(3), &hypotheses).is_none());
        assert!(arrival.into_evidence(assumptions, axioms).is_none());
    }

    #[test]
    fn resolve_hypothesis_rows_preserves_first_match_for_inline_and_indexed_paths() {
        let small_available = vec![atom(1), atom(2), atom(1)];
        let small_rows = vec![knowledge(10), knowledge(20), knowledge(30)];
        assert_eq!(
            resolve_hypothesis_rows(&[atom(2), atom(1)], &small_available, &small_rows),
            Some(vec![knowledge(20), knowledge(10)])
        );
        assert_eq!(
            resolve_hypothesis_rows(&[atom(99)], &small_available, &small_rows),
            None
        );

        let mut large_available: Vec<Proposition> = (1..=32).map(atom).collect();
        large_available.push(atom(5));
        let large_rows: Vec<KnowledgeId> = (101..=133).map(knowledge).collect();
        let needed = vec![atom(30), atom(5), atom(1), atom(17)];
        assert_eq!(
            resolve_hypothesis_rows(&needed, &large_available, &large_rows),
            Some(vec![
                knowledge(130),
                knowledge(105),
                knowledge(101),
                knowledge(117),
            ])
        );
        assert_eq!(
            resolve_hypothesis_rows(
                &[atom(1), atom(2), atom(3), atom(999)],
                &large_available,
                &large_rows,
            ),
            None
        );
    }
}
