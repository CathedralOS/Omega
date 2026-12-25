// Forms concrete proof goals for each obligation kind, dispatches identity and storage/case checks, and caches verified join arrivals.

use super::knowledge_index::{
    KnowledgeIndex, NarrowedKnowledge, SharedKnowledgeIndex, formed_observation_axioms,
    search_proof_evidence, search_proof_evidence_compact_fast_path,
    search_proof_evidence_full_budget, search_proof_evidence_with_witnesses,
};
use super::substitution::{CollectionContractBindings, at_call_actuals, substitute_goal};
use super::verification::{
    Hypotheses, verify_compacted, verify_compacted_only, verify_indexed,
    verify_indexed_capturing_hint, verify_proof_evidence,
};
use super::{
    Discharged, Evidence, MachineProofHints, PassOneProofHint, PassOneProofPayload, refusal,
};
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

/// How an obligation's proof evidence is retained and cached across Pass 1 -> Pass 2.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SealHintMode {
    /// Proof evidence is discarded after verification (`Discharged::Verified`).
    None,
    /// `OperationSafety` obligation sealed under `ReleaseProofEvidence { seal_operations: true, fact_accounting: Disabled }`.
    /// Eligible for Pass 1 `ObligationEvidenceSeal` reuse when context, goal, and premises match identically.
    OperationSafety,
    /// Terminal `CollectionRequirement` obligation sealed under `ReleaseProofEvidence { seal_operations: true, fact_accounting: Disabled }`.
    /// Eligible for Pass 1 `ObligationEvidenceSeal` reuse when context, goal, and premises match identically and either `seal.goal == goal` or no non-scalar/CFG operation in the machine changed.
    CollectionRequirement,
    /// Must retain full `Evidence` (`RetainAll` or `AccountPublicationBoundary`).
    Retained,
}

struct VerifiedGoalEntry {
    goal_hash: u64,
    goal: Proposition,
    used_assumptions: Vec<Proposition>,
    used_assumption_hashes: Vec<u64>,
    used_axioms: Vec<Proposition>,
    used_axiom_hashes: Vec<u64>,
}

const VERIFIED_GOAL_SHARDS: usize = 16;
const VERIFIED_GOAL_SHARD_CAP: usize = 128;

/// Per-machine cache of kernel-verified `(goal, used_assumptions, used_axioms)`
/// judgments sharing the machine's single immutable `PropositionContext`.
/// Used only for `SealHintMode::None` / `ArrivalDisposition::VerifyOnly` calls
/// where every cited assumption and axiom is resolved in full against the
/// query point's live dominating rows.
pub(crate) struct VerifiedGoalTable {
    shards: [std::sync::Mutex<Vec<VerifiedGoalEntry>>; VERIFIED_GOAL_SHARDS],
}

impl Default for VerifiedGoalTable {
    fn default() -> Self {
        Self {
            shards: std::array::from_fn(|_| std::sync::Mutex::new(Vec::new())),
        }
    }
}

impl VerifiedGoalTable {
    #[inline]
    fn hash_prop(proposition: &Proposition) -> u64 {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(proposition) | 1
    }

    pub(crate) fn lookup(
        &self,
        knowledge: &SharedKnowledgeIndex,
        goal: &Proposition,
        hypotheses: &Hypotheses<&Proposition>,
        need_premises: bool,
    ) -> Option<Option<(Vec<Proposition>, Vec<Proposition>)>> {
        self.lookup_with_optional_index(Some(knowledge), goal, hypotheses, need_premises)
    }

    fn lookup_with_optional_index(
        &self,
        knowledge: Option<&SharedKnowledgeIndex>,
        goal: &Proposition,
        hypotheses: &Hypotheses<&Proposition>,
        need_premises: bool,
    ) -> Option<Option<(Vec<Proposition>, Vec<Proposition>)>> {
        let goal_hash = Self::hash_prop(goal);
        let shard = &self.shards[(goal_hash as usize) & (VERIFIED_GOAL_SHARDS - 1)];
        let Ok(entries) = shard.lock() else {
            return None;
        };
        for entry in entries.iter() {
            if entry.goal_hash != goal_hash || &entry.goal != goal {
                continue;
            }
            if resolve_hypothesis_rows_hashed(
                knowledge,
                &entry.used_assumptions,
                &entry.used_assumption_hashes,
                &hypotheses.assumptions,
                &hypotheses.assumption_rows,
            )
            .is_some()
                && resolve_hypothesis_rows_hashed(
                    knowledge,
                    &entry.used_axioms,
                    &entry.used_axiom_hashes,
                    &hypotheses.axioms,
                    &hypotheses.axiom_rows,
                )
                .is_some()
            {
                return Some(
                    need_premises
                        .then(|| (entry.used_assumptions.clone(), entry.used_axioms.clone())),
                );
            }
        }
        None
    }

    pub(crate) fn insert(
        &self,
        goal: Proposition,
        used_assumptions: Vec<Proposition>,
        used_axioms: Vec<Proposition>,
    ) {
        let goal_hash = Self::hash_prop(&goal);
        let shard = &self.shards[(goal_hash as usize) & (VERIFIED_GOAL_SHARDS - 1)];
        let Ok(mut entries) = shard.lock() else {
            return;
        };
        if entries.len() >= VERIFIED_GOAL_SHARD_CAP {
            return;
        }
        if entries.iter().any(|existing| {
            existing.goal_hash == goal_hash
                && existing.goal == goal
                && existing.used_assumptions == used_assumptions
                && existing.used_axioms == used_axioms
        }) {
            return;
        }
        let used_assumption_hashes = used_assumptions.iter().map(Self::hash_prop).collect();
        let used_axiom_hashes = used_axioms.iter().map(Self::hash_prop).collect();
        entries.push(VerifiedGoalEntry {
            goal_hash,
            goal,
            used_assumptions,
            used_assumption_hashes,
            used_axioms,
            used_axiom_hashes,
        });
    }
}

/// Shared machine facts, CFG, knowledge index, and proof-search activity for goal discharge.
pub(crate) struct DecisionContext<'a, 'b> {
    pub(crate) context: &'a PropositionContext,
    pub(crate) graph: &'a Graph,
    pub(crate) tables: &'a MachineTables,
    pub(crate) knowledge: &'b mut KnowledgeIndex,
    pub(crate) id: MachineId,
    pub(crate) activity: &'b mut ProofSearchActivity,
    pub(crate) proof_hints: Option<MachineProofHints<'a>>,
    pub(crate) verified_goals: Option<&'a VerifiedGoalTable>,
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
    build_context: &mut GoalBuildContext<'_, '_>,
    obligation: ObligationId,
    kind: &ObligationKind,
) -> Checked<Proposition> {
    let goal = stated_goal(build_context, obligation, kind)?;
    concrete(
        build_context.tables,
        build_context.id,
        Construct::Obligation(obligation),
        &goal,
    )?;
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
    build_context: &mut GoalBuildContext<'_, '_>,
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
    } = build_context;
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
                super::substitution::CallClauseMode::Goal,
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
    used_assumption_hashes: Vec<u64>,
    used_axioms: Vec<Proposition>, // Compacted axiom propositions required for cache hit.
    used_axiom_hashes: Vec<u64>,
    proof: ArrivalProof,
}

impl VerifiedArrivalEvidence {
    fn new(
        used_assumptions: Vec<Proposition>,
        used_axioms: Vec<Proposition>,
        proof: ArrivalProof,
    ) -> Self {
        use std::hash::BuildHasher;
        let hasher = arena::BuildIndexHasher;
        let used_assumption_hashes = used_assumptions
            .iter()
            .map(|prop| hasher.hash_one(prop) | 1)
            .collect();
        let used_axiom_hashes = used_axioms
            .iter()
            .map(|prop| hasher.hash_one(prop) | 1)
            .collect();
        Self {
            used_assumptions,
            used_assumption_hashes,
            used_axioms,
            used_axiom_hashes,
            proof,
        }
    }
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
const EMPTY_HYPOTHESIS_SLOT: u32 = u32::MAX;
const MAX_HYPOTHESIS_SCRATCH_CAPACITY: usize = 4096;
const AXIOM_INDEX_BIT: u32 = 1 << 31;

#[derive(Clone, Copy)]
struct HypothesisHashSlot {
    hash: u64,
    tagged_index: u32,
}

const EMPTY_HYPOTHESIS_HASH_SLOT: HypothesisHashSlot = HypothesisHashSlot {
    hash: 0,
    tagged_index: EMPTY_HYPOTHESIS_SLOT,
};
const _: () = assert!(std::mem::size_of::<HypothesisHashSlot>() == 16);

#[derive(Default)]
struct HypothesisProbeScratch {
    slots: Vec<HypothesisHashSlot>,
    dirty: Vec<u32>,
}

impl HypothesisProbeScratch {
    fn prepare(&mut self, expected_entries: usize) -> usize {
        let capacity = expected_entries
            .saturating_mul(2)
            .max(ARRIVAL_HYPOTHESIS_INLINE_THRESHOLD * 2)
            .next_power_of_two();
        if self.slots.len() < capacity {
            self.slots.clear();
            self.slots.resize(capacity, EMPTY_HYPOTHESIS_HASH_SLOT);
            self.dirty.clear();
        } else {
            for slot in self.dirty.drain(..) {
                self.slots[slot as usize] = EMPTY_HYPOTHESIS_HASH_SLOT;
            }
        }
        self.slots.len() - 1
    }

    fn insert_if_absent<
        Assumptions: std::borrow::Borrow<Proposition>,
        Axioms: std::borrow::Borrow<Proposition>,
    >(
        &mut self,
        mask: usize,
        hash: u64,
        tagged_index: u32,
        proposition: &Proposition,
        assumptions: &[Assumptions],
        axioms: &[Axioms],
    ) {
        let mut slot_position = (hash as usize) & mask;
        loop {
            let existing = self.slots[slot_position];
            if existing.tagged_index == EMPTY_HYPOTHESIS_SLOT {
                self.slots[slot_position] = HypothesisHashSlot { hash, tagged_index };
                self.dirty
                    .push(u32::try_from(slot_position).expect("hypothesis slot overflow"));
                return;
            }
            if existing.hash == hash {
                let existing_prop = if (existing.tagged_index & AXIOM_INDEX_BIT) == 0 {
                    assumptions[existing.tagged_index as usize].borrow()
                } else {
                    axioms[(existing.tagged_index & !AXIOM_INDEX_BIT) as usize].borrow()
                };
                if existing_prop == proposition {
                    return;
                }
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn lookup<
        Assumptions: std::borrow::Borrow<Proposition>,
        Axioms: std::borrow::Borrow<Proposition>,
    >(
        &self,
        mask: usize,
        hash: u64,
        proposition: &Proposition,
        assumptions: &[Assumptions],
        axioms: &[Axioms],
    ) -> Option<u32> {
        let mut slot_position = (hash as usize) & mask;
        loop {
            let existing = self.slots[slot_position];
            if existing.tagged_index == EMPTY_HYPOTHESIS_SLOT {
                return None;
            }
            if existing.hash == hash {
                let existing_prop = if (existing.tagged_index & AXIOM_INDEX_BIT) == 0 {
                    assumptions[existing.tagged_index as usize].borrow()
                } else {
                    axioms[(existing.tagged_index & !AXIOM_INDEX_BIT) as usize].borrow()
                };
                if existing_prop == proposition {
                    return Some(existing.tagged_index);
                }
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn release(mut self) {
        if self.slots.len() > MAX_HYPOTHESIS_SCRATCH_CAPACITY {
            self.slots = Vec::new();
            self.dirty = Vec::new();
        } else {
            for slot in self.dirty.drain(..) {
                self.slots[slot as usize] = EMPTY_HYPOTHESIS_HASH_SLOT;
            }
        }
        HYPOTHESIS_PROBE_SCRATCH.with(|cell| {
            if let Ok(mut slot) = cell.try_borrow_mut() {
                *slot = self;
            }
        });
    }

    fn acquire() -> Self {
        HYPOTHESIS_PROBE_SCRATCH.with(|cell| {
            cell.try_borrow_mut()
                .map(|mut slot| std::mem::take(&mut *slot))
                .unwrap_or_default()
        })
    }
}

thread_local! {
    static HYPOTHESIS_PROBE_SCRATCH: std::cell::RefCell<HypothesisProbeScratch> =
        std::cell::RefCell::new(HypothesisProbeScratch::default());
}

fn proposition_present_in_bucket<Available: std::borrow::Borrow<Proposition>>(
    knowledge: Option<&SharedKnowledgeIndex>,
    needed: &Proposition,
    needed_hash: u64,
    available_propositions: &[Available],
    available_rows: &[terminal_check_tables::KnowledgeId],
) -> bool {
    use std::hash::BuildHasher;
    for (&row_id, available) in available_rows.iter().zip(available_propositions.iter()) {
        let available_prop = available.borrow();
        let hash = match knowledge {
            Some(index) => index.row_prop_hash(row_id, available_prop),
            None => arena::BuildIndexHasher.hash_one(available_prop) | 1,
        };
        if hash == needed_hash && available_prop == needed {
            return true;
        }
    }
    false
}

/// Checks that every needed proposition is admitted at the query point across
/// either `assumptions` or `axioms`. Used only for verified-only / seal-reuse
/// Pass 2 hits (never for retained `ProofEvidence` whose `ProofNode` embeds
/// bucket-specific `Assumption(i)` vs `Axiom(j)` indices), so scalar-folded
/// facts promoted from branch assumptions to operation-semantics axioms still
/// reuse their Pass 1 verification or kernel seal.
/// Checks whether `Equal(Value { id: a, scalar_type }, Boolean(b))` is directly
/// entailed by a 1-hop value equality `a == c` (either orientation) plus
/// `Equal(Value { id: c, scalar_type }, Boolean(b))` in `hypotheses.assumptions`.
fn boolean_condition_entailed_by_alias(
    target: &Proposition,
    hypotheses: &Hypotheses<&Proposition>,
) -> bool {
    let Proposition::Equal(
        semantic_vocabulary::ScalarTerm::Value {
            id: target_id,
            scalar_type: target_type,
        },
        semantic_vocabulary::ScalarTerm::Boolean(holds),
    ) = target
    else {
        return false;
    };
    let has_matching_boolean = hypotheses.assumptions.iter().any(|&assumption| {
        matches!(
            assumption,
            Proposition::Equal(
                semantic_vocabulary::ScalarTerm::Value { scalar_type, .. },
                semantic_vocabulary::ScalarTerm::Boolean(value),
            ) if scalar_type == target_type && value == holds
        )
    });
    if !has_matching_boolean {
        return false;
    }
    for &assumption in &hypotheses.assumptions {
        let Proposition::Equal(
            semantic_vocabulary::ScalarTerm::Value {
                id: left_id,
                scalar_type: left_type,
            },
            semantic_vocabulary::ScalarTerm::Value {
                id: right_id,
                scalar_type: right_type,
            },
        ) = assumption
        else {
            continue;
        };
        if left_type != target_type || right_type != target_type {
            continue;
        }
        let alias = if left_id == target_id {
            *right_id
        } else if right_id == target_id {
            *left_id
        } else {
            continue;
        };
        let expected = Proposition::Equal(
            semantic_vocabulary::ScalarTerm::Value {
                id: alias,
                scalar_type: *target_type,
            },
            semantic_vocabulary::ScalarTerm::Boolean(*holds),
        );
        if hypotheses.assumptions.contains(&&expected) {
            return true;
        }
    }
    false
}

fn admit_hint_propositions_pair(
    knowledge: Option<&SharedKnowledgeIndex>,
    needed_assumptions: &[Proposition],
    needed_assumption_hashes: &[u64],
    needed_axioms: &[Proposition],
    needed_axiom_hashes: &[u64],
    hypotheses: &Hypotheses<&Proposition>,
    goal_for_observation_axioms: &Proposition,
    allow_boolean_alias: bool,
    collect_retained: bool,
) -> Option<(Vec<Proposition>, Vec<Proposition>)> {
    let total_needed = needed_assumptions.len() + needed_axioms.len();
    if total_needed == 0 {
        return Some((Vec::new(), Vec::new()));
    }
    let total_available = hypotheses.assumptions.len() + hypotheses.axioms.len();
    let use_probe = total_needed >= 3
        && total_available > ARRIVAL_HYPOTHESIS_INLINE_THRESHOLD
        && hypotheses.assumptions.len() < (AXIOM_INDEX_BIT as usize)
        && hypotheses.axioms.len() < (AXIOM_INDEX_BIT as usize);
    let mut in_assumptions = if collect_retained {
        Vec::with_capacity(needed_assumptions.len())
    } else {
        Vec::new()
    };
    let mut in_axioms = if collect_retained {
        Vec::with_capacity(needed_axioms.len())
    } else {
        Vec::new()
    };
    let mut observation_axioms: Option<std::borrow::Cow<'_, [Proposition]>> = None;
    if !use_probe {
        for (needed, &needed_hash) in needed_assumptions.iter().zip(needed_assumption_hashes) {
            if proposition_present_in_bucket(
                knowledge,
                needed,
                needed_hash,
                &hypotheses.assumptions,
                &hypotheses.assumption_rows,
            ) {
                if collect_retained {
                    in_assumptions.push(needed.clone());
                }
            } else if proposition_present_in_bucket(
                knowledge,
                needed,
                needed_hash,
                &hypotheses.axioms,
                &hypotheses.axiom_rows,
            ) {
                if collect_retained {
                    in_axioms.push(needed.clone());
                }
            } else if allow_boolean_alias && boolean_condition_entailed_by_alias(needed, hypotheses)
            {
                debug_assert!(!collect_retained);
            } else {
                return None;
            }
        }
        for (needed, &needed_hash) in needed_axioms.iter().zip(needed_axiom_hashes) {
            if proposition_present_in_bucket(
                knowledge,
                needed,
                needed_hash,
                &hypotheses.assumptions,
                &hypotheses.assumption_rows,
            ) {
                if collect_retained {
                    in_assumptions.push(needed.clone());
                }
            } else if proposition_present_in_bucket(
                knowledge,
                needed,
                needed_hash,
                &hypotheses.axioms,
                &hypotheses.axiom_rows,
            ) || observation_axioms
                .get_or_insert_with(|| {
                    formed_observation_axioms(goal_for_observation_axioms, &[][..])
                })
                .contains(needed)
            {
                if collect_retained {
                    in_axioms.push(needed.clone());
                }
            } else {
                return None;
            }
        }
        return Some((in_assumptions, in_axioms));
    }
    use std::hash::BuildHasher;
    let hash_avail = |row_id: terminal_check_tables::KnowledgeId, prop: &Proposition| -> u64 {
        match knowledge {
            Some(index) => index.row_prop_hash(row_id, prop),
            None => arena::BuildIndexHasher.hash_one(prop) | 1,
        }
    };
    let mut scratch = HypothesisProbeScratch::acquire();
    let mask = scratch.prepare(total_available);
    for (assumption_index, (&row_id, &prop)) in hypotheses
        .assumption_rows
        .iter()
        .zip(hypotheses.assumptions.iter())
        .enumerate()
    {
        let hash = hash_avail(row_id, prop);
        scratch.insert_if_absent(
            mask,
            hash,
            assumption_index as u32,
            prop,
            &hypotheses.assumptions,
            &hypotheses.axioms,
        );
    }
    for (axiom_index, (&row_id, prop)) in hypotheses
        .axiom_rows
        .iter()
        .zip(hypotheses.axioms.iter())
        .enumerate()
    {
        let hash = hash_avail(row_id, prop);
        scratch.insert_if_absent(
            mask,
            hash,
            (axiom_index as u32) | AXIOM_INDEX_BIT,
            prop,
            &hypotheses.assumptions,
            &hypotheses.axioms,
        );
    }
    let mut ok = true;
    for (needed, &needed_hash) in needed_assumptions.iter().zip(needed_assumption_hashes) {
        if let Some(tagged) = scratch.lookup(
            mask,
            needed_hash,
            needed,
            &hypotheses.assumptions,
            &hypotheses.axioms,
        ) {
            if collect_retained {
                if (tagged & AXIOM_INDEX_BIT) == 0 {
                    in_assumptions.push(needed.clone());
                } else {
                    in_axioms.push(needed.clone());
                }
            }
        } else if allow_boolean_alias && boolean_condition_entailed_by_alias(needed, hypotheses) {
            debug_assert!(!collect_retained);
        } else {
            ok = false;
            break;
        }
    }
    if ok {
        for (needed, &needed_hash) in needed_axioms.iter().zip(needed_axiom_hashes) {
            if let Some(tagged) = scratch.lookup(
                mask,
                needed_hash,
                needed,
                &hypotheses.assumptions,
                &hypotheses.axioms,
            ) {
                if collect_retained {
                    if (tagged & AXIOM_INDEX_BIT) == 0 {
                        in_assumptions.push(needed.clone());
                    } else {
                        in_axioms.push(needed.clone());
                    }
                }
            } else if observation_axioms
                .get_or_insert_with(|| {
                    formed_observation_axioms(goal_for_observation_axioms, &[][..])
                })
                .contains(needed)
            {
                if collect_retained {
                    in_axioms.push(needed.clone());
                }
            } else {
                ok = false;
                break;
            }
        }
    }
    scratch.release();
    ok.then_some((in_assumptions, in_axioms))
}

fn resolve_hypothesis_rows_hashed<Available: std::borrow::Borrow<Proposition>>(
    knowledge: Option<&SharedKnowledgeIndex>,
    needed_propositions: &[Proposition],
    needed_hashes: &[u64],
    available_propositions: &[Available],
    available_rows: &[terminal_check_tables::KnowledgeId],
) -> Option<Vec<terminal_check_tables::KnowledgeId>> {
    use std::hash::BuildHasher;
    if needed_propositions.is_empty() {
        return Some(Vec::new());
    }
    let hash_avail = |row_id: terminal_check_tables::KnowledgeId, prop: &Proposition| -> u64 {
        match knowledge {
            Some(index) => index.row_prop_hash(row_id, prop),
            None => arena::BuildIndexHasher.hash_one(prop) | 1,
        }
    };
    let mut resolved = Vec::with_capacity(needed_propositions.len());
    if available_propositions.len() <= ARRIVAL_HYPOTHESIS_INLINE_THRESHOLD
        || needed_propositions.len() <= 6
    {
        for (needed, &needed_hash) in needed_propositions.iter().zip(needed_hashes) {
            let mut matched = None;
            for (available_index, (&row_id, available)) in available_rows
                .iter()
                .zip(available_propositions.iter())
                .enumerate()
            {
                let available_prop = available.borrow();
                if hash_avail(row_id, available_prop) == needed_hash && available_prop == needed {
                    matched = Some(available_index);
                    break;
                }
            }
            resolved.push(available_rows[matched?]);
        }
        return Some(resolved);
    }
    let mut scratch = HypothesisProbeScratch::acquire();
    let mask = scratch.prepare(available_propositions.len());
    for (hypothesis_index, (&row_id, proposition)) in available_rows
        .iter()
        .zip(available_propositions.iter())
        .enumerate()
    {
        let proposition = proposition.borrow();
        let hash = hash_avail(row_id, proposition);
        let hypothesis_slot =
            u32::try_from(hypothesis_index).expect("hypothesis lookup exceeded u32 limit");
        scratch.insert_if_absent(
            mask,
            hash,
            hypothesis_slot,
            proposition,
            available_propositions,
            &[] as &[&Proposition],
        );
    }
    let mut missing = false;
    for (needed, &needed_hash) in needed_propositions.iter().zip(needed_hashes) {
        let Some(hypothesis_index) = scratch.lookup(
            mask,
            needed_hash,
            needed,
            available_propositions,
            &[] as &[&Proposition],
        ) else {
            missing = true;
            break;
        };
        resolved.push(available_rows[hypothesis_index as usize]);
    }
    scratch.release();
    (!missing).then_some(resolved)
}

impl VerifiedArrivalEvidence {
    pub(crate) fn into_pass_one_hint(self) -> PassOneProofHint {
        match self.proof {
            ArrivalProof::Verified(goal) => PassOneProofHint {
                goal,
                used_assumptions: self.used_assumptions,
                used_assumption_hashes: self.used_assumption_hashes,
                used_axioms: self.used_axioms,
                used_axiom_hashes: self.used_axiom_hashes,
                payload: PassOneProofPayload::VerifiedOnly,
            },
            ArrivalProof::Retained {
                proof_evidence,
                fact,
            } => PassOneProofHint {
                goal: fact.proposition,
                used_assumptions: self.used_assumptions,
                used_assumption_hashes: self.used_assumption_hashes,
                used_axioms: self.used_axioms,
                used_axiom_hashes: self.used_axiom_hashes,
                payload: PassOneProofPayload::WithProof(proof_evidence),
            },
        }
    }

    fn resolve_rows(
        &self,
        knowledge: Option<&SharedKnowledgeIndex>,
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
        let assumption_rows = resolve_hypothesis_rows_hashed(
            knowledge,
            &self.used_assumptions,
            &self.used_assumption_hashes,
            &hypotheses.assumptions,
            &hypotheses.assumption_rows,
        )?;
        let axiom_rows = resolve_hypothesis_rows_hashed(
            knowledge,
            &self.used_axioms,
            &self.used_axiom_hashes,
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
    decision: &mut DecisionContext<'_, '_>,
    target: ObligationTarget<'_>,
    arrival: ArrivalSlot<'_>,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
) -> Checked<ArrivalOutcome> {
    // Preserve full premise ordinals for callers retaining truth evidence.
    // Verdict-only rounds can reuse the same checked arrival as other goals.
    if target.goal == Proposition::Truth
        && !matches!(arrival.disposition, ArrivalDisposition::VerifyOnly { .. })
    {
        return decide_indexed(decision, target, &[], counterexamples)
            .map(ArrivalOutcome::Evidence);
    }
    let DecisionContext {
        context,
        graph,
        tables,
        knowledge,
        id,
        activity,
        proof_hints,
        verified_goals,
    } = decision;
    let (context, graph, tables, id, proof_hints, verified_goals) = (
        *context,
        *graph,
        *tables,
        *id,
        *proof_hints,
        *verified_goals,
    );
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
    let shared_index = knowledge.shared_handle();
    let lookup = |knowledge: &SharedKnowledgeIndex,
                  goal: &Proposition,
                  hypotheses: &Hypotheses<&Proposition>|
     -> Option<ArrivalOutcome> {
        let mut cell = verified_arrivals
            .get(slot)?
            .lock()
            .expect("verified arrival");
        let (assumptions, axioms) =
            cell.as_ref()?
                .resolve_rows(Some(knowledge), goal, hypotheses)?;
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
                    *cell = Some(VerifiedArrivalEvidence::new(
                        used_assumptions,
                        used_axioms,
                        ArrivalProof::Verified(evidence.goal),
                    ));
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
                    *cell = Some(VerifiedArrivalEvidence::new(
                        used_assumptions,
                        used_axioms,
                        ArrivalProof::Retained {
                            proof_evidence,
                            fact,
                        },
                    ));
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
                    *cell = Some(VerifiedArrivalEvidence::new(
                        used_assumptions,
                        used_axioms,
                        ArrivalProof::Retained {
                            proof_evidence: evidence.proof_evidence.clone(),
                            fact: evidence.fact.clone(),
                        },
                    ));
                }
                ArrivalOutcome::Evidence(evidence)
            }
            ArrivalDisposition::ReturnOnce => ArrivalOutcome::Evidence(evidence),
        }
    };
    let capture_sink = match proof_hints {
        Some(MachineProofHints::Capture(sink)) => Some(sink),
        Some(MachineProofHints::Reuse { .. }) | None => None,
    };
    let verify_and_finish = |goal: Proposition,
                             selected: Hypotheses<&Proposition>,
                             proof: ProofEvidenceEnvelope|
     -> Checked<ArrivalOutcome> {
        let outcome = if let ArrivalDisposition::VerifyOnly { cache } = disposition {
            let (used_assumptions, used_axioms, _proof_evidence) =
                verify_compacted_only(context, id, obligation, &goal, selected, proof)?;
            if let Some(verified_goals) = verified_goals {
                verified_goals.insert(goal.clone(), used_assumptions.clone(), used_axioms.clone());
            }
            if cache && let Some(entry) = verified_arrivals.get(slot) {
                if let Some(sink) = capture_sink
                    && let Ok(mut guard) = sink.lock()
                {
                    guard.proof_hints.push((
                        obligation,
                        point,
                        PassOneProofHint::verified_only(
                            goal.clone(),
                            used_assumptions.clone(),
                            used_axioms.clone(),
                        ),
                    ));
                }
                let mut cell = entry.lock().expect("verified arrival");
                *cell = Some(VerifiedArrivalEvidence::new(
                    used_assumptions,
                    used_axioms,
                    ArrivalProof::Verified(goal),
                ));
            } else if let Some(sink) = capture_sink
                && let Ok(mut guard) = sink.lock()
            {
                guard.proof_hints.push((
                    obligation,
                    point,
                    PassOneProofHint::verified_only(goal, used_assumptions, used_axioms),
                ));
            }
            ArrivalOutcome::Verified
        } else {
            let (evidence, used_assumptions, used_axioms) =
                verify_compacted(context, id, obligation, goal, selected, proof)?;
            if let Some(sink) = capture_sink
                && let Ok(mut guard) = sink.lock()
            {
                guard.proof_hints.push((
                    obligation,
                    point,
                    PassOneProofHint::with_proof(
                        evidence.goal.clone(),
                        used_assumptions.clone(),
                        used_axioms.clone(),
                        evidence.proof_evidence.clone(),
                    ),
                ));
            }
            finish(evidence, used_assumptions, used_axioms)
        };
        Ok(outcome)
    };
    let try_hint = |knowledge: &SharedKnowledgeIndex,
                    hint: &PassOneProofHint,
                    goal: &Proposition,
                    hypotheses: &Hypotheses<&Proposition>|
     -> Option<ArrivalOutcome> {
        if let ArrivalDisposition::VerifyOnly {
            cache: retain_verified,
        } = disposition
        {
            let (retained_assumptions, retained_axioms) = admit_hint_propositions_pair(
                Some(knowledge),
                &hint.used_assumptions,
                &hint.used_assumption_hashes,
                &hint.used_axioms,
                &hint.used_axiom_hashes,
                hypotheses,
                goal,
                !retain_verified,
                retain_verified,
            )?;
            if retain_verified && let Some(entry) = verified_arrivals.get(slot) {
                let mut cell = entry.lock().expect("verified arrival");
                *cell = Some(VerifiedArrivalEvidence::new(
                    retained_assumptions,
                    retained_axioms,
                    ArrivalProof::Verified(goal.clone()),
                ));
            }
            return Some(ArrivalOutcome::Verified);
        }
        let assumption_rows = resolve_hypothesis_rows_hashed(
            Some(knowledge),
            &hint.used_assumptions,
            &hint.used_assumption_hashes,
            &hypotheses.assumptions,
            &hypotheses.assumption_rows,
        );
        let axiom_rows = assumption_rows.and_then(|assumption_rows| {
            let axiom_rows = resolve_hypothesis_rows_hashed(
                Some(knowledge),
                &hint.used_axioms,
                &hint.used_axiom_hashes,
                &hypotheses.axioms,
                &hypotheses.axiom_rows,
            )?;
            Some((assumption_rows, axiom_rows))
        });
        let (assumption_rows, axiom_rows) = axiom_rows?;
        if let ArrivalDisposition::VerifyOnly { cache } = disposition {
            if cache && let Some(entry) = verified_arrivals.get(slot) {
                let mut cell = entry.lock().expect("verified arrival");
                *cell = Some(VerifiedArrivalEvidence::new(
                    hint.used_assumptions.clone(),
                    hint.used_axioms.clone(),
                    ArrivalProof::Verified(goal.clone()),
                ));
            }
            return Some(ArrivalOutcome::Verified);
        }
        let PassOneProofPayload::WithProof(proof_evidence) = &hint.payload else {
            return None;
        };
        let axioms = formed_observation_axioms(goal, &hint.used_axioms);
        let fact = verify_proof_evidence(
            context,
            id,
            obligation,
            goal,
            &hint.used_assumptions,
            &axioms,
            proof_evidence,
        );
        let fact = fact.ok()?;
        let evidence = Evidence {
            goal: goal.clone(),
            assumptions: assumption_rows,
            axioms: axiom_rows,
            proof_evidence: proof_evidence.clone(),
            fact,
        };
        Some(finish(
            evidence,
            hint.used_assumptions.clone(),
            hint.used_axioms.clone(),
        ))
    };
    let concerns = Construct::Obligation(obligation);
    let mut available = knowledge.narrowed_or_full(graph, tables, id, concerns, point, &goal)?;
    let mut need_full_hint_check = None;
    {
        let hypotheses = match &available {
            NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
        };
        if let Some(outcome) = lookup(&shared_index, &goal, hypotheses) {
            return Ok(outcome);
        }
        if let ArrivalDisposition::VerifyOnly { cache } = disposition
            && let Some(verified_goals) = verified_goals
            && let Some(matched) = verified_goals.lookup(
                &shared_index,
                &goal,
                hypotheses,
                cache || capture_sink.is_some(),
            )
        {
            if let Some((used_assumptions, used_axioms)) = matched {
                if cache && let Some(entry) = verified_arrivals.get(slot) {
                    let mut cell = entry.lock().expect("verified arrival");
                    *cell = Some(VerifiedArrivalEvidence::new(
                        used_assumptions,
                        used_axioms,
                        ArrivalProof::Verified(goal),
                    ));
                } else if let Some(sink) = capture_sink
                    && let Ok(mut guard) = sink.lock()
                {
                    guard.proof_hints.push((
                        obligation,
                        point,
                        PassOneProofHint::verified_only(goal, used_assumptions, used_axioms),
                    ));
                }
            }
            return Ok(ArrivalOutcome::Verified);
        }
        if let Some(MachineProofHints::Reuse { hints, .. }) = proof_hints {
            if let Some(hint) = hints.find(obligation, point, &goal) {
                if let Some(outcome) = try_hint(&shared_index, hint, &goal, hypotheses) {
                    return Ok(outcome);
                }
                if matches!(available, NarrowedKnowledge::Narrowed(_)) {
                    need_full_hint_check = Some(hint);
                }
            } else if hints.context_matches(context) {
                let mut matched_outcome = None;
                let mut fallback_hint = None;
                hints.for_each_by_goal(&goal, 8, |hint| {
                    if let Some(outcome) = try_hint(&shared_index, hint, &goal, hypotheses) {
                        matched_outcome = Some(outcome);
                        return true;
                    }
                    if fallback_hint.is_none() {
                        fallback_hint = Some(hint);
                    }
                    false
                });
                if let Some(outcome) = matched_outcome {
                    return Ok(outcome);
                }
                if matches!(available, NarrowedKnowledge::Narrowed(_)) {
                    need_full_hint_check = fallback_hint;
                }
            }
        }
    }
    if let Some(hint) = need_full_hint_check {
        drop(available);
        let saved_kept = knowledge.save_kept_rows();
        {
            let full = knowledge.full_borrowed(graph, tables, id, concerns, point)?;
            if let Some(outcome) = lookup(&shared_index, &goal, &full) {
                return Ok(outcome);
            }
            if let Some(outcome) = try_hint(&shared_index, hint, &goal, &full) {
                return Ok(outcome);
            }
        }
        available = NarrowedKnowledge::Narrowed(knowledge.restore_kept_rows_borrowed(saved_kept));
    }
    let hypotheses = match &available {
        NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
    };
    if let Some((assumption_rows, assumptions)) = compact_arrival_assumptions(&goal, hypotheses)
        && assumptions.len() < hypotheses.assumptions.len()
    {
        let mut probe = activity.continuation();
        let result = search_proof_evidence_compact_fast_path(
            context,
            &tables.values,
            id,
            obligation,
            &goal,
            prove::PropositionSlice::Borrowed(&assumptions),
            &hypotheses.axioms_for(&goal),
            unreached,
            &mut probe,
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
            let narrowed_result = if diagnose {
                search_proof_evidence_full_budget(
                    context,
                    &tables.values,
                    id,
                    obligation,
                    &goal,
                    prove::PropositionSlice::Borrowed(&narrowed.assumptions),
                    &narrowed.axioms_for(&goal),
                    unreached,
                    &mut narrowed_activity,
                )
            } else {
                search_proof_evidence(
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
                )
            };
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
                    if let Some(sink) = capture_sink
                        && let Ok(mut guard) = sink.lock()
                    {
                        guard.proof_hints.push((
                            obligation,
                            point,
                            PassOneProofHint::with_proof(
                                evidence.goal.clone(),
                                used_assumptions.clone(),
                                used_axioms.clone(),
                                evidence.proof_evidence.clone(),
                            ),
                        ));
                    }
                    return Ok(finish(evidence, used_assumptions, used_axioms));
                }
                if !diagnose {
                    return Err(narrowed_result.expect_err("checked Ok above"));
                }
            }
            let full = knowledge.full_borrowed(graph, tables, id, concerns, point)?;
            if let Some(outcome) = lookup(&shared_index, &goal, &full) {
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
    decision: &mut DecisionContext<'_, '_>,
    target: ObligationTarget<'_>,
    call_witnesses: &[prove::CallResultWitness],
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
) -> Checked<Evidence> {
    if let (Discharged::ProofEvidence(evidence), None) = decide_indexed_discharged(
        decision,
        target,
        call_witnesses,
        counterexamples,
        SealHintMode::Retained,
    )? {
        return Ok(*evidence);
    }
    unreachable!("decide_indexed with SealHintMode::Retained always returns ProofEvidence")
}

pub(crate) fn decide_indexed_discharged(
    decision: &mut DecisionContext<'_, '_>,
    target: ObligationTarget<'_>,
    call_witnesses: &[prove::CallResultWitness],
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
    seal_mode: SealHintMode,
) -> Checked<(Discharged, Option<terminal_codec::ObligationEvidenceSeal>)> {
    let DecisionContext {
        context,
        graph,
        tables,
        knowledge,
        id,
        activity,
        proof_hints,
        verified_goals,
    } = decision;
    let (context, graph, tables, id, proof_hints, verified_goals) = (
        *context,
        *graph,
        *tables,
        *id,
        *proof_hints,
        *verified_goals,
    );
    let ObligationTarget {
        obligation,
        point,
        goal,
        unreached,
    } = target;
    let shared_index = knowledge.shared_handle();
    let concerns = Construct::Obligation(obligation);
    let mut available = knowledge.borrowed_cone(graph, tables, id, concerns, point, &goal)?;
    let di_capture_sink = match proof_hints {
        Some(MachineProofHints::Capture(sink)) => Some(sink),
        Some(MachineProofHints::Reuse { .. }) | None => None,
    };
    if matches!(seal_mode, SealHintMode::None)
        && let Some(verified_goals) = verified_goals
    {
        let initial = match &available {
            NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
        };
        if let Some(matched) =
            verified_goals.lookup(&shared_index, &goal, initial, di_capture_sink.is_some())
        {
            if let (Some(sink), Some((used_assumptions, used_axioms))) = (di_capture_sink, matched)
                && let Ok(mut guard) = sink.lock()
            {
                guard.proof_hints.push((
                    obligation,
                    point,
                    PassOneProofHint::verified_only(goal, used_assumptions, used_axioms),
                ));
            }
            return Ok((Discharged::Verified, None));
        }
    }
    if let Some(MachineProofHints::Reuse {
        hints,
        pass1_seals,
        allow_collection_seal_reuse,
        ..
    }) = proof_hints
    {
        let exact_hint = hints.find(obligation, point, &goal);
        let reusable_verified_or_seal = match seal_mode {
            SealHintMode::None => Some(None),
            SealHintMode::OperationSafety => pass1_seals
                .binary_search_by_key(&obligation, |seal| seal.obligation)
                .ok()
                .and_then(|seal_index| pass1_seals.get(seal_index))
                .filter(|seal| {
                    seal.machine == id && seal.obligation == obligation && seal.goal == goal
                })
                .map(Some),
            SealHintMode::CollectionRequirement => pass1_seals
                .binary_search_by_key(&obligation, |seal| seal.obligation)
                .ok()
                .and_then(|seal_index| pass1_seals.get(seal_index))
                .filter(|seal| {
                    seal.machine == id
                        && seal.obligation == obligation
                        && (allow_collection_seal_reuse || seal.goal == goal)
                })
                .map(Some),
            SealHintMode::Retained => None,
        };
        let try_single_hint =
            |knowledge: &SharedKnowledgeIndex,
             hint: &crate::discharge::PassOneProofHint,
             hypotheses: &Hypotheses<&Proposition>|
             -> Option<(Discharged, Option<terminal_codec::ObligationEvidenceSeal>)> {
                if let Some(maybe_seal) = reusable_verified_or_seal {
                    if admit_hint_propositions_pair(
                        Some(knowledge),
                        &hint.used_assumptions,
                        &hint.used_assumption_hashes,
                        &hint.used_axioms,
                        &hint.used_axiom_hashes,
                        hypotheses,
                        &goal,
                        true,
                        false,
                    )
                    .is_some()
                    {
                        return Some((Discharged::Verified, maybe_seal.cloned()));
                    }
                    return None;
                }
                let assumption_rows = resolve_hypothesis_rows_hashed(
                    Some(knowledge),
                    &hint.used_assumptions,
                    &hint.used_assumption_hashes,
                    &hypotheses.assumptions,
                    &hypotheses.assumption_rows,
                );
                let axiom_rows = assumption_rows.as_ref().and_then(|_| {
                    resolve_hypothesis_rows_hashed(
                        Some(knowledge),
                        &hint.used_axioms,
                        &hint.used_axiom_hashes,
                        &hypotheses.axioms,
                        &hypotheses.axiom_rows,
                    )
                });
                let assumption_rows = assumption_rows?;
                let axiom_rows = axiom_rows?;
                match seal_mode {
                    SealHintMode::None => return Some((Discharged::Verified, None)),
                    SealHintMode::OperationSafety => {
                        if let Ok(seal_index) =
                            pass1_seals.binary_search_by_key(&obligation, |seal| seal.obligation)
                            && let Some(seal) = pass1_seals.get(seal_index)
                            && seal.machine == id
                            && seal.obligation == obligation
                            && seal.goal == goal
                        {
                            return Some((Discharged::Verified, Some(seal.clone())));
                        }
                    }
                    SealHintMode::CollectionRequirement => {
                        if let Ok(seal_index) =
                            pass1_seals.binary_search_by_key(&obligation, |seal| seal.obligation)
                            && let Some(seal) = pass1_seals.get(seal_index)
                            && seal.machine == id
                            && seal.obligation == obligation
                            && (allow_collection_seal_reuse || seal.goal == goal)
                        {
                            return Some((Discharged::Verified, Some(seal.clone())));
                        }
                    }
                    SealHintMode::Retained => {}
                }
                let PassOneProofPayload::WithProof(proof_evidence) = &hint.payload else {
                    return None;
                };
                let axioms = formed_observation_axioms(&goal, &hint.used_axioms);
                let fact = verify_proof_evidence(
                    context,
                    id,
                    obligation,
                    &goal,
                    &hint.used_assumptions,
                    &axioms,
                    proof_evidence,
                );
                let fact = fact.ok()?;
                Some((
                    Discharged::ProofEvidence(Box::new(Evidence {
                        goal: goal.clone(),
                        assumptions: assumption_rows,
                        axioms: axiom_rows,
                        proof_evidence: proof_evidence.clone(),
                        fact,
                    })),
                    None,
                ))
            };
        let try_any_hint =
            |knowledge: &SharedKnowledgeIndex,
             hypotheses: &Hypotheses<&Proposition>|
             -> Option<(Discharged, Option<terminal_codec::ObligationEvidenceSeal>)> {
                if let Some(hint) = exact_hint
                    && let Some(discharged) = try_single_hint(knowledge, hint, hypotheses)
                {
                    return Some(discharged);
                }
                if hints.context_matches(context) {
                    let mut matched = None;
                    hints.for_each_by_goal(&goal, 8, |hint| {
                        if exact_hint.is_some_and(|exact| std::ptr::eq(exact, hint)) {
                            return false;
                        }
                        if let Some(discharged) = try_single_hint(knowledge, hint, hypotheses) {
                            matched = Some(discharged);
                            return true;
                        }
                        false
                    });
                    if matched.is_some() {
                        return matched;
                    }
                }
                None
            };
        let initial = match &available {
            NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
        };
        if let Some(discharged) = try_any_hint(&shared_index, initial) {
            return Ok(discharged);
        }
        if matches!(available, NarrowedKnowledge::Narrowed(_))
            && (exact_hint.is_some() || hints.context_matches(context))
        {
            drop(available);
            let saved_kept = knowledge.save_kept_rows();
            {
                let full = knowledge.full_borrowed(graph, tables, id, concerns, point)?;
                if let Some(discharged) = try_any_hint(&shared_index, &full) {
                    return Ok(discharged);
                }
            }
            available =
                NarrowedKnowledge::Narrowed(knowledge.restore_kept_rows_borrowed(saved_kept));
        }
    }
    let capture_sink = match proof_hints {
        Some(MachineProofHints::Capture(sink)) => Some(sink),
        Some(MachineProofHints::Reuse { .. }) | None => None,
    };
    let finish_verify =
        |goal: Proposition,
         selected: Hypotheses<&Proposition>,
         proof_evidence: ProofEvidenceEnvelope|
         -> Checked<(Discharged, Option<terminal_codec::ObligationEvidenceSeal>)> {
            match seal_mode {
                SealHintMode::None => {
                    let (used_assumptions, used_axioms, _proof_evidence) = verify_compacted_only(
                        context,
                        id,
                        obligation,
                        &goal,
                        selected,
                        proof_evidence,
                    )?;
                    if let Some(verified_goals) = verified_goals {
                        verified_goals.insert(
                            goal.clone(),
                            used_assumptions.clone(),
                            used_axioms.clone(),
                        );
                    }
                    if let Some(sink) = capture_sink
                        && let Ok(mut guard) = sink.lock()
                    {
                        guard.proof_hints.push((
                            obligation,
                            point,
                            PassOneProofHint::verified_only(goal, used_assumptions, used_axioms),
                        ));
                    }
                    Ok((Discharged::Verified, None))
                }
                SealHintMode::OperationSafety | SealHintMode::CollectionRequirement => {
                    let (evidence, used_assumptions, used_axioms) =
                        verify_compacted(context, id, obligation, goal, selected, proof_evidence)?;
                    if let Some(sink) = capture_sink
                        && let Ok(mut guard) = sink.lock()
                    {
                        guard.proof_hints.push((
                            obligation,
                            point,
                            PassOneProofHint::sealed(
                                evidence.goal.clone(),
                                used_assumptions,
                                used_axioms,
                            ),
                        ));
                    }
                    Ok((Discharged::ProofEvidence(Box::new(evidence)), None))
                }
                SealHintMode::Retained => {
                    if let Some(sink) = capture_sink {
                        let (evidence, hint) = verify_indexed_capturing_hint(
                            context,
                            id,
                            obligation,
                            goal,
                            selected,
                            proof_evidence,
                        )?;
                        if let Ok(mut guard) = sink.lock() {
                            guard.proof_hints.push((obligation, point, hint));
                        }
                        return Ok((Discharged::ProofEvidence(Box::new(evidence)), None));
                    }
                    let evidence =
                        verify_indexed(context, id, obligation, goal, selected, proof_evidence)?;
                    Ok((Discharged::ProofEvidence(Box::new(evidence)), None))
                }
            }
        };
    match available {
        NarrowedKnowledge::Narrowed(narrowed) => {
            let mut narrowed_activity = activity.continuation();
            let narrowed_result = search_proof_evidence_full_budget(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                prove::PropositionSlice::Borrowed(&narrowed.assumptions),
                &narrowed.axioms_for(&goal),
                unreached,
                &mut narrowed_activity,
            );
            activity.record_continuation_work(&mut narrowed_activity);
            if let Ok(proof_evidence) = narrowed_result {
                return finish_verify(goal, narrowed, proof_evidence);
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
            finish_verify(goal, full, proof_evidence)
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
            finish_verify(goal, hypotheses, proof_evidence)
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
            proof_hints: None,
            verified_goals: None,
        };
        let proved = decide_storage_predicate(&mut decision, goal.at, goal.point, &statement)?;
        if !proved {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Verifies a storage/oracle proof against only the cited subset of borrowed
/// assumptions and axioms so large unused cones are neither cloned nor
/// re-validated by `proof_admission`.
fn accept_borrowed_storage_proof(
    context: &PropositionContext,
    statement: &Proposition,
    hypotheses: &mut Hypotheses<&Proposition>,
    proof: proof_admission::ProofNode,
) -> bool {
    let Some(identity) = semantic_vocabulary::EvidenceIdentity::new(1) else {
        return false;
    };
    let mut envelope = ProofEvidenceEnvelope {
        identity,
        proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
        proof,
    };
    if super::verification::compact_premises(
        &mut envelope,
        &mut hypotheses.assumptions,
        &mut hypotheses.axioms,
    )
    .is_none()
    {
        return false;
    }
    let assumptions: Vec<Proposition> = hypotheses.assumptions.iter().copied().cloned().collect();
    proof_admission::accept_proof_evidence(
        context,
        statement,
        &assumptions,
        &hypotheses.axioms,
        &envelope.proof,
    )
    .is_ok()
}

/// Proves a storage relation with the kernel from facts available at `point`.
pub(super) fn decide_storage_predicate(
    decision: &mut DecisionContext<'_, '_>,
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
        proof_hints: _,
        verified_goals,
    } = decision;
    let (context, graph, tables, id) = (*context, *graph, *tables, *id);
    let shared_index = verified_goals.is_some().then(|| knowledge.shared_handle());
    let accepted = |mut hypotheses: Hypotheses<&Proposition>,
                    search_activity: &mut ProofSearchActivity| {
        if let (Some(verified_goals), Some(shared_index)) = (*verified_goals, shared_index.as_ref())
            && verified_goals
                .lookup(shared_index, statement, &hypotheses, false)
                .is_some()
        {
            return true;
        }
        let proved = prove::Prover::from_slice(
            context,
            prove::PropositionSlice::Borrowed(&hypotheses.assumptions),
            &hypotheses.axioms,
            &tables.values,
            search_activity,
        )
        .prove(statement);
        proved.is_ok_and(|proof| {
            accept_borrowed_storage_proof(context, statement, &mut hypotheses, proof)
        })
    };
    Ok(
        match knowledge.borrowed_cone(graph, tables, id, at, point, statement)? {
            NarrowedKnowledge::Narrowed(narrowed) => {
                let mut narrowed_activity = activity.continuation();
                let hit = accepted(narrowed, &mut narrowed_activity);
                activity.record_continuation_work(&mut narrowed_activity);
                hit || {
                    let full = knowledge.full_borrowed(graph, tables, id, at, point)?;
                    accepted(full, activity)
                }
            }
            NarrowedKnowledge::All(hypotheses) => accepted(hypotheses, activity),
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
    verified_goals: Option<&'a VerifiedGoalTable>,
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
    pub(super) fn new(decision: DecisionContext<'a, 'b>, concerns: Construct) -> Self {
        Self {
            context: decision.context,
            graph: decision.graph,
            tables: decision.tables,
            knowledge: decision.knowledge,
            machine: decision.id,
            concerns,
            activity: decision.activity,
            verified_goals: decision.verified_goals,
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
                let mut decision = DecisionContext {
                    context: self.context,
                    graph: self.graph,
                    tables: self.tables,
                    knowledge: self.knowledge,
                    id: self.machine,
                    activity: self.activity,
                    proof_hints: None,
                    verified_goals: self.verified_goals,
                };
                decide_storage_predicate(&mut decision, self.concerns, point, &statement)?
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
            return Ok(recorded.filter(|&constant_index| constant_index < extent));
        }
        let resolved = (|| -> Checked<Option<u64>> {
            let Some(row) = self.tables.values.get(index) else {
                return Ok(None);
            };
            if row.rigid.is_some() || row.scalar_type.as_integer().is_none() {
                return Ok(None);
            }
            let probe = Proposition::Equal(
                ScalarTerm::value(index, row.scalar_type),
                ScalarTerm::value(index, row.scalar_type),
            );
            let try_resolve = |mut hypotheses: Hypotheses<&Proposition>,
                               search_activity: &mut ProofSearchActivity|
             -> Checked<Option<u64>> {
                let mut prover = prove::Prover::from_slice(
                    self.context,
                    prove::PropositionSlice::Borrowed(&hypotheses.assumptions),
                    &hypotheses.axioms,
                    &self.tables.values,
                    search_activity,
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
                let proof = prover.prove(&statement);
                drop(prover);
                let accepted = proof.is_ok_and(|proof| {
                    accept_borrowed_storage_proof(self.context, &statement, &mut hypotheses, proof)
                });
                Ok(accepted.then_some(candidate))
            };
            match self.knowledge.borrowed_cone(
                self.graph,
                self.tables,
                self.machine,
                self.concerns,
                point,
                &probe,
            )? {
                NarrowedKnowledge::Narrowed(narrowed) => {
                    let mut narrowed_activity = self.activity.continuation();
                    let found = try_resolve(narrowed, &mut narrowed_activity)?;
                    self.activity
                        .record_continuation_work(&mut narrowed_activity);
                    if found.is_some() {
                        Ok(found)
                    } else {
                        let full = self.knowledge.full_borrowed(
                            self.graph,
                            self.tables,
                            self.machine,
                            self.concerns,
                            point,
                        )?;
                        try_resolve(full, self.activity)
                    }
                }
                NarrowedKnowledge::All(hypotheses) => try_resolve(hypotheses, self.activity),
            }
        })()?;
        self.fixed_indices.insert(key, resolved);
        Ok(resolved.filter(|&constant_index| constant_index < extent))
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
        let mut decision = DecisionContext {
            context,
            graph,
            tables,
            knowledge,
            id: machine,
            activity,
            proof_hints: None,
            verified_goals: None,
        };
        decide_storage_predicate(&mut decision, concerns, point, &statement)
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
                ValueOrigin::Operation(operation) => {
                    graph.locate(ProgramPoint::AfterOperation(operation))?.0
                }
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
            (IndexSelector::Fixed(left_index), IndexSelector::Fixed(right_index)) => (
                fixed_term(u64_ty, left_index)?,
                fixed_term(u64_ty, right_index)?,
            ),
            (IndexSelector::Runtime(left_value), IndexSelector::Fixed(right_index)) => {
                let (ty, left_term) = runtime_term(left_value)?;
                (left_term, fixed_with(ty, right_index)?)
            }
            (IndexSelector::Fixed(left_index), IndexSelector::Runtime(right_value)) => {
                let (ty, right_term) = runtime_term(right_value)?;
                (fixed_with(ty, left_index)?, right_term)
            }
            (IndexSelector::Runtime(left_value), IndexSelector::Runtime(right_value)) => {
                let (lty, left_term) = runtime_term(left_value)?;
                let (rty, right_term) = runtime_term(right_value)?;
                if relation == IndexRelation::Equal && lty != rty {
                    return None;
                }
                (left_term, right_term)
            }
        })
    };
    let Some((left_term, right_term)) = terms() else {
        return Ok(None);
    };
    Ok(Some(match relation {
        IndexRelation::Equal => Proposition::Equal(left_term, right_term),
        IndexRelation::Distinct => Proposition::Disjunction(vec![
            Proposition::LessThan(left_term.clone(), right_term.clone()),
            Proposition::LessThan(right_term, left_term),
        ]),
        IndexRelation::LessThan => Proposition::LessThan(left_term, right_term),
        IndexRelation::LessOrEqual => Proposition::LessOrEqual(left_term, right_term),
    }))
}

#[cfg(test)]
mod arrival_resolution_tests {
    use super::resolve_hypothesis_rows_hashed;
    use arena::NumericId;
    use std::hash::BuildHasher;

    fn resolve_hypothesis_rows<Available: std::borrow::Borrow<Proposition>>(
        needed: &[Proposition],
        available: &[Available],
        rows: &[KnowledgeId],
    ) -> Option<Vec<KnowledgeId>> {
        let hashes: Vec<u64> = needed
            .iter()
            .map(|prop| arena::BuildIndexHasher.hash_one(prop) | 1)
            .collect();
        resolve_hypothesis_rows_hashed(None, needed, &hashes, available, rows)
    }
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
        let arrival = super::VerifiedArrivalEvidence::new(
            vec![atom(1)],
            vec![atom(2)],
            super::ArrivalProof::Verified(atom(3)),
        );
        let mut hypotheses = super::Hypotheses {
            assumptions: vec![atom(4), atom(1)],
            assumption_rows: vec![knowledge(8), knowledge(9)],
            axioms: vec![atom(2)],
            axiom_rows: vec![knowledge(10)],
        };
        let (assumptions, axioms) = arrival
            .resolve_rows(None, &atom(3), &hypotheses)
            .expect("exact judgment survives a premise reorder");
        assert_eq!(assumptions, vec![knowledge(9)]);
        assert_eq!(axioms, vec![knowledge(10)]);
        assert!(arrival.resolve_rows(None, &atom(4), &hypotheses).is_none());
        hypotheses.assumptions[1] = atom(2);
        assert!(arrival.resolve_rows(None, &atom(3), &hypotheses).is_none());
        hypotheses.assumptions[1] = atom(1);
        hypotheses.axioms[0] = atom(1);
        assert!(arrival.resolve_rows(None, &atom(3), &hypotheses).is_none());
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

    #[test]
    fn verified_goal_table_hits_only_when_all_used_premises_and_axioms_are_live() {
        use super::VerifiedGoalTable;
        use crate::Hypotheses;

        let cache = VerifiedGoalTable::default();
        let goal = atom(90);
        let needed_assumptions = vec![atom(1), atom(2)];
        let needed_axioms = vec![atom(30)];
        cache.insert(
            goal.clone(),
            needed_assumptions.clone(),
            needed_axioms.clone(),
        );

        let available_assumptions = [atom(1), atom(2), atom(3)];
        let available_axioms = [atom(30), atom(31)];
        let matching = Hypotheses {
            assumption_rows: vec![knowledge(1), knowledge(2), knowledge(3)],
            assumptions: available_assumptions.iter().collect(),
            axiom_rows: vec![knowledge(4), knowledge(5)],
            axioms: available_axioms.to_vec(),
        };
        let hit = cache.lookup_with_optional_index(None, &goal, &matching, true);
        assert_eq!(hit, Some(Some((needed_assumptions, needed_axioms))));

        // Missing assumption must fail closed.
        let missing_assumption_props = [atom(1), atom(3)];
        let missing_assumption = Hypotheses {
            assumption_rows: vec![knowledge(1), knowledge(3)],
            assumptions: missing_assumption_props.iter().collect(),
            axiom_rows: vec![knowledge(4)],
            axioms: vec![available_axioms[0].clone()],
        };
        assert!(
            cache
                .lookup_with_optional_index(None, &goal, &missing_assumption, false)
                .is_none()
        );

        // Missing axiom must fail closed.
        let missing_axiom = Hypotheses {
            assumption_rows: vec![knowledge(1), knowledge(2)],
            assumptions: vec![&available_assumptions[0], &available_assumptions[1]],
            axiom_rows: vec![knowledge(5)],
            axioms: vec![available_axioms[1].clone()],
        };
        assert!(
            cache
                .lookup_with_optional_index(None, &goal, &missing_axiom, false)
                .is_none()
        );
    }

    #[test]
    fn pass_one_machine_hints_distinguish_program_points_and_reject_mismatched_context() {
        use crate::discharge::{
            PassOneCapturedMachineHints, PassOneMachineHints, PassOneProofHint,
        };
        use semantic_vocabulary::{EdgeId, ObligationId, PropositionContext, ScalarType, ValueId};
        use terminal_check_tables::ProgramPoint;

        let value_one = ValueId::new(1).unwrap();
        let value_two = ValueId::new(2).unwrap();
        let pass1_context = PropositionContext::from_value_types([
            (value_one, ScalarType::Boolean),
            (value_two, ScalarType::Boolean),
        ])
        .unwrap();
        let altered_context =
            PropositionContext::from_value_types([(value_one, ScalarType::Boolean)]).unwrap();

        let obligation = ObligationId::new(7).unwrap();
        let edge_one = ProgramPoint::Edge(EdgeId::new(1).unwrap());
        let edge_two = ProgramPoint::Edge(EdgeId::new(2).unwrap());
        let goal = atom(50);

        let mut captured = PassOneCapturedMachineHints {
            context: Some(pass1_context.clone()),
            ..Default::default()
        };
        captured.proof_hints.push((
            obligation,
            edge_one,
            PassOneProofHint::verified_only(goal.clone(), vec![atom(10)], vec![]),
        ));
        captured.proof_hints.push((
            obligation,
            edge_two,
            PassOneProofHint::verified_only(goal.clone(), vec![atom(20)], vec![]),
        ));
        let hints = PassOneMachineHints::from_captured(captured).expect("built hints");

        assert!(hints.context_matches(&pass1_context));
        assert!(!hints.context_matches(&altered_context));

        let hint_one = hints
            .find(obligation, edge_one, &goal)
            .expect("edge one hint");
        let hint_two = hints
            .find(obligation, edge_two, &goal)
            .expect("edge two hint");
        assert_eq!(hint_one.used_assumptions, vec![atom(10)]);
        assert_eq!(hint_two.used_assumptions, vec![atom(20)]);
        assert!(hints.find(obligation, edge_one, &atom(99)).is_none());

        // Positive: shifted ObligationId/ProgramPoint still finds exact-goal hints via `for_each_by_goal`.
        let mut by_goal_hits = 0usize;
        hints.for_each_by_goal(&goal, 8, |_| {
            by_goal_hits += 1;
            false
        });
        assert_eq!(by_goal_hits, 2);

        // Negative: unmatched goal returns zero candidates.
        let mut unmatched_hits = 0usize;
        hints.for_each_by_goal(&atom(99), 8, |_| {
            unmatched_hits += 1;
            false
        });
        assert_eq!(unmatched_hits, 0);
    }
}
