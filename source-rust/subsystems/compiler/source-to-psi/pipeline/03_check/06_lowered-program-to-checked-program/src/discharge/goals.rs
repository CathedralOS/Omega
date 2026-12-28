// Forms concrete proof goals for each obligation kind, dispatches identity and storage/case checks, and caches verified join arrivals.

use super::knowledge_index::{
    KnowledgeIndex, NarrowedKnowledge, SharedKnowledgeIndex, search_proof_evidence,
    search_proof_evidence_compact_fast_path, search_proof_evidence_full_budget,
    search_proof_evidence_with_witnesses,
};
use super::substitution::{CollectionContractBindings, at_call_actuals, substitute_goal};
use super::verification::{
    Hypotheses, verify_compacted, verify_compacted_only, verify_indexed,
    verify_indexed_with_premises,
};
use super::{Discharged, Evidence, refusal};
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

/// Evidence needed by the current judgment.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum EvidenceMode {
    /// Proof evidence is discarded after verification (`Discharged::Verified`).
    None,
    /// `OperationSafety` obligation sealed under `ReleaseProofEvidence { seal_operations: true, fact_accounting: Disabled }`.
    OperationSafety,
    /// Terminal `CollectionRequirement` obligation sealed under `ReleaseProofEvidence { seal_operations: true, fact_accounting: Disabled }`.
    CollectionRequirement,
    /// Must retain full `Evidence` (`RetainAll` or `AccountPublicationBoundary`).
    Retained,
}

struct VerifiedGoalEntry {
    goal: Proposition,
    premises: super::HashedPremises,
}

// Separate shard selection from the low bits used for table probes.
const VERIFIED_GOAL_SHARDS: usize = 8;

fn goal_shard(hash: u64) -> usize {
    (hash >> (u64::BITS - VERIFIED_GOAL_SHARDS.ilog2())) as usize
}

/// Per-machine cache of kernel-verified `(goal, used_assumptions, used_axioms)`
/// judgments sharing the machine's single immutable `PropositionContext`.
/// Used only for `EvidenceMode::None` / `ArrivalDisposition::VerifyOnly` calls
/// where every cited assumption and axiom is resolved in full against the
/// query point's live dominating rows.
pub(crate) struct VerifiedGoalTable {
    proofs: Option<std::sync::Arc<super::ledger::MachineProofs>>,
    shards: std::sync::OnceLock<
        Box<[std::sync::Mutex<arena::InlineProbeTable<VerifiedGoalEntry>>; VERIFIED_GOAL_SHARDS]>,
    >,
}

impl Default for VerifiedGoalTable {
    fn default() -> Self {
        Self {
            proofs: None,
            shards: std::sync::OnceLock::new(),
        }
    }
}

impl VerifiedGoalTable {
    pub(super) fn new(proofs: Option<std::sync::Arc<super::ledger::MachineProofs>>) -> Self {
        Self {
            proofs,
            shards: std::sync::OnceLock::new(),
        }
    }

    fn init_shards(
        &self,
    ) -> &[std::sync::Mutex<arena::InlineProbeTable<VerifiedGoalEntry>>; VERIFIED_GOAL_SHARDS] {
        self.shards
            .get_or_init(|| Box::new(std::array::from_fn(|_| std::sync::Mutex::default())))
    }

    pub(super) fn proofs(&self) -> Option<&std::sync::Arc<super::ledger::MachineProofs>> {
        self.proofs.as_ref()
    }

    #[inline]
    fn hash_prop(proposition: &Proposition) -> u64 {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(proposition)
    }

    fn lookup(
        &self,
        knowledge: &SharedKnowledgeIndex,
        goal: &Proposition,
        hypotheses: &Hypotheses<&Proposition>,
        need_premises: bool,
    ) -> Option<Option<super::HashedPremises>> {
        self.lookup_with_optional_index(Some(knowledge), goal, hypotheses, need_premises)
    }

    fn lookup_with_optional_index(
        &self,
        knowledge: Option<&SharedKnowledgeIndex>,
        goal: &Proposition,
        hypotheses: &Hypotheses<&Proposition>,
        need_premises: bool,
    ) -> Option<Option<super::HashedPremises>> {
        let shards = self.shards.get()?;
        let goal_hash = Self::hash_prop(goal);
        let shard = &shards[goal_shard(goal_hash)];
        let Ok(entries) = shard.lock() else {
            return None;
        };
        // All candidate proofs of this goal see the same live rows. Build at
        // most one index per role, even when earlier candidates fail to match.
        let mut assumptions = HypothesisRows::new(
            knowledge,
            &hypotheses.assumptions,
            &hypotheses.assumption_rows,
            false,
        )?;
        let mut axioms =
            HypothesisRows::new(knowledge, &hypotheses.axioms, &hypotheses.axiom_rows, false)?;
        let entry = entries.get(goal_hash, |entry| {
            &entry.goal == goal
                && assumptions
                    .resolve_hashed(
                        entry.premises.assumptions(),
                        entry.premises.assumption_hashes(),
                        false,
                    )
                    .is_some()
                && axioms
                    .resolve_hashed(
                        entry.premises.axioms(),
                        entry.premises.axiom_hashes(),
                        false,
                    )
                    .is_some()
        })?;
        Some(need_premises.then(|| entry.premises.clone()))
    }

    pub(crate) fn insert(
        &self,
        goal: Proposition,
        used_assumptions: Vec<Proposition>,
        used_axioms: Vec<Proposition>,
    ) {
        self.insert_compacted(
            goal,
            super::HashedPremises::new(used_assumptions, used_axioms),
        );
    }

    fn insert_compacted(&self, goal: Proposition, premises: super::HashedPremises) {
        let goal_hash = Self::hash_prop(&goal);
        let shard = &self.init_shards()[goal_shard(goal_hash)];
        let Ok(mut entries) = shard.lock() else {
            return;
        };
        // Several proofs of the same goal may require different dominating
        // facts. Index every alternative and compare the exact premises.
        if entries.contains(goal_hash, |existing| {
            existing.goal == goal
                && existing.premises.assumptions() == premises.assumptions()
                && existing.premises.axioms() == premises.axioms()
        }) {
            return;
        }
        entries.push_unchecked(goal_hash, VerifiedGoalEntry { goal, premises });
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
    premises: super::HashedPremises,
    proof: ArrivalProof,
}

impl VerifiedArrivalEvidence {
    fn new(
        used_assumptions: Vec<Proposition>,
        used_axioms: Vec<Proposition>,
        proof: ArrivalProof,
    ) -> Self {
        Self {
            premises: super::HashedPremises::new(used_assumptions, used_axioms),
            proof,
        }
    }

    // A probe may still be discarded by the ordered join loop. Until the
    // caller commits the result, neither cache may expose it to another goal.
    pub(crate) fn publish(
        self,
        entry: &std::sync::Mutex<Option<Self>>,
        share: Option<&VerifiedGoalTable>,
    ) {
        if let Some(goals) = share
            && let ArrivalProof::Verified(goal) = &self.proof
        {
            goals.insert_compacted(goal.clone(), self.premises.clone());
        }
        *entry.lock().expect("verified arrival") = Some(self);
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
    Pending {
        entry: VerifiedArrivalEvidence,
        share_goal: bool,
    },
    Evidence(Evidence),
    Cached {
        slot: usize,
        assumptions: Vec<terminal_check_tables::KnowledgeId>,
        axioms: Vec<terminal_check_tables::KnowledgeId>,
    },
}

const ARRIVAL_HYPOTHESIS_INLINE_THRESHOLD: usize = 16;

/// One live premise bucket at one query point. Small queries compare rows
/// directly. Larger ones index the same rows in order, keeping the first
/// occurrence. A hash alone never establishes a proposition.
pub(super) struct HypothesisRows<'a, Available> {
    knowledge: Option<&'a SharedKnowledgeIndex>,
    propositions: &'a [Available],
    rows: &'a [terminal_check_tables::KnowledgeId],
    index: arena::InlineProbeTable<usize>,
}

impl<'a, Available: std::borrow::Borrow<Proposition>> HypothesisRows<'a, Available> {
    pub(super) fn new(
        knowledge: Option<&'a SharedKnowledgeIndex>,
        propositions: &'a [Available],
        rows: &'a [terminal_check_tables::KnowledgeId],
        index_rows: bool,
    ) -> Option<Self> {
        if propositions.len() != rows.len() {
            return None;
        }
        let mut bucket = Self {
            knowledge,
            propositions,
            rows,
            index: arena::InlineProbeTable::new(),
        };
        if index_rows {
            bucket.prepare_index();
        }
        Some(bucket)
    }

    fn prepare_index(&mut self) {
        if !self.index.is_empty() || self.rows.len() <= ARRIVAL_HYPOTHESIS_INLINE_THRESHOLD {
            return;
        }
        let propositions = self.propositions;
        self.index = arena::InlineProbeTable::with_capacity(self.rows.len());
        for (position, available) in propositions.iter().enumerate() {
            let proposition = available.borrow();
            let hash = self.hash(position);
            self.index.insert_unique(
                hash,
                |&prior| propositions[prior].borrow() == proposition,
                position,
            );
        }
    }

    /// Even a verdict-only query resolves every premise by exact equality.
    /// Only consumers of retained evidence need the matching row ordinals.
    fn resolve_hashed(
        &mut self,
        needed: &[Proposition],
        hashes: &[u64],
        needs_rows: bool,
    ) -> Option<Vec<terminal_check_tables::KnowledgeId>> {
        if needed.len() != hashes.len() {
            return None;
        }
        if needed.len() > 6 {
            self.prepare_index();
        }
        let mut rows = if needs_rows {
            Vec::with_capacity(needed.len())
        } else {
            Vec::new()
        };
        for (proposition, &hash) in needed.iter().zip(hashes) {
            let row = self.resolve(proposition, hash)?;
            if needs_rows {
                rows.push(row);
            }
        }
        Some(rows)
    }

    fn hash(&self, position: usize) -> u64 {
        use std::hash::BuildHasher;
        let proposition = self.propositions[position].borrow();
        match self.knowledge {
            Some(knowledge) => knowledge.row_prop_hash(self.rows[position], proposition),
            None => arena::BuildIndexHasher.hash_one(proposition) | 1,
        }
    }

    pub(super) fn position(&self, needed: &Proposition, hash: u64) -> Option<usize> {
        let matches = |position: usize| self.propositions[position].borrow() == needed;
        if self.index.is_empty() {
            (0..self.rows.len()).find(|&position| self.hash(position) == hash && matches(position))
        } else {
            self.index.get(hash, |&position| matches(position)).copied()
        }
    }

    pub(super) fn resolve(
        &self,
        needed: &Proposition,
        hash: u64,
    ) -> Option<terminal_check_tables::KnowledgeId> {
        Some(self.rows[self.position(needed, hash)?])
    }
}
pub(super) fn resolve_hypothesis_rows_for_certificate(
    knowledge: Option<&SharedKnowledgeIndex>,
    needed_assumptions: &[Proposition],
    needed_axioms: &[Proposition],
    live: &Hypotheses<&Proposition>,
    needs_rows: bool,
) -> Option<(
    Vec<terminal_check_tables::KnowledgeId>,
    Vec<terminal_check_tables::KnowledgeId>,
)> {
    fn resolve_slice<Available: std::borrow::Borrow<Proposition>>(
        knowledge: Option<&SharedKnowledgeIndex>,
        needed: &[Proposition],
        available_propositions: &[Available],
        available_rows: &[terminal_check_tables::KnowledgeId],
        needs_rows: bool,
    ) -> Option<Vec<terminal_check_tables::KnowledgeId>> {
        if needed.is_empty() {
            return Some(Vec::new());
        }
        if available_propositions.len() != available_rows.len() {
            return None;
        }
        let mut resolved = if needs_rows {
            Vec::with_capacity(needed.len())
        } else {
            Vec::new()
        };
        if available_rows.len() <= ARRIVAL_HYPOTHESIS_INLINE_THRESHOLD {
            for wanted in needed {
                let position = available_propositions
                    .iter()
                    .position(|present| present.borrow() == wanted)?;
                if needs_rows {
                    resolved.push(available_rows[position]);
                }
            }
            return Some(resolved);
        }
        use std::hash::BuildHasher;
        let bucket = HypothesisRows::new(
            knowledge,
            available_propositions,
            available_rows,
            needed.len() > 2,
        )?;
        for wanted in needed {
            let hash = arena::BuildIndexHasher.hash_one(wanted) | 1;
            let row = bucket.resolve(wanted, hash)?;
            if needs_rows {
                resolved.push(row);
            }
        }
        Some(resolved)
    }

    let assumption_rows = resolve_slice(
        knowledge,
        needed_assumptions,
        &live.assumptions,
        &live.assumption_rows,
        needs_rows,
    )?;
    let axiom_rows = resolve_slice(
        knowledge,
        needed_axioms,
        &live.axioms,
        &live.axiom_rows,
        needs_rows,
    )?;
    Some((assumption_rows, axiom_rows))
}

impl VerifiedArrivalEvidence {
    fn resolve_rows(
        &self,
        knowledge: Option<&SharedKnowledgeIndex>,
        goal: &Proposition,
        hypotheses: &Hypotheses<impl std::borrow::Borrow<Proposition>>,
        needs_rows: bool,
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
        let assumption_rows = HypothesisRows::new(
            knowledge,
            &hypotheses.assumptions,
            &hypotheses.assumption_rows,
            false,
        )?
        .resolve_hashed(
            self.premises.assumptions(),
            self.premises.assumption_hashes(),
            needs_rows,
        )?;
        let axiom_rows =
            HypothesisRows::new(knowledge, &hypotheses.axioms, &hypotheses.axiom_rows, false)?
                .resolve_hashed(
                    self.premises.axioms(),
                    self.premises.axiom_hashes(),
                    needs_rows,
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
            assumptions: std::sync::Arc::from(assumptions),
            axioms: std::sync::Arc::from(axioms),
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
        verified_goals,
    } = decision;
    let (context, graph, tables, id, verified_goals) =
        (*context, *graph, *tables, *id, *verified_goals);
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
        let (assumptions, axioms) = cell.as_ref()?.resolve_rows(
            Some(knowledge),
            goal,
            hypotheses,
            !matches!(disposition, ArrivalDisposition::VerifyOnly { .. }),
        )?;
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
                assumptions: std::sync::Arc::from(assumptions),
                axioms: std::sync::Arc::from(axioms),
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
                if cache {
                    ArrivalOutcome::Pending {
                        entry: VerifiedArrivalEvidence::new(
                            used_assumptions,
                            used_axioms,
                            ArrivalProof::Verified(evidence.goal),
                        ),
                        share_goal: false,
                    }
                } else {
                    ArrivalOutcome::Verified
                }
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
                        assumptions: assumptions.to_vec(),
                        axioms: axioms.to_vec(),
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
    let verify_and_finish = |goal: Proposition,
                             selected: Hypotheses<&Proposition>,
                             proof: ProofEvidenceEnvelope|
     -> Checked<ArrivalOutcome> {
        let outcome = if let ArrivalDisposition::VerifyOnly { cache } = disposition {
            let (used_assumptions, used_axioms, _proof_evidence) =
                verify_compacted_only(context, id, obligation, &goal, selected, proof)?;
            if cache {
                ArrivalOutcome::Pending {
                    entry: VerifiedArrivalEvidence::new(
                        used_assumptions,
                        used_axioms,
                        ArrivalProof::Verified(goal),
                    ),
                    share_goal: true,
                }
            } else {
                if let Some(verified_goals) = verified_goals {
                    verified_goals.insert(goal, used_assumptions, used_axioms);
                }
                ArrivalOutcome::Verified
            }
        } else {
            let (evidence, used_assumptions, used_axioms) =
                verify_compacted(context, id, obligation, goal, selected, proof)?;
            finish(evidence, used_assumptions, used_axioms)
        };
        Ok(outcome)
    };
    let concerns = Construct::Obligation(obligation);
    let independent = if matches!(disposition, ArrivalDisposition::VerifyOnly { .. })
        && activity.mode() == crate::AutomaticDischargeMode::Default
    {
        prove::FlatFacts::premise_free_arrival(context, (&tables.values).into(), &goal)
    } else {
        None
    };
    let available = if independent.is_some() {
        // Even a closed arrival must name a real point and cannot conceal a
        // malformed dominating row. Only the premise walk and copies disappear.
        knowledge.check_bad_rows(graph, tables, id, concerns, point)?;
        graph.locate_with_dominance_info(point)?;
        NarrowedKnowledge::All(Hypotheses {
            assumption_rows: Vec::new(),
            axiom_rows: Vec::new(),
            assumptions: Vec::new(),
            axioms: Vec::new(),
        })
    } else {
        knowledge.narrowed_or_full(graph, tables, id, concerns, point, &goal)?
    };
    {
        let hypotheses = match &available {
            NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
        };
        if let Some(outcome) = lookup(&shared_index, &goal, hypotheses) {
            return Ok(outcome);
        }
        if let ArrivalDisposition::VerifyOnly { cache } = disposition
            && let Some(verified_goals) = verified_goals
            && let Some(matched) = verified_goals.lookup(&shared_index, &goal, hypotheses, cache)
        {
            if let Some(premises) = matched
                && cache
            {
                return Ok(ArrivalOutcome::Pending {
                    entry: VerifiedArrivalEvidence {
                        premises,
                        proof: ArrivalProof::Verified(goal),
                    },
                    share_goal: false,
                });
            }
            return Ok(ArrivalOutcome::Verified);
        }
    }
    if let Some(proof) = independent {
        let NarrowedKnowledge::All(selected) = available else {
            unreachable!("premise-free arrival has an empty context")
        };
        let envelope = ProofEvidenceEnvelope {
            identity: semantic_vocabulary::EvidenceIdentity::new(obligation.get())
                .expect("obligation identities are nonzero"),
            proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
            proof,
        };
        return verify_and_finish(goal, selected, envelope);
    }
    let hypotheses = match &available {
        NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
    };
    if let Some((assumption_rows, assumptions)) = compact_arrival_assumptions(&goal, hypotheses)
        && assumptions.len() < hypotheses.assumptions.len()
    {
        let mut probe = activity.take_probe();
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
        activity.finish_probe(probe, false);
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
            let mut narrowed_activity = activity.take_probe();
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
            activity.finish_probe(narrowed_activity, false);
            if let Ok(proof_evidence) = narrowed_result {
                return verify_and_finish(goal, narrowed, proof_evidence);
            }
            // Every row excluded by `narrowed_or_full` is variable-disjoint from
            // `goal` and `narrowed` when the machine has no incomplete rows.
            // Disjoint premises can prove `goal` only by contradicting each other
            // (`Falsehood` -> `ex_falso`), avoiding a redundant full search over
            // the same connected component on weakenable join arrivals.
            if let Some(disconnected) =
                knowledge.disconnected_from_last_narrow(tables, graph, point)?
            {
                let mut disjoint_activity = activity.take_probe();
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
                activity.finish_probe(disjoint_activity, false);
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
    if let Discharged::ProofEvidence(evidence) = decide_indexed_discharged(
        decision,
        target,
        call_witnesses,
        counterexamples,
        EvidenceMode::Retained,
    )? {
        return Ok(std::sync::Arc::unwrap_or_clone(evidence));
    }
    unreachable!("decide_indexed with EvidenceMode::Retained always returns ProofEvidence")
}

pub(crate) fn decide_indexed_discharged(
    decision: &mut DecisionContext<'_, '_>,
    target: ObligationTarget<'_>,
    call_witnesses: &[prove::CallResultWitness],
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
    seal_mode: EvidenceMode,
) -> Checked<Discharged> {
    let DecisionContext {
        context,
        graph,
        tables,
        knowledge,
        id,
        activity,
        verified_goals,
    } = decision;
    let (context, graph, tables, id, verified_goals) =
        (*context, *graph, *tables, *id, *verified_goals);
    let ObligationTarget {
        obligation,
        point,
        goal,
        unreached,
    } = target;
    let concerns = Construct::Obligation(obligation);
    let proofs = verified_goals.and_then(|cache| cache.proofs.as_ref());
    let candidate_seal = proofs.and_then(|proofs| proofs.candidate(id, obligation, &goal));
    // When recording, consult already verified goals before adding another
    // premise-free certificate. The cold path omits those redundant rows.
    if let (Some(proofs), Some(seal)) = (proofs, candidate_seal)
        && seal.has_no_hypotheses()
        && !(proofs.records_output() && matches!(seal_mode, EvidenceMode::None))
    {
        knowledge.check_bad_rows(graph, tables, id, concerns, point)?;
        let cache = verified_goals.filter(|_| matches!(seal_mode, EvidenceMode::None));
        if let Some(discharged) = proofs.verify_candidate(
            context, id, obligation, &goal, seal, None, None, seal_mode, cache, false,
        ) {
            return Ok(discharged);
        }
    }
    let shared_index = knowledge.shared_handle();
    let post_opt_seal = proofs.and_then(|proofs| proofs.candidate_post_opt(id, obligation, &goal));
    if let Some(proofs) = proofs
        && (candidate_seal.is_some() || post_opt_seal.is_some())
    {
        let mut try_full = false;
        let cache = verified_goals.filter(|_| matches!(seal_mode, EvidenceMode::None));
        {
            let available = knowledge.borrowed_cone(graph, tables, id, concerns, point, &goal)?;
            let initial = match &available {
                NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
            };
            if matches!(seal_mode, EvidenceMode::None)
                && let Some(verified_goals) = verified_goals
                && verified_goals
                    .lookup(&shared_index, &goal, initial, false)
                    .is_some()
            {
                return Ok(Discharged::Verified);
            }
            if let Some(seal) = candidate_seal
                && let Some(discharged) = proofs.verify_candidate(
                    context,
                    id,
                    obligation,
                    &goal,
                    seal,
                    Some(initial),
                    Some(&shared_index),
                    seal_mode,
                    cache,
                    false,
                )
            {
                return Ok(discharged);
            }
            if let Some(post_opt_seal) = post_opt_seal {
                let live = if post_opt_seal.has_no_hypotheses() {
                    None
                } else {
                    Some(initial)
                };
                if let Some(discharged) = proofs.verify_candidate(
                    context,
                    id,
                    obligation,
                    &goal,
                    post_opt_seal,
                    live,
                    Some(&shared_index),
                    seal_mode,
                    cache,
                    false,
                ) {
                    return Ok(discharged);
                }
            }
            if matches!(available, NarrowedKnowledge::Narrowed(_)) {
                try_full = true;
            } else if !proofs.records_output()
                && let Some(seal) = candidate_seal
                && let Some(discharged) = proofs.verify_grafted_candidate(
                    context,
                    id,
                    obligation,
                    &goal,
                    seal,
                    initial,
                    Some(&shared_index),
                    seal_mode,
                    cache,
                )
            {
                return Ok(discharged);
            }
        }
        if try_full {
            let full = knowledge.full_borrowed(graph, tables, id, concerns, point)?;
            if let Some(seal) = candidate_seal
                && let Some(discharged) = proofs.verify_candidate(
                    context,
                    id,
                    obligation,
                    &goal,
                    seal,
                    Some(&full),
                    Some(&shared_index),
                    seal_mode,
                    cache,
                    false,
                )
            {
                return Ok(discharged);
            }
            if let Some(post_opt_seal) = post_opt_seal
                && let Some(discharged) = proofs.verify_candidate(
                    context,
                    id,
                    obligation,
                    &goal,
                    post_opt_seal,
                    Some(&full),
                    Some(&shared_index),
                    seal_mode,
                    cache,
                    false,
                )
            {
                return Ok(discharged);
            }
            if !proofs.records_output()
                && let Some(seal) = candidate_seal
                && let Some(discharged) = proofs.verify_grafted_candidate(
                    context,
                    id,
                    obligation,
                    &goal,
                    seal,
                    &full,
                    Some(&shared_index),
                    seal_mode,
                    cache,
                )
            {
                return Ok(discharged);
            }
        }
        proofs.search();
    }
    let available = knowledge.borrowed_cone(graph, tables, id, concerns, point, &goal)?;
    if matches!(seal_mode, EvidenceMode::None)
        && let Some(verified_goals) = verified_goals
    {
        let initial = match &available {
            NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
        };
        if verified_goals
            .lookup(&shared_index, &goal, initial, false)
            .is_some()
        {
            return Ok(Discharged::Verified);
        }
    }
    if let Some(proofs) = proofs
        && candidate_seal.is_none()
        && post_opt_seal.is_none()
    {
        proofs.search();
    }
    let finish_verify = |goal: Proposition,
                         selected: Hypotheses<&Proposition>,
                         proof_evidence: ProofEvidenceEnvelope|
     -> Checked<Discharged> {
        match seal_mode {
            EvidenceMode::None => {
                let (used_assumptions, used_axioms, accepted_proof) = verify_compacted_only(
                    context,
                    id,
                    obligation,
                    &goal,
                    selected,
                    proof_evidence,
                )?;
                if let Some(proofs) = proofs {
                    proofs.record(
                        id,
                        obligation,
                        &goal,
                        &used_assumptions,
                        &used_axioms,
                        &accepted_proof,
                    );
                }
                if let Some(verified_goals) = verified_goals {
                    verified_goals.insert(goal, used_assumptions, used_axioms);
                }
                Ok(Discharged::Verified)
            }
            EvidenceMode::OperationSafety => {
                let (used_assumptions, used_axioms, accepted_proof) = verify_compacted_only(
                    context,
                    id,
                    obligation,
                    &goal,
                    selected,
                    proof_evidence,
                )?;
                let observed =
                    super::knowledge_index::formed_observation_axioms(&goal, &used_axioms);
                let encoding_refusal = |error| Refusal {
                    reason: RefusalReason::ForeignIdentity,
                    site: terminal_check_tables::RefusalSite::Machine(
                        id,
                        Construct::Obligation(obligation),
                    ),
                    source_span: None,
                    detail: format!("evidence encoding {error:?}").into_boxed_str(),
                    obligation: None,
                };
                let seal = match observed {
                    std::borrow::Cow::Borrowed(_) => {
                        let seal = terminal_codec::ObligationEvidenceSeal::seal(
                            id,
                            obligation,
                            &goal,
                            &used_assumptions,
                            &used_axioms,
                            &accepted_proof,
                        )
                        .map_err(encoding_refusal)?;
                        if let Some(proofs) = proofs {
                            proofs.record_seal(seal.clone());
                        }
                        seal
                    }
                    std::borrow::Cow::Owned(observed_axioms) => {
                        if let Some(proofs) = proofs {
                            proofs.record(
                                id,
                                obligation,
                                &goal,
                                &used_assumptions,
                                &used_axioms,
                                &accepted_proof,
                            );
                        }
                        terminal_codec::ObligationEvidenceSeal::seal(
                            id,
                            obligation,
                            &goal,
                            &used_assumptions,
                            &observed_axioms,
                            &accepted_proof,
                        )
                        .map_err(encoding_refusal)?
                    }
                };
                Ok(Discharged::OperationSeal(std::sync::Arc::new(seal)))
            }
            EvidenceMode::CollectionRequirement => {
                let (evidence, assumptions, axioms) =
                    verify_compacted(context, id, obligation, goal, selected, proof_evidence)?;
                if let Some(proofs) = proofs {
                    proofs.record(
                        id,
                        obligation,
                        &evidence.goal,
                        &assumptions,
                        &axioms,
                        &evidence.proof_evidence,
                    );
                }
                Ok(Discharged::ProofEvidence(std::sync::Arc::new(evidence)))
            }
            EvidenceMode::Retained => {
                if let Some(proofs) = proofs
                    && proofs.records_output()
                {
                    let (evidence, assumptions, axioms, compacted_proof) =
                        verify_indexed_with_premises(
                            context,
                            id,
                            obligation,
                            goal,
                            selected,
                            proof_evidence,
                        )?;
                    proofs.record(
                        id,
                        obligation,
                        &evidence.goal,
                        &assumptions,
                        &axioms,
                        &compacted_proof,
                    );
                    Ok(Discharged::ProofEvidence(std::sync::Arc::new(evidence)))
                } else {
                    let evidence =
                        verify_indexed(context, id, obligation, goal, selected, proof_evidence)?;
                    Ok(Discharged::ProofEvidence(std::sync::Arc::new(evidence)))
                }
            }
        }
    };
    match available {
        NarrowedKnowledge::Narrowed(narrowed) => {
            let mut narrowed_activity = activity.take_probe();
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
            activity.finish_probe(narrowed_activity, false);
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
        let mut prover = prove::Prover::from_slice(
            context,
            prove::PropositionSlice::Borrowed(&hypotheses.assumptions),
            &hypotheses.axioms,
            &tables.values,
            search_activity,
        );
        let proved = prover.prove(statement);
        prover.recycle_scratch();
        proved.is_ok_and(|proof| {
            accept_borrowed_storage_proof(context, statement, &mut hypotheses, proof)
        })
    };
    Ok(
        match knowledge.borrowed_cone(graph, tables, id, at, point, statement)? {
            NarrowedKnowledge::Narrowed(narrowed) => {
                let mut narrowed_activity = activity.take_probe();
                let hit = accepted(narrowed, &mut narrowed_activity);
                activity.finish_probe(narrowed_activity, false);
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
                    prover.recycle_scratch();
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
                    prover.recycle_scratch();
                    return Ok(None);
                };
                let proof = prover.prove(&statement);
                prover.recycle_scratch();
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
                    let mut narrowed_activity = self.activity.take_probe();
                    let found = try_resolve(narrowed, &mut narrowed_activity);
                    self.activity.finish_probe(narrowed_activity, false);
                    let found = found?;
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
    use super::HypothesisRows;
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
        HypothesisRows::new(None, available, rows, false)?.resolve_hashed(needed, &hashes, true)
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
            .resolve_rows(None, &atom(3), &hypotheses, true)
            .expect("exact judgment survives a premise reorder");
        assert_eq!(assumptions, vec![knowledge(9)]);
        assert_eq!(axioms, vec![knowledge(10)]);
        assert!(
            arrival
                .resolve_rows(None, &atom(4), &hypotheses, false)
                .is_none()
        );
        hypotheses.assumptions[1] = atom(2);
        assert!(
            arrival
                .resolve_rows(None, &atom(3), &hypotheses, false)
                .is_none()
        );
        hypotheses.assumptions[1] = atom(1);
        hypotheses.axioms[0] = atom(1);
        assert!(
            arrival
                .resolve_rows(None, &atom(3), &hypotheses, false)
                .is_none()
        );
        assert!(arrival.into_evidence(assumptions, axioms).is_none());
    }

    #[test]
    fn premise_lookup_refuses_misaligned_rows_and_hashes() {
        let propositions = [atom(1)];
        let rows = [knowledge(1)];
        assert!(
            HypothesisRows::new(None, &propositions, &rows, false)
                .unwrap()
                .resolve_hashed(&propositions, &[], false)
                .is_none()
        );
        assert!(resolve_hypothesis_rows(&propositions, &propositions, &[]).is_none());
        assert!(
            resolve_hypothesis_rows(&propositions, &propositions, &[rows[0], knowledge(2)])
                .is_none()
        );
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
    fn verdict_only_lookup_checks_every_indexed_premise_without_retaining_rows() {
        let available: Vec<_> = (1..=32).map(atom).collect();
        let row_ids: Vec<_> = (101..=132).map(knowledge).collect();
        let mut bucket = HypothesisRows::new(None, &available, &row_ids, false).unwrap();
        let needed = &available[..8];
        let hashes: Vec<_> = needed
            .iter()
            .map(|premise| arena::BuildIndexHasher.hash_one(premise) | 1)
            .collect();
        assert_eq!(
            bucket.resolve_hashed(needed, &hashes, false),
            Some(Vec::new())
        );
        let mut wrong = needed.to_vec();
        // A matching hash cannot license a different proposition.
        wrong[7] = atom(90);
        assert!(bucket.resolve_hashed(&wrong, &hashes, false).is_none());
        assert_eq!(
            bucket.resolve_hashed(needed, &hashes, true).unwrap(),
            row_ids[..8]
        );
    }

    #[test]
    fn discarded_join_probes_never_publish_their_judgments() {
        let pending = |goal| {
            super::VerifiedArrivalEvidence::new(
                vec![atom(1)],
                vec![atom(2)],
                super::ArrivalProof::Verified(goal),
            )
        };
        let goals = super::VerifiedGoalTable::default();
        let arrival = std::sync::Mutex::new(None::<super::VerifiedArrivalEvidence>);
        let premise = atom(1);
        let mut rows = crate::Hypotheses {
            assumption_rows: vec![knowledge(1)],
            assumptions: vec![&premise],
            axiom_rows: vec![knowledge(2)],
            axioms: vec![atom(2)],
        };
        let goal = Proposition::Conjunction(vec![atom(1), atom(2)]);
        let discarded = pending(goal.clone());
        drop(discarded);
        let accepted = pending(goal.clone());
        assert!(
            goals
                .lookup_with_optional_index(None, &goal, &rows, false)
                .is_none()
        );
        assert!(arrival.lock().unwrap().is_none());
        accepted.publish(&arrival, Some(&goals));
        assert!(
            goals
                .lookup_with_optional_index(None, &goal, &rows, false)
                .is_some()
        );
        let cell = arrival.lock().unwrap();
        let published = cell.as_ref().unwrap();
        assert!(published.resolve_rows(None, &goal, &rows, false).is_some());
        rows.axioms[0] = atom(3);
        assert!(
            goals
                .lookup_with_optional_index(None, &goal, &rows, false)
                .is_none()
        );
        assert!(published.resolve_rows(None, &goal, &rows, false).is_none());
    }

    #[test]
    fn verified_goal_table_hits_only_when_all_used_premises_and_axioms_are_live() {
        use super::VerifiedGoalTable;
        use crate::Hypotheses;

        let cache = VerifiedGoalTable::default();
        let goal = atom(90);
        // All alternatives collide on the goal, but none of these premises
        // is available at the later query point.
        for missing in 100..=240 {
            cache.insert(goal.clone(), vec![atom(missing)], Vec::new());
        }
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
        let hit = cache
            .lookup_with_optional_index(None, &goal, &matching, true)
            .flatten()
            .expect("both roles match");
        assert_eq!(hit.assumptions(), needed_assumptions);
        assert_eq!(hit.axioms(), needed_axioms);
        let second_hit = cache
            .lookup_with_optional_index(None, &goal, &matching, true)
            .flatten()
            .expect("the same judgment remains available");
        assert!(std::ptr::eq(hit.assumptions(), second_hit.assumptions()));
        assert!(std::ptr::eq(hit.axiom_hashes(), second_hit.axiom_hashes()));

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
}
