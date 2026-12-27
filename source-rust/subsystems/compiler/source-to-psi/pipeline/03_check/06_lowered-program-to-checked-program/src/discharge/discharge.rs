// Whole-module proof discharge coordinator, verdict types, and evidence sealing.
//
// Checking a lowered module runs in two phases after affine checking:
// 1. `prepare_discharge_collecting` forwards binder suppliers, validates
//    boundary/provider reference outputs, operational rules, and nominal
//    cleanup, prepares `Inhabitation` and `Unreached` tables, eliminates
//    impossible undeclared crash routes, finalizes callable refinements, and
//    admits law instances and generic identity tables.
// 2. `finish_discharge` verifies that `analyses` belongs to this exact module,
//    builds shared `ModuleCheckContext` summaries, and dispatches
//    `machine::machine` across machines in parallel via
//    `machine_batch::check_with_formed`. Under
//    `DischargeRetention::ReleaseProofEvidence`, each clean machine eagerly
//    seals `OperationSafety` and terminal `CollectionRequirement` obligations
//    (projecting collection proofs to their canonical terminal bound and
//    compacting unused premise rows before encoding), extracts boundary
//    `CheckedSemanticFacts`, and drops heavy proof trees and check tables so
//    peak memory stays bounded. `publish_rankings` writes settled `Preserving`
//    rank comparisons back to `TerminalModule`.

// Scope boundary: requirement machines (interface signatures with no body)
// are refused with `Unsupported` rather than accepted vacuously. Individual
// unproved obligations are recorded per-machine in `MachineDischarge::verdicts`;
// top-level `Err` is reserved for module-level structural or identity defects.

// Provenance: submodules divide the work into `preparation` (shared machine
// structures, CFGs, storage models), `machine` (per-machine checking),
// `substitution` (call/storage/entry bindings), `goals` (obligation goal
// construction and arrival caching), `knowledge_index` (dominating-fact
// indexing and variable-cone narrowing), `verification` (hypothesis collection,
// premise compaction, kernel verification), `assembly_obligations` (x86-64
// architectural proof goals), and `semantic_facts` (checked boundary facts).

mod assembly_obligations;
mod each_custody;
mod goals;
pub(crate) use goals::VerifiedGoalTable;
mod knowledge_index;
#[cfg(test)]
mod loan_phase;
mod machine;
mod preparation;
mod semantic_facts;
mod substitution;
mod verification;

pub(crate) use goals::{
    ArrivalDisposition, ArrivalOutcome, ArrivalSlot, DecisionContext, ObligationTarget,
    VerifiedArrivalEvidence, contains_non_integer_declaration_identity, contract_covers_goal,
    decide_identity, decide_indexed, decide_indexed_with_arrivals,
    split_mixed_identity_conjunction, unproved_conservation,
};
#[cfg(any(test, feature = "test-support"))]
pub(crate) use goals::{GoalBuildContext, goal};
pub(crate) use knowledge_index::{
    BorrowedHypotheses, KnowledgeIndex, KnowledgeIndexPool, formed_observation_axioms,
    search_proof_evidence, unproved,
};
#[cfg(any(test, feature = "test-support"))]
pub(crate) use knowledge_index::{NarrowedKnowledge, connected};
use machine::machine;
#[cfg(any(test, feature = "test-support"))]
pub(crate) use preparation::prepare;
pub(crate) use preparation::{
    BranchWarningInputs, FormedMachine, InferenceAnalyses, MachineStructure, MachineStructures,
    ModuleCheckContext, prepare_inhabitation, with_prepared_machine,
};
pub(crate) use substitution::{
    Bindings, CallClauseMode, CaseAnswer, ErasedTerms, Unbound, at_call_actuals, entry_goal,
    entry_snapshot_conjuncts, erased_actuals, is_unsupported_operation_semantics, operation_result,
    position, push_knowledge, result_equation, scalar_actual, scalar_actuals, semantics_refusal,
    storage_conjuncts, substitute, substitute_goal, substitute_observed_premise,
};
pub use verification::derive_contract_obligation;
pub(crate) use verification::{
    Hypotheses, derive_theorem_obligation, hypotheses, verify, verify_proof_evidence,
};

use crate::calls::static_contracts;
use crate::control_flow::rankings;
use crate::control_flow::rankings::FiniteIntegerRanking;
use crate::effects::operational;
use crate::obligations::formation::{ContractCheckingScope, prepare_contract_checking_collecting};
use crate::obligations::{formation, machine_batch, machine_inputs, minted};
use crate::proofs::{equality, laws, prove};
use crate::reports::branch_warnings;
use crate::storage::{owned_cleanup, places};
use crate::{Carried, ProofSearchActivity};
use arena::IdTable;
use proof_admission::{AcceptedFact, ProofEvidenceEnvelope};
use semantic_vocabulary::{
    BlockId, EdgeId, InvocationSite, MachineId, ObligationId, PlaceId, Proposition, ValueId,
};
use substitution::knowledge_proposition;
use terminal_check_tables::edges::Callee;
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::values::Justification;
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, ProgramPoint, Refusal, RefusalReason,
};
use terminal_codec::ObligationEvidenceSeal;
use terminal_psi::{TerminalMachine, TerminalModule};

/// Results from the affine check (`verdict::check_affine`) that machine checking reads.
#[derive(Debug, Clone)]
pub(crate) struct VerifiedAffine {
    /// Borrowed names that each machine's verified ownership walk ends, grouped by edge
    /// (only machines that end borrows appear, sorted by machine).
    pub(crate) borrow_ends: std::sync::Arc<[(MachineId, std::sync::Arc<[(EdgeId, PlaceId)]>)]>,
    /// Each machine's received claims (`minted::ReceivedClaims`), sorted by machine.
    pub(crate) claims: Vec<(MachineId, minted::ReceivedClaims)>,
}

/// Per-machine Pass 1 summary snapshot compared mechanically in Pass 2 before
/// reusing an optimization-untouched machine's discharge, seals, and facts.
pub(crate) struct PassOneMachineSnapshot {
    pub(crate) obligations_len: usize,
    pub(crate) beyond: std::sync::Arc<[ValueId]>,
    pub(crate) call_witnesses: std::sync::Arc<[prove::CallResultWitness]>,
    pub(crate) borrow_ends: std::sync::Arc<[(EdgeId, PlaceId)]>,
    pub(crate) claims_ok: bool,
    pub(crate) entry_claims_len: usize,
    pub(crate) block_entry_claims_len: usize,
}

/// Payload carried by one Pass 1 proof hint.
pub(crate) enum PassOneProofPayload {
    /// Non-sealed obligation or join arrival already kernel-accepted in Pass 1
    /// under an identical `PropositionContext`. Reused in Pass 2 only when
    /// `context`, `goal`, `used_assumptions`, and `used_axioms` all match
    /// Pass 2's freshly-built dominating facts identically (same contract as
    /// `VerifiedArrivalEvidence` across weakening rounds).
    VerifiedOnly,
    /// `OperationSafety` obligation already kernel-accepted and sealed into
    /// Pass 1's `ObligationEvidenceSeal` under an identical `PropositionContext`.
    /// Reused in Pass 2 only when `context`, `goal`, `seal.goal`, `used_assumptions`,
    /// and `used_axioms` all match Pass 2's freshly-built dominating facts identically.
    Sealed,
    /// Retained-evidence obligation (`CollectionRequirement`, `RetainAll`, or
    /// `AccountPublicationBoundary`): carries the compacted `ProofEvidenceEnvelope`
    /// and re-verifies it independently through the proof kernel in Pass 2.
    WithProof(ProofEvidenceEnvelope),
}

/// Compacted assumption and axiom propositions paired with their non-zero
/// lookup hashes (`assumption_count` splits assumptions from axioms).
pub(super) struct HashedPremises {
    propositions: std::sync::Arc<[Proposition]>,
    hashes: std::sync::Arc<[u64]>,
    assumption_count: u32,
}

impl HashedPremises {
    pub(super) fn new(used_assumptions: Vec<Proposition>, used_axioms: Vec<Proposition>) -> Self {
        use std::hash::BuildHasher;
        let assumption_count =
            u32::try_from(used_assumptions.len()).expect("premise assumption count fits in u32");
        let mut propositions = used_assumptions;
        propositions.extend(used_axioms);
        let hasher = arena::BuildIndexHasher;
        let hashes: std::sync::Arc<[u64]> = propositions
            .iter()
            .map(|prop| hasher.hash_one(prop) | 1)
            .collect();
        Self {
            propositions: std::sync::Arc::from(propositions),
            hashes,
            assumption_count,
        }
    }

    #[inline]
    pub(super) fn assumptions(&self) -> &[Proposition] {
        &self.propositions[..self.assumption_count as usize]
    }

    #[inline]
    pub(super) fn axioms(&self) -> &[Proposition] {
        &self.propositions[self.assumption_count as usize..]
    }

    #[inline]
    pub(super) fn assumption_hashes(&self) -> &[u64] {
        &self.hashes[..self.assumption_count as usize]
    }

    #[inline]
    pub(super) fn axiom_hashes(&self) -> &[u64] {
        &self.hashes[self.assumption_count as usize..]
    }
}

/// Compacted Pass 1 proof certificate or proof-evidence hint for one obligation.
pub(crate) struct PassOneProofHint {
    pub(crate) goal: Proposition,
    pub(super) premises: HashedPremises,
    pub(crate) payload: PassOneProofPayload,
}

impl PassOneProofHint {
    #[inline]
    pub(crate) fn used_assumptions(&self) -> &[Proposition] {
        self.premises.assumptions()
    }

    #[inline]
    pub(crate) fn used_axioms(&self) -> &[Proposition] {
        self.premises.axioms()
    }

    #[inline]
    pub(crate) fn used_assumption_hashes(&self) -> &[u64] {
        self.premises.assumption_hashes()
    }

    #[inline]
    pub(crate) fn used_axiom_hashes(&self) -> &[u64] {
        self.premises.axiom_hashes()
    }

    pub(crate) fn with_proof(
        goal: Proposition,
        used_assumptions: Vec<Proposition>,
        used_axioms: Vec<Proposition>,
        proof_evidence: ProofEvidenceEnvelope,
    ) -> Self {
        Self::build(
            goal,
            used_assumptions,
            used_axioms,
            PassOneProofPayload::WithProof(proof_evidence),
        )
    }

    pub(crate) fn verified_only(
        goal: Proposition,
        used_assumptions: Vec<Proposition>,
        used_axioms: Vec<Proposition>,
    ) -> Self {
        Self::build(
            goal,
            used_assumptions,
            used_axioms,
            PassOneProofPayload::VerifiedOnly,
        )
    }

    pub(crate) fn sealed(
        goal: Proposition,
        used_assumptions: Vec<Proposition>,
        used_axioms: Vec<Proposition>,
    ) -> Self {
        Self::build(
            goal,
            used_assumptions,
            used_axioms,
            PassOneProofPayload::Sealed,
        )
    }

    fn build(
        goal: Proposition,
        used_assumptions: Vec<Proposition>,
        used_axioms: Vec<Proposition>,
        payload: PassOneProofPayload,
    ) -> Self {
        Self {
            goal,
            premises: HashedPremises::new(used_assumptions, used_axioms),
            payload,
        }
    }
}

/// Pass 1 capture accumulator for one machine: proof certificates/hints,
/// machine `PropositionContext`, and final settled inferred join predicates.
#[derive(Default)]
pub(crate) struct PassOneCapturedMachineHints {
    pub(crate) context: Option<semantic_vocabulary::PropositionContext>,
    pub(crate) proof_hints: Vec<(ObligationId, ProgramPoint, PassOneProofHint)>,
    pub(crate) settled_joins: Option<std::sync::Arc<[(BlockId, Proposition)]>>,
    pub(crate) settled_preserving: Option<std::sync::Arc<[ObligationId]>>,
}

/// Proof hints and settled inferred join predicates captured for one machine
/// during Pass 1. Proof hints are sorted by `(ObligationId, ProgramPoint)`
/// while preserving distinct goals and keeping the latest entry per `(id, point, goal)`.
pub(crate) struct PassOneMachineHints {
    context: Option<semantic_vocabulary::PropositionContext>,
    entries: std::sync::Arc<[(ObligationId, ProgramPoint, PassOneProofHint)]>,
    /// Secondary index `(goal_hash, entry_index)` sorted by `(goal_hash, entry_index)`
    /// so Pass 2 obligations whose `ObligationId` or `ProgramPoint` shifted after
    /// optimization still find exact-goal Pass 1 proofs in O(log N) when
    /// `context_matches(context)` holds.
    by_goal: std::sync::Arc<[(u64, u32)]>,
    pub(crate) settled_joins: Option<std::sync::Arc<[(BlockId, Proposition)]>>,
    pub(crate) settled_preserving: Option<std::sync::Arc<[ObligationId]>>,
}

impl PassOneMachineHints {
    pub(crate) fn context_matches(
        &self,
        context: &semantic_vocabulary::PropositionContext,
    ) -> bool {
        self.context.as_ref() == Some(context)
    }

    pub(crate) fn from_captured(captured: PassOneCapturedMachineHints) -> Option<Self> {
        let PassOneCapturedMachineHints {
            context,
            mut proof_hints,
            settled_joins,
            settled_preserving,
        } = captured;
        if proof_hints.is_empty() && settled_joins.is_none() && settled_preserving.is_none() {
            return None;
        }
        proof_hints.sort_by_key(|(obligation, point, _)| (*obligation, *point));
        let mut compacted: Vec<(ObligationId, ProgramPoint, PassOneProofHint)> =
            Vec::with_capacity(proof_hints.len());
        for (obligation, point, hint) in proof_hints {
            let group_start = compacted
                .iter()
                .rposition(|(existing_id, existing_point, _)| {
                    *existing_id != obligation || *existing_point != point
                })
                .map_or(0, |index| index + 1);
            if let Some(existing) = compacted[group_start..]
                .iter_mut()
                .find(|(_, _, entry)| entry.goal == hint.goal)
            {
                // Keep a `WithProof` payload if one is already present unless replaced by another `WithProof`.
                let keep_existing = matches!(existing.2.payload, PassOneProofPayload::WithProof(_))
                    && matches!(
                        hint.payload,
                        PassOneProofPayload::VerifiedOnly | PassOneProofPayload::Sealed
                    );
                if !keep_existing {
                    existing.2 = hint;
                }
            } else {
                compacted.push((obligation, point, hint));
            }
        }
        use std::hash::BuildHasher as _;
        let hasher = arena::BuildIndexHasher;
        let mut by_goal: Vec<(u64, u32)> = compacted
            .iter()
            .enumerate()
            .filter_map(|(index, (_, _, hint))| {
                u32::try_from(index)
                    .ok()
                    .map(|hint_index| (hasher.hash_one(&hint.goal), hint_index))
            })
            .collect();
        if by_goal.len() > 1 && !by_goal.is_sorted() {
            by_goal.sort_unstable();
        }
        Some(Self {
            context,
            entries: std::sync::Arc::from(compacted),
            by_goal: std::sync::Arc::from(by_goal),
            settled_joins,
            settled_preserving,
        })
    }

    pub(crate) fn find(
        &self,
        obligation: ObligationId,
        point: ProgramPoint,
        goal: &Proposition,
    ) -> Option<&PassOneProofHint> {
        let start = self.entries.partition_point(|(id, existing_point, _)| {
            (*id, *existing_point) < (obligation, point)
        });
        for (id, existing_point, hint) in &self.entries[start..] {
            if *id != obligation || *existing_point != point {
                break;
            }
            if &hint.goal == goal {
                return Some(hint);
            }
        }
        None
    }

    /// Visits up to `max_candidates` Pass 1 hints with `hint.goal == *goal`,
    /// stopping early as soon as `visit` returns `true`. Callers must verify
    /// `self.context_matches(context)` and re-admit every cited assumption and
    /// axiom at the Pass 2 program point.
    pub(crate) fn for_each_by_goal<'a>(
        &'a self,
        goal: &Proposition,
        max_candidates: usize,
        mut visit: impl FnMut(&'a PassOneProofHint) -> bool,
    ) {
        use std::hash::BuildHasher as _;
        let key = arena::BuildIndexHasher.hash_one(goal);
        let start = self.by_goal.partition_point(|&(hash, _)| hash < key);
        let mut checked = 0usize;
        for &(hash, index) in &self.by_goal[start..] {
            if hash != key || checked >= max_candidates {
                break;
            }
            let hint = &self.entries[index as usize].2;
            if &hint.goal == goal {
                checked += 1;
                if visit(hint) {
                    return;
                }
            }
        }
    }
}

/// Per-machine Pass 1 proof-hint channel passed through `machine`, `joins`,
/// and `DecisionContext`.
#[derive(Clone, Copy)]
pub(crate) enum MachineProofHints<'a> {
    Capture(&'a std::sync::Mutex<PassOneCapturedMachineHints>),
    Reuse {
        hints: &'a PassOneMachineHints,
        pass1_seals: &'a [ObligationEvidenceSeal],
        allow_collection_seal_reuse: bool,
        use_settled_joins: bool,
    },
}

/// Pass 1 affine verification result for one machine whose `reference_ends`
/// candidate set was empty. Reused in Pass 2 only when the machine is untouched,
/// no transitive callee changed CFG/non-scalar ops, and Pass 2's fresh
/// `reference_ends` candidate set is also empty.
pub(crate) struct PassOneAffineEntry {
    pub(crate) borrowed_header_ends: std::sync::Arc<[(EdgeId, PlaceId)]>,
    pub(crate) claims: minted::ReceivedClaims,
}

/// Precomputed per-machine layout & content-return conditions shared between
/// `finish_discharge` Pass 1/Pass 2 snapshot checks and `machine::check_prepared_machine`
/// so each machine computes them at most once.
#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct PrecomputedMachineConditions {
    pub(crate) layout_calls:
        std::sync::Arc<[(ObligationId, terminal_psi::ScalarPredicateCondition)]>,
    pub(crate) layout_returns:
        std::sync::Arc<[(EdgeId, u32, terminal_psi::ScalarPredicateCondition)]>,
    pub(crate) content_returns:
        std::sync::Arc<[(usize, std::sync::Arc<[semantic_vocabulary::ClaimId]>)]>,
}

impl PrecomputedMachineConditions {
    pub(crate) fn new(
        layout_calls: Vec<(ObligationId, terminal_psi::ScalarPredicateCondition)>,
        layout_returns: Vec<(EdgeId, u32, terminal_psi::ScalarPredicateCondition)>,
        content_returns: Vec<(usize, Vec<semantic_vocabulary::ClaimId>)>,
    ) -> Self {
        Self {
            layout_calls: std::sync::Arc::from(layout_calls),
            layout_returns: std::sync::Arc::from(layout_returns),
            content_returns: content_returns
                .into_iter()
                .map(|(ordinal, claims)| (ordinal, std::sync::Arc::from(claims)))
                .collect(),
        }
    }
}

/// Pass 1 immutable `StoragePlan` and storage-only body knowledge captured for
/// pure-scalar-only Pass 2 reuse when no overlay literal or runtime index exists.
pub(crate) struct PassOneBodyStorage {
    pub(crate) storage: std::sync::Arc<places::StoragePlan>,
    pub(crate) facts: terminal_check_tables::MachineKnowledge,
    pub(crate) propositions: terminal_check_tables::MachinePropositions,
    pub(crate) places_len: usize,
    pub(crate) values_len: usize,
    pub(crate) edges_len: usize,
    pub(crate) invocations_len: usize,
    pub(crate) obligations_len: usize,
    pub(crate) conditions: PrecomputedMachineConditions,
}

pub(crate) enum PassOneBodyStorageFlow<'a> {
    Capture(&'a mut Option<PassOneBodyStorage>),
    Reuse {
        saved: &'a PassOneBodyStorage,
        allow_body_facts: bool,
    },
}

/// Per-machine Pass 1 snapshot, hints, affine summary, structure, and body
/// storage captured before optimization runs.
#[derive(Default)]
pub(crate) struct PassOneSnapshotSlot {
    pub(crate) machine: Option<PassOneMachineSnapshot>,
    pub(crate) hints: Option<PassOneMachineHints>,
    pub(crate) affine: Option<PassOneAffineEntry>,
    pub(crate) structure: Option<std::sync::Arc<MachineStructure>>,
    pub(crate) body_storage: Option<PassOneBodyStorage>,
}

/// Pass 1 snapshots, hints, and affine entries captured for all root machines
/// before optimization runs.
pub(crate) struct PassOneSnapshots {
    pub(crate) slots: Vec<PassOneSnapshotSlot>,
}

/// Per-machine Pass 1 accepted outputs held for fail-closed reuse in Pass 2.
pub(crate) struct PassOneMachineEntry {
    pub(crate) snapshot: PassOneMachineSnapshot,
    pub(crate) discharge: MachineDischarge,
    pub(crate) seals: Vec<ObligationEvidenceSeal>,
    pub(crate) facts: Option<checked_program::CheckedSemanticFacts>,
}

const REUSE_FLAG_CHANGED_MACHINE: u8 = 1 << 0;
const REUSE_FLAG_CHANGED_STRUCTURE: u8 = 1 << 1;
const REUSE_FLAG_CHANGED_STORAGE_SCALAR_OPERAND: u8 = 1 << 2;
const REUSE_FLAG_HAS_RUNTIME_INDEX: u8 = 1 << 3;
/// True for scalar-only changed machines without runtime indices
/// (`changed_structure == false && changed_cfg_or_non_scalar == false && !has_runtime_index`)
/// whose Pass 1 loan check succeeded with zero conflicts, so Pass 2 can mark
/// `ObligationKind::Loan` rows as `Discharged::Lent` without re-running `loans_with_index_proof`.
const REUSE_FLAG_LOANS_REUSABLE: u8 = 1 << 4;

#[derive(Default)]
pub(crate) struct PassOneReusePending {
    pub(crate) entry: Option<PassOneMachineEntry>,
    pub(crate) affine: Option<PassOneAffineEntry>,
}

pub(crate) struct PassOneReuseSlot {
    flags: u8,
    seals_start: u32,
    seals_end: u32,
    pub(crate) pending: std::sync::Mutex<PassOneReusePending>,
    pub(crate) hints: Option<PassOneMachineHints>,
    pub(crate) structure: Option<std::sync::Arc<MachineStructure>>,
    pub(crate) body_storage: Option<PassOneBodyStorage>,
}

/// Pass 1 reusable outputs + optimization change masks passed into Pass 2's
/// `finish_discharge`. Any mismatch on a machine or its transitive callees
/// fails closed to full Pass 2 proof checking.
pub(crate) struct PassOneMachineReuse {
    /// Kept as `&[bool]` because `terminal_semantics` validation hooks take a slice.
    pub(crate) changed_cfg_or_non_scalar: std::sync::Arc<[bool]>,
    pub(crate) slots: std::sync::Arc<[PassOneReuseSlot]>,
    /// Flat CSR pool of Pass 1 seals for changed machines, indexed by
    /// `slots[slot].seals_start..slots[slot].seals_end`.
    pub(crate) machine_seals: std::sync::Arc<[ObligationEvidenceSeal]>,
}

impl PassOneMachineReuse {
    #[inline]
    pub(crate) fn machine_count(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    pub(crate) fn machine_changed(&self, slot: usize) -> Option<bool> {
        self.slots
            .get(slot)
            .map(|row| (row.flags & REUSE_FLAG_CHANGED_MACHINE) != 0)
    }

    #[inline]
    pub(crate) fn cfg_or_non_scalar_changed(&self, slot: usize) -> Option<bool> {
        self.changed_cfg_or_non_scalar.get(slot).copied()
    }

    #[inline]
    pub(crate) fn structure_changed(&self, slot: usize) -> Option<bool> {
        self.slots
            .get(slot)
            .map(|row| (row.flags & REUSE_FLAG_CHANGED_STRUCTURE) != 0)
    }

    #[inline]
    pub(crate) fn storage_scalar_operand_changed(&self, slot: usize) -> Option<bool> {
        self.slots
            .get(slot)
            .map(|row| (row.flags & REUSE_FLAG_CHANGED_STORAGE_SCALAR_OPERAND) != 0)
    }

    #[inline]
    pub(crate) fn has_runtime_index(&self, slot: usize) -> Option<bool> {
        self.slots
            .get(slot)
            .map(|row| (row.flags & REUSE_FLAG_HAS_RUNTIME_INDEX) != 0)
    }

    #[inline]
    pub(crate) fn loans_reusable(&self, slot: usize) -> bool {
        self.slots
            .get(slot)
            .is_some_and(|row| (row.flags & REUSE_FLAG_LOANS_REUSABLE) != 0)
    }

    #[inline]
    pub(crate) fn seals_for(&self, slot: usize) -> &[ObligationEvidenceSeal] {
        let Some(row) = self.slots.get(slot) else {
            return &[];
        };
        &self.machine_seals[row.seals_start as usize..row.seals_end as usize]
    }

    #[inline]
    pub(crate) fn structure_for(&self, slot: usize) -> Option<&std::sync::Arc<MachineStructure>> {
        self.slots.get(slot).and_then(|row| row.structure.as_ref())
    }

    #[inline]
    pub(crate) fn has_affine_entry(&self, slot: usize) -> bool {
        self.slots
            .get(slot)
            .is_some_and(|row| row.pending.lock().is_ok_and(|guard| guard.affine.is_some()))
    }

    #[inline]
    pub(crate) fn take_affine_entry(&self, slot: usize) -> Option<PassOneAffineEntry> {
        let row = self.slots.get(slot)?;
        let mut guard = row.pending.lock().ok()?;
        guard.affine.take()
    }

    pub(crate) fn drop_parallel(self) {
        let Self {
            changed_cfg_or_non_scalar,
            slots,
            machine_seals,
        } = self;
        drop(changed_cfg_or_non_scalar);
        drop(slots);
        drop(machine_seals);
    }

    pub(crate) fn build(
        snapshots: PassOneSnapshots,
        discharge: Discharge,
        seals: Vec<ObligationEvidenceSeal>,
        semantic_facts: Option<checked_program::CheckedSemanticFacts>,
        changed_machines: &[bool],
        changed_cfg_or_non_scalar: Vec<bool>,
        changed_structure: &[bool],
        changed_storage_scalar_operand: &[bool],
        has_runtime_index: &[bool],
    ) -> Self {
        let count = snapshots.slots.len();
        let mut seals_by_slot: Vec<Vec<ObligationEvidenceSeal>> =
            (0..count).map(|_| Vec::new()).collect();
        let mut changed_seals: Vec<(u32, ObligationEvidenceSeal)> = Vec::new();
        let mut dropped_seals: Vec<ObligationEvidenceSeal> = Vec::new();
        for seal in seals {
            let slot = usize::try_from(seal.machine.get() - 1).unwrap_or(usize::MAX);
            if slot < count {
                if changed_machines.get(slot).copied() == Some(false) {
                    seals_by_slot[slot].push(seal);
                } else {
                    changed_seals
                        .push((u32::try_from(slot).expect("machine slot fits in u32"), seal));
                }
            } else {
                dropped_seals.push(seal);
            }
        }
        drop(dropped_seals);
        changed_seals.sort_by_key(|(slot, _)| *slot);
        let mut seal_ranges: Vec<(u32, u32)> = vec![(0, 0); count];
        let mut machine_seals: Vec<ObligationEvidenceSeal> =
            Vec::with_capacity(changed_seals.len());
        for (slot_u32, seal) in changed_seals {
            let slot = slot_u32 as usize;
            let pos = u32::try_from(machine_seals.len()).expect("seal index fits in u32");
            let range = &mut seal_ranges[slot];
            if range.0 == range.1 {
                range.0 = pos;
            }
            machine_seals.push(seal);
            range.1 = pos + 1;
        }
        let mut facts_by_slot: Option<Vec<checked_program::CheckedSemanticFacts>> =
            semantic_facts.as_ref().map(|_| {
                (0..count)
                    .map(|_| checked_program::CheckedSemanticFacts::default())
                    .collect()
            });
        if let (Some(all_facts), Some(by_slot)) = (semantic_facts, facts_by_slot.as_mut()) {
            for fact in all_facts.facts {
                let slot = usize::try_from(fact.machine.get() - 1).unwrap_or(usize::MAX);
                if slot < count && changed_machines.get(slot).copied() == Some(false) {
                    by_slot[slot].facts.push(fact);
                }
            }
            for unresolved in all_facts.unresolved {
                let slot = usize::try_from(unresolved.machine.get() - 1).unwrap_or(usize::MAX);
                if slot < count && changed_machines.get(slot).copied() == Some(false) {
                    by_slot[slot].unresolved.push(unresolved);
                }
            }
            for withheld in all_facts.withheld_guarantees {
                let slot = usize::try_from(withheld.machine.get() - 1).unwrap_or(usize::MAX);
                if slot < count && changed_machines.get(slot).copied() == Some(false) {
                    by_slot[slot].withheld_guarantees.push(withheld);
                }
            }
        }
        let mut discharge_by_slot: Vec<Option<MachineDischarge>> =
            (0..count).map(|_| None).collect();
        for (machine_id, machine_discharge) in discharge.machines.into_rows() {
            let slot = usize::try_from(machine_id.get() - 1).unwrap_or(usize::MAX);
            if let Some(target) = discharge_by_slot.get_mut(slot) {
                *target = Some(machine_discharge);
            }
        }
        let mut facts_iter = facts_by_slot.map(Vec::into_iter);
        let slots = snapshots
            .slots
            .into_iter()
            .zip(discharge_by_slot)
            .zip(seals_by_slot)
            .zip(seal_ranges)
            .enumerate()
            .map(
                |(slot, (((captured, maybe_discharge), slot_seals), (seals_start, seals_end)))| {
                    let slot_facts = facts_iter.as_mut().and_then(Iterator::next);
                    let machine_changed = changed_machines.get(slot).copied() == Some(true);
                    let machine_unchanged = changed_machines.get(slot).copied() == Some(false);
                    let cfg_unchanged = changed_cfg_or_non_scalar.get(slot).copied() == Some(false);
                    let structure_changed = changed_structure.get(slot).copied() == Some(true);
                    let structure_unchanged = changed_structure.get(slot).copied() == Some(false);
                    let scalar_op_changed =
                        changed_storage_scalar_operand.get(slot).copied() == Some(true);
                    let runtime_index = has_runtime_index.get(slot).copied() == Some(true);
                    let no_runtime_index = has_runtime_index.get(slot).copied() == Some(false);
                    let mut flags = 0u8;
                    if machine_changed {
                        flags |= REUSE_FLAG_CHANGED_MACHINE;
                    }
                    if structure_changed {
                        flags |= REUSE_FLAG_CHANGED_STRUCTURE;
                    }
                    if scalar_op_changed {
                        flags |= REUSE_FLAG_CHANGED_STORAGE_SCALAR_OPERAND;
                    }
                    if runtime_index {
                        flags |= REUSE_FLAG_HAS_RUNTIME_INDEX;
                    }
                    if machine_changed
                        && structure_unchanged
                        && cfg_unchanged
                        && no_runtime_index
                        && let Some(taken) = &maybe_discharge
                        && taken.conflicts.is_empty()
                        && taken.verdicts.values().all(Result::is_ok)
                    {
                        flags |= REUSE_FLAG_LOANS_REUSABLE;
                    }
                    let entry = if machine_unchanged
                        && let Some(snapshot) = captured.machine
                        && let Some(mut taken) = maybe_discharge
                    {
                        // Pass 2 never materializes source warnings; release any deferred handle.
                        taken.branch_warnings = branch_warnings::Deferred::default();
                        let all_ok = taken.verdicts.values().all(Result::is_ok)
                            && taken.uses.iter().all(|used| used.verdict.is_ok())
                            && taken.windows.iter().all(|window| window.verdict.is_ok())
                            && taken.conflicts.is_empty();
                        all_ok.then_some(PassOneMachineEntry {
                            snapshot,
                            discharge: taken,
                            seals: slot_seals,
                            facts: slot_facts,
                        })
                    } else {
                        None
                    };
                    let affine = if machine_unchanged || (cfg_unchanged && no_runtime_index) {
                        captured.affine
                    } else {
                        None
                    };
                    PassOneReuseSlot {
                        flags,
                        seals_start,
                        seals_end,
                        pending: std::sync::Mutex::new(PassOneReusePending { entry, affine }),
                        hints: captured.hints,
                        structure: structure_unchanged.then_some(captured.structure).flatten(),
                        body_storage: cfg_unchanged.then_some(captured.body_storage).flatten(),
                    }
                },
            )
            .collect();
        Self {
            changed_cfg_or_non_scalar: std::sync::Arc::from(changed_cfg_or_non_scalar),
            slots,
            machine_seals: std::sync::Arc::from(machine_seals),
        }
    }
}

pub(crate) enum PassOneDischargeReuse<'a> {
    None,
    Capture(&'a mut Option<PassOneSnapshots>),
    Reuse(&'a PassOneMachineReuse),
}

pub(crate) fn compute_affected_by_cfg_change(
    module: &TerminalModule,
    checking: &terminal_check_tables::CheckTables,
    changed_cfg_or_non_scalar: &[bool],
) -> Vec<bool> {
    let count = module.machines.len();
    let any_changed = changed_cfg_or_non_scalar.iter().any(|&flag| flag);
    let mut affected = vec![false; count];
    if !any_changed {
        return affected;
    }
    let mut queue: Vec<usize> = Vec::new();
    let mut edges: Vec<(u32, u32)> = Vec::new();
    for (slot, flag) in changed_cfg_or_non_scalar.iter().copied().enumerate() {
        if slot < count && flag {
            affected[slot] = true;
            queue.push(slot);
        }
    }
    for (caller_id, tables) in checking.machines.iter() {
        let caller_slot = usize::try_from(caller_id.get() - 1).unwrap_or(usize::MAX);
        if caller_slot >= count {
            continue;
        }
        let mut has_dynamic_call = false;
        for invocation in tables.invocations.values() {
            match invocation.callee {
                Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(
                    callee_id,
                )) => {
                    let callee_slot = usize::try_from(callee_id.get() - 1).unwrap_or(usize::MAX);
                    if callee_slot < count {
                        edges.push((callee_slot as u32, caller_slot as u32));
                    } else {
                        has_dynamic_call = true;
                    }
                }
                Callee::Declared(semantic_vocabulary::TargetMachineCallable::Boundary(_))
                | Callee::Selected { .. } => {}
            }
        }
        if has_dynamic_call && !affected[caller_slot] {
            affected[caller_slot] = true;
            queue.push(caller_slot);
        }
    }
    let mut reverse_builder = arena::CsrBuilder::new(count as u32);
    for &(callee_slot, _) in &edges {
        reverse_builder
            .count(callee_slot)
            .expect("reverse caller count");
    }
    let mut reverse_fill = reverse_builder
        .start_fill::<u32>()
        .expect("reverse caller fill");
    for &(callee_slot, caller_slot) in &edges {
        reverse_fill
            .push(callee_slot, caller_slot)
            .expect("reverse caller push");
    }
    let reverse_callers = reverse_fill.finish().expect("reverse caller csr");
    while let Some(callee_slot) = queue.pop() {
        for &caller_slot_u32 in reverse_callers.row(callee_slot as u32) {
            let caller_slot = caller_slot_u32 as usize;
            if !affected[caller_slot] {
                affected[caller_slot] = true;
                queue.push(caller_slot);
            }
        }
    }
    affected
}

fn claims_summary_for_machine(
    verified: Option<&VerifiedAffine>,
    id: MachineId,
) -> (bool, usize, usize) {
    let Some(verified) = verified else {
        return (false, 0, 0);
    };
    let claims = &verified.claims;
    let direct_slot = (id.get() as usize).wrapping_sub(1);
    let row = if let Some((machine, row)) = claims.get(direct_slot)
        && *machine == id
    {
        Some(row)
    } else {
        claims
            .binary_search_by_key(&id, |(machine, _)| *machine)
            .ok()
            .map(|claim_index| &claims[claim_index].1)
    };
    match row {
        Some(Ok(plan)) => (true, plan.entry_claims.len(), plan.block_entry_claims.len()),
        Some(Err(_)) | None => (false, 0, 0),
    }
}

fn release_accepted_machine_tables(
    tables: &mut MachineTables,
    retention: DischargeRetention,
    has_branches: bool,
) {
    if let DischargeRetention::ReleaseProofEvidence {
        retain_branch_warnings,
        eager_branch_warnings,
        ..
    } = retention
        && (!retain_branch_warnings || !has_branches || eager_branch_warnings)
    {
        tables.knowledge = Default::default();
        tables.propositions = Default::default();
        tables.places = Default::default();
        tables.roots = Default::default();
        if !tables
            .invocations
            .values()
            .any(|call| matches!(call.callee, Callee::Selected { .. }))
        {
            tables.values = Default::default();
        }
        tables.edges = Default::default();
        tables.collection_contracts = Default::default();
        tables.erased_field_terms = Vec::new();
        tables.mutable_omission_constructions = Vec::new();
        tables.mutable_omission_stores = Vec::new();
        tables.omitted_field_initializations = Vec::new();
        tables.omission_scope_exits = Vec::new();
        tables.quotient_soundness = Vec::new();
        tables.applied_operations = Vec::new();
        tables.restated_ensures = Vec::new();
        tables.realized_guarantees = Vec::new();
        tables.record_index_equalities = Vec::new();
        tables.index_arguments = None;
        tables.crash_summaries = Default::default();
        tables.forwarded_suppliers = Vec::new();
    }
}

/// Proof evidence the kernel accepted for one check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Evidence {
    /// Goal the kernel checked over this machine's values.
    pub goal: Proposition,
    /// Knowledge rows passed as proof evidence assumptions, by index.
    pub assumptions: std::sync::Arc<[KnowledgeId]>,
    /// Program-point semantic axioms, in proof evidence order. Verification appends
    /// intrinsic bounds of the consumer's goal after these rows.
    pub axioms: std::sync::Arc<[KnowledgeId]>,
    pub proof_evidence: ProofEvidenceEnvelope,
    /// Kernel acceptance result, including whether the math core checked the
    /// proof evidence or refused an unsupported rule family.
    pub fact: AcceptedFact,
}

/// Check against scalar applications in the selected target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetCondition {
    Predicate(terminal_psi::ScalarPredicateCondition),
    Range(terminal_semantics::TargetScalarRange),
}

/// Generic identity proof reused for a specialized record index goal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecializedIndex {
    pub generic: equality::Judgment,
    pub goal: semantic_vocabulary::ClauseIdentity,
}

/// Conjunction combining typed declaration identities with scalar or structural
/// clauses proved by proof evidence records.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MixedConjunction {
    pub proof_evidence: std::sync::Arc<[Evidence]>,
    pub identities: std::sync::Arc<[equality::Judgment]>,
}

/// How the checker proved one requirement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Discharged {
    /// Dataflow across all reaching edges proved this nominal membership.
    RetainedMembership,
    /// Typed source `Identity` checked against its mathematical term.
    Identity(std::sync::Arc<equality::Judgment>),
    /// The proof evidence proves the generic equality. The checker verified that
    /// substituting this machine's static arguments yields the concrete goal.
    SpecializedIndex(std::sync::Arc<SpecializedIndex>),
    /// Conjunction of same-type integer comparisons proved by operand identity.
    Identities(std::sync::Arc<[equality::Judgment]>),
    /// Conjunction combining typed declaration identities with scalar or
    /// structural clauses proved by proof evidence records.
    MixedConjunction(std::sync::Arc<MixedConjunction>),
    /// The result conserves the declared projection of every listed owned entry claim on all normal returns.
    ConservedContent(std::sync::Arc<[semantic_vocabulary::ClaimId]>),
    /// Proof evidence accepted by the kernel.
    ProofEvidence(std::sync::Arc<Evidence>),
    /// A `NormalGuarantee` of a theorem over value-indexed data. The theorem's
    /// body is an induction over erased evidence that never runs; the math
    /// signature proves the clause for all formal values and the kernel checks
    /// it (`laws::prove_family`). Callers import this clause by citing the
    /// theorem (`wiki/spec/proofs/contracts.md`, "Citation and induction": "An
    /// ordinary statement call cites a checked theorem. Establish its
    /// `requires` under exact operand substitution before importing its
    /// `ensures`").
    Law(std::sync::Arc<laws::LawJudgment>),
    /// Ground prerequisite still needed in its concrete target closure.
    TargetCondition(std::sync::Arc<TargetCondition>),
    /// A `PublishedGuarantee` whose `NormalGuarantee` on every normal return
    /// edge has a proof evidence record (listed here). Empty when the machine has no
    /// normal return, where the clause holds vacuously.
    EveryExit(std::sync::Arc<[ObligationId]>),
    /// A `DataDomain` clause that a store or zero-initialization did not prove,
    /// with the refusal reason: the write opens an invariant window
    /// (`wiki/spec/language/dependent_values.md`, "Invariant windows": "A write
    /// known to preserve the default domain keeps it established. Otherwise the
    /// write opens a window on the place, whose actual new contents remain
    /// available to ordinary flow reasoning. The domain must be proved again at
    /// the next consumption point"). This is neither a refusal nor a proof.
    /// Every consumption point reached while the window is open must prove the
    /// clause and records its verdict in `MachineDischarge::windows` under this
    /// check's ID.
    ///
    /// Zero-initializing storage (`let x: T;`) when zero fails the clause opens
    /// the same window: "Zeroing storage is permitted independently of
    /// establishing a value." and "If zero satisfies the default domain, the
    /// value is zero-constructible. Otherwise the type is gated: construction
    /// or checked qualification must establish the domain before observation."
    Window(std::sync::Arc<Refusal>),
    /// A `DataDomain` clause on a store that writes no storage the clause
    /// reads (`Storage::untouched`): the clause stays true, so the store
    /// neither opens nor closes a window (dependent_values.md: "A write known
    /// to preserve the default domain keeps it established."). Structural check
    /// with no proof evidence.
    Preserved,
    /// A valid `Loan`: no other loan in the call conflicts with it, and any
    /// reborrow asks for no more access than its parent (`places::loans`).
    /// loans.md: "Loan descent, access attenuation, temporal containment and
    /// restoration are resource judgments. Logical facts cannot create,
    /// amplify, transfer, extend, return, consume or duplicate authority."
    /// Structural check with no proof evidence; the loan ends when its call returns.
    Lent,
    /// Canonical finite integer relation and its authenticated private bindings.
    /// Each internal edge comparison has its own kernel proof evidence; no `Truth`
    /// proposition stands in for well-foundedness.
    FiniteIntegerRanking(std::sync::Arc<FiniteIntegerRanking>),
    /// Proved obligation whose heavyweight `Evidence` / proof tree was already
    /// sealed (when required) and released eagerly after machine verification.
    Verified,
}

#[cfg(any(test, feature = "test-support"))]
impl Discharged {
    pub fn proof_evidence(&self) -> Option<&Evidence> {
        match self {
            Self::ProofEvidence(evidence) => Some(evidence.as_ref()),
            Self::MixedConjunction(mixed) => mixed.proof_evidence.first(),
            Self::SpecializedIndex(_)
            | Self::Identity(_)
            | Self::Identities(_)
            | Self::Law(_)
            | Self::ConservedContent(_)
            | Self::TargetCondition(_)
            | Self::EveryExit(_)
            | Self::Window(_)
            | Self::Preserved
            | Self::Lent
            | Self::RetainedMembership
            | Self::FiniteIntegerRanking(_)
            | Self::Verified => None,
        }
    }
}

/// Consumption point reached by an open invariant window, and whether the
/// clause was re-proved there. dependent_values.md: "The domain must be proved
/// again at the next consumption point" and "An unclosed window rejects with
/// both the opening write or storage cast and the failing consumption point."
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WindowUse {
    /// The `DataDomain` check left unproved by the opening write
    /// (`Discharged::Window`); identifies both the window and its proof evidence.
    pub opened_by: ObligationId,
    /// Consumption site: the operation, or the terminator's edge or block.
    pub at: Construct,
    /// Kernel verdict on the clause for the place's contents at this use.
    /// `Err(Unproved)` if a store opened the window, or `Err(Unestablished)`
    /// if zero-initialization did; either rejects the program.
    pub verdict: Checked<Evidence>,
}

/// Operation or terminator that reads storage, and whether that storage is
/// initialized there. This structural check has no obligation row, so its
/// verdicts sit beside the proof checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StorageUse {
    /// The operation, or for a terminator its edge.
    pub at: Construct,
    /// `Err(Unestablished)` if any path reaches the read with an uninitialized
    /// scalar leaf; rejects the program.
    pub verdict: Checked<()>,
}

/// Checking result for one machine.
#[derive(Debug)]
pub struct MachineDischarge {
    /// One verdict per proof check, indexed by `ObligationId`.
    pub verdicts: IdTable<ObligationId, Checked<Discharged>>,
    /// One verdict per storage read, in block and operation order (terminator last).
    pub uses: Vec<StorageUse>,
    /// One verdict per consumption point reached by an open invariant window,
    /// in block and operation order.
    pub windows: Vec<WindowUse>,
    /// Joins where some arrival could not prove the inferred predicate. Those
    /// joins drop inferred facts while keeping any declared predicate (`joins`).
    #[cfg(any(test, feature = "test-support"))]
    pub weakened_joins: Vec<BlockId>,
    /// Conflicting loans and what each conflicts with (their verdicts are `Conflict`).
    pub conflicts: Vec<places::ConflictingLoan>,
    /// Validated order counterexamples for unproved order checks, formatted
    /// with source names during diagnostic rendering.
    pub(crate) counterexamples: Vec<(ObligationId, prove::OrderCounterexample)>,
    /// Deferred warning inputs used only for accepted diagnostics; they never
    /// affect mandatory proofs or storage/loan checks.
    pub(crate) branch_warnings: branch_warnings::Deferred,
    /// Pass 1 `OperationSafety` seals reused in Pass 2 after verifying identical
    /// context, goal, and live Pass 2 premises.
    pub(crate) reused_seals: Vec<ObligationEvidenceSeal>,
}

/// Authored transition arm whose condition contradicts consistent incoming
/// facts (`wiki/spec/language/state_contracts.md`, "Unreachable branches": "A
/// checked contradiction between valid premises can establish that a
/// particular arrival is impossible", and "issue an unreachable-branch warning
/// when an authored branch contradicts its machine's entry contract or
/// established source facts"). `premises` lists the facts cited by the
/// refutation in authored order (excluding the branch condition itself); it
/// need not be minimal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImpossibleArm {
    pub block: BlockId,
    pub premises: std::sync::Arc<[Justification]>,
}

#[cfg(any(test, feature = "test-support"))]
impl MachineDischarge {
    /// Uninitialized storage reads; each rejects the program, like an `Unproved` check.
    pub fn unestablished(&self) -> impl Iterator<Item = &Refusal> {
        self.uses
            .iter()
            .filter_map(|used| used.verdict.as_ref().err())
    }
}

#[derive(Debug, Default)]
pub struct Discharge {
    pub machines: IdTable<MachineId, MachineDischarge>, // One discharge result per machine in the module.
    pub(crate) seals: Vec<ObligationEvidenceSeal>, // Eagerly sealed operation/collection proofs when ReleaseProofEvidence::seal_operations is set.
    pub(crate) semantic_facts: Option<checked_program::CheckedSemanticFacts>, // Populated when boundary fact accounting is enabled.
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum DischargeRetention {
    RetainAll,
    ReleaseProofEvidence {
        seal_operations: bool,
        retain_branch_warnings: bool,
        eager_branch_warnings: bool,
        fact_accounting: crate::FactAccountingMode,
    },
}

impl DischargeRetention {
    pub(crate) const fn retains_branch_warnings(self) -> bool {
        match self {
            Self::RetainAll => true,
            Self::ReleaseProofEvidence {
                retain_branch_warnings,
                ..
            } => retain_branch_warnings,
        }
    }
}

impl Discharge {
    /// Frees proof verdicts, storage/window checks, conflicts, and
    /// counterexamples after acceptance and seal extraction. Keeps only
    /// deferred branch-warning inputs for `AcceptedAdvisories`.
    /// Moves deferred branch-warning handles out of each machine so Pass 1
    /// advisories can materialize concurrently with optimization and Pass 2
    /// while `PassOneMachineReuse::build` consumes the remaining discharge.
    pub(crate) fn take_branch_warnings(&mut self) -> IdTable<MachineId, branch_warnings::Deferred> {
        let mut warnings = IdTable::default();
        for (_, machine) in self.machines.iter_mut() {
            warnings.push(std::mem::take(&mut machine.branch_warnings));
        }
        warnings
    }

    pub(crate) fn release_accepted_proofs(&mut self) {
        self.seals = Vec::new();
        for (_, machine) in self.machines.iter_mut() {
            machine.verdicts = IdTable::default();
            machine.uses = Vec::new();
            machine.windows = Vec::new();
            #[cfg(any(test, feature = "test-support"))]
            {
                machine.weakened_joins = Vec::new();
            }
            machine.conflicts = Vec::new();
            machine.counterexamples = Vec::new();
        }
    }

    /// Returns one seal per proved `OperationSafety` check and per proved
    /// `CollectionRequirement` that owns a Terminal Psi indexing/range check
    /// (`terminal_obligation == Some(obligation)`). Publication saves these
    /// seals with their full proof evidence records in `ObligationEvidenceSeal`.
    pub fn operation_seals(
        &self,
        elaboration: &Elaboration,
    ) -> Checked<Vec<ObligationEvidenceSeal>> {
        enum SealWork<'a> {
            OperationSafety {
                machine: MachineId,
                tables: &'a MachineTables,
                obligation: ObligationId,
                evidence: &'a Evidence,
            },
            CollectionRequirement {
                machine: MachineId,
                tables: &'a MachineTables,
                lowered: &'a TerminalMachine,
                obligation: ObligationId,
                site: terminal_check_tables::obligations::ExecutionSite,
                evidence: &'a Evidence,
            },
        }

        let mut work = Vec::new();
        for (machine, result) in self.machines.iter() {
            let tables = terminal_check_tables::row(
                &elaboration.tables.machines,
                machine,
                machine,
                Construct::Machine,
            )?;
            let lowered = terminal_machine(&elaboration.module.machines, machine, machine)?;
            for (obligation, verdict) in result.verdicts.iter() {
                let Ok(Discharged::ProofEvidence(evidence)) = verdict else {
                    continue;
                };
                let row = terminal_check_tables::row(
                    &tables.obligations,
                    obligation,
                    machine,
                    Construct::Obligation(obligation),
                )?;
                match row.kind {
                    ObligationKind::OperationSafety { .. } => {
                        work.push(SealWork::OperationSafety {
                            machine,
                            tables,
                            obligation,
                            evidence,
                        });
                    }
                    ObligationKind::CollectionRequirement { contract, .. } => {
                        let contract_row = terminal_check_tables::row(
                            &tables.collection_contracts,
                            contract,
                            machine,
                            Construct::Obligation(obligation),
                        )?;
                        if contract_row.terminal_obligation != Some(obligation) {
                            continue;
                        }
                        work.push(SealWork::CollectionRequirement {
                            machine,
                            tables,
                            lowered,
                            obligation,
                            site: contract_row.site,
                            evidence,
                        });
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
                    | ObligationKind::RankComparison { .. } => continue,
                }
            }
        }

        let max_collection_machine_slot = work
            .iter()
            .filter_map(|item| match item {
                SealWork::CollectionRequirement { machine, .. } => {
                    usize::try_from(machine.get() - 1).ok()
                }
                SealWork::OperationSafety { .. } => None,
            })
            .max();
        let mut collection_lookups: Vec<Option<CollectionSealLookup>> = max_collection_machine_slot
            .map_or_else(Vec::new, |max_slot| (0..=max_slot).map(|_| None).collect());
        for item in &work {
            if let SealWork::CollectionRequirement {
                machine,
                tables,
                lowered,
                ..
            } = item
            {
                let slot = usize::try_from(machine.get() - 1).expect("bounded machine id");
                if collection_lookups[slot].is_none() {
                    collection_lookups[slot] = Some(CollectionSealLookup::new(tables, lowered));
                }
            }
        }
        let type_index = (!collection_lookups.is_empty()).then(|| {
            terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
                &elaboration.module.types.structural_types,
            )
        });

        let build_seal = |item: SealWork<'_>| -> Checked<ObligationEvidenceSeal> {
            let (machine, tables, obligation, evidence, sealed_goal, mut sealed_proof_evidence) =
                match item {
                    SealWork::OperationSafety {
                        machine,
                        tables,
                        obligation,
                        evidence,
                    } => (
                        machine,
                        tables,
                        obligation,
                        evidence,
                        evidence.goal.clone(),
                        evidence.proof_evidence.clone(),
                    ),
                    SealWork::CollectionRequirement {
                        machine,
                        tables,
                        lowered,
                        obligation,
                        site,
                        evidence,
                    } => {
                        let machine_slot =
                            usize::try_from(machine.get() - 1).expect("bounded machine id");
                        let collection_lookup = collection_lookups[machine_slot]
                            .as_ref()
                            .expect("collection requirement builds machine lookup");
                        let canonical = canonical_collection_bound(
                            &elaboration.module,
                            type_index
                                .as_ref()
                                .expect("collection requirement builds type index"),
                            lowered,
                            collection_lookup,
                            machine,
                            site,
                            obligation,
                        )?;
                        let proof =
                        project_proof(&evidence.proof_evidence.proof, &canonical).ok_or_else(
                            || {
                                refusal(
                                    RefusalReason::ForeignIdentity,
                                    machine,
                                    Construct::Obligation(obligation),
                                    "collection requirement proof does not cover its terminal bound",
                                )
                            },
                        )?;
                        let mut proof_evidence = evidence.proof_evidence.clone();
                        proof_evidence.proof = proof;
                        (
                            machine,
                            tables,
                            obligation,
                            evidence,
                            canonical,
                            proof_evidence,
                        )
                    }
                };
            // The published proof has its own premise ordinals. Compact rows
            // after projection and before resolving propositions so unreferenced
            // hypotheses are never materialized for the seal.
            let (assumption_rows, axiom_rows) = verification::compact_premise_rows(
                &mut sealed_proof_evidence,
                &evidence.assumptions,
                &evidence.axioms,
            );
            let resolve = |rows: &[KnowledgeId]| {
                rows.iter()
                    .map(|row| {
                        knowledge_proposition(tables, *row).ok_or_else(|| {
                            refusal(
                                RefusalReason::ForeignIdentity,
                                machine,
                                Construct::Obligation(obligation),
                                "evidence cites a knowledge row with no proposition",
                            )
                        })
                    })
                    .collect::<Checked<Vec<_>>>()
            };
            let assumptions = resolve(&assumption_rows)?;
            let axioms = resolve(&axiom_rows)?;
            let axioms = formed_observation_axioms(&sealed_goal, axioms).into_owned();
            ObligationEvidenceSeal::seal(
                machine,
                obligation,
                sealed_goal,
                assumptions,
                axioms,
                sealed_proof_evidence,
            )
            .map_err(|error| Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(
                    machine,
                    Construct::Obligation(obligation),
                ),
                source_span: None,
                detail: format!("evidence encoding {error:?}").into_boxed_str(),
                obligation: None,
            })
        };

        work.into_iter().map(build_seal).collect()
    }
}

fn build_machine_seals(
    module: &TerminalModule,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    lowered: &TerminalMachine,
    machine: MachineId,
    tables: &MachineTables,
    result: &mut MachineDischarge,
) -> Checked<Vec<ObligationEvidenceSeal>> {
    enum MachineSealWork {
        OperationSafety {
            obligation: ObligationId,
            evidence: Evidence,
        },
        CollectionRequirement {
            obligation: ObligationId,
            site: terminal_check_tables::obligations::ExecutionSite,
            evidence: Evidence,
        },
    }

    let mut seal_items = Vec::new();
    let mut needs_collection_lookup = false;
    for (obligation, verdict) in result.verdicts.iter_mut() {
        if !matches!(verdict, Ok(Discharged::ProofEvidence(_))) {
            continue;
        }
        let row = terminal_check_tables::row(
            &tables.obligations,
            obligation,
            machine,
            Construct::Obligation(obligation),
        )?;
        match row.kind {
            ObligationKind::OperationSafety { .. } => {
                let Ok(Discharged::ProofEvidence(evidence)) =
                    std::mem::replace(verdict, Ok(Discharged::Verified))
                else {
                    unreachable!("checked ProofEvidence above");
                };
                seal_items.push(MachineSealWork::OperationSafety {
                    obligation,
                    evidence: std::sync::Arc::unwrap_or_clone(evidence),
                });
            }
            ObligationKind::CollectionRequirement { contract, .. } => {
                let contract_row = terminal_check_tables::row(
                    &tables.collection_contracts,
                    contract,
                    machine,
                    Construct::Obligation(obligation),
                )?;
                if contract_row.terminal_obligation != Some(obligation) {
                    continue;
                }
                let Ok(Discharged::ProofEvidence(evidence)) =
                    std::mem::replace(verdict, Ok(Discharged::Verified))
                else {
                    unreachable!("checked ProofEvidence above");
                };
                needs_collection_lookup = true;
                seal_items.push(MachineSealWork::CollectionRequirement {
                    obligation,
                    site: contract_row.site,
                    evidence: std::sync::Arc::unwrap_or_clone(evidence),
                });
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
            | ObligationKind::RankComparison { .. } => continue,
        }
    }

    let collection_lookup =
        needs_collection_lookup.then(|| CollectionSealLookup::new(tables, lowered));

    let build_seal = |item: MachineSealWork| -> Checked<ObligationEvidenceSeal> {
        let (obligation, assumption_ids, axiom_ids, sealed_goal, mut sealed_proof_evidence) =
            match item {
                MachineSealWork::OperationSafety {
                    obligation,
                    evidence,
                } => (
                    obligation,
                    evidence.assumptions,
                    evidence.axioms,
                    evidence.goal,
                    evidence.proof_evidence,
                ),
                MachineSealWork::CollectionRequirement {
                    obligation,
                    site,
                    evidence,
                } => {
                    let lookup = collection_lookup
                        .as_ref()
                        .expect("collection requirement builds machine lookup");
                    let canonical = canonical_collection_bound(
                        module, type_index, lowered, lookup, machine, site, obligation,
                    )?;
                    let proof = project_proof(&evidence.proof_evidence.proof, &canonical)
                        .ok_or_else(|| {
                            refusal(
                                RefusalReason::ForeignIdentity,
                                machine,
                                Construct::Obligation(obligation),
                                "collection requirement proof does not cover its terminal bound",
                            )
                        })?;
                    let mut proof_evidence = evidence.proof_evidence;
                    proof_evidence.proof = proof;
                    (
                        obligation,
                        evidence.assumptions,
                        evidence.axioms,
                        canonical,
                        proof_evidence,
                    )
                }
            };
        let (assumption_rows, axiom_rows) = verification::compact_premise_rows(
            &mut sealed_proof_evidence,
            &assumption_ids,
            &axiom_ids,
        );
        let resolve = |rows: &[KnowledgeId]| {
            rows.iter()
                .map(|row| {
                    knowledge_proposition(tables, *row).ok_or_else(|| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            machine,
                            Construct::Obligation(obligation),
                            "evidence cites a knowledge row with no proposition",
                        )
                    })
                })
                .collect::<Checked<Vec<_>>>()
        };
        let assumptions = resolve(&assumption_rows)?;
        let axioms = resolve(&axiom_rows)?;
        let axioms = formed_observation_axioms(&sealed_goal, axioms).into_owned();
        ObligationEvidenceSeal::seal(
            machine,
            obligation,
            sealed_goal,
            assumptions,
            axioms,
            sealed_proof_evidence,
        )
        .map_err(|error| Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: terminal_check_tables::RefusalSite::Machine(
                machine,
                Construct::Obligation(obligation),
            ),
            source_span: None,
            detail: format!("evidence encoding {error:?}").into_boxed_str(),
            obligation: None,
        })
    };

    let mut built: Vec<ObligationEvidenceSeal> = seal_items
        .into_iter()
        .map(build_seal)
        .collect::<Checked<Vec<_>>>()?;
    if !result.reused_seals.is_empty() {
        built.append(&mut result.reused_seals);
        if built.len() > 1 && !built.is_sorted_by_key(|seal| seal.obligation) {
            built.sort_unstable_by_key(|seal| seal.obligation);
        }
    }
    Ok(built)
}

fn release_machine_proof_evidence(result: &mut MachineDischarge) {
    for (_, verdict) in result.verdicts.iter_mut() {
        let replace = matches!(
            verdict,
            Ok(Discharged::ProofEvidence(_)
                | Discharged::MixedConjunction(_)
                | Discharged::Law(_)
                | Discharged::SpecializedIndex(_)
                | Discharged::Identity(_)
                | Discharged::Identities(_)
                | Discharged::EveryExit(_)
                | Discharged::Window(_)
                | Discharged::ConservedContent(_)
                | Discharged::Preserved
                | Discharged::Lent
                | Discharged::RetainedMembership)
        );
        if replace {
            *verdict = Ok(Discharged::Verified);
        }
    }
}

/// Derive a kernel-valid proof of `target` from an accepted `node` in O(depth)
/// without repeating proof search, using direct subproof extraction or
/// conjunction elimination/introduction.
fn project_proof(
    node: &proof_admission::ProofNode,
    target: &Proposition,
) -> Option<proof_admission::ProofNode> {
    use proof_admission::{PrimitiveJudgment, ProofNode, ProofRule};
    if node.conclusion == *target {
        return Some(node.clone());
    }
    if *target == Proposition::Truth {
        return Some(ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
        });
    }
    if let Proposition::Conjunction(parts) = &node.conclusion {
        if let ProofRule::ConjunctionIntroduction(subproofs) = &node.rule
            && subproofs.len() == parts.len()
        {
            for subproof in subproofs {
                if let Some(found) = project_proof(subproof, target) {
                    return Some(found);
                }
            }
        }
        for (conjunct, part) in parts.iter().enumerate() {
            let eliminated = ProofNode {
                conclusion: part.clone(),
                rule: ProofRule::ConjunctionElimination {
                    conjunction: std::sync::Arc::new(node.clone()),
                    conjunct,
                },
            };
            if let Some(found) = project_proof(&eliminated, target) {
                return Some(found);
            }
        }
    }
    if let Proposition::Conjunction(needed) = target {
        let mut proofs = Vec::with_capacity(needed.len());
        for part in needed {
            proofs.push(std::sync::Arc::new(project_proof(node, part)?));
        }
        return Some(ProofNode {
            conclusion: target.clone(),
            rule: ProofRule::ConjunctionIntroduction(proofs),
        });
    }
    None
}

/// Per-machine lookup tables built lazily when sealing `CollectionRequirement`
/// obligations so each seal resolves its operation, block, and value types in O(1).
struct CollectionSealLookup {
    scalar_types: IdTable<ValueId, semantic_vocabulary::ScalarType>, // Dense value -> ScalarType mirror of tables.values.
    operation_locations: std::sync::Arc<[Option<(usize, usize)>]>, // OperationId - 1 -> (block_index, operation_index).
    block_locations: std::sync::Arc<[Option<usize>]>,              // BlockId - 1 -> block_index.
}

impl CollectionSealLookup {
    fn new(tables: &MachineTables, lowered: &TerminalMachine) -> Self {
        let mut scalar_types = IdTable::default();
        for (_, value_row) in tables.values.iter() {
            scalar_types.push(value_row.scalar_type);
        }
        let max_block_slot = lowered
            .blocks
            .iter()
            .filter_map(|block| usize::try_from(block.id.get() - 1).ok())
            .max();
        let max_operation_slot = lowered
            .blocks
            .iter()
            .flat_map(|block| block.operations.iter())
            .filter_map(|operation| usize::try_from(operation.id.get() - 1).ok())
            .max();
        let mut block_locations = vec![None; max_block_slot.map_or(0, |slot| slot + 1)];
        let mut operation_locations = vec![None; max_operation_slot.map_or(0, |slot| slot + 1)];
        for (block_index, block) in lowered.blocks.iter().enumerate() {
            if let Ok(block_slot) = usize::try_from(block.id.get() - 1) {
                block_locations[block_slot] = Some(block_index);
            }
            for (operation_index, operation) in block.operations.iter().enumerate() {
                if let Ok(operation_slot) = usize::try_from(operation.id.get() - 1) {
                    operation_locations[operation_slot] = Some((block_index, operation_index));
                }
            }
        }
        Self {
            scalar_types,
            operation_locations: std::sync::Arc::from(operation_locations),
            block_locations: std::sync::Arc::from(block_locations),
        }
    }

    fn operation_location(
        &self,
        operation_id: semantic_vocabulary::OperationId,
    ) -> Option<(usize, usize)> {
        let operation_slot = usize::try_from(operation_id.get() - 1).ok()?;
        *self.operation_locations.get(operation_slot)?
    }

    fn block_location(&self, block_id: BlockId) -> Option<usize> {
        let block_slot = usize::try_from(block_id.get() - 1).ok()?;
        *self.block_locations.get(block_slot)?
    }
}

/// Reconstruct the canonical Terminal Psi bound goal for a published
/// `CollectionRequirement` seal.
fn canonical_collection_bound(
    module: &TerminalModule,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    lowered: &TerminalMachine,
    lookup: &CollectionSealLookup,
    machine: MachineId,
    site: terminal_check_tables::obligations::ExecutionSite,
    obligation: ObligationId,
) -> Checked<Proposition> {
    use terminal_check_tables::obligations::ExecutionSite;
    let concerns = Construct::Obligation(obligation);
    let foreign = |detail: &str| refusal(RefusalReason::ForeignIdentity, machine, concerns, detail);
    let (projections, preceding) = match site {
        ExecutionSite::Operation(operation_id) => {
            let Some((block_index, operation_index)) = lookup.operation_location(operation_id)
            else {
                return Err(foreign("collection requirement names no operation"));
            };
            let block = &lowered.blocks[block_index];
            let operation = &block.operations[operation_index];
            if let Some((owned, goal)) =
                terminal_semantics::operation_safety_goal(operation, &lookup.scalar_types)
                    .map_err(semantics_refusal(machine, operation_id))?
                && owned == obligation
            {
                return Ok(goal);
            }
            (
                operation.kind.structural_projections(),
                &block.operations[..operation_index],
            )
        }
        ExecutionSite::Block(block_id) => {
            let Some(block_index) = lookup.block_location(block_id) else {
                return Err(foreign("collection requirement names no block"));
            };
            let block = &lowered.blocks[block_index];
            (block.terminator.storage_uses(), block.operations.as_slice())
        }
    };
    let mut found = None;
    for projection in projections {
        if !projection.path.iter().any(|step| {
            step.runtime_index()
                .is_some_and(|(_, owned)| owned == obligation)
        }) {
            continue;
        }
        let Some(root) = lowered.structural_place_type(projection.root) else {
            return Err(foreign("runtime index projection lost its root type"));
        };
        terminal_semantics::visit_runtime_index_goals(
            type_index,
            |id| module.structural_type(id),
            root,
            projection.path,
            &lookup.scalar_types,
            |application| {
                module
                    .scalars
                    .scalar_applications
                    .declaration(application)
                    .and_then(|declaration| declaration.scalar_type())
            },
            |prefix| {
                terminal_semantics::preceding_collection_length(
                    preceding,
                    projection.root,
                    prefix,
                    terminal_semantics::runtime_structural_field(type_index, root, prefix)
                        .map(|field| field.id),
                )
            },
            |owned, goal| {
                if owned == obligation {
                    found = Some(goal);
                }
            },
        )
        .map_err(|_| foreign("runtime index seal lost its canonical bound"))?;
    }
    found.ok_or_else(|| foreign("collection requirement owns no terminal bound goal"))
}

/// Checks every machine's proof requirements and fills each machine's
/// `knowledge` table. Top-level errors indicate module-level problems
/// (unresolved ID, pre-populated knowledge); individual proof failures appear
/// in the machine's verdicts. Branch conditions, dispatch bindings, and value
/// relations act as ordinary premises.
pub fn discharge(
    elaboration: &mut Elaboration,
    activity: &mut ProofSearchActivity,
) -> Checked<Discharge> {
    discharge_inner(elaboration, &[], &[], activity)
}

/// Like `discharge`, but reuses proof evidence records from `carried` for machines that
/// stage 04 specialized from an already-proved generic check form. The kernel
/// verifies each carried proof evidence against the specialized goal and
/// hypotheses without re-running proof search (generics.md, "Static type
/// equality"). Any requirement without an accepted carried proof evidence falls
/// back to ordinary checking, so carrying never changes the verdict.
#[cfg(any(test, feature = "test-support"))]
pub fn discharge_carrying(
    elaboration: &mut Elaboration,
    carried: &[Carried<'_>],
    activity: &mut ProofSearchActivity,
) -> Checked<Discharge> {
    discharge_inner(elaboration, carried, &[], activity)
}

/// Read-only fields of `Elaboration` needed while checking machines and
/// holding `ModuleAnalyses<'_>` against `module` alongside `&mut CheckTables`.
pub(crate) struct ElaborationView<'a> {
    pub(crate) module: &'a TerminalModule,
    pub(crate) sources: &'a IdTable<MachineId, terminal_check_tables::program::MachineSources>,
    pub(crate) requirements: &'a [MachineId],
    pub(crate) nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    pub(crate) schemas: &'a [terminal_check_tables::contracts::StaticSchemaQuestion],
}

pub(crate) struct PreparedDischarge<'l> {
    structures: Option<MachineStructures>,
    inhabitation: terminal_semantics::inhabitation::Inhabitation,
    unreached: Unreached,
    law_instances: std::sync::Arc<[MachineId]>,
    /// The Identity table of a generic check form with const record
    /// parameters, checked once; `None` for any other module.
    identities: Option<equality::IdentityTables>,
    theorems: std::sync::Arc<[(MachineId, &'l laws::LawJudgment)]>,
}

impl PreparedDischarge<'_> {
    pub(crate) fn take_analyses<'m>(
        &mut self,
        module: &'m TerminalModule,
        nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
    ) -> InferenceAnalyses<'m> {
        ContractCheckingScope::build_analyses(module, nominal_calls)
    }
}

pub(crate) fn prepare_discharge<'l>(
    elaboration: &mut Elaboration,
    laws: &'l [laws::LawJudgment],
    identities: Option<&terminal_check_tables::mathematics::IdentityTable>,
    activity: &mut ProofSearchActivity,
) -> Checked<PreparedDischarge<'l>> {
    // Direct discharge bypasses the checks in examine_with_retention.
    crate::nominal_calls::validate(elaboration)?;
    prepare_discharge_collecting(
        elaboration,
        laws,
        identities,
        None,
        activity,
        &mut Vec::new(),
        &crate::reports::slow_check::SlowCheckMonitor::disabled(),
    )
}

/// Both entry points have validated the nominal call table. Cleanup only adds
/// cleanup invocations and their requirements, leaving nominal calls intact.
pub(crate) fn prepare_discharge_collecting<'l>(
    elaboration: &mut Elaboration,
    laws: &'l [laws::LawJudgment],
    identities: Option<&terminal_check_tables::mathematics::IdentityTable>,
    pass_one_reuse: Option<&PassOneMachineReuse>,
    activity: &mut ProofSearchActivity,
    further: &mut Vec<Refusal>,
    monitor: &crate::reports::slow_check::SlowCheckMonitor,
) -> Checked<PreparedDischarge<'l>> {
    let _phase = monitor.phase("prepare_discharge");
    crate::static_contracts::forward_binder_suppliers(elaboration);
    for boundary in &elaboration.module.interfaces.boundary_machines {
        terminal_semantics::closed_conformances::validate_boundary_result_lifetimes(
            &elaboration.module,
            boundary,
        )
        .and_then(|_| {
            terminal_semantics::references::validate_declared_boundary_reference_outputs(
                &elaboration.module.types.structural_types,
                boundary,
            )
        })
        .map_err(|detail| {
            refusal(
                RefusalReason::ForeignIdentity,
                elaboration
                    .module
                    .machines
                    .first()
                    .map(|machine| machine.id)
                    .unwrap_or_else(|| MachineId::new(1).expect("one is a machine identity")),
                Construct::Machine,
                detail,
            )
        })?;
    }
    terminal_semantics::references::validate_provider_reference_outputs(&elaboration.module)
        .map_err(|detail| {
            let reason = if detail.contains("has no unique normal output effect")
                || detail.contains("exceeds its published lifetime anchors")
            {
                RefusalReason::Violation
            } else {
                RefusalReason::ForeignIdentity
            };
            refusal(
                reason,
                elaboration
                    .module
                    .machines
                    .first()
                    .map(|machine| machine.id)
                    .unwrap_or_else(|| MachineId::new(1).expect("one is a machine identity")),
                Construct::Machine,
                detail,
            )
        })?;
    let mut scope = prepare_contract_checking_collecting(
        elaboration,
        pass_one_reuse,
        activity,
        further,
        monitor,
    )?;
    let elaboration = scope.source();
    minted::width_questions_are_minted(elaboration)?;
    {
        let _sub = monitor.phase("prepare_discharge/operational");
        operational::judge(elaboration)?;
    }
    terminal_semantics::nominal_cleanup::validate_normal_returns(&elaboration.module).map_err(
        |detail| {
            let reason = if detail.contains("is not served") {
                RefusalReason::Unsupported
            } else if detail.contains("duplicate machine identities")
                || detail.contains("is absent")
                || detail.contains("invalid control graph")
                || detail.contains("lost its required public contract")
            {
                RefusalReason::ForeignIdentity
            } else {
                RefusalReason::Violation
            };
            refusal(
                reason,
                elaboration
                    .module
                    .machines
                    .first()
                    .map(|machine| machine.id)
                    .unwrap_or_else(|| MachineId::new(1).expect("one is nonzero")),
                Construct::Machine,
                detail,
            )
        },
    )?;
    let diagnostic = elaboration
        .module
        .machines
        .first()
        .map(|machine| machine.id)
        .unwrap_or_else(|| MachineId::new(1).expect("one is a machine identity"));
    let inhabitation = prepare_inhabitation(&elaboration.module, diagnostic)?;
    let unreached = Unreached::new(elaboration);
    {
        let _sub = monitor.phase("prepare_discharge/crashes");
        crate::effects::crashes::specialize_crash_routes(
            &mut scope,
            &unreached,
            &inhabitation,
            activity,
        )?;
    }
    {
        let _sub = monitor.phase("prepare_discharge/finalize_refinements");
        scope.finalize_callable_refinements(activity)?;
    }
    let mut law_instances = scope
        .source()
        .static_schemas
        .iter()
        .flat_map(|schema| &schema.bindings)
        .flat_map(|binding| &binding.members)
        .flat_map(|member| member.instances.iter().map(|instance| instance.machine))
        .collect::<Vec<_>>();
    if law_instances.len() > 1 && !law_instances.is_sorted() {
        law_instances.sort_unstable();
    }
    if !law_instances.is_empty() {
        static_contracts::admit(scope.source())?;
    }
    // Each machine that is the theorem of a proved law, with that law, in
    // machine order.
    let theorems: Vec<(MachineId, &laws::LawJudgment)> = scope
        .source()
        .machines
        .iter()
        .flat_map(|(id, symbol)| {
            laws.iter()
                .filter(move |law| law.theorem == Some(*symbol))
                .map(move |law| (id, law))
        })
        .collect();
    let identities =
        identities.map(|table| equality::check_identity_table(&scope.source().module, table));
    let structures = scope.into_structures();
    Ok(PreparedDischarge {
        structures,
        inhabitation,
        unreached,
        law_instances: std::sync::Arc::from(law_instances),
        identities,
        theorems: std::sync::Arc::from(theorems),
    })
}

pub(crate) fn finish_discharge<'m>(
    view: ElaborationView<'m>,
    checking: &mut terminal_check_tables::CheckTables,
    prepared: PreparedDischarge<'_>,
    carried: &[Carried<'_>],
    verified: Option<&'m VerifiedAffine>,
    analyses: &'m terminal_semantics::ModuleAnalyses<'_>,
    retention: DischargeRetention,
    activity: &mut ProofSearchActivity,
    monitor: &crate::reports::slow_check::SlowCheckMonitor,
) -> Checked<Discharge> {
    finish_discharge_with_reuse(
        view,
        checking,
        prepared,
        carried,
        verified,
        analyses,
        DischargeExecutionContext {
            retention,
            pass_one_reuse: PassOneDischargeReuse::None,
            prelude_plan: None,
            activity,
            monitor,
        },
    )
}

pub(crate) fn empty_branch_warnings() -> branch_warnings::Deferred {
    branch_warnings::Deferred::default()
}

pub(crate) struct DischargeExecutionContext<'a, 'r> {
    pub(crate) retention: DischargeRetention,
    pub(crate) pass_one_reuse: PassOneDischargeReuse<'r>,
    pub(crate) prelude_plan: Option<&'a crate::publication::prelude_reuse::PreludeClosurePlan>,
    pub(crate) activity: &'a mut ProofSearchActivity,
    pub(crate) monitor: &'a crate::reports::slow_check::SlowCheckMonitor,
}

pub(crate) fn finish_discharge_with_reuse<'m>(
    view: ElaborationView<'m>,
    checking: &mut terminal_check_tables::CheckTables,
    prepared: PreparedDischarge<'_>,
    carried: &[Carried<'_>],
    verified: Option<&'m VerifiedAffine>,
    analyses: &'m terminal_semantics::ModuleAnalyses<'_>,
    execution: DischargeExecutionContext<'_, '_>,
) -> Checked<Discharge> {
    let DischargeExecutionContext {
        retention,
        mut pass_one_reuse,
        prelude_plan,
        activity,
        monitor,
    } = execution;
    let _phase = monitor.phase("finish_discharge");
    let PreparedDischarge {
        structures,
        inhabitation,
        unreached,
        law_instances,
        identities,
        theorems,
    } = prepared;
    let module = view.module;
    analyses.package_sites().map_err(|detail| Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Program,
        source_span: None,
        detail: Box::from(detail),
        obligation: None,
    })?;
    let formed = formation::FormedModule::new(module, view.nominal_calls, view.schemas);
    let inputs = machine_inputs::PreparedMachineInputs::new(
        module,
        view.sources,
        &checking.machines,
        view.requirements,
        carried,
    );
    // Observe the same immutable type family used by inference above. The
    // existing module-scoped exclusion graph serves every machine; only this
    // borrowed declaration view is needed beside it for projected paths.
    let empty_contracts = terminal_semantics::inhabitation::TerminalContracts::new(
        module.types.structural_types.iter(),
    );
    // Replay shared callees once across the module. Verify `analyses` belongs
    // to this exact module so we never mix answers from another module's bodies.
    if !std::ptr::eq(analyses.module(), module) {
        let first = module
            .machines
            .first()
            .map_or(MachineId::new(1).expect("one is nonzero"), |machine| {
                machine.id
            });
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            first,
            Construct::Machine,
            "the machine checks received the analyses of another module",
        ));
    }
    let summaries = ModuleCheckContext {
        analyses,
        borrowed_storage: terminal_semantics::descriptor_results::ModuleSummaries::borrowed_storage(
            module,
            formed.nominal_calls(),
        ),
        cleanup_catalog: owned_cleanup::Catalog::new(module),
        received_claims: verified.map_or(&[][..], |verified| verified.claims.as_slice()),
        carried_referents: places::CarriedReferentsTable::new(module.types.structural_types.len()),
        field_overlaps: terminal_psi::OverlappingFields::from_applications(
            &module.layouts.target_layout_applications,
        )
        .map(std::sync::Arc::new),
        type_clauses: std::sync::Arc::new(places::ModuleTypeClauses::new(
            &module.types.structural_types,
        )),
    };
    let seal_type_index = matches!(
        retention,
        DischargeRetention::ReleaseProofEvidence {
            seal_operations: true,
            ..
        }
    )
    .then(|| {
        terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        )
    });
    // Only one machine can hold a strict majority of all obligations. Keep
    // ordinary multi-machine batches parallel only at the machine level.
    let checking_single_machine = checking.machines.len() == 1;
    let batch_obligations: usize = checking
        .machines
        .values()
        .map(|tables| tables.obligations.len())
        .sum();
    let mut seals = Vec::new();
    let mut collected_facts = matches!(
        retention,
        DischargeRetention::ReleaseProofEvidence {
            fact_accounting,
            ..
        } if fact_accounting.accounts_boundary()
    )
    .then(checked_program::CheckedSemanticFacts::default);
    struct PassOneMachineCapture {
        slot: usize,
        snapshot: Option<PassOneMachineSnapshot>,
        hints: Option<PassOneMachineHints>,
        structure: Option<std::sync::Arc<MachineStructure>>,
        body_storage: Option<PassOneBodyStorage>,
    }
    // PassOneSnapshots is consumed as a unit. If the closure exceeds the
    // existing body storage budget, the hints and analysis copies would
    // also be discarded without ever reaching the optimized closure.
    const MAX_BODY_STORAGE_CAPTURE_MACHINES: usize = 8_192;
    let capture_snapshots = matches!(pass_one_reuse, PassOneDischargeReuse::Capture(_))
        && module.machines.len() <= MAX_BODY_STORAGE_CAPTURE_MACHINES;
    let capture_body_storage = capture_snapshots;
    let mut captured_slots: Option<Vec<PassOneSnapshotSlot>> = capture_snapshots.then(|| {
        (0..module.machines.len())
            .map(|_| PassOneSnapshotSlot::default())
            .collect()
    });
    let reuse_ref = match &pass_one_reuse {
        PassOneDischargeReuse::Reuse(reuse) => Some(*reuse),
        PassOneDischargeReuse::None | PassOneDischargeReuse::Capture(_) => None,
    };
    let affected_by_cfg_change = reuse_ref.map(|reuse| {
        compute_affected_by_cfg_change(module, checking, &reuse.changed_cfg_or_non_scalar)
    });
    let machines = machine_batch::check_with_formed(
        &mut checking.machines,
        structures,
        activity,
        |id, tables, owned_formed, activity| {
            // A requirement has no body, so each implementation proves its
            // guarantees. Refuse them here rather than leaving them vacuously valid.
            let inputs = inputs.for_machine(id)?;
            if inputs.requirement {
                drop(owned_formed);
                return Ok((
                    MachineDischarge {
                        verdicts: tables.obligations.map(|obligation, _| {
                            Err(refusal(
                                RefusalReason::Unsupported,
                                id,
                                Construct::Obligation(obligation),
                                "a requirement's guarantee is proved by each implementation, not here",
                            ))
                        }),
                        uses: Vec::new(),
                        windows: Vec::new(),
                        #[cfg(any(test, feature = "test-support"))]
                        weakened_joins: Vec::new(),
                        conflicts: Vec::new(),
                        counterexamples: Vec::new(),
                        branch_warnings: branch_warnings::Deferred::default(),
                        reused_seals: Vec::new(),
                    },
                    Vec::new(),
                    None,
                    None,
                ));
            }
            let lowered = terminal_machine(&module.machines, id, id)?;
            let beyond = unreached.values(lowered, tables);
            let call_witnesses = unreached.call_witnesses(lowered, tables);
            let proved = if theorems.is_empty() {
                &[][..]
            } else {
                let start = theorems.partition_point(|(machine, _)| *machine < id);
                let end = start + theorems[start..].partition_point(|(machine, _)| *machine <= id);
                &theorems[start..end]
            };
            let borrow_ends = verified.map(|verified| {
                let ends = &verified.borrow_ends;
                let direct_slot = (id.get() as usize).wrapping_sub(1);
                if let Some((machine, slice)) = ends.get(direct_slot)
                    && *machine == id
                {
                    slice.as_ref()
                } else {
                    ends.binary_search_by_key(&id, |(machine, _)| *machine)
                        .map_or(&[][..], |position| ends[position].1.as_ref())
                }
            });
            let machine_slot = usize::try_from(id.get() - 1).unwrap_or(usize::MAX);
            let mut guard = monitor.machine("finish_discharge", id, tables.obligations.len(), 0);
            if let Some(plan) = prelude_plan
                && let Some(entry) = plan.hit_for_slot(machine_slot)
            {
                drop(owned_formed);
                let (reused_discharge, reused_seals) = entry.discharge_and_seals();
                release_accepted_machine_tables(tables, retention, !inputs.branches.is_empty());
                return Ok((reused_discharge, reused_seals, None, None));
            }
            if let Some(reuse) = reuse_ref
                && reuse.machine_changed(machine_slot) == Some(false)
                && affected_by_cfg_change
                    .as_ref()
                    .and_then(|flags| flags.get(machine_slot).copied())
                    == Some(false)
                && let Some(reuse_slot) = reuse.slots.get(machine_slot)
                && let Ok(mut pending_guard) = reuse_slot.pending.lock()
                && let Some(entry) = pending_guard.entry.as_ref()
            {
                let pass2_borrow_ends = borrow_ends.unwrap_or(&[]);
                let (claims_ok, entry_claims_len, block_entry_claims_len) =
                    claims_summary_for_machine(verified, id);
                let fast_match = tables.obligations.len() == entry.snapshot.obligations_len
                    && pass2_borrow_ends == entry.snapshot.borrow_ends.as_ref()
                    && beyond.as_slice() == entry.snapshot.beyond.as_ref()
                    && call_witnesses.as_slice() == entry.snapshot.call_witnesses.as_ref()
                    && claims_ok == entry.snapshot.claims_ok
                    && entry_claims_len == entry.snapshot.entry_claims_len
                    && block_entry_claims_len == entry.snapshot.block_entry_claims_len;
                let analyses_match = fast_match;
                if analyses_match && let Some(reused) = pending_guard.entry.take() {
                    drop(pending_guard);
                    drop(owned_formed);
                    release_accepted_machine_tables(tables, retention, !inputs.branches.is_empty());
                    return Ok((reused.discharge, reused.seals, reused.facts, None));
                }
            }
            let captured_snapshot = (capture_snapshots && machine_slot < module.machines.len())
                .then(|| {
                    let (claims_ok, entry_claims_len, block_entry_claims_len) =
                        claims_summary_for_machine(verified, id);
                    PassOneMachineSnapshot {
                        obligations_len: tables.obligations.len(),
                        beyond: std::sync::Arc::from(beyond.as_slice()),
                        call_witnesses: std::sync::Arc::from(call_witnesses.as_slice()),
                        borrow_ends: std::sync::Arc::from(borrow_ends.unwrap_or(&[])),
                        claims_ok,
                        entry_claims_len,
                        block_entry_claims_len,
                    }
                });
            let mut pass1_conditions: Option<PrecomputedMachineConditions> = None;
            if capture_body_storage
                && machine_slot < module.machines.len()
                && let (Ok(layout_calls), Ok(layout_returns), Ok(content_returns)) = (
                    terminal_semantics::layout_call_conditions_in(analyses, lowered),
                    terminal_semantics::layout_return_conditions_in(analyses, lowered),
                    terminal_semantics::content_transformations::forwarding::checked_returns_in(
                        analyses, lowered,
                    ),
                )
            {
                pass1_conditions = Some(PrecomputedMachineConditions::new(
                    layout_calls,
                    layout_returns,
                    content_returns,
                ));
            }
            let captured_structure = if capture_body_storage
                && machine_slot < module.machines.len()
                && let Some(Ok(formed)) = &owned_formed
            {
                Some(std::sync::Arc::clone(&formed.structure))
            } else {
                None
            };
            let local_hint_sink = capture_snapshots
                .then(|| std::sync::Mutex::new(PassOneCapturedMachineHints::default()));
            let pass2_hints_ref = reuse_ref
                .and_then(|reuse| reuse.slots.get(machine_slot))
                .and_then(|slot| slot.hints.as_ref());
            let machine_proof_hints = if let Some(sink) = local_hint_sink.as_ref() {
                Some(MachineProofHints::Capture(sink))
            } else if let Some(hints) = pass2_hints_ref {
                let pass1_seals = reuse_ref.map_or(&[][..], |reuse| reuse.seals_for(machine_slot));
                let allow_collection_seal_reuse = reuse_ref.is_some_and(|reuse| {
                    reuse.cfg_or_non_scalar_changed(machine_slot) == Some(false)
                });
                Some(MachineProofHints::Reuse {
                    hints,
                    pass1_seals,
                    allow_collection_seal_reuse,
                    use_settled_joins: true,
                })
            } else {
                None
            };
            let mut local_body_storage_sink: Option<PassOneBodyStorage> = None;
            let mut precomputed_conditions: Option<PrecomputedMachineConditions> =
                pass1_conditions.clone();
            let unaffected_by_cfg = affected_by_cfg_change
                .as_ref()
                .and_then(|flags| flags.get(machine_slot).copied())
                == Some(false);
            let reused_body_storage_ref = reuse_ref
                .and_then(|reuse| reuse.slots.get(machine_slot))
                .and_then(|slot| slot.body_storage.as_ref())
                .filter(|saved| {
                    if unaffected_by_cfg {
                        precomputed_conditions = Some(saved.conditions.clone());
                        return true;
                    }
                    let Ok(layout_calls) =
                        terminal_semantics::layout_call_conditions_in(analyses, lowered)
                    else {
                        return false;
                    };
                    let Ok(layout_returns) =
                        terminal_semantics::layout_return_conditions_in(analyses, lowered)
                    else {
                        return false;
                    };
                    let Ok(content_returns) =
                        terminal_semantics::content_transformations::forwarding::checked_returns_in(
                            analyses, lowered,
                        )
                    else {
                        return false;
                    };
                    let cond = PrecomputedMachineConditions::new(
                        layout_calls,
                        layout_returns,
                        content_returns,
                    );
                    let matched = cond == saved.conditions;
                    precomputed_conditions = Some(cond);
                    matched
                });
            let body_storage_flow = if capture_body_storage {
                Some(PassOneBodyStorageFlow::Capture(
                    &mut local_body_storage_sink,
                ))
            } else {
                reused_body_storage_ref.map(|saved| PassOneBodyStorageFlow::Reuse {
                    saved,
                    allow_body_facts: reuse_ref.is_some_and(|reuse| {
                        reuse.storage_scalar_operand_changed(machine_slot) == Some(false)
                    }),
                })
            };
            let reuse_loans = reused_body_storage_ref.is_some()
                && reuse_ref.is_some_and(|reuse| reuse.loans_reusable(machine_slot));
            let allow_nested_parallel = checking_single_machine
                || (tables.obligations.len() >= machine::MIN_PARALLEL_OPERATIONS
                    && tables.obligations.len() > batch_obligations / 2);
            let mut result = machine(
                formed,
                owned_formed,
                &inhabitation,
                id,
                tables,
                &beyond,
                &call_witnesses,
                inputs.carried.map(|position| &carried[position]),
                inputs.branches,
                equality::LawScope {
                    instances: &law_instances,
                    identities: identities.as_ref(),
                },
                proved,
                &empty_contracts,
                &summaries,
                borrow_ends,
                retention,
                allow_nested_parallel,
                machine_proof_hints,
                body_storage_flow,
                precomputed_conditions,
                reuse_loans,
                activity,
                &mut guard,
            )?;
            let captured_body_storage_entry = if capture_body_storage
                && machine_slot < module.machines.len()
            {
                local_body_storage_sink.and_then(|mut saved| {
                    let conditions = pass1_conditions.take().or_else(|| {
                        Some(PrecomputedMachineConditions::new(
                            terminal_semantics::layout_call_conditions_in(analyses, lowered)
                                .ok()?,
                            terminal_semantics::layout_return_conditions_in(analyses, lowered)
                                .ok()?,
                            terminal_semantics::content_transformations::forwarding::checked_returns_in(
                                analyses, lowered,
                            )
                            .ok()?,
                        ))
                    });
                    saved.conditions = conditions?;
                    Some(saved)
                })
            } else {
                None
            };
            if reuse_ref.is_some() {
                let proposed_ok = result.verdicts.values().all(Result::is_ok)
                    && result.uses.iter().all(|used| used.verdict.is_ok())
                    && result.windows.iter().all(|window| window.verdict.is_ok())
                    && result.conflicts.is_empty();
                if !proposed_ok {
                    // Fail-closed completeness retry: re-check this machine from
                    // scratch without Pass 1 join, storage, loan, or seal shortcuts.
                    tables.knowledge = Default::default();
                    result = machine(
                        formed,
                        None,
                        &inhabitation,
                        id,
                        tables,
                        &beyond,
                        &call_witnesses,
                        inputs.carried.map(|position| &carried[position]),
                        inputs.branches,
                        equality::LawScope {
                            instances: &law_instances,
                            identities: identities.as_ref(),
                        },
                        proved,
                        &empty_contracts,
                        &summaries,
                        borrow_ends,
                        retention,
                        allow_nested_parallel,
                        None,
                        None,
                        None,
                        false,
                        activity,
                        &mut guard,
                    )?;
                }
            }
            let captured_hint = if capture_snapshots && machine_slot < module.machines.len() {
                local_hint_sink
                    .and_then(|sink| sink.into_inner().ok())
                    .and_then(PassOneMachineHints::from_captured)
            } else {
                None
            };
            guard.record_final_counts(tables.obligations.len(), tables.knowledge.len());
            guard.set_subphase("seals", tables.knowledge.len());
            let mut machine_seals = Vec::new();
            let mut machine_facts = None;
            if let DischargeRetention::ReleaseProofEvidence {
                seal_operations,
                retain_branch_warnings,
                eager_branch_warnings,
                fact_accounting,
            } = retention
            {
                let all_ok = result.verdicts.values().all(Result::is_ok)
                    && result.uses.iter().all(|used| used.verdict.is_ok())
                    && result.windows.iter().all(|window| window.verdict.is_ok())
                    && result.conflicts.is_empty();
                if seal_operations && all_ok {
                    machine_seals = build_machine_seals(
                        module,
                        seal_type_index
                            .as_ref()
                            .expect("seal type index prepared when sealing operations"),
                        lowered,
                        id,
                        tables,
                        &mut result,
                    )?;
                }
                if fact_accounting.accounts_boundary() && all_ok {
                    machine_facts = Some(semantic_facts::extract_machine_facts(
                        id,
                        lowered,
                        tables,
                        &result,
                        &machine_seals,
                    ));
                }
                release_machine_proof_evidence(&mut result);
                if all_ok {
                    result.uses = Vec::new();
                    result.windows = Vec::new();
                    if retain_branch_warnings
                        && eager_branch_warnings
                        && !inputs.branches.is_empty()
                    {
                        let mut advisory_activity = ProofSearchActivity::default();
                        let _ = result.branch_warnings.materialize(
                            lowered,
                            tables,
                            inputs.branches,
                            &mut advisory_activity,
                        );
                    }
                    if !retain_branch_warnings
                        || inputs.branches.is_empty()
                        || eager_branch_warnings
                    {
                        tables.knowledge = Default::default();
                        tables.propositions = Default::default();
                        tables.places = Default::default();
                        tables.roots = Default::default();
                        // The final effect check resolves each selected call through
                        // its operand declaration, even after discharge succeeds.
                        if !tables
                            .invocations
                            .values()
                            .any(|call| matches!(call.callee, Callee::Selected { .. }))
                        {
                            tables.values = Default::default();
                        }
                        tables.edges = Default::default();
                        tables.collection_contracts = Default::default();
                        tables.erased_field_terms = Vec::new();
                        tables.mutable_omission_constructions = Vec::new();
                        tables.mutable_omission_stores = Vec::new();
                        tables.omitted_field_initializations = Vec::new();
                        tables.omission_scope_exits = Vec::new();
                        tables.quotient_soundness = Vec::new();
                        tables.applied_operations = Vec::new();
                        tables.restated_ensures = Vec::new();
                        tables.realized_guarantees = Vec::new();
                        tables.record_index_equalities = Vec::new();
                        tables.index_arguments = None;
                        tables.crash_summaries = Default::default();
                        tables.forwarded_suppliers = Vec::new();
                    }
                }
            }
            let machine_capture = capture_snapshots.then_some(PassOneMachineCapture {
                slot: machine_slot,
                snapshot: captured_snapshot,
                hints: captured_hint,
                structure: captured_structure,
                body_storage: captured_body_storage_entry,
            });
            Ok((result, machine_seals, machine_facts, machine_capture))
        },
        |(machine, mut machine_seals, machine_facts, machine_capture)| {
            seals.append(&mut machine_seals);
            if let (Some(collected), Some(mut extracted)) = (&mut collected_facts, machine_facts) {
                collected.facts.append(&mut extracted.facts);
                collected.unresolved.append(&mut extracted.unresolved);
            }
            if let (Some(capture), Some(slots)) = (machine_capture, &mut captured_slots)
                && let Some(target) = slots.get_mut(capture.slot)
            {
                if let Some(snapshot) = capture.snapshot {
                    target.machine = Some(snapshot);
                }
                if let Some(hints) = capture.hints {
                    target.hints = Some(hints);
                }
                if let Some(structure) = capture.structure {
                    structure.join_plan.release_caches();
                    target.structure = Some(structure);
                }
                if let Some(body_storage) = capture.body_storage {
                    target.body_storage = Some(body_storage);
                }
            }
            machine
        },
    )?;
    if let Some(collected) = &mut collected_facts {
        collected.sort_by_machine();
    }
    if let (PassOneDischargeReuse::Capture(out), Some(slots)) =
        (&mut pass_one_reuse, captured_slots)
    {
        **out = Some(PassOneSnapshots { slots });
    }
    Ok(Discharge {
        machines,
        seals,
        semantic_facts: collected_facts,
    })
}

pub(crate) fn publish_rankings(
    module: &mut TerminalModule,
    discharges: &IdTable<MachineId, MachineDischarge>,
) -> Checked<()> {
    for machine in &mut module.machines {
        if machine.ranked_scc.is_none() {
            continue;
        }
        let discharge =
            terminal_check_tables::row(discharges, machine.id, machine.id, Construct::Machine)?;
        rankings::publish_comparisons(machine, discharge)?;
    }
    Ok(())
}

/// `laws` are the laws the mathematical signature proved. A machine of the
/// elaboration that one of them is the theorem of takes that law as the
/// proof of the clause it states (`Discharged::Law`).
pub(crate) fn discharge_inner(
    elaboration: &mut Elaboration,
    carried: &[Carried<'_>],
    laws: &[laws::LawJudgment],
    activity: &mut ProofSearchActivity,
) -> Checked<Discharge> {
    let mut prepared = prepare_discharge(elaboration, laws, None, activity)?;
    let discharged = elaboration.with_provisional_provider_candidates(|elaboration| {
        let module = &elaboration.module;
        let analyses = prepared
            .take_analyses(module, &elaboration.nominal_calls)
            .map_err(|error| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    error.machine(),
                    error
                        .operation(module)
                        .map(Construct::Operation)
                        .unwrap_or(Construct::Machine),
                    &error.in_module(module),
                )
            })?;
        finish_discharge(
            ElaborationView {
                module: &elaboration.module,
                sources: &elaboration.sources,
                requirements: &elaboration.requirements,
                nominal_calls: &elaboration.nominal_calls,
                schemas: &elaboration.static_schemas,
            },
            &mut elaboration.tables,
            prepared,
            carried,
            None,
            &analyses,
            DischargeRetention::RetainAll,
            activity,
            &crate::reports::slow_check::SlowCheckMonitor::disabled(),
        )
    })?;
    publish_rankings(&mut elaboration.module, &discharged.machines)?;
    Ok(discharged)
}

/// Values without a defining operation in this machine that represent results
/// outside integer proof reach (`prove::reach`): formals whose inferred
/// precondition came from an unreached caller argument, and return values of
/// private helpers that return unreached values. Unproved goals depending on
/// them report `Incomplete` instead of rejecting.
///
/// Only inferred conditions propagate this across calls. Written contracts
/// stay the program's own claim: unestablished arrivals or returns fail where
/// the operation occurs, and callers needing more than the contract are rejected.
pub(crate) struct Unreached {
    pub(crate) formals: IdTable<MachineId, Vec<ValueId>>,
    pub(crate) results: IdTable<MachineId, bool>,
    pub(crate) witnesses: IdTable<MachineId, Vec<prove::ResultWitness>>,
}

impl Unreached {
    pub(crate) fn new(elaboration: &Elaboration) -> Self {
        Self {
            formals: elaboration.tables.machines.map(|_, _| Vec::new()),
            results: elaboration.tables.machines.map(|_, _| false),
            witnesses: elaboration.tables.machines.map(|_, _| Vec::new()),
        }
    }

    /// The unreached values of the machine `lowered`: its marked formals and
    /// the results of its calls of marked helpers.
    pub(crate) fn values(&self, lowered: &TerminalMachine, tables: &MachineTables) -> Vec<ValueId> {
        let mut values = self.formals.get(lowered.id).cloned().unwrap_or_default();
        for call in tables.invocations.values() {
            if let Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) =
                call.callee
                && self.results.get(callee) == Some(&true)
                && let InvocationSite::Operation(operation) = call.site
                && let Some(result) = operation_result(lowered, operation)
            {
                values.push(result);
            }
        }
        values
    }

    /// Direct scalar calls inside `lowered` whose callees have proved concrete
    /// `(arguments -> result)` witnesses.
    pub(crate) fn call_witnesses(
        &self,
        lowered: &TerminalMachine,
        tables: &MachineTables,
    ) -> Vec<prove::CallResultWitness> {
        let mut out = Vec::new();
        for call in tables.invocations.values() {
            if let Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) =
                call.callee
                && let Some(witnesses) = self.witnesses.get(callee)
                && !witnesses.is_empty()
                && let InvocationSite::Operation(operation) = call.site
                && let Some(result) = operation_result(lowered, operation)
            {
                let actuals = crate::scalar_actuals(&call.actuals);
                out.push(prove::CallResultWitness {
                    result,
                    actuals,
                    witnesses: witnesses.clone(),
                });
            }
        }
        out
    }
}

pub(crate) fn refusal(
    reason: RefusalReason,
    machine: MachineId,
    concerns: Construct,
    detail: &str,
) -> Refusal {
    Refusal {
        reason,
        site: terminal_check_tables::RefusalSite::Machine(machine, concerns),
        source_span: None,
        detail: Box::from(detail),
        obligation: None,
    }
}

pub(crate) fn terminal_machine(
    machines: &[TerminalMachine],
    id: MachineId,
    from: MachineId,
) -> Checked<&TerminalMachine> {
    usize::try_from(id.get() - 1)
        .ok()
        .and_then(|position| machines.get(position))
        .filter(|machine| machine.id == id)
        .ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                from,
                Construct::Machine,
                "machine is not at its position in the module",
            )
        })
}
