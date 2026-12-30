// Whole-module proof discharge coordinator, verdict types, and evidence sealing.
//
// Checking a lowered module runs in two phases:
// 1. `prepare_discharge_collecting` forwards binder suppliers, validates
//    boundary/provider reference outputs, operational rules, and nominal
//    cleanup, prepares `Inhabitation` and `Unreached` tables, eliminates
//    impossible undeclared crash routes, finalizes callable refinements, and
//    admits law instances and generic identity tables.
// 2. `finish_discharge` shares one set of module indices and callee summaries
//    across ranked waves. Each wave verifies reference ends, affine claims
//    and machine obligations before releasing its descriptor rows and graphs.
//    Under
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
pub(crate) mod ledger;
#[cfg(test)]
mod loan_phase;
mod machine;
mod preparation;
mod semantic_facts;
mod substitution;
pub(crate) mod verification;

pub(crate) use goals::{
    ArrivalDisposition, ArrivalOutcome, ArrivalSlot, DecisionContext, ObligationTarget,
    VerifiedArrivalEvidence, contains_non_integer_declaration_identity, contract_covers_goal,
    decide_identity, decide_indexed, decide_indexed_with_arrivals,
    split_mixed_identity_conjunction, unproved_conservation,
};
#[cfg(any(test, feature = "test-support"))]
pub(crate) use goals::{GoalBuildContext, goal};
#[cfg(any(test, feature = "test-support"))]
pub(crate) use knowledge_index::connected;
pub(crate) use knowledge_index::{
    BorrowedHypotheses, KnowledgeIndex, NarrowedKnowledge, formed_observation_axioms,
    search_proof_evidence, search_proof_evidence_speculative_status, unproved,
};
use machine::machine;
pub(crate) use preparation::{
    BranchWarningInputs, FormedMachine, InferenceAnalyses, MachineStructures, ModuleCheckContext,
    prepare_inhabitation, with_prepared_machine,
};
pub(crate) use substitution::{
    Bindings, CallClauseMode, CaseAnswer, ErasedTerms, Unbound, at_call_actuals, entry_goal,
    entry_snapshot_conjuncts, erased_actuals, is_unsupported_operation_semantics, operation_result,
    position, push_knowledge, scalar_actual, scalar_actuals, semantics_refusal, storage_conjuncts,
    substitute, substitute_goal, substitute_observed_premise, validates_scalar_result_equation,
};
pub use verification::derive_contract_obligation;
pub(crate) use verification::{
    ElidedBooleanHint, ElidedBooleanKind, Hypotheses, PassOneOptHints, PendingBatchProof,
    derive_theorem_obligation, hypotheses, verify, verify_pending_batch, verify_proof_evidence,
};

use crate::calls::static_contracts;
use crate::control_flow::rankings;
use crate::control_flow::rankings::FiniteIntegerRanking;
use crate::effects::operational;
use crate::obligations::formation::{
    CarriedPreparedAnalyses, ContractCheckingScope, prepare_contract_checking_collecting,
};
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
    Checked, Construct, KnowledgeId, MachineTables, Refusal, RefusalReason,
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
}

/// Compacted assumption and axiom propositions paired with their non-zero
/// lookup hashes (`assumption_count` splits assumptions from axioms).
#[derive(Clone)]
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

/// Kernel-verified Pass 1 proof for one `ArrivalInvariant` obligation kept in
/// memory until Pass 2 finishes re-checking the optimized body.
pub(crate) type PassOneArrivalCertificate = terminal_codec::proof_ledger::ArrivalCertificateRecord;

/// Settled Pass 1 join predicates and arrival certificates kept in memory only
/// for machines that Pass 2 re-checks after optimization. Every Pass 2 arrival
/// still passes full premise resolution and proof-kernel verification.
pub(crate) struct PassOneJoinWitness {
    pub(crate) settled_predicates: std::sync::Arc<[(BlockId, Proposition)]>,
    pub(crate) arrival_certificates: std::sync::Arc<[PassOneArrivalCertificate]>,
    goal_index: std::sync::OnceLock<Box<[(u64, usize)]>>,
}

impl PassOneJoinWitness {
    pub(crate) fn new(
        settled_predicates: std::sync::Arc<[(BlockId, Proposition)]>,
        arrival_certificates: std::sync::Arc<[PassOneArrivalCertificate]>,
    ) -> Self {
        Self {
            settled_predicates,
            arrival_certificates,
            goal_index: Default::default(),
        }
    }

    fn by_goal(&self, goal: &Proposition) -> Option<&PassOneArrivalCertificate> {
        use std::hash::BuildHasher;
        let index = self.goal_index.get_or_init(|| {
            let mut rows: Box<[_]> = self
                .arrival_certificates
                .iter()
                .enumerate()
                .map(|(slot, cert)| (arena::BuildIndexHasher.hash_one(&cert.goal), slot))
                .collect();
            // Break ties in obligation order, including for repeated goals.
            rows.sort_unstable();
            rows
        });
        let hash = arena::BuildIndexHasher.hash_one(goal);
        let start = index.partition_point(|entry| entry.0 < hash);
        index[start..]
            .iter()
            .take_while(|entry| entry.0 == hash)
            .map(|&(_, slot)| &self.arrival_certificates[slot])
            .find(|cert| &cert.goal == goal)
    }
}

/// Compact per-machine join witness held across optimization until Pass 2
/// either drops it (for whole-machine reused slots) or decodes it lazily.
pub(crate) enum CompressedPassOneJoinWitness {
    Compressed(Box<[u8]>),
    Raw(PassOneJoinWitness),
}

impl CompressedPassOneJoinWitness {
    fn compress(witness: PassOneJoinWitness) -> Self {
        match terminal_codec::proof_ledger::encode_join_witness_blob(
            &witness.settled_predicates,
            &witness.arrival_certificates,
        ) {
            Some(blob) => Self::Compressed(blob.into_boxed_slice()),
            None => Self::Raw(witness),
        }
    }

    fn rehome_on_coordinator(&mut self) {
        if let Self::Compressed(blob) = self
            && !blob.is_empty()
        {
            *blob = blob.to_vec().into_boxed_slice();
        }
    }

    fn into_witness(self) -> Option<PassOneJoinWitness> {
        match self {
            Self::Compressed(blob) => {
                let (settled_predicates, arrival_certificates) =
                    terminal_codec::proof_ledger::decode_join_witness_blob(&blob)?;
                Some(PassOneJoinWitness::new(
                    settled_predicates,
                    arrival_certificates,
                ))
            }
            Self::Raw(witness) => Some(witness),
        }
    }
}

/// Compact per-machine Pass 1 `VerifiedGoalTable` judgments held across
/// optimization until Pass 2 drops them (for whole-machine reused slots) or
/// decodes them lazily when `p1_ctx == prepared.context`.
pub(crate) struct CompressedPassOneVerifiedGoals(Box<[u8]>);

impl CompressedPassOneVerifiedGoals {
    pub(super) fn compress(
        entries: &[(&Proposition, &[Proposition], &[Proposition])],
    ) -> Option<Self> {
        if entries.is_empty() {
            return None;
        }
        let blob = terminal_codec::proof_ledger::encode_verified_goals_blob(entries)?;
        (!blob.is_empty()).then(|| Self(blob.into_boxed_slice()))
    }

    pub(super) fn decode(&self) -> Option<Vec<(Proposition, Vec<Proposition>, Vec<Proposition>)>> {
        terminal_codec::proof_ledger::decode_verified_goals_blob(&self.0)
    }

    fn rehome_on_coordinator(&mut self) {
        if !self.0.is_empty() {
            self.0 = self.0.to_vec().into_boxed_slice();
        }
    }
}

/// Accepted Pass 1 per-machine snapshot surviving until the optimizer reports changes.
#[derive(Default)]
pub(crate) struct PassOneSnapshotSlot {
    pub(crate) machine: Option<PassOneMachineSnapshot>,
    pub(crate) borrowed_header_ends: Option<std::sync::Arc<[(EdgeId, PlaceId)]>>,
    /// Per-machine Pass 1 seals compressed inline on the worker thread so Pass
    /// 1 never retains ~250 MiB of unpacked `ProofNode` trees across optimization.
    pub(crate) seals: Option<PassOneMachineSeals>,
    pub(crate) join_witness: Option<CompressedPassOneJoinWitness>,
    pub(crate) verified_goals: Option<CompressedPassOneVerifiedGoals>,
    pub(crate) prepared_reuse: Option<preparation::PassOnePreparedReuse>,
    pub(crate) pass_one_context: Option<std::sync::Arc<semantic_vocabulary::PropositionContext>>,
}

/// Captured in dense machine order, before optimization runs.
pub(crate) struct PassOneSnapshots {
    pub(crate) slots: Vec<PassOneSnapshotSlot>,
}

#[cfg(test)]
impl PassOneSnapshots {
    pub(crate) fn decode_seals(&self) -> Vec<ObligationEvidenceSeal> {
        let mut decoded = Vec::new();
        for (slot, entry) in self.slots.iter().enumerate() {
            if let Some(seals) = &entry.seals {
                decoded.extend(
                    seals
                        .decode_seals(slot)
                        .expect("captured Pass 1 seals decode cleanly"),
                );
            }
        }
        decoded
    }
}

/// Compressed per-machine Pass 1 seals held across optimization until Pass 2
/// consumes or discards them.
pub(crate) enum PassOneMachineSeals {
    Compressed { count: u32, blob: Box<[u8]> },
    Raw(Box<[ObligationEvidenceSeal]>),
}

impl PassOneMachineSeals {
    fn compress(
        slot: usize,
        seals: impl AsRef<[ObligationEvidenceSeal]> + Into<Box<[ObligationEvidenceSeal]>>,
    ) -> Self {
        if seals.as_ref().is_empty() {
            return Self::Compressed {
                count: 0,
                blob: Box::default(),
            };
        }
        match terminal_codec::proof_ledger::encode_machine_seals_blob(slot, seals.as_ref()) {
            Some((count, blob)) => Self::Compressed {
                count,
                blob: blob.into_boxed_slice(),
            },
            None => Self::Raw(seals.into()),
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        match self {
            Self::Compressed { count, .. } => *count == 0,
            Self::Raw(seals) => seals.is_empty(),
        }
    }

    pub(super) fn decode_seals(&self, slot: usize) -> Option<Vec<ObligationEvidenceSeal>> {
        match self {
            Self::Compressed { count, blob } => {
                terminal_codec::proof_ledger::decode_machine_seals_blob(slot, *count, blob)
            }
            Self::Raw(seals) => Some(seals.to_vec()),
        }
    }

    fn rehome_on_coordinator(&mut self) {
        if let Self::Compressed { blob, .. } = self
            && !blob.is_empty()
        {
            *blob = blob.to_vec().into_boxed_slice();
        }
    }

    fn into_seals(self, slot: usize) -> Option<Vec<ObligationEvidenceSeal>> {
        match self {
            Self::Compressed { count, blob } => {
                terminal_codec::proof_ledger::decode_machine_seals_blob(slot, count, &blob)
            }
            Self::Raw(seals) => Some(seals.into_vec()),
        }
    }
}

/// Per-machine Pass 1 accepted outputs held for fail-closed reuse in Pass 2.
pub(crate) struct PassOneMachineEntry {
    pub(crate) snapshot: PassOneMachineSnapshot,
    // An all-Verified table needs only its checked size. Keep exceptional
    // verdicts (e.g. ranking witnesses and target conditions) verbatim.
    pub(crate) discharge: Option<MachineDischarge>,
    pub(crate) seals: PassOneMachineSeals,
    pub(crate) facts: Option<checked_program::CheckedSemanticFacts>,
}

#[derive(Default)]
pub(crate) struct PassOneReusePending {
    pub(crate) entry: Option<PassOneMachineEntry>,
    pub(crate) pass_one_seals: Option<PassOneMachineSeals>,
    pub(crate) join_witness: Option<CompressedPassOneJoinWitness>,
    pub(crate) verified_goals: Option<CompressedPassOneVerifiedGoals>,
    pub(crate) prepared_reuse: Option<preparation::PassOnePreparedReuse>,
    pub(crate) pass_one_context: Option<std::sync::Arc<semantic_vocabulary::PropositionContext>>,
}

pub(crate) struct PassOneReuseSlot {
    changed: bool,
    borrowed_header_ends: Option<std::sync::Arc<[(EdgeId, PlaceId)]>>,
    pub(crate) pending: std::sync::Mutex<PassOneReusePending>,
}

/// Pass 1 reusable outputs + optimization change masks passed into Pass 2's
/// `finish_discharge`. Any mismatch on a machine or its transitive callees
/// fails closed to full Pass 2 proof checking.
pub(crate) struct PassOneMachineReuse {
    /// Only populated by rejudgment of the same accepted closure.
    pub(crate) edited_bodies: Option<Box<[bool]>>,
    /// Kept as `&[bool]` because `terminal_semantics` validation hooks take a slice.
    pub(crate) changed_cfg_or_non_scalar: std::sync::Arc<[bool]>,
    pub(crate) slots: std::sync::Arc<[PassOneReuseSlot]>,
    pub(crate) opt_hints: Option<std::sync::Arc<[Option<std::sync::Arc<PassOneOptHints>>]>>,
}

impl PassOneMachineReuse {
    pub(crate) fn with_opt_hints(
        mut self,
        opt_hints: Box<[Option<std::sync::Arc<PassOneOptHints>>]>,
    ) -> Self {
        if opt_hints.len() == self.slots.len() && opt_hints.iter().any(Option::is_some) {
            self.opt_hints = Some(std::sync::Arc::from(opt_hints));
        }
        self
    }

    #[inline]
    pub(crate) fn opt_hints(&self, slot: usize) -> Option<std::sync::Arc<PassOneOptHints>> {
        self.opt_hints
            .as_deref()
            .and_then(|hints| hints.get(slot))
            .and_then(Clone::clone)
    }
    #[inline]
    pub(crate) fn machine_count(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    pub(crate) fn machine_changed(&self, slot: usize) -> Option<bool> {
        self.slots.get(slot).map(|row| row.changed)
    }

    #[inline]
    pub(crate) fn can_reuse_machine(&self, slot: usize) -> bool {
        self.changed_cfg_or_non_scalar.get(slot) == Some(&false)
            && self.slots.get(slot).is_some_and(|row| {
                !row.changed && row.pending.lock().is_ok_and(|guard| guard.entry.is_some())
            })
    }

    /// Borrowed-header reference ends proven in Pass 1 when neither this machine's
    /// non-scalar/CFG structure nor any transitive callee's CFG changed.
    #[inline]
    pub(crate) fn affine_borrow_ends(&self, slot: usize) -> Option<&[(EdgeId, PlaceId)]> {
        if self.changed_cfg_or_non_scalar.get(slot) != Some(&false) {
            return None;
        }
        self.slots
            .get(slot)
            .filter(|row| !row.changed)
            .and_then(|row| row.borrowed_header_ends.as_deref())
    }

    pub(crate) fn build(
        snapshots: PassOneSnapshots,
        discharge: Discharge,
        seals: Vec<ObligationEvidenceSeal>,
        semantic_facts: Option<checked_program::CheckedSemanticFacts>,
        changed_machines: &[bool],
        changed_cfg_or_non_scalar: Vec<bool>,
    ) -> Self {
        let count = snapshots.slots.len();
        let slot_reusable = |slot: usize| -> bool {
            changed_machines.get(slot) == Some(&false)
                && snapshots
                    .slots
                    .get(slot)
                    .is_some_and(|captured| captured.machine.is_some())
        };
        // Captured seals normally live in snapshots. Keep any eager seals flat
        // and preserve obligation order even for an interleaved input.
        let mut seals = seals;
        if !seals.is_sorted_by_key(|seal| seal.machine) {
            seals.sort_by_key(|seal| seal.machine);
        }
        let mut remaining = seals.as_slice();
        let mut facts_by_slot: Option<Vec<checked_program::CheckedSemanticFacts>> =
            semantic_facts.as_ref().map(|_| {
                (0..count)
                    .map(|_| checked_program::CheckedSemanticFacts::default())
                    .collect()
            });
        if let (Some(all_facts), Some(by_slot)) = (semantic_facts, facts_by_slot.as_mut()) {
            for fact in all_facts.facts {
                let slot = usize::try_from(fact.machine.get() - 1).unwrap_or(usize::MAX);
                if slot_reusable(slot) {
                    by_slot[slot].facts.push(fact);
                }
            }
            for unresolved in all_facts.unresolved {
                let slot = usize::try_from(unresolved.machine.get() - 1).unwrap_or(usize::MAX);
                if slot_reusable(slot) {
                    by_slot[slot].unresolved.push(unresolved);
                }
            }
            for withheld in all_facts.withheld_guarantees {
                let slot = usize::try_from(withheld.machine.get() - 1).unwrap_or(usize::MAX);
                if slot_reusable(slot) {
                    by_slot[slot].withheld_guarantees.push(withheld);
                }
            }
        }
        let first_slot = discharge.machines.first_raw().saturating_sub(1);
        let discharge_rows = discharge.machines.into_values();
        let build_slot = |(slot, captured, maybe_discharge, slot_seals, slot_facts): (
            usize,
            PassOneSnapshotSlot,
            Option<MachineDischarge>,
            &[ObligationEvidenceSeal],
            Option<checked_program::CheckedSemanticFacts>,
        )| {
            let machine_unchanged = changed_machines.get(slot).copied() == Some(false);
            let (
                entry,
                keep_pass_one_seals,
                keep_join_witness,
                keep_verified_goals,
                keep_prepared_reuse,
                keep_pass_one_context,
            ) = if machine_unchanged
                && let Some(snapshot) = captured.machine
                && let Some(mut taken) = maybe_discharge
            {
                // Pass 2 never materializes source warnings; release any deferred handle.
                taken.branch_warnings = branch_warnings::Deferred::default();
                let all_ok = taken.verdicts.values().all(Result::is_ok)
                    && taken.uses.iter().all(|used| used.verdict.is_ok())
                    && taken.windows.iter().all(|window| window.verdict.is_ok())
                    && taken.conflicts.is_empty();
                if all_ok {
                    let reused_entry = PassOneMachineEntry {
                        discharge: if taken.verdicts.len() == snapshot.obligations_len
                            && taken
                                .verdicts
                                .values()
                                .all(|verdict| matches!(verdict, Ok(Discharged::Verified)))
                            && taken.uses.is_empty()
                            && taken.windows.is_empty()
                            && taken.counterexamples.is_empty()
                            && taken.reused_seals.is_empty()
                        {
                            None
                        } else {
                            Some(taken)
                        },
                        snapshot,
                        seals: captured
                            .seals
                            .unwrap_or_else(|| PassOneMachineSeals::compress(slot, slot_seals)),
                        facts: slot_facts,
                    };
                    (Some(reused_entry), None, None, None, None, None)
                } else {
                    let pass_one_seals = captured.seals.or_else(|| {
                        (!slot_seals.is_empty())
                            .then(|| PassOneMachineSeals::compress(slot, slot_seals))
                    });
                    (
                        None,
                        pass_one_seals,
                        captured.join_witness,
                        captured.verified_goals,
                        captured.prepared_reuse,
                        captured.pass_one_context,
                    )
                }
            } else {
                let pass_one_seals = captured.seals.or_else(|| {
                    (!slot_seals.is_empty())
                        .then(|| PassOneMachineSeals::compress(slot, slot_seals))
                });
                (
                    None,
                    pass_one_seals,
                    captured.join_witness,
                    captured.verified_goals,
                    captured.prepared_reuse,
                    captured.pass_one_context,
                )
            };
            PassOneReuseSlot {
                changed: !machine_unchanged,
                borrowed_header_ends: if machine_unchanged {
                    captured.borrowed_header_ends
                } else {
                    None
                },
                pending: std::sync::Mutex::new(PassOneReusePending {
                    entry,
                    pass_one_seals: keep_pass_one_seals,
                    join_witness: keep_join_witness,
                    verified_goals: keep_verified_goals,
                    prepared_reuse: keep_prepared_reuse,
                    pass_one_context: keep_pass_one_context,
                }),
            }
        };
        let parallel = worker_budget::current_workers() > 1 && count >= 64;
        let slots: Vec<PassOneReuseSlot> = if parallel
            && first_slot == 0
            && discharge_rows.len() == count
            && seals.is_empty()
            && facts_by_slot.is_none()
        {
            use worker_budget::prelude::*;
            snapshots
                .slots
                .into_par_iter()
                .zip_eq(discharge_rows.into_par_iter())
                .enumerate()
                .map(|(slot, (captured, discharge))| {
                    build_slot((slot, captured, Some(discharge), &[], None))
                })
                .collect()
        } else {
            let mut rows = discharge_rows.into_iter();
            let mut facts_iter = facts_by_slot.map(Vec::into_iter);
            let raw_items = snapshots
                .slots
                .into_iter()
                .enumerate()
                .map(|(slot, captured)| {
                    let maybe_discharge = if slot as u64 >= first_slot {
                        rows.next()
                    } else {
                        None
                    };
                    let length = remaining
                        .iter()
                        .take_while(|seal| seal.machine.get() == slot as u64 + 1)
                        .count();
                    let (slot_seals, rest) = remaining.split_at(length);
                    remaining = rest;
                    let slot_facts = facts_iter.as_mut().and_then(Iterator::next);
                    (slot, captured, maybe_discharge, slot_seals, slot_facts)
                });
            if parallel {
                use worker_budget::prelude::*;
                raw_items
                    .collect::<Vec<_>>()
                    .into_par_iter()
                    .map(build_slot)
                    .collect()
            } else {
                raw_items.map(build_slot).collect()
            }
        };
        Self {
            edited_bodies: None,
            changed_cfg_or_non_scalar: std::sync::Arc::from(changed_cfg_or_non_scalar),
            slots: std::sync::Arc::from(slots),
            opt_hints: None,
        }
    }
}

pub(crate) enum PassOneDischargeReuse<'a> {
    None,
    Capture(&'a mut Option<PassOneSnapshots>),
    Reuse(&'a PassOneMachineReuse),
}

impl PassOneDischargeReuse<'_> {
    /// The verdict owner chooses whether to capture. The module size only
    /// determines how many rows the capture needs.
    fn begin_capture(&self, machine_count: usize) -> Option<PassOneSnapshots> {
        match self {
            Self::Capture(_) => Some(PassOneSnapshots {
                slots: (0..machine_count)
                    .map(|_| PassOneSnapshotSlot::default())
                    .collect(),
            }),
            Self::None | Self::Reuse(_) => None,
        }
    }
}

#[cfg(test)]
#[test]
fn snapshot_slots_cover_every_machine_without_retaining_body_state() {
    let machine_count = 8_193;

    let mut output = None;
    let request = PassOneDischargeReuse::Capture(&mut output);
    let capture = request
        .begin_capture(machine_count)
        .expect("requested capture");
    assert_eq!(capture.slots.len(), machine_count);
    assert!(
        PassOneDischargeReuse::None
            .begin_capture(machine_count)
            .is_none()
    );
}

pub(crate) fn compute_affected_by_cfg_change(
    module: &TerminalModule,
    checking: &terminal_check_tables::CheckTables,
    changed_cfg_or_non_scalar: &[bool],
) -> Vec<bool> {
    let count = module.machines.len();
    // An incomplete mask cannot establish that any transitive callee is unchanged.
    if changed_cfg_or_non_scalar.len() != count || u32::try_from(count).is_err() {
        return vec![true; count];
    }
    let mut affected = changed_cfg_or_non_scalar.to_vec();
    if !affected.contains(&true) {
        return affected;
    }
    let mut edges = Vec::new();
    for (caller_id, tables) in checking.machines.iter() {
        let Ok(caller_slot) = usize::try_from(caller_id.get() - 1) else {
            return vec![true; count];
        };
        if caller_slot >= count {
            return vec![true; count];
        }
        for invocation in tables.invocations.values() {
            match invocation.callee {
                Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(
                    callee_id,
                )) => {
                    if let Ok(callee_slot) = usize::try_from(callee_id.get() - 1)
                        && callee_slot < count
                    {
                        edges.push((callee_slot as u32, caller_slot as u32));
                    } else {
                        affected[caller_slot] = true;
                    }
                }
                // A selected callable can target a changed body. A declared
                // boundary has no machine body in this graph.
                Callee::Selected { .. } => affected[caller_slot] = true,
                Callee::Declared(semantic_vocabulary::TargetMachineCallable::Boundary(_)) => {}
            }
        }
    }
    if terminal_semantics::dependents::mark_dependents(&edges, &mut affected).is_err() {
        // A partial dependency graph never licenses reuse.
        affected.fill(true);
    }
    affected
}
fn release_accepted_machine_tables(
    tables: &mut MachineTables,
    retention: DischargeRetention,
    has_branches: bool,
    preserve_lowered_tables: bool,
) {
    if let DischargeRetention::ReleaseProofEvidence { advisories, .. } = retention
        && (!has_branches || advisories != crate::AdvisoryRequest::Deferred)
    {
        tables.knowledge = Default::default();
        tables.propositions = Default::default();
        if preserve_lowered_tables {
            return;
        }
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
    /// Kernel-verified `OperationSafety` obligation already sealed in canonical
    /// `ObligationEvidenceSeal` form, avoiding duplicate wire encoding and
    /// hashing during machine seal publication.
    OperationSeal(std::sync::Arc<ObligationEvidenceSeal>),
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
            | Self::OperationSeal(_)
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
    /// Frozen prelude seals, moved into the batch when the verified prelude matches.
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
    #[cfg(test)]
    pub(crate) in_process_certificates: usize,
    pub machines: IdTable<MachineId, MachineDischarge>, // One discharge result per machine in the module.
    pub(crate) seals: Vec<ObligationEvidenceSeal>, // Eagerly sealed operation/collection proofs when ReleaseProofEvidence::seal_operations is set.
    pub(crate) semantic_facts: Option<checked_program::CheckedSemanticFacts>, // Populated when boundary fact accounting is enabled.
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum DischargeRetention {
    RetainAll,
    ReleaseProofEvidence {
        seal_operations: bool,
        advisories: crate::AdvisoryRequest,
        fact_accounting: crate::FactAccountingMode,
    },
}

impl DischargeRetention {
    pub(crate) const fn retains_branch_warnings(self) -> bool {
        match self {
            Self::RetainAll => true,
            Self::ReleaseProofEvidence { advisories, .. } => {
                !matches!(advisories, crate::AdvisoryRequest::Discard)
            }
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
            Ready(&'a ObligationEvidenceSeal),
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
                if let Ok(Discharged::OperationSeal(seal)) = verdict {
                    work.push(SealWork::Ready(seal.as_ref()));
                    continue;
                }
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
                SealWork::Ready(_) | SealWork::OperationSafety { .. } => None,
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
                    SealWork::Ready(seal) => return Ok(seal.clone()),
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
            let axioms = formed_observation_axioms(&sealed_goal, axioms);
            ObligationEvidenceSeal::seal(
                machine,
                obligation,
                &sealed_goal,
                &assumptions,
                &axioms,
                &sealed_proof_evidence,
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
        Ready(ObligationEvidenceSeal),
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
        if matches!(verdict, Ok(Discharged::OperationSeal(_))) {
            let Ok(Discharged::OperationSeal(seal)) =
                std::mem::replace(verdict, Ok(Discharged::Verified))
            else {
                unreachable!("checked OperationSeal above");
            };
            seal_items.push(MachineSealWork::Ready(std::sync::Arc::unwrap_or_clone(
                seal,
            )));
            continue;
        }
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
                MachineSealWork::Ready(seal) => return Ok(seal),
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
        let axioms = formed_observation_axioms(&sealed_goal, axioms);
        ObligationEvidenceSeal::seal(
            machine,
            obligation,
            &sealed_goal,
            &assumptions,
            &axioms,
            &sealed_proof_evidence,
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

    seal_items.into_iter().map(build_seal).collect()
}

fn release_machine_proof_evidence(result: &mut MachineDischarge) {
    for (_, verdict) in result.verdicts.iter_mut() {
        let replace = matches!(
            verdict,
            Ok(Discharged::ProofEvidence(_)
                | Discharged::OperationSeal(_)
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
#[derive(Clone, Copy)]
pub(crate) struct ElaborationView<'a> {
    pub(crate) module: &'a TerminalModule,
    pub(crate) sources: &'a terminal_check_tables::CheckingRows<
        MachineId,
        terminal_check_tables::program::MachineSources,
    >,
    pub(crate) requirements: &'a [MachineId],
    pub(crate) nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    pub(crate) schemas: &'a [terminal_check_tables::contracts::StaticSchemaQuestion],
}

pub(crate) struct PreparedDischarge<'l> {
    structures: Option<MachineStructures>,
    reusable_analyses: Option<CarriedPreparedAnalyses>,
    inhabitation: terminal_semantics::inhabitation::Inhabitation,
    unreached: Unreached,
    law_instances: std::sync::Arc<[MachineId]>,
    /// The Identity table of a generic check form with const record
    /// parameters, checked once; `None` for any other module.
    identities: Option<equality::IdentityTables>,
    theorems: std::sync::Arc<[(MachineId, &'l laws::LawJudgment)]>,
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
        None,
        activity,
        &mut Vec::new(),
        &crate::reports::slow_check::SlowCheckMonitor::disabled(),
    )
}

/// Both entry points have validated the nominal call table. Cleanup only adds
/// cleanup invocations and their requirements, leaving nominal calls intact.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prepare_discharge_collecting<'l>(
    elaboration: &mut Elaboration,
    laws: &'l [laws::LawJudgment],
    identities: Option<&terminal_check_tables::mathematics::IdentityTable>,
    pass_one_reuse: Option<&PassOneMachineReuse>,
    retained_analyses: Option<(terminal_semantics::ReusableModuleAnalyses, Box<[usize]>)>,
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
        pass_one_reuse.filter(|_| activity.mode() != crate::AutomaticDischargeMode::FloorOnly),
        retained_analyses,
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
    let unreached = Unreached::default();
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
    let (structures, reusable_analyses) = scope.into_prepared_parts();
    Ok(PreparedDischarge {
        structures,
        reusable_analyses,
        inhabitation,
        unreached,
        law_instances: std::sync::Arc::from(law_instances),
        identities,
        theorems: std::sync::Arc::from(theorems),
    })
}

pub(crate) fn finish_discharge(
    view: ElaborationView<'_>,
    checking: &mut terminal_check_tables::CheckTables,
    prepared: PreparedDischarge<'_>,
    carried: &[Carried<'_>],
    retention: DischargeRetention,
    activity: &mut ProofSearchActivity,
    monitor: &crate::reports::slow_check::SlowCheckMonitor,
) -> Checked<Discharge> {
    match finish_discharge_with_reuse(
        view,
        checking,
        prepared,
        carried,
        None,
        DischargeExecutionContext {
            retention,
            pass_one_reuse: PassOneDischargeReuse::None,
            preserve_lowered_tables: false,
            proof_session: None,
            prelude_plan: None,
            activity,
            monitor,
        },
    ) {
        Ok(outcome) => outcome.discharge,
        Err(crate::verdict::affine::AffineStreamFailure::NoSharedAnalyses(error)) => Err(refusal(
            RefusalReason::ForeignIdentity,
            error.machine(),
            error
                .operation(view.module)
                .map(Construct::Operation)
                .unwrap_or(Construct::Machine),
            &error.in_module(view.module),
        )),
        Err(crate::verdict::affine::AffineStreamFailure::ReferenceEndError(error)) => Err(refusal(
            crate::verdict::affine::reference_end_refusal_reason(error.kind),
            error.machine,
            error
                .edge
                .map(Construct::Edge)
                .or_else(|| error.operation.map(Construct::Operation))
                .or_else(|| error.block.map(Construct::Block))
                .unwrap_or(Construct::Machine),
            &error.detail,
        )),
        Err(crate::verdict::affine::AffineStreamFailure::Refused(refused)) => Err(refused),
        Err(crate::verdict::affine::AffineStreamFailure::Decided(Err(refused))) => Err(refused),
        Err(crate::verdict::affine::AffineStreamFailure::Decided(Ok(_)))
        | Err(crate::verdict::affine::AffineStreamFailure::Unsupported(_)) => Err(refusal(
            RefusalReason::ForeignIdentity,
            view.module
                .machines
                .first()
                .map_or(MachineId::new(1).expect("one is nonzero"), |m| m.id),
            Construct::Machine,
            "standalone discharge cannot return an affine verdict",
        )),
    }
}

pub(crate) fn empty_branch_warnings() -> branch_warnings::Deferred {
    branch_warnings::Deferred::default()
}

pub(crate) struct StreamedAffineContext<'a> {
    pub(crate) names: &'a terminal_check_tables::CheckingRows<
        MachineId,
        terminal_check_tables::names::MachineNames,
    >,
    pub(crate) capture_prelude_affine: bool,
}

pub(crate) struct StreamedDischargeOutcome {
    pub(crate) affine_unestablished: Vec<crate::verdict::UnestablishedUse>,
    pub(crate) discharge: Checked<Discharge>,
    pub(crate) prelude_affine: Option<VerifiedAffine>,
    pub(crate) reusable_analyses: Option<terminal_semantics::ReusableModuleAnalyses>,
}

pub(crate) struct DischargeExecutionContext<'a, 'r> {
    pub(crate) retention: DischargeRetention,
    pub(crate) pass_one_reuse: PassOneDischargeReuse<'r>,
    /// Keep lowered `MachineTables` columns intact during Pass 1 (releasing only
    /// `knowledge`/`propositions`) so optimizing compilations can restore lowered
    /// tables in-place before Pass 2 without cloning every `MachineTables`.
    pub(crate) preserve_lowered_tables: bool,
    pub(crate) proof_session: Option<&'a crate::ProofSession>,
    pub(crate) prelude_plan: Option<&'a crate::publication::prelude_reuse::PreludeClosurePlan>,
    pub(crate) activity: &'a mut ProofSearchActivity,
    pub(crate) monitor: &'a crate::reports::slow_check::SlowCheckMonitor,
}

const HEAVY_WAVE_MACHINES: usize = 128;
const HEAVY_WAVE_LIMIT: usize = 2 * HEAVY_WAVE_MACHINES;
const DISCHARGE_WAVE_MACHINES: usize = 512;

// The largest machines retain the most descriptor and proof state. Run the
// top heavy machines in two 128-machine waves (keeping all workers saturated
// while capping concurrent monsters in `machine_batch`), then amortize wave
// setup over 512-machine waves.
fn discharge_waves<Row>(ranked: &[Row]) -> impl Iterator<Item = &[Row]> {
    let (heavy, tail) = ranked.split_at(ranked.len().min(HEAVY_WAVE_LIMIT));
    heavy
        .chunks(HEAVY_WAVE_MACHINES)
        .chain(tail.chunks(DISCHARGE_WAVE_MACHINES))
}

#[test]
fn discharge_waves_keep_rank_order_across_group_boundaries() {
    for count in [0, 1, 127, 128, 129, 255, 256, 257, 767, 768, 769, 1281] {
        let ranked: Vec<_> = (0..count).collect();
        let mut offset = 0;
        for wave in discharge_waves(&ranked) {
            let width: usize = match offset {
                0..HEAVY_WAVE_LIMIT => HEAVY_WAVE_MACHINES,
                HEAVY_WAVE_LIMIT.. => DISCHARGE_WAVE_MACHINES,
            };
            assert_eq!(wave.len(), width.min(count - offset));
            assert_eq!(wave, &ranked[offset..offset + wave.len()]);
            offset += wave.len();
        }
        assert_eq!(offset, count);
    }
}

pub(crate) fn finish_discharge_with_reuse(
    view: ElaborationView<'_>,
    checking: &mut terminal_check_tables::CheckTables,
    prepared: PreparedDischarge<'_>,
    carried: &[Carried<'_>],
    streamed_affine: Option<StreamedAffineContext<'_>>,
    execution: DischargeExecutionContext<'_, '_>,
) -> Result<StreamedDischargeOutcome, crate::verdict::affine::AffineStreamFailure> {
    let DischargeExecutionContext {
        retention,
        mut pass_one_reuse,
        preserve_lowered_tables,
        prelude_plan,
        proof_session,
        activity,
        monitor,
    } = execution;
    let _phase = monitor.phase("finish_discharge");
    let PreparedDischarge {
        mut structures,
        reusable_analyses,
        inhabitation,
        unreached,
        law_instances,
        identities,
        theorems,
    } = prepared;
    let module = view.module;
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
    let cleanup_catalog = owned_cleanup::Catalog::new(module);
    let carried_referents = places::CarriedReferentsTable::new(module.types.structural_types.len());
    let field_overlaps = terminal_psi::OverlappingFields::from_applications(
        &module.layouts.target_layout_applications,
    )
    .map(std::sync::Arc::new);
    let type_clauses = std::sync::Arc::new(places::ModuleTypeClauses::new(
        &module.types.structural_types,
    ));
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
    let total_machines = checking.machines.len();
    let checking_single_machine = total_machines == 1;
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
    let timed = crate::reports::slow_check::timed();
    let discharge_start = timed.then(std::time::Instant::now);
    let pass_hits = std::sync::atomic::AtomicUsize::new(0);
    let recheck_ns = std::sync::atomic::AtomicU64::new(0);
    // Floor conformance must check even unchanged machines without consuming their snapshots.
    let (mut captured, reuse_ref) = match &pass_one_reuse {
        PassOneDischargeReuse::None => (None, None),
        PassOneDischargeReuse::Capture(_) | PassOneDischargeReuse::Reuse(_)
            if activity.mode() == crate::AutomaticDischargeMode::FloorOnly =>
        {
            (None, None)
        }
        PassOneDischargeReuse::Capture(_) => {
            (pass_one_reuse.begin_capture(module.machines.len()), None)
        }
        PassOneDischargeReuse::Reuse(reuse) => (None, Some(*reuse)),
    };
    let capture_snapshots = captured.is_some();
    let mut batch = proof_session.and_then(|session| {
        if reuse_ref.is_some() {
            ledger::Batch::prepare_pass_two(session, module, activity)
        } else {
            ledger::Batch::prepare_pass_one(session, module, checking, activity)
        }
    });
    let affected_by_cfg_change = reuse_ref.map(|reuse| {
        compute_affected_by_cfg_change(module, checking, &reuse.changed_cfg_or_non_scalar)
    });
    // The module is frozen until ranking publication. Bind once so type indices,
    // package checks and cached callee summaries survive descriptor eviction.
    let mut wave_analyses = match reusable_analyses {
        Some(carried)
            if carried.provider_candidates_len == module.interfaces.provider_candidates.len()
                && carried.closed_conformances_len
                    == module.proofs.closed_conformance_applications.len() =>
        {
            terminal_semantics::ModuleAnalyses::from_reusable(module, carried.analyses, &[])
                .map(|analyses| analyses.with_nominal_calls(view.nominal_calls))
        }
        Some(_) | None => ContractCheckingScope::build_analyses(module, view.nominal_calls),
    }
    .map_err(crate::verdict::affine::AffineStreamFailure::NoSharedAnalyses)?;
    if let Err(detail) = wave_analyses.package_sites() {
        return Ok(StreamedDischargeOutcome {
            affine_unestablished: Vec::new(),
            discharge: Err(Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Program,
                source_span: None,
                detail: Box::from(detail),
                obligation: None,
            }),
            prelude_affine: None,
            reusable_analyses: None,
        });
    }
    struct CapturedPassOneMachine {
        slot: usize,
        snapshot: PassOneMachineSnapshot,
        borrowed_header_ends: Option<std::sync::Arc<[(EdgeId, PlaceId)]>>,
        seals: Option<PassOneMachineSeals>,
        join_witness: Option<CompressedPassOneJoinWitness>,
        verified_goals: Option<CompressedPassOneVerifiedGoals>,
        prepared_reuse: Option<preparation::PassOnePreparedReuse>,
    }
    enum StreamedMachineOutcome {
        ReferenceError(terminal_semantics::reference_ends::Error),
        Skipped,
        AffineRefusal(MachineId, crate::verdict::affine::AffineRefusal),
        AffineOnly(Vec<crate::verdict::UnestablishedUse>),
        DischargeRefusal {
            refused: Refusal,
            unavailable: Vec<crate::verdict::UnestablishedUse>,
        },
        Checked {
            machine: MachineDischarge,
            seals: Box<[ObligationEvidenceSeal]>,
            facts: Option<checked_program::CheckedSemanticFacts>,
            capture: Option<CapturedPassOneMachine>,
            unavailable: Vec<crate::verdict::UnestablishedUse>,
            prelude_affine: Option<(
                MachineId,
                std::sync::Arc<[(EdgeId, PlaceId)]>,
                minted::ReceivedClaims,
            )>,
            in_process_certificates: usize,
            in_process_reused: bool,
        },
    }
    let first_affine_deciding = std::sync::atomic::AtomicU64::new(u64::MAX);
    let first_discharge_failure = std::sync::atomic::AtomicU64::new(u64::MAX);
    let mut affine_unestablished: Vec<crate::verdict::UnestablishedUse> = Vec::new();
    let mut earliest_affine_deciding: Option<crate::verdict::affine::AffineStreamFailure> = None;
    let mut unsupported_affine: Vec<(MachineId, Refusal)> = Vec::new();
    let mut earliest_discharge_failure: Option<Refusal> = None;
    let capture_prelude = streamed_affine
        .as_ref()
        .is_some_and(|ctx| ctx.capture_prelude_affine);
    let mut prelude_borrow_ends: Vec<(MachineId, std::sync::Arc<[(EdgeId, PlaceId)]>)> = Vec::new();
    let mut prelude_claims: Vec<(MachineId, minted::ReceivedClaims)> = Vec::new();
    let mut machines: IdTable<MachineId, MachineDischarge> = IdTable::default();
    let mut table_slots: Vec<Option<(MachineId, &mut MachineTables)>> =
        checking.machines.iter_mut().map(Some).collect();
    // Rank globally before partitioning so expensive proofs can overlap. The
    // projection below retains machine identity order for diagnostics and seals.
    let mut work_order: Vec<(
        (
            bool,
            std::cmp::Reverse<(usize, usize, usize, usize)>,
            MachineId,
        ),
        usize,
    )> = Vec::with_capacity(total_machines);
    for (slot_index, entry) in table_slots.iter().enumerate() {
        let (id, machine_tables) = entry.as_ref().expect("populated slot");
        let formed = structures
            .as_ref()
            .and_then(|rows| rows.get(*id))
            .and_then(std::sync::OnceLock::get);
        let weight = machine_batch::machine_weight(machine_tables, formed);
        // Keep active work in the same waves. A reuse candidate still has
        // to match its proof inputs in the worker before it can be accepted.
        let slot = usize::try_from(id.get() - 1).unwrap_or(usize::MAX);
        let reuse_candidate = prelude_plan.is_some_and(|plan| plan.hit_for_slot(slot).is_some())
            || reuse_ref.is_some_and(|reuse| {
                affected_by_cfg_change
                    .as_ref()
                    .and_then(|flags| flags.get(slot))
                    == Some(&false)
                    && reuse.can_reuse_machine(slot)
            });
        work_order.push(((reuse_candidate, weight, *id), slot_index));
    }
    if !work_order.is_sorted_by_key(|row| row.0) {
        work_order.sort_unstable_by_key(|row| row.0);
    }
    let claim_needs_walk: Option<Box<[bool]>> = streamed_affine
        .is_some()
        .then(|| crate::verdict::affine::compute_claim_needs_walk(module));
    let ref_ends_needs_mask: Option<Box<[bool]>> = streamed_affine
        .is_some()
        .then(|| crate::verdict::affine::compute_reference_ends_needs_mask(module));
    let mut outcome_slots: Vec<Option<StreamedMachineOutcome>> =
        (0..total_machines).map(|_| None).collect();
    let mut lane_scratches: Vec<crate::CheckingScratch> = Vec::new();
    let mut borrowed_storage_summaries =
        terminal_semantics::descriptor_results::ModuleSummaries::borrowed_storage(
            module,
            formed.nominal_calls(),
        );
    let requires_reference_ends = |machine: MachineId| {
        let slot = usize::try_from(machine.get() - 1).unwrap_or(usize::MAX);
        ref_ends_needs_mask
            .as_deref()
            .and_then(|flags| flags.get(slot).copied())
            != Some(false)
            && !prelude_plan.is_some_and(|plan| plan.hit_for_slot(slot).is_some())
            && !reuse_ref.is_some_and(|reuse| {
                reuse.can_reuse_machine(slot) || reuse.affine_borrow_ends(slot).is_some()
            })
    };
    let mut processed = 0;
    for wave_chunk in discharge_waves(&work_order) {
        let wave_entries: Vec<_> = wave_chunk
            .iter()
            .map(|&(_, slot)| table_slots[slot].take().expect("each slot taken once"))
            .collect();
        let wave_formed = wave_entries
            .iter()
            .map(|(machine, _)| {
                structures
                    .as_mut()
                    .and_then(|rows| rows.get_mut(*machine))
                    .and_then(std::sync::OnceLock::take)
            })
            .collect();
        let mut wave_unverified = Vec::new();
        if streamed_affine.is_some() {
            wave_unverified.extend(
                wave_entries.iter().filter_map(|&(machine, _)| {
                    requires_reference_ends(machine).then_some(machine)
                }),
            );
        }
        let reference_failure = |error: terminal_semantics::reference_ends::Error| {
            // Error path only: ensure deterministic lowest-ID reporting if a
            // lower-ID machine in another wave also fails reference-end analysis.
            let earlier_ids: Vec<_> = module
                .machines
                .iter()
                .map(|machine| machine.id)
                .filter(|&machine| machine < error.machine && requires_reference_ends(machine))
                .collect();
            for earlier_wave in earlier_ids.chunks(DISCHARGE_WAVE_MACHINES) {
                if let Err(earlier_error) =
                    terminal_semantics::reference_ends::candidates_for_machines_in(
                        &wave_analyses,
                        Some(earlier_wave),
                    )
                {
                    return crate::verdict::affine::AffineStreamFailure::ReferenceEndError(
                        earlier_error,
                    );
                }
            }
            crate::verdict::affine::AffineStreamFailure::ReferenceEndError(error)
        };
        let wave_reference_ends = if wave_unverified.is_empty() {
            None
        } else {
            let _sub = monitor.phase("check_affine/reference_graph");
            Some(
                terminal_semantics::reference_ends::CandidateWave::new(
                    &wave_analyses,
                    wave_unverified,
                )
                .map_err(reference_failure)?,
            )
        };
        let mut wave_error = None;
        machine_batch::check_wave_with_scratch(
            wave_entries,
            wave_formed,
            &mut lane_scratches,
            activity,
            |id, tables, owned_formed, activity| -> Checked<StreamedMachineOutcome> {
                use std::sync::atomic::Ordering;
                // Even a canceled affine walk owes reference disposition. Candidate
                // errors take precedence, in the same order as a separate wave.
                let requested = if let Some(wave) = wave_reference_ends.as_ref() {
                    let _guard = monitor.machine("reference_ends", id, 0, 0);
                    match wave.for_machine(id) {
                        Ok(requested) => requested,
                        Err(error) => return Ok(StreamedMachineOutcome::ReferenceError(error)),
                    }
                } else {
                    None
                };
                if id.get() > first_affine_deciding.load(Ordering::Relaxed) {
                    drop(owned_formed);
                    return Ok(StreamedMachineOutcome::Skipped);
                }
                activity.scratch.begin_machine();
                let machine_slot = usize::try_from(id.get() - 1).unwrap_or(usize::MAX);
                let inputs = match inputs.for_machine(id) {
                    Ok(inputs) => inputs,
                    Err(refused) => {
                        drop(owned_formed);
                        first_discharge_failure.fetch_min(id.get(), Ordering::Relaxed);
                        return Ok(StreamedMachineOutcome::DischargeRefusal {
                            refused,
                            unavailable: Vec::new(),
                        });
                    }
                };
                // Prelude hit reuses both affine and discharge outputs directly.
                if let Some(plan) = prelude_plan
                    && let Some(entry) = plan.hit_for_slot(machine_slot)
                {
                    if let Some(machine_proofs) = batch
                        .as_ref()
                        .and_then(|batch| batch.machines.get(machine_slot))
                    {
                        machine_proofs.mark_pass_reused();
                    }
                    drop(owned_formed);
                    let (reused_discharge, reused_seals) = entry.discharge_and_seals();
                    release_accepted_machine_tables(
                        tables,
                        retention,
                        !inputs.branches.is_empty(),
                        preserve_lowered_tables,
                    );
                    return Ok(StreamedMachineOutcome::Checked {
                        machine: reused_discharge,
                        seals: reused_seals.into_boxed_slice(),
                        facts: None,
                        capture: None,
                        unavailable: Vec::new(),
                        prelude_affine: None,
                        in_process_certificates: 0,
                        in_process_reused: false,
                    });
                }
                let lowered = match terminal_machine(&module.machines, id, id) {
                    Ok(lowered) => lowered,
                    Err(refused) => {
                        drop(owned_formed);
                        first_discharge_failure.fetch_min(id.get(), Ordering::Relaxed);
                        return Ok(StreamedMachineOutcome::DischargeRefusal {
                            refused,
                            unavailable: Vec::new(),
                        });
                    }
                };
                // Pass 2 untouched machines with no transitive CFG/non-scalar edits
                // reuse Pass 1 outputs without running affine or proof discharge.
                let mut full_reuse_mismatched = false;
                if !inputs.requirement
                    && let Some(reuse) = reuse_ref
                    && reuse.machine_changed(machine_slot) == Some(false)
                    && affected_by_cfg_change
                        .as_ref()
                        .and_then(|flags| flags.get(machine_slot).copied())
                        == Some(false)
                    && let Some(reuse_slot) = reuse.slots.get(machine_slot)
                    && let Ok(mut pending_guard) = reuse_slot.pending.lock()
                    && let Some(entry) = pending_guard.entry.as_ref()
                {
                    // Only the empty analysis has no caller/callee inputs to
                    // compare. Recheck if either pass carries inference data.
                    let analyses_match = tables.obligations.len() == entry.snapshot.obligations_len
                        && unreached.formals.is_empty()
                        && unreached.results.is_empty()
                        && unreached.witnesses.is_empty()
                        && entry.snapshot.beyond.is_empty()
                        && entry.snapshot.call_witnesses.is_empty();
                    if analyses_match && let Some(reused) = pending_guard.entry.take() {
                        drop(pending_guard);
                        let Some(decoded) = reused.seals.into_seals(machine_slot) else {
                            return Ok(StreamedMachineOutcome::DischargeRefusal {
                                refused: refusal(
                                    RefusalReason::ForeignIdentity,
                                    id,
                                    Construct::Machine,
                                    "pass 1 compressed obligation seals failed decoding",
                                ),
                                unavailable: Vec::new(),
                            });
                        };
                        if let Some(machine_proofs) = batch
                            .as_ref()
                            .and_then(|batch| batch.machines.get(machine_slot))
                        {
                            machine_proofs.mark_pass_reused();
                        }
                        pass_hits.fetch_add(1, Ordering::Relaxed);
                        drop(owned_formed);
                        release_accepted_machine_tables(
                            tables,
                            retention,
                            !inputs.branches.is_empty(),
                            preserve_lowered_tables,
                        );
                        let discharge = reused.discharge.unwrap_or_else(|| MachineDischarge {
                            verdicts: tables.obligations.map(|_, _| Ok(Discharged::Verified)),
                            uses: Vec::new(),
                            windows: Vec::new(),
                            #[cfg(any(test, feature = "test-support"))]
                            weakened_joins: Vec::new(),
                            conflicts: Vec::new(),
                            counterexamples: Vec::new(),
                            branch_warnings: branch_warnings::Deferred::default(),
                            reused_seals: Vec::new(),
                        });
                        return Ok(StreamedMachineOutcome::Checked {
                            machine: discharge,
                            seals: decoded.into_boxed_slice(),
                            facts: reused.facts,
                            capture: None,
                            unavailable: Vec::new(),
                            prelude_affine: None,
                            in_process_certificates: 0,
                            in_process_reused: false,
                        });
                    }
                    full_reuse_mismatched = true;
                }
                let beyond = unreached.values(lowered, tables);
                let call_witnesses = unreached.call_witnesses(lowered, tables);
                let pass_one_borrow_ends =
                    if streamed_affine.is_some() && !full_reuse_mismatched && !inputs.requirement {
                        reuse_ref.and_then(|reuse| reuse.affine_borrow_ends(machine_slot))
                    } else {
                        None
                    };
                let (requested_candidates, history) = requested.unzip();
                let reference_history = history.flatten();
                let mut local_affine_unavailable = Vec::new();
                let local_affine = if pass_one_borrow_ends.is_some() {
                    None
                } else if let Some(affine_ctx) = streamed_affine.as_ref() {
                    let _affine_guard = monitor.machine("check_affine", id, 0, 0);
                    static EMPTY_CANDIDATES: terminal_semantics::reference_ends::Candidates =
                        terminal_semantics::reference_ends::Candidates::new();
                    let fallback_ends;
                    let candidates = if ref_ends_needs_mask
                        .as_deref()
                        .and_then(|flags| flags.get(machine_slot).copied())
                        == Some(false)
                    {
                        Some(&EMPTY_CANDIDATES)
                    } else {
                        match requested_candidates.as_ref() {
                            Some(found) => Some(found),
                            None => {
                                match terminal_semantics::reference_ends::candidates_for_machines_in(
                                    &wave_analyses,
                                    Some(&[id]),
                                ) {
                                    Ok(table) => {
                                        fallback_ends = table;
                                        fallback_ends.get(id)
                                    }
                                    Err(error) => {
                                        drop(owned_formed);
                                        first_affine_deciding.fetch_min(id.get(), Ordering::Relaxed);
                                        return Ok(StreamedMachineOutcome::AffineRefusal(
                                            id,
                                            crate::verdict::affine::AffineRefusal::Refused(refusal(
                                                crate::verdict::affine::reference_end_refusal_reason(
                                                    error.kind,
                                                ),
                                                error.machine,
                                                Construct::Machine,
                                                &error.detail,
                                            )),
                                        ));
                                    }
                                }
                            }
                        }
                    };
                    let needs_claims = claim_needs_walk
                        .as_deref()
                        .and_then(|flags| flags.get(machine_slot).copied())
                        != Some(false);
                    match crate::verdict::affine::affine_plan(
                        &wave_analyses,
                        id,
                        candidates,
                        reference_history.as_ref(),
                        needs_claims,
                    ) {
                        Ok(mut verified_machine) => {
                            if !verified_machine.unavailable.is_empty() {
                                match crate::verdict::affine::locate_unavailable(
                                    view.sources,
                                    affine_ctx.names,
                                    &wave_analyses,
                                    id,
                                    std::mem::take(&mut verified_machine.unavailable),
                                ) {
                                    Ok(rows) => local_affine_unavailable = rows,
                                    Err(err) => {
                                        drop(owned_formed);
                                        first_affine_deciding
                                            .fetch_min(id.get(), Ordering::Relaxed);
                                        return Ok(StreamedMachineOutcome::AffineRefusal(
                                            id,
                                            crate::verdict::affine::AffineRefusal::Decided(Err(
                                                err,
                                            )),
                                        ));
                                    }
                                }
                            }
                            Some(verified_machine)
                        }
                        Err(refused) => {
                            drop(owned_formed);
                            if refused.decides() {
                                first_affine_deciding.fetch_min(id.get(), Ordering::Relaxed);
                            }
                            return Ok(StreamedMachineOutcome::AffineRefusal(id, refused));
                        }
                    }
                } else {
                    None
                };
                drop(requested_candidates);
                if id.get() > first_discharge_failure.load(Ordering::Relaxed) {
                    drop(owned_formed);
                    drop(local_affine);
                    return Ok(StreamedMachineOutcome::AffineOnly(local_affine_unavailable));
                }
                if inputs.requirement {
                    drop(owned_formed);
                    let prelude_affine = if capture_prelude {
                        local_affine
                            .map(|verified| (id, verified.borrowed_header_ends, verified.claims))
                    } else {
                        drop(local_affine);
                        None
                    };
                    return Ok(StreamedMachineOutcome::Checked {
                        machine: MachineDischarge {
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
                        seals: Vec::new().into_boxed_slice(),
                        facts: None,
                        capture: None,
                        unavailable: local_affine_unavailable,
                        prelude_affine,
                        in_process_certificates: 0,
                        in_process_reused: false,
                    });
                }
                let proved = if theorems.is_empty() {
                    &[][..]
                } else {
                    let start = theorems.partition_point(|(machine, _)| *machine < id);
                    let end =
                        start + theorems[start..].partition_point(|(machine, _)| *machine <= id);
                    &theorems[start..end]
                };
                let mut guard =
                    monitor.machine("finish_discharge", id, tables.obligations.len(), 0);
                let captured_snapshot = if capture_snapshots
                    && machine_slot < module.machines.len()
                    && local_affine_unavailable.is_empty()
                    && let Some(verified) = local_affine.as_ref()
                    && verified.claims.is_ok()
                {
                    Some((
                        PassOneMachineSnapshot {
                            obligations_len: tables.obligations.len(),
                            beyond: std::sync::Arc::from(beyond.as_slice()),
                            call_witnesses: std::sync::Arc::from(call_witnesses.as_slice()),
                        },
                        Some(std::sync::Arc::clone(&verified.borrowed_header_ends)),
                    ))
                } else {
                    None
                };
                let allow_nested_parallel = checking_single_machine
                    || (tables.obligations.len() >= machine::MIN_PARALLEL_OPERATIONS
                        && tables.obligations.len() > batch_obligations / 2);
                let batch_proofs = batch
                    .as_ref()
                    .and_then(|plan| plan.machines.get(machine_slot));
                let machine_start = timed.then(std::time::Instant::now);
                let (claims_source, machine_borrow_ends) = if let Some(ends) = pass_one_borrow_ends
                {
                    (minted::MachineClaims::PassOneVerified, Some(ends))
                } else if let Some(verified) = local_affine.as_ref() {
                    let claims_source = if verified.has_claims {
                        minted::MachineClaims::Streamed(&verified.claims)
                    } else {
                        minted::MachineClaims::PassOneVerified
                    };
                    (claims_source, Some(verified.borrowed_header_ends.as_ref()))
                } else {
                    (minted::MachineClaims::Module, None)
                };
                let (
                    pass_one_joins_compressed,
                    pass_one_prepared,
                    pass_one_context,
                    pass_one_seals,
                    pass_one_verified_goals,
                ) = reuse_ref
                    .and_then(|reuse| reuse.slots.get(machine_slot))
                    .and_then(|slot| {
                        let mut pending = slot.pending.lock().ok()?;
                        Some((
                            pending.join_witness.take(),
                            pending.prepared_reuse.take(),
                            pending.pass_one_context.take(),
                            pending.pass_one_seals.take(),
                            pending.verified_goals.take(),
                        ))
                    })
                    .unwrap_or((None, None, None, None, None));
                let pass_one_opt_hints =
                    reuse_ref.and_then(|reuse| reuse.opt_hints(machine_slot));
                let (effective_proofs, local_in_process_proofs) = if reuse_ref.is_some()
                    && !batch_proofs
                        .is_some_and(|machine_proofs| machine_proofs.has_prior_from_pass_one())
                    && let Some(seals) = pass_one_seals.filter(|seals| !seals.is_empty())
                {
                    let stdlib_prior =
                        batch_proofs.and_then(|machine_proofs| machine_proofs.stdlib_prior_clone());
                    let built = std::sync::Arc::new(
                        ledger::MachineProofs::from_pass_one_in_process_seals(
                            machine_slot,
                            seals,
                            stdlib_prior,
                            pass_one_opt_hints,
                        ),
                    );
                    (Some(std::sync::Arc::clone(&built)), Some(built))
                } else if let Some(machine_proofs) = batch_proofs {
                    if let Some(hints) = pass_one_opt_hints {
                        machine_proofs.set_opt_hints(hints);
                    }
                    (Some(std::sync::Arc::clone(machine_proofs)), None)
                } else if let Some(hints) = pass_one_opt_hints {
                    let built = std::sync::Arc::new(ledger::MachineProofs::from_opt_hints_only(
                        machine_slot,
                        hints,
                        None,
                    ));
                    (Some(built), None)
                } else {
                    (None, None)
                };
                let pass_one_joins = pass_one_joins_compressed
                    .and_then(CompressedPassOneJoinWitness::into_witness);
                let used_pass_one_joins = pass_one_joins.is_some();
                let used_pass_one_prepared = pass_one_prepared.is_some();
                let summaries = ModuleCheckContext {
                    analyses: &wave_analyses,
                    reference_history: reference_history.as_ref(),
                    borrowed_storage: &borrowed_storage_summaries,
                    cleanup_catalog: &cleanup_catalog,
                    carried_referents: &carried_referents,
                    field_overlaps: &field_overlaps,
                    type_clauses: &type_clauses,
                };
                let mut discharge_res = machine(
                    effective_proofs.clone(),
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
                    claims_source,
                    machine_borrow_ends,
                    retention,
                    allow_nested_parallel,
                    pass_one_joins.as_ref(),
                    pass_one_verified_goals,
                    pass_one_prepared,
                    pass_one_context.as_deref(),
                    capture_snapshots,
                    activity,
                    &mut guard,
                );
                drop(pass_one_joins);
                drop(pass_one_context);
                let seeded_failed = (used_pass_one_joins || used_pass_one_prepared)
                    && match &discharge_res {
                        Err(_) => true,
                        Ok(outcome) => {
                            let res = &outcome.discharge;
                            !res.verdicts.values().all(Result::is_ok)
                                || !res.uses.iter().all(|used| used.verdict.is_ok())
                                || !res.windows.iter().all(|window| window.verdict.is_ok())
                                || !res.conflicts.is_empty()
                        }
                    };
                if seeded_failed {
                    tables.knowledge = Default::default();
                    tables.propositions = Default::default();
                    discharge_res = machine(
                        effective_proofs.clone(),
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
                        claims_source,
                        machine_borrow_ends,
                        retention,
                        allow_nested_parallel,
                        None,
                        None,
                        None,
                        None,
                        capture_snapshots,
                        activity,
                        &mut guard,
                    );
                }
                drop(reference_history);
                let prelude_affine = if capture_prelude && local_affine_unavailable.is_empty() {
                    local_affine
                        .map(|verified| (id, verified.borrowed_header_ends, verified.claims))
                } else {
                    drop(local_affine);
                    None
                };
                let machine::MachineCheckOutcome {
                    discharge: mut result,
                    captured_joins: captured_join_witness,
                    captured_verified_goals,
                    captured_prepared,
                    pass_one_verified_goal_hits,
                } = match discharge_res {
                    Ok(result) => result,
                    Err(refused) => {
                        first_discharge_failure.fetch_min(id.get(), Ordering::Relaxed);
                        return Ok(StreamedMachineOutcome::DischargeRefusal {
                            refused,
                            unavailable: local_affine_unavailable,
                        });
                    }
                };
                guard.record_final_counts(tables.obligations.len(), tables.knowledge.len());
                guard.set_subphase("seals", tables.knowledge.len());
                let mut machine_seals = Vec::new();
                let mut machine_facts = None;
                if let DischargeRetention::ReleaseProofEvidence {
                    seal_operations,
                    advisories,
                    fact_accounting,
                } = retention
                {
                    let all_ok = result.verdicts.values().all(Result::is_ok)
                        && result.uses.iter().all(|used| used.verdict.is_ok())
                        && result.windows.iter().all(|window| window.verdict.is_ok())
                        && result.conflicts.is_empty();
                    if seal_operations && all_ok {
                        match build_machine_seals(
                            module,
                            seal_type_index
                                .as_ref()
                                .expect("seal type index prepared when sealing operations"),
                            lowered,
                            id,
                            tables,
                            &mut result,
                        ) {
                            Ok(built) => machine_seals = built,
                            Err(refused) => {
                                first_discharge_failure.fetch_min(id.get(), Ordering::Relaxed);
                                return Ok(StreamedMachineOutcome::DischargeRefusal {
                                    refused,
                                    unavailable: local_affine_unavailable,
                                });
                            }
                        }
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
                        if advisories == crate::AdvisoryRequest::Eager
                            && !inputs.branches.is_empty()
                            && !result.branch_warnings.is_materialized()
                        {
                            let mut advisory_activity = ProofSearchActivity::default();
                            let _ = result.branch_warnings.materialize(
                                lowered,
                                tables,
                                inputs.branches,
                                &mut advisory_activity,
                            );
                        }
                        release_accepted_machine_tables(
                            tables,
                            retention,
                            !inputs.branches.is_empty(),
                            preserve_lowered_tables,
                        );
                    }
                }
                if let Some(proofs) = batch_proofs {
                    proofs.seal_machine_output();
                }
                let in_process_seal_hits = local_in_process_proofs
                    .as_ref()
                    .map_or(0, |proofs| proofs.hits());
                let in_process_certificates =
                    in_process_seal_hits.saturating_add(pass_one_verified_goal_hits);
                let in_process_reused = local_in_process_proofs.as_ref().is_some_and(|proofs| {
                    !proofs.rechecked() && in_process_certificates != 0
                });
                let rechecked = match effective_proofs.as_ref() {
                    Some(machine_proofs) => machine_proofs.rechecked(),
                    None => batch.is_none(),
                };
                if let Some(started) = machine_start
                    && rechecked
                {
                    recheck_ns.fetch_add(
                        u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX),
                        Ordering::Relaxed,
                    );
                }
                let (machine_capture, out_seals) = if let Some((snapshot, ends)) = captured_snapshot
                {
                    let compressed_joins =
                        captured_join_witness.map(CompressedPassOneJoinWitness::compress);
                    if !capture_prelude {
                        let compressed =
                            PassOneMachineSeals::compress(machine_slot, machine_seals);
                        (
                            Some(CapturedPassOneMachine {
                                slot: machine_slot,
                                snapshot,
                                borrowed_header_ends: ends,
                                seals: Some(compressed),
                                join_witness: compressed_joins,
                                verified_goals: captured_verified_goals,
                                prepared_reuse: captured_prepared,
                            }),
                            Vec::new(),
                        )
                    } else {
                        (
                            Some(CapturedPassOneMachine {
                                slot: machine_slot,
                                snapshot,
                                borrowed_header_ends: ends,
                                seals: None,
                                join_witness: compressed_joins,
                                verified_goals: captured_verified_goals,
                                prepared_reuse: captured_prepared,
                            }),
                            machine_seals,
                        )
                    }
                } else {
                    (None, machine_seals)
                };
                Ok(StreamedMachineOutcome::Checked {
                    machine: result,
                    seals: out_seals.into_boxed_slice(),
                    facts: machine_facts,
                    capture: machine_capture,
                    unavailable: local_affine_unavailable,
                    prelude_affine,
                    in_process_certificates,
                    in_process_reused,
                })
            },
            |rank, mut outcome| {
                if let StreamedMachineOutcome::ReferenceError(error) = outcome {
                    wave_error.get_or_insert(error);
                    return;
                }
                if let StreamedMachineOutcome::Checked {
                    capture: Some(captured_machine),
                    ..
                } = &mut outcome
                {
                    if let Some(seals) = captured_machine.seals.as_mut() {
                        seals.rehome_on_coordinator();
                    }
                    if let Some(joins) = captured_machine.join_witness.as_mut() {
                        joins.rehome_on_coordinator();
                    }
                    if let Some(goals) = captured_machine.verified_goals.as_mut() {
                        goals.rehome_on_coordinator();
                    }
                    if let Some(ends_arc) = captured_machine.borrowed_header_ends.as_mut()
                        && !ends_arc.is_empty()
                    {
                        *ends_arc = std::sync::Arc::from(&**ends_arc);
                    }
                }
                let (_, slot_index) = wave_chunk[rank];
                outcome_slots[slot_index] = Some(outcome);
            },
        )
        .map_err(crate::verdict::affine::AffineStreamFailure::Refused)?;
        if let Some(error) = wave_error {
            return Err(reference_failure(error));
        }
        drop(wave_reference_ends);
        if let Some(batch) = batch.as_mut() {
            for &((_, _, machine), _) in wave_chunk {
                batch.release_decoded_inputs(machine).map_err(|detail| {
                    crate::verdict::affine::AffineStreamFailure::Refused(refusal(
                        RefusalReason::ForeignIdentity,
                        machine,
                        Construct::Machine,
                        detail,
                    ))
                })?;
            }
        }
        processed += wave_chunk.len();
        if processed < total_machines {
            wave_analyses.evict_descriptor_rows();
            borrowed_storage_summaries.evict_validated_graphs();
        }
    }
    drop(lane_scratches);
    drop(table_slots);
    drop(structures);
    let reusable_analyses = Some(wave_analyses.into_reusable());
    drop(borrowed_storage_summaries);
    if total_machines > 16_384 {
        worker_budget::purge_phase_memory();
    }
    let mut total_in_process_certificates = 0usize;
    let mut total_in_process_reused = 0usize;
    for outcome in outcome_slots.into_iter().flatten() {
        if earliest_affine_deciding.is_some() {
            break;
        }
        match outcome {
            StreamedMachineOutcome::ReferenceError(_) => {
                unreachable!("reference error resolved in wave")
            }
            StreamedMachineOutcome::Skipped => {}
            StreamedMachineOutcome::AffineRefusal(machine_id, refused) => match refused {
                crate::verdict::affine::AffineRefusal::Unsupported(refused) => {
                    unsupported_affine.push((machine_id, refused));
                }
                crate::verdict::affine::AffineRefusal::Refused(refused) => {
                    earliest_affine_deciding = Some(
                        crate::verdict::affine::AffineStreamFailure::Refused(refused),
                    );
                }
                crate::verdict::affine::AffineRefusal::Decided(verdict) => {
                    earliest_affine_deciding = Some(
                        crate::verdict::affine::AffineStreamFailure::Decided(verdict),
                    );
                }
            },
            StreamedMachineOutcome::AffineOnly(mut unavailable) => {
                affine_unestablished.append(&mut unavailable);
            }
            StreamedMachineOutcome::DischargeRefusal {
                refused,
                mut unavailable,
            } => {
                affine_unestablished.append(&mut unavailable);
                if earliest_discharge_failure.is_none() {
                    earliest_discharge_failure = Some(refused);
                }
            }
            StreamedMachineOutcome::Checked {
                machine,
                seals: outcome_seals,
                facts: machine_facts,
                capture: machine_capture,
                mut unavailable,
                prelude_affine,
                in_process_certificates,
                in_process_reused,
            } => {
                total_in_process_certificates =
                    total_in_process_certificates.saturating_add(in_process_certificates);
                total_in_process_reused += usize::from(in_process_reused);
                affine_unestablished.append(&mut unavailable);
                if let Some((machine_id, ends, claims)) = prelude_affine {
                    if !ends.is_empty() {
                        prelude_borrow_ends.push((machine_id, ends));
                    }
                    prelude_claims.push((machine_id, claims));
                }
                if earliest_discharge_failure.is_none() {
                    seals.extend(outcome_seals.into_vec());
                    if let (Some(collected), Some(mut extracted)) =
                        (&mut collected_facts, machine_facts)
                    {
                        collected.facts.append(&mut extracted.facts);
                        collected.unresolved.append(&mut extracted.unresolved);
                    }
                    if let (Some(captured_machine), Some(snapshots)) =
                        (machine_capture, &mut captured)
                    {
                        let slot = captured_machine.slot;
                        snapshots.slots[slot].machine = Some(captured_machine.snapshot);
                        snapshots.slots[slot].borrowed_header_ends =
                            captured_machine.borrowed_header_ends;
                        snapshots.slots[slot].seals = captured_machine.seals;
                        snapshots.slots[slot].join_witness = captured_machine.join_witness;
                        snapshots.slots[slot].verified_goals = captured_machine.verified_goals;
                        snapshots.slots[slot].prepared_reuse = captured_machine.prepared_reuse;
                    }
                    machines.push(machine);
                }
            }
        }
    }
    if let Some(failure) = earliest_affine_deciding {
        return Err(failure);
    }
    if !unsupported_affine.is_empty() {
        return Err(crate::verdict::affine::AffineStreamFailure::Unsupported(
            unsupported_affine,
        ));
    }
    if let Some(refused) = earliest_discharge_failure {
        return Ok(StreamedDischargeOutcome {
            affine_unestablished,
            discharge: Err(refused),
            prelude_affine: None,
            reusable_analyses: None,
        });
    }
    if let Some(collected) = &mut collected_facts {
        collected.sort_by_machine();
    }
    let pass = if reuse_ref.is_some() { 2 } else { 1 };
    if discharge_start.is_some()
        && let Some(batch) = &batch
    {
        batch.report_stdlib_reuse(pass);
    }
    let (batch_reused, batch_certificates) = batch.map_or((0, 0), ledger::Batch::finish);
    if let Some(started) = discharge_start {
        let total = module.machines.len();
        let reused = (batch_reused + pass_hits.into_inner() + total_in_process_reused).min(total);
        let rechecked = total.saturating_sub(reused);
        let certificates = batch_certificates.saturating_add(total_in_process_certificates);
        let decision = if reused == 0 { "FULL_RECHECK" } else { "REUSE" };
        eprintln!(
            "[tier6a] reused={reused} rechecked={rechecked} total={total} decision={decision} pass={pass} certificates={certificates} recheck_us={:.3} discharge_us={:.3}",
            recheck_ns.into_inner() as f64 / 1000.0,
            started.elapsed().as_secs_f64() * 1e6
        );
    }
    if let PassOneDischargeReuse::Capture(out) = &mut pass_one_reuse {
        **out = captured;
    }
    let prelude_affine = if capture_prelude && affine_unestablished.is_empty() {
        Some(VerifiedAffine {
            borrow_ends: std::sync::Arc::from(prelude_borrow_ends),
            claims: prelude_claims,
        })
    } else {
        None
    };
    Ok(StreamedDischargeOutcome {
        affine_unestablished,
        discharge: Ok(Discharge {
            #[cfg(test)]
            in_process_certificates: total_in_process_certificates,
            machines,
            seals,
            semantic_facts: collected_facts,
        }),
        prelude_affine,
        reusable_analyses,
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
    let prepared = prepare_discharge(elaboration, laws, None, activity)?;
    let discharged = elaboration.with_provisional_provider_candidates(|elaboration| {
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
#[derive(Default)]
pub(crate) struct Unreached {
    pub(crate) formals: IdTable<MachineId, Vec<ValueId>>,
    pub(crate) results: IdTable<MachineId, bool>,
    pub(crate) witnesses: IdTable<MachineId, Vec<prove::ResultWitness>>,
}

impl Unreached {
    /// The unreached values of the machine `lowered`: its marked formals and
    /// the results of its calls of marked helpers.
    pub(crate) fn values(&self, lowered: &TerminalMachine, tables: &MachineTables) -> Vec<ValueId> {
        let mut values = self.formals.get(lowered.id).cloned().unwrap_or_default();
        if self.results.is_empty() {
            return values;
        }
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
        let mut call_result_witnesses = Vec::new();
        if self.witnesses.is_empty() {
            return call_result_witnesses;
        }
        for call in tables.invocations.values() {
            if let Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) =
                call.callee
                && let Some(witnesses) = self.witnesses.get(callee)
                && !witnesses.is_empty()
                && let InvocationSite::Operation(operation) = call.site
                && let Some(result) = operation_result(lowered, operation)
            {
                let actuals = crate::scalar_actuals(&call.actuals);
                call_result_witnesses.push(prove::CallResultWitness {
                    result,
                    actuals,
                    witnesses: witnesses.clone(),
                });
            }
        }
        call_result_witnesses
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
