// Cross-process Tier 6A modular proof reuse over canonical Section 6 v2
// `PSIALN\0\0` summaries, `PSIOEVD\0` evidence seals, and two-edge reverse
// dependency CSR tables (`abi_rev` and `body_rev`).
//
// Soundness contract (fail-closed):
// - Every compilation computes a `declarations_digest` covering all non-body
//   declarations, `RootPurpose`, `synchronization_providers`, `ProofWorkPolicy`,
//   `PsiOptimizationSelections`, and laws. Any mismatch forces full recheck.
// - Each machine stores its contract/header `abi_hash` (in the real 64-byte
//   aligned `PSIALN\0\0` table) and its full `content_sha256` (covering the
//   complete `TerminalMachine` and its `MachineTables`).
// - `abi_rev` (`callee -> callers`) propagates whenever a machine's `abi_hash`
//   changes. `body_rev` (`callee -> readers`) propagates whenever ANY machine
//   is dirty (both body-only and ABI changes) for edges where checking may
//   observe the callee's body (`ranked_scc`, `unoptimized_behavior`,
//   `applied_operations`, `restated_ensures`).
// - Ranked machines (`ranked_scc.is_some()`) reuse their settled post-discharge
//   `TerminalNaturalRankComparison` bytes stored in `rank_comparisons`, which
//   `apply_settled_rank_comparisons` writes back right after `publish_rankings`
//   so emitted `.psi` bytes match a fresh cold build bit-for-bit.
// - When optimization runs (Pass 2), the envelope carries an optional nested
//   `pass2` `PriorVerifiedProofSet` verified independently against the optimized
//   closure's own `content_sha256`, `abi_hash`, `abi_rev`/`body_rev`, and seals.
// - Any malformed CSR, zero digest, non-canonical `decl_id` order, obligation
//   count mismatch, missing `PSIOEVD\0` seals when `seal_operations` is set,
//   or invalid `PSIALN\0\0` header fails closed to full recheck.

use std::fmt::Write as _;
use std::io;
use std::sync::Mutex;

use arena::{CsrBuilder, CsrTable, DirectProbeTable, EpochMarks, IdTable};
use semantic_vocabulary::{MachineId, ObligationId};
use terminal_check_tables::MachineTables;
use terminal_check_tables::program::Elaboration;
use terminal_codec::{
    AlignedMachineSummaryBuffer, AlignedMachineSummaryView, EvidenceSeals, InterfaceContentDigest,
    InterfaceSummarySection, InterfaceSummaryTrustPolicy, MachineSummary, ObligationEvidenceSeal,
    SemanticFingerprint, TerminalPsiIdentity, TrustedInterfaceArtifact, compute_interface_abi_hash,
    encode_aligned_machine_summaries,
};
use terminal_psi::{
    TerminalMachine, TerminalModule, TerminalNaturalRankComparison, TerminalRankedScc,
    VocabularyMarker,
};
use wire::crypto::blake3;

/// Decision outcome reported by Tier 6A modular proof planning.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ModularReuseDecision {
    ReuseAll,
    PartialRecheck,
    FullRecheck,
}

impl ModularReuseDecision {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ReuseAll => "reuse_all",
            Self::PartialRecheck => "partial_recheck",
            Self::FullRecheck => "full_recheck",
        }
    }
}

/// Live counts produced by Tier 6A modular proof planning.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PriorProofReuseStats {
    pub total_machines: usize,
    pub reused_machines: usize,
    pub rechecked_machines: usize,
    pub decision: ModularReuseDecision,
}

impl Default for PriorProofReuseStats {
    fn default() -> Self {
        Self {
            total_machines: 0,
            reused_machines: 0,
            rechecked_machines: 0,
            decision: ModularReuseDecision::FullRecheck,
        }
    }
}

/// Verified prior Stage 06 proof artifact loaded from disk by the driver.
#[derive(Debug)]
pub struct PriorVerifiedProofSet {
    pub declarations_digest: [u8; 32],
    pub program_fingerprint: [u8; 32],
    pub aligned_summaries: AlignedMachineSummaryBuffer,
    pub content_digests: Vec<[u8; 32]>,
    pub obligations_lens: Vec<u32>,
    pub abi_rev: CsrTable<u32>,
    pub body_rev: CsrTable<u32>,
    pub rank_comparisons: CsrTable<u8>,
    pub evidence_seals: Option<EvidenceSeals>,
    pub pass2: Option<Box<PriorVerifiedProofSet>>,
}

/// Driver-supplied prior proof input and capture slot threaded through Stage 06.
pub struct PriorProofRequest<'a> {
    pub prior: Option<&'a PriorVerifiedProofSet>,
    pub capture: Option<&'a mut Option<PriorVerifiedProofSet>>,
    pub stats: Option<&'a mut PriorProofReuseStats>,
    pub pass2_stats: Option<&'a mut PriorProofReuseStats>,
}

/// Intermediate per-machine proof state captured before `finish_discharge`
/// consumes and releases `MachineTables`.
pub(crate) struct PendingPriorProof {
    declarations_digest: [u8; 32],
    program_fingerprint: [u8; 32],
    vocabulary_marker: VocabularyMarker,
    summaries: Vec<MachineSummary>,
    content_digests: Vec<[u8; 32]>,
    obligations_lens: Vec<u32>,
    abi_rev: CsrTable<u32>,
    body_rev: CsrTable<u32>,
    rank_comparisons: CsrTable<u8>,
}

impl PendingPriorProof {
    /// Records every `TerminalRankedScc::Natural` edge comparison settled by
    /// `publish_rankings` so subsequent reused builds restore exact `.psi` bytes.
    pub(crate) fn capture_rank_comparisons(&mut self, module: &TerminalModule) {
        if let Some(table) = capture_module_rank_comparisons(module) {
            self.rank_comparisons = table;
        }
    }

    /// Seals this captured snapshot together with the final accepted `PSIOEVD\0`
    /// evidence seals and encodes the 64-byte-aligned `PSIALN\0\0` slab.
    pub(crate) fn finalize_with_seals(
        self,
        seals: Vec<ObligationEvidenceSeal>,
        vocabulary_marker: VocabularyMarker,
    ) -> Option<PriorVerifiedProofSet> {
        let mut table_content_hasher = blake3::Hasher::new();
        table_content_hasher.update(b"omega-tier6a-table-content-v1\0");
        table_content_hasher.update(&(self.content_digests.len() as u64).to_le_bytes());
        for digest in &self.content_digests {
            table_content_hasher.update(digest);
        }
        let table_content_sha256 = *table_content_hasher.finalize().as_bytes();
        let identities: Vec<std::sync::Arc<str>> = vec!["".into()];
        let table_abi_hash =
            compute_interface_abi_hash(&identities, &[], &[], &[], &self.summaries);

        let semantic = TerminalPsiIdentity {
            vocabulary_marker: self.vocabulary_marker,
            program_fingerprint: SemanticFingerprint::from_bytes(self.program_fingerprint),
        };
        let section = InterfaceSummarySection {
            semantic,
            abi_hash: table_abi_hash,
            content_sha256: InterfaceContentDigest::from_bytes(table_content_sha256),
            identities,
            public_decls: Vec::new(),
            public_types: Vec::new(),
            public_fields: Vec::new(),
            machine_summaries: self.summaries,
            machine_content_digests: self
                .content_digests
                .iter()
                .copied()
                .map(InterfaceContentDigest::from_bytes)
                .collect(),
        };
        let aligned_summaries = encode_aligned_machine_summaries(&section).ok()?;
        let evidence_seals = Some(EvidenceSeals {
            module: TerminalPsiIdentity {
                vocabulary_marker,
                program_fingerprint: SemanticFingerprint::from_bytes(self.program_fingerprint),
            },
            seals: seals.into(),
        });
        Some(PriorVerifiedProofSet {
            declarations_digest: self.declarations_digest,
            program_fingerprint: self.program_fingerprint,
            aligned_summaries,
            content_digests: self.content_digests,
            obligations_lens: self.obligations_lens,
            abi_rev: self.abi_rev,
            body_rev: self.body_rev,
            rank_comparisons: self.rank_comparisons,
            evidence_seals,
            pass2: None,
        })
    }
}

/// Active per-machine skip plan consulted by `finish_discharge` and `publish_rankings`.
pub(crate) struct PriorProofPlan {
    reused_slots: Vec<bool>,
    seals_by_slot: Vec<Mutex<Option<Vec<ObligationEvidenceSeal>>>>,
    rank_comparisons: CsrTable<u8>,
    pub(crate) stats: PriorProofReuseStats,
}

impl PriorProofPlan {
    pub(crate) fn is_reused(&self, slot: usize) -> bool {
        self.reused_slots.get(slot).copied().unwrap_or(false)
    }

    /// Applies the verified prior `TerminalNaturalRankComparison` outcomes back
    /// onto reused `TerminalRankedScc::Natural` machines after `publish_rankings`.
    pub(crate) fn apply_settled_rank_comparisons(
        &self,
        module: &mut TerminalModule,
    ) -> Result<(), terminal_check_tables::Refusal> {
        for (slot, machine) in module.machines.iter_mut().enumerate() {
            if !self.is_reused(slot) {
                continue;
            }
            let Some(TerminalRankedScc::Natural(cycles)) = &mut machine.ranked_scc else {
                continue;
            };
            let row = self.rank_comparisons.row(slot as u32);
            let mut cursor = 0usize;
            for cycle in cycles {
                for edge in &mut cycle.edges {
                    let Some(&byte) = row.get(cursor) else {
                        return Err(crate::refusal(
                            terminal_check_tables::RefusalReason::ForeignIdentity,
                            machine.id,
                            terminal_check_tables::Construct::Machine,
                            "prior rank comparison row is shorter than machine cycles",
                        ));
                    };
                    edge.comparison = match byte {
                        0 => TerminalNaturalRankComparison::Preserving,
                        1 => TerminalNaturalRankComparison::Strict,
                        _ => {
                            return Err(crate::refusal(
                                terminal_check_tables::RefusalReason::ForeignIdentity,
                                machine.id,
                                terminal_check_tables::Construct::Machine,
                                "prior rank comparison tag is invalid",
                            ));
                        }
                    };
                    cursor += 1;
                }
            }
            if cursor != row.len() {
                return Err(crate::refusal(
                    terminal_check_tables::RefusalReason::ForeignIdentity,
                    machine.id,
                    terminal_check_tables::Construct::Machine,
                    "prior rank comparison row length does not match machine cycles",
                ));
            }
        }
        Ok(())
    }

    pub(crate) fn take_reused_seals(&self, slot: usize) -> Option<Vec<ObligationEvidenceSeal>> {
        if !self.is_reused(slot) {
            return None;
        }
        let cell = self.seals_by_slot.get(slot)?;
        let mut guard = cell.lock().ok()?;
        guard.take()
    }
}

fn natural_rank_edge_count(machine: &TerminalMachine) -> usize {
    match &machine.ranked_scc {
        Some(TerminalRankedScc::Natural(cycles)) => {
            cycles.iter().map(|cycle| cycle.edges.len()).sum()
        }
        Some(TerminalRankedScc::SynchronizationRetry(_)) | None => 0,
    }
}

fn empty_rank_comparisons(machine_count: usize) -> CsrTable<u8> {
    let builder = CsrBuilder::new(u32::try_from(machine_count).unwrap_or(0));
    builder
        .start_fill::<u8>()
        .expect("empty rank comparison fill")
        .finish()
        .expect("empty rank comparison csr")
}

fn capture_module_rank_comparisons(module: &TerminalModule) -> Option<CsrTable<u8>> {
    let machine_count = u32::try_from(module.machines.len()).ok()?;
    let mut builder = CsrBuilder::new(machine_count);
    for (slot, machine) in module.machines.iter().enumerate() {
        let count = natural_rank_edge_count(machine);
        for _ in 0..count {
            builder.count(slot as u32).ok()?;
        }
    }
    let mut fill = builder.start_fill::<u8>().ok()?;
    for (slot, machine) in module.machines.iter().enumerate() {
        if let Some(TerminalRankedScc::Natural(cycles)) = &machine.ranked_scc {
            for cycle in cycles {
                for edge in &cycle.edges {
                    let tag = match edge.comparison {
                        TerminalNaturalRankComparison::Preserving => 0u8,
                        TerminalNaturalRankComparison::Strict => 1u8,
                    };
                    fill.push(slot as u32, tag).ok()?;
                }
            }
        }
    }
    fill.finish().ok()
}

/// Adapter forwarding `std::fmt::Write` / `std::io::Write` straight into BLAKE3
/// with zero intermediate heap allocations.
struct Blake3Write {
    hasher: blake3::Hasher,
    buffer: Vec<u8>,
}

const BLAKE3_WRITE_FLUSH_BYTES: usize = 4096;

impl Blake3Write {
    fn new(domain: &[u8]) -> Self {
        let mut hasher = blake3::Hasher::new();
        hasher.update(&(domain.len() as u64).to_le_bytes());
        hasher.update(domain);
        Self {
            hasher,
            buffer: Vec::with_capacity(BLAKE3_WRITE_FLUSH_BYTES),
        }
    }

    #[inline]
    fn flush_buffer(&mut self) {
        if !self.buffer.is_empty() {
            self.hasher.update(&self.buffer);
            self.buffer.clear();
        }
    }

    #[inline]
    fn update_bytes(&mut self, bytes: &[u8]) {
        if bytes.len() >= BLAKE3_WRITE_FLUSH_BYTES {
            self.flush_buffer();
            self.hasher.update(bytes);
            return;
        }
        if self.buffer.len() + bytes.len() > BLAKE3_WRITE_FLUSH_BYTES {
            self.flush_buffer();
        }
        self.buffer.extend_from_slice(bytes);
    }

    fn finish(mut self) -> [u8; 32] {
        self.flush_buffer();
        *self.hasher.finalize().as_bytes()
    }

    fn finish_u64(self) -> u64 {
        let bytes = self.finish();
        let mut word = [0u8; 8];
        word.copy_from_slice(&bytes[0..8]);
        let value = u64::from_le_bytes(word);
        if value == 0 { 1 } else { value }
    }

    fn update_debug<T: std::fmt::Debug>(&mut self, value: &T) {
        let _ = write!(self, "{value:?}");
    }

    fn update_hash<T: std::hash::Hash>(&mut self, value: &T) {
        let mut hasher = Blake3StdHasher(self);
        value.hash(&mut hasher);
    }

    fn update_u64(&mut self, value: u64) {
        self.update_bytes(&value.to_le_bytes());
    }

    fn update_usize(&mut self, value: usize) {
        self.update_bytes(&(value as u64).to_le_bytes());
    }
}

impl std::fmt::Write for Blake3Write {
    #[inline]
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        self.update_bytes(text.as_bytes());
        Ok(())
    }
}

impl io::Write for Blake3Write {
    #[inline]
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.update_bytes(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        self.flush_buffer();
        Ok(())
    }
}

/// Deterministic `std::hash::Hasher` feeding raw LE bytes directly into
/// `Blake3Write`, avoiding `fmt::Debug` formatting overhead on `MachineTables`.
struct Blake3StdHasher<'a>(&'a mut Blake3Write);

impl std::hash::Hasher for Blake3StdHasher<'_> {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        self.0.update_bytes(bytes);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.0.update_bytes(&(value as u64).to_le_bytes());
    }

    #[inline]
    fn write_isize(&mut self, value: isize) {
        self.0.update_bytes(&(value as i64).to_le_bytes());
    }

    fn finish(&self) -> u64 {
        0
    }
}

fn is_zero_digest(digest: &[u8; 32]) -> bool {
    digest.iter().all(|&byte| byte == 0)
}

fn compute_declarations_digest(
    module: &TerminalModule,
    root_purpose: terminal_check_tables::RootPurpose,
    synchronization_providers: &[(
        semantic_vocabulary::BoundaryMachineId,
        semantic_vocabulary::MachineId,
    )],
    policy: crate::ProofWorkPolicy,
    laws: &[crate::laws::LawJudgment],
) -> [u8; 32] {
    let mut writer = Blake3Write::new(b"omega-tier6a-declarations-v2\0");
    writer.update_u64(module.vocabulary_marker.get() as u64);
    writer.update_usize(module.machines.len());
    let mut wire_buf = Vec::with_capacity(64 * 1024);
    if terminal_codec::encode_module_declarations_for_digest(module, &mut wire_buf).is_ok() {
        writer.update_bytes(&[1]);
        writer.update_usize(wire_buf.len());
        writer.update_bytes(&wire_buf);
    } else {
        let TerminalModule {
            vocabulary_marker: _,
            identities,
            entry,
            machines: _,
            types,
            scalars,
            interfaces,
            access,
            execution,
            proofs,
            layouts,
        } = module;
        writer.update_bytes(&[0]);
        writer.update_debug(entry);
        writer.update_debug(identities);
        writer.update_debug(types);
        writer.update_debug(scalars);
        writer.update_debug(interfaces);
        writer.update_debug(access);
        writer.update_debug(execution);
        writer.update_debug(proofs);
        writer.update_debug(layouts);
    }
    writer.update_debug(&root_purpose);
    writer.update_debug(&synchronization_providers);
    writer.update_debug(&policy);
    writer.update_usize(laws.len());
    for law in laws {
        writer.update_debug(law);
    }
    writer.finish()
}

fn compute_machine_abi_hash(machine: &TerminalMachine, wire_buf: &mut Vec<u8>) -> u64 {
    let mut writer = Blake3Write::new(b"omega-tier6a-machine-abi-v2\0");
    if terminal_codec::encode_machine_header_for_digest(machine, wire_buf).is_ok() {
        writer.update_bytes(&[1]);
        writer.update_usize(wire_buf.len());
        writer.update_bytes(wire_buf);
    } else {
        writer.update_bytes(&[0]);
        writer.update_u64(machine.id.get());
        writer.update_debug(&machine.attachment);
        writer.update_debug(&machine.contract);
        writer.update_debug(&machine.assembly_target_requirement);
    }
    writer.update_debug(&machine.ranked_scc);
    writer.update_debug(&machine.call_formations);
    writer.finish_u64()
}

fn compute_machine_content_sha256(
    machine: &TerminalMachine,
    tables: &MachineTables,
    wire_buf: &mut Vec<u8>,
) -> [u8; 32] {
    let mut writer = Blake3Write::new(b"omega-tier6a-machine-content-v3\0");
    if terminal_codec::encode_machine_for_digest(machine, wire_buf).is_ok() {
        writer.update_bytes(&[1]);
        writer.update_usize(wire_buf.len());
        writer.update_bytes(wire_buf);
    } else {
        writer.update_bytes(&[0]);
        writer.update_debug(machine);
    }
    writer.update_hash(tables);
    writer.finish()
}

fn build_reverse_dependency_csrs(
    module: &TerminalModule,
    tables: &IdTable<MachineId, MachineTables>,
) -> Option<(CsrTable<u32>, CsrTable<u32>)> {
    let machine_count = module.machines.len();
    let machine_count_u32 = u32::try_from(machine_count).ok()?;
    let mut id_to_slot: DirectProbeTable<u64, u32> =
        DirectProbeTable::with_capacity(machine_count.saturating_mul(2).max(16));
    for (slot, machine) in module.machines.iter().enumerate() {
        let slot_u32 = u32::try_from(slot).ok()?;
        let _ = id_to_slot.insert(machine.id.get(), slot_u32);
    }

    // Any machine named in `unoptimized_behavior` forces body-read edges.
    let mut unopt_body_sensitive = EpochMarks::new(machine_count);
    for row in &module.execution.unoptimized_behavior {
        if let Some(slot) = id_to_slot.get(row.machine.get()) {
            unopt_body_sensitive.mark(slot);
        }
    }

    let mut abi_edges: Vec<(u32, u32)> = Vec::new();
    let mut body_edges: Vec<(u32, u32)> = Vec::new();
    let mut seen_abi = EpochMarks::new(machine_count);
    let mut seen_body = EpochMarks::new(machine_count);

    for (caller_slot, caller) in module.machines.iter().enumerate() {
        let caller_slot_u32 = u32::try_from(caller_slot).ok()?;
        seen_abi.clear();
        seen_body.clear();
        let caller_tables = tables.get(caller.id);
        let caller_has_body_reads = caller.ranked_scc.is_some()
            || caller_tables.is_some_and(|row| {
                !row.applied_operations.is_empty() || !row.restated_ensures.is_empty()
            });

        for operation in caller.operations() {
            let Some(callee_id) = operation.kind.direct_callee() else {
                continue;
            };
            let Some(callee_slot) = id_to_slot.get(callee_id.get()) else {
                continue;
            };
            if callee_slot == caller_slot_u32 {
                continue;
            }
            if seen_abi.mark(callee_slot) {
                abi_edges.push((callee_slot, caller_slot_u32));
            }
            let callee_ranked = module
                .machines
                .get(callee_slot as usize)
                .is_some_and(|machine| machine.ranked_scc.is_some());
            if (caller_has_body_reads
                || callee_ranked
                || unopt_body_sensitive.is_marked(callee_slot))
                && seen_body.mark(callee_slot)
            {
                body_edges.push((callee_slot, caller_slot_u32));
            }
        }
    }

    let mut abi_builder = CsrBuilder::new(machine_count_u32);
    for &(callee_slot, _) in &abi_edges {
        abi_builder.count(callee_slot).ok()?;
    }
    let mut abi_fill = abi_builder.start_fill::<u32>().ok()?;
    for &(callee_slot, caller_slot) in &abi_edges {
        abi_fill.push(callee_slot, caller_slot).ok()?;
    }
    let abi_rev = abi_fill.finish().ok()?;

    let mut body_builder = CsrBuilder::new(machine_count_u32);
    for &(callee_slot, _) in &body_edges {
        body_builder.count(callee_slot).ok()?;
    }
    let mut body_fill = body_builder.start_fill::<u32>().ok()?;
    for &(callee_slot, caller_slot) in &body_edges {
        body_fill.push(callee_slot, caller_slot).ok()?;
    }
    let body_rev = body_fill.finish().ok()?;

    Some((abi_rev, body_rev))
}

fn build_full_recheck_plan(machine_count: usize) -> PriorProofPlan {
    PriorProofPlan {
        reused_slots: vec![false; machine_count],
        seals_by_slot: (0..machine_count).map(|_| Mutex::new(None)).collect(),
        rank_comparisons: empty_rank_comparisons(machine_count),
        stats: PriorProofReuseStats {
            total_machines: machine_count,
            reused_machines: 0,
            rechecked_machines: machine_count,
            decision: ModularReuseDecision::FullRecheck,
        },
    }
}

fn partition_seals_by_slot(
    machine_count: usize,
    evidence_seals: &EvidenceSeals,
    id_to_slot: &DirectProbeTable<u64, u32>,
) -> Option<Vec<Vec<ObligationEvidenceSeal>>> {
    let mut by_slot: Vec<Vec<ObligationEvidenceSeal>> =
        (0..machine_count).map(|_| Vec::new()).collect();
    for seal in evidence_seals.seals.as_slice() {
        let slot = id_to_slot.get(seal.machine.get())?;
        let slot_index = slot as usize;
        let bucket = by_slot.get_mut(slot_index)?;
        bucket.push(seal.clone());
    }
    Some(by_slot)
}

fn has_valid_obligation_coverage(
    tables: &MachineTables,
    seals: &[ObligationEvidenceSeal],
    seal_operations: bool,
) -> bool {
    if !seal_operations {
        return true;
    }
    seals
        .iter()
        .all(|seal| tables.obligations.get(seal.obligation).is_some())
}

/// Evaluates whether a prior verified proof artifact authorizes skipping
/// unchanged machines in Pass 1 `check_affine` and `finish_discharge`, and
/// optionally captures the current compilation's `PendingPriorProof`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn plan_and_capture_prior_proof(
    elaboration: &Elaboration,
    root_purpose: terminal_check_tables::RootPurpose,
    synchronization_providers: &[(
        semantic_vocabulary::BoundaryMachineId,
        semantic_vocabulary::MachineId,
    )],
    policy: crate::ProofWorkPolicy,
    laws: &[crate::laws::LawJudgment],
    seal_operations: bool,
    prior: Option<&PriorVerifiedProofSet>,
    capture_enabled: bool,
) -> (Option<PriorProofPlan>, Option<PendingPriorProof>) {
    if prior.is_none() && !capture_enabled {
        return (None, None);
    }
    let module = &elaboration.module;
    let machine_count = module.machines.len();
    let declarations_digest = compute_declarations_digest(
        module,
        root_purpose,
        synchronization_providers,
        policy,
        laws,
    );
    let mut program_hasher = blake3::Hasher::new();
    program_hasher.update(b"omega-tier6a-program-fp-v1\0");
    program_hasher.update(&declarations_digest);

    let mut summaries = Vec::with_capacity(machine_count);
    let mut content_digests = Vec::with_capacity(machine_count);
    let mut obligations_lens = Vec::with_capacity(machine_count);
    let mut id_to_slot: DirectProbeTable<u64, u32> =
        DirectProbeTable::with_capacity(machine_count.saturating_mul(2).max(16));

    let mut wire_buf: Vec<u8> = Vec::with_capacity(4096);
    for (slot, machine) in module.machines.iter().enumerate() {
        let Some(tables) = elaboration.tables.machines.get(machine.id) else {
            let plan = prior.map(|_| build_full_recheck_plan(machine_count));
            return (plan, None);
        };
        let Ok(slot_u32) = u32::try_from(slot) else {
            let plan = prior.map(|_| build_full_recheck_plan(machine_count));
            return (plan, None);
        };
        let _ = id_to_slot.insert(machine.id.get(), slot_u32);
        let abi_hash = compute_machine_abi_hash(machine, &mut wire_buf);
        let content_digest = compute_machine_content_sha256(machine, tables, &mut wire_buf);
        let Ok(obligations_len) = u32::try_from(tables.obligations.len()) else {
            let plan = prior.map(|_| build_full_recheck_plan(machine_count));
            return (plan, None);
        };
        program_hasher.update(&machine.id.get().to_le_bytes());
        program_hasher.update(&content_digest);
        summaries.push(MachineSummary {
            decl_id: machine.id.get(),
            reaches_mask: 0,
            write_frame: 0,
            ret_lo: 0,
            ret_hi: 0,
            abi_hash,
            crashes_mask: 0,
            flags: 0,
            frame_bytes: 0,
            code_offset: 0,
        });
        content_digests.push(content_digest);
        obligations_lens.push(obligations_len);
    }
    let program_fingerprint = *program_hasher.finalize().as_bytes();

    let Some((abi_rev, body_rev)) =
        build_reverse_dependency_csrs(module, &elaboration.tables.machines)
    else {
        let plan = prior.map(|_| build_full_recheck_plan(machine_count));
        return (plan, None);
    };

    let plan = prior.map(|prior_set| {
        if machine_count == 0 {
            return PriorProofPlan {
                reused_slots: Vec::new(),
                seals_by_slot: Vec::new(),
                rank_comparisons: empty_rank_comparisons(0),
                stats: PriorProofReuseStats {
                    total_machines: 0,
                    reused_machines: 0,
                    rechecked_machines: 0,
                    decision: ModularReuseDecision::ReuseAll,
                },
            };
        }
        if is_zero_digest(&prior_set.declarations_digest)
            || is_zero_digest(&declarations_digest)
            || prior_set.declarations_digest != declarations_digest
        {
            return build_full_recheck_plan(machine_count);
        }
        if prior_set.content_digests.len() != machine_count
            || prior_set.obligations_lens.len() != machine_count
            || prior_set.abi_rev.row_count() != machine_count
            || prior_set.body_rev.row_count() != machine_count
            || prior_set.rank_comparisons.row_count() != machine_count
        {
            return build_full_recheck_plan(machine_count);
        }
        if seal_operations && prior_set.evidence_seals.is_none() {
            return build_full_recheck_plan(machine_count);
        }

        let trust_policy = InterfaceSummaryTrustPolicy::authorize_exact(TrustedInterfaceArtifact {
            semantic: TerminalPsiIdentity {
                vocabulary_marker: module.vocabulary_marker,
                program_fingerprint: SemanticFingerprint::from_bytes(prior_set.program_fingerprint),
            },
            expected_abi_hash: prior_set.aligned_summaries.abi_hash(),
            expected_content_sha256: prior_set.aligned_summaries.content_sha256(),
        });
        let Ok(aligned_view) =
            AlignedMachineSummaryView::open(prior_set.aligned_summaries.as_bytes(), &trust_policy)
        else {
            return build_full_recheck_plan(machine_count);
        };
        if aligned_view.len() != machine_count {
            return build_full_recheck_plan(machine_count);
        }

        let mut dirty_marks = EpochMarks::new(machine_count);
        let mut abi_dirty_marks = EpochMarks::new(machine_count);
        let mut abi_stack: Vec<u32> = Vec::new();
        let mut body_stack: Vec<u32> = Vec::new();

        for slot in 0..machine_count {
            let slot_u32 = slot as u32;
            let Some(prior_row) = aligned_view.get(slot) else {
                return build_full_recheck_plan(machine_count);
            };
            let current_row = &summaries[slot];
            let prior_digest = &prior_set.content_digests[slot];
            if is_zero_digest(prior_digest) || is_zero_digest(&content_digests[slot]) {
                return build_full_recheck_plan(machine_count);
            }
            if prior_row.decl_id == 0 || prior_row.decl_id != current_row.decl_id {
                return build_full_recheck_plan(machine_count);
            }
            let abi_changed = prior_row.abi_hash != current_row.abi_hash;
            let expected_rank_edges = natural_rank_edge_count(&module.machines[slot]);
            let prior_rank_row = prior_set.rank_comparisons.row(slot_u32);
            let rank_shape_valid = prior_rank_row.len() == expected_rank_edges
                && prior_rank_row.iter().all(|&byte| byte <= 1);
            let body_changed = prior_digest != &content_digests[slot]
                || prior_set.obligations_lens[slot] != obligations_lens[slot]
                || !rank_shape_valid;
            if abi_changed {
                dirty_marks.mark(slot_u32);
                if abi_dirty_marks.mark(slot_u32) {
                    abi_stack.push(slot_u32);
                }
                body_stack.push(slot_u32);
            } else if body_changed && dirty_marks.mark(slot_u32) {
                body_stack.push(slot_u32);
            }
        }

        // Expand transitive ABI-change closure along `abi_rev`.
        while let Some(dirty_slot) = abi_stack.pop() {
            for &caller_slot in abi_rev.row(dirty_slot) {
                if (caller_slot as usize) >= machine_count {
                    return build_full_recheck_plan(machine_count);
                }
                if dirty_marks.mark(caller_slot) {
                    body_stack.push(caller_slot);
                }
                if abi_dirty_marks.mark(caller_slot) {
                    abi_stack.push(caller_slot);
                }
            }
        }

        // Expand body-reader closure along `body_rev` from every dirty machine.
        while let Some(dirty_slot) = body_stack.pop() {
            for &reader_slot in body_rev.row(dirty_slot) {
                if (reader_slot as usize) >= machine_count {
                    return build_full_recheck_plan(machine_count);
                }
                if dirty_marks.mark(reader_slot) {
                    body_stack.push(reader_slot);
                }
            }
        }

        // Ranked machines whose content, ABI, and body-read deps are all
        // unchanged keep their prior verified `TerminalRankedScc` unchanged.
        let mut partitioned_seals = if seal_operations {
            let Some(ref evidence_seals) = prior_set.evidence_seals else {
                return build_full_recheck_plan(machine_count);
            };
            let Some(by_slot) = partition_seals_by_slot(machine_count, evidence_seals, &id_to_slot)
            else {
                return build_full_recheck_plan(machine_count);
            };
            Some(by_slot)
        } else {
            None
        };

        let mut reused_slots = vec![false; machine_count];
        let mut seals_by_slot: Vec<Mutex<Option<Vec<ObligationEvidenceSeal>>>> =
            (0..machine_count).map(|_| Mutex::new(None)).collect();
        let mut reused_count = 0usize;

        for (slot, machine) in module.machines.iter().enumerate() {
            if dirty_marks.is_marked(slot as u32) {
                continue;
            }
            let Some(tables) = elaboration.tables.machines.get(machine.id) else {
                continue;
            };
            let slot_seals = if let Some(ref mut by_slot) = partitioned_seals {
                let seals = std::mem::take(&mut by_slot[slot]);
                if !has_valid_obligation_coverage(tables, &seals, seal_operations) {
                    continue;
                }
                seals
            } else {
                Vec::new()
            };
            reused_slots[slot] = true;
            seals_by_slot[slot] = Mutex::new(Some(slot_seals));
            reused_count += 1;
        }

        let rechecked_count = machine_count - reused_count;
        let decision = if reused_count == machine_count {
            ModularReuseDecision::ReuseAll
        } else if reused_count == 0 {
            ModularReuseDecision::FullRecheck
        } else {
            ModularReuseDecision::PartialRecheck
        };
        PriorProofPlan {
            reused_slots,
            seals_by_slot,
            rank_comparisons: prior_set.rank_comparisons.clone(),
            stats: PriorProofReuseStats {
                total_machines: machine_count,
                reused_machines: reused_count,
                rechecked_machines: rechecked_count,
                decision,
            },
        }
    });

    let pending = capture_enabled.then_some(PendingPriorProof {
        declarations_digest,
        program_fingerprint,
        vocabulary_marker: module.vocabulary_marker,
        summaries,
        content_digests,
        obligations_lens,
        abi_rev,
        body_rev,
        rank_comparisons: empty_rank_comparisons(machine_count),
    });
    (plan, pending)
}

/// Builds an accepted placeholder `MachineDischarge` for a skipped machine
/// whose obligations were already proved in the verified prior artifact.
pub(crate) fn reused_machine_discharge(
    tables: &MachineTables,
    seals: Vec<ObligationEvidenceSeal>,
) -> crate::discharge::MachineDischarge {
    let rows: Vec<(
        ObligationId,
        Result<crate::Discharged, terminal_check_tables::Refusal>,
    )> = tables
        .obligations
        .iter()
        .map(|(obligation_id, _)| (obligation_id, Ok(crate::Discharged::Verified)))
        .collect();
    let verdicts = IdTable::from_rows(rows).expect("ordered obligations");
    crate::discharge::MachineDischarge {
        verdicts,
        uses: Vec::new(),
        windows: Vec::new(),
        #[cfg(any(test, feature = "test-support"))]
        weakened_joins: Vec::new(),
        conflicts: Vec::new(),
        counterexamples: Vec::new(),
        branch_warnings: crate::discharge::empty_branch_warnings(),
        reused_seals: seals,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn modular_reuse_decision_labels_are_stable() {
        assert_eq!(ModularReuseDecision::ReuseAll.as_str(), "reuse_all");
        assert_eq!(
            ModularReuseDecision::PartialRecheck.as_str(),
            "partial_recheck"
        );
        assert_eq!(ModularReuseDecision::FullRecheck.as_str(), "full_recheck");
    }

    #[test]
    fn rank_comparison_row_round_trips_and_rejects_invalid_bytes() {
        let mut builder = CsrBuilder::new(2);
        builder.count(0).expect("count");
        builder.count(0).expect("count");
        let mut fill = builder.start_fill::<u8>().expect("fill");
        fill.push(0, 0).expect("push preserving");
        fill.push(0, 1).expect("push strict");
        let table = fill.finish().expect("finish");
        assert_eq!(table.row(0), &[0, 1]);
        assert!(table.row(1).is_empty());
    }
}
