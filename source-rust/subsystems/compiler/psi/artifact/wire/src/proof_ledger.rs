//! Optional source-checking certificates after the canonical PSIART sections
//! (Section 6 `PSIALN\0\0` revision 4: unified compact Oracle-PCC columnar
//! layout for ordinary modular `.psi` artifacts and aligned per-machine
//! `PSIOEVD\0` format-4 Oracle-PCC spans for zero-copy `mmap` shipped stdlib
//! Format 332 artifacts). No decoded value here represents a successful judgment.

use std::sync::Arc;

use semantic_vocabulary::{
    BlockId, EvidenceIdentity, MachineId, ObligationId, Proposition, ValueId,
};
use terminal_psi::{ProofEvidenceEnvelope, VocabularyMarker};
use wire::{crypto::blake3, cursor::Cursor};

use psi_callable_encoding::oracle_bitstream::{
    read_bounded_count, read_oracle_proof_evidence, read_uleb128, read_usize,
    write_compact_proposition, write_oracle_proof_evidence, write_uleb128, write_usize,
};

use crate::obligation_evidence::codec::{
    PropositionBytePool, decode_proposition_pool, decode_proposition_pool_spans,
    index_seal_columns, materialize_modular_machine_seals, read_hybrid_pool_index,
    read_hypothesis_pool_refs, read_hypothesis_pool_refs_into_csr, read_len_ranges_column,
    read_marker_column, validate_modular_columnar_streams, with_seal_decode_scratch,
    write_hybrid_pool_index, write_hypothesis_pool_refs_from_indices,
};
use crate::{
    CodecError, MappedPsiFile, ObligationEvidenceSeal, Reader, TerminalPsiIdentity, Writer,
};

const MAGIC: &[u8; 8] = b"PSIALN\0\0";
const REVISION: u32 = 4;
const STDLIB_ROW_BYTES: usize = 128;
const MODULAR_BASE_KEY_BYTES: usize = 64;
// Bit 0 formerly meant interleaved 96-byte rows. It is not a valid flag.
const NOMINAL_LOOKUP: u8 = 4;
const HEADER_BYTES: usize = 146;
type Digest = [u8; 32];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MachineKey {
    pub abi_hash: Digest,
    pub content_sha256: Digest,
    /// Canonical BLAKE3 over the machine's nominal declaration and state identity
    /// for cross-program stdlib proof-candidate lookup.
    pub identity_hash: Digest,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofIndex {
    pub compiler_binary_identity: Digest,
    pub declarations_digest: Digest,
    /// Zero for ordinary modular proof reuse; domain-separated live source
    /// digest for explicit shipped stdlib Format 332 artifacts.
    pub source_digest: Digest,
    /// Slot zero is MachineId 1. Both graphs map callee to caller slots.
    pub machines: Vec<MachineKey>,
    pub abi_rev: Vec<Vec<u32>>,
    pub body_rev: Vec<Vec<u32>>,
}

mod shared;
use shared::{LazyPublicationEvidence, Projection, SharedRows, publication_rows};

const PSIOEVD_MAGIC: &[u8; 8] = b"PSIOEVD\0";
const PSIOEVD_FORMAT_MARKER: u16 = 4;
const PSIOEVD_HEADER_BYTES: usize = 80;

fn placeholder_identity() -> TerminalPsiIdentity {
    TerminalPsiIdentity {
        vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
        program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([0; 32]),
    }
}

fn valid_psioevd_header(
    blob: &[u8],
    expected_seal_count: u32,
    expected_module: Option<TerminalPsiIdentity>,
) -> bool {
    if blob.len() < PSIOEVD_HEADER_BYTES {
        return false;
    }
    if &blob[0..8] != PSIOEVD_MAGIC
        || u16::from_le_bytes([blob[8], blob[9]]) != PSIOEVD_FORMAT_MARKER
    {
        return false;
    }
    if let Some(module) = expected_module
        && (u16::from_le_bytes([blob[10], blob[11]]) != module.vocabulary_marker.get()
            || &blob[12..44] != module.program_fingerprint.as_bytes())
    {
        return false;
    }
    u32::from_le_bytes([blob[44], blob[45], blob[46], blob[47]]) == expected_seal_count
}

/// Compresses one machine's validated seals into its canonical `PSIOEVD\0`
/// per-machine blob immediately after Pass 1 discharge so the caller can drop
/// unpacked `ObligationEvidenceSeal`s right away.
pub fn encode_machine_seals_blob(
    slot: usize,
    seals: &[ObligationEvidenceSeal],
) -> Option<(u32, Vec<u8>)> {
    if !owned(slot, seals) {
        return None;
    }
    let seal_count = u32::try_from(seals.len()).ok()?;
    if seal_count == 0 {
        return Some((0, Vec::new()));
    }
    let mut writer = Writer::default();
    crate::obligation_evidence::codec::write_seal_chunks(
        &mut writer,
        placeholder_identity(),
        vec![seals],
    )
    .ok()?;
    Some((seal_count, writer.finish()))
}

/// Decodes one machine's compressed `PSIOEVD\0` blob created by
/// [`encode_machine_seals_blob`], verifying machine ownership and seal count.
pub fn decode_machine_seals_blob(
    slot: usize,
    seal_count: u32,
    blob: &[u8],
) -> Option<Vec<ObligationEvidenceSeal>> {
    if seal_count == 0 {
        return blob.is_empty().then(Vec::new);
    }
    let mut seals = Vec::with_capacity(seal_count as usize);
    let identity = crate::obligation_evidence::read_seals(blob, |seal| {
        seals.push(seal);
        Ok(())
    })
    .ok()?;
    if identity != placeholder_identity()
        || seals.len() != seal_count as usize
        || !owned(slot, &seals)
    {
        return None;
    }
    Some(seals)
}

/// Kernel-verified Pass 1 proof for one `ArrivalInvariant` obligation retained
/// in compact form across optimization until Pass 2 re-checks the machine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArrivalCertificateRecord {
    pub obligation: ObligationId,
    pub edge_scalar_arguments: Box<[ValueId]>,
    pub has_erased_arguments: bool,
    pub goal: Proposition,
    pub assumptions: Arc<[Proposition]>,
    pub axioms: Arc<[Proposition]>,
    pub proof_evidence: ProofEvidenceEnvelope,
}

/// Compresses one machine's Pass 1 settled join predicates and arrival
/// certificates into a deduplicated proposition-pool + oracle-bitstream blob so
/// Pass 1 never holds hundreds of MiB of unpacked `ProofNode` ASTs across
/// optimization.
pub fn encode_join_witness_blob(
    settled_predicates: &[(BlockId, Proposition)],
    arrival_certificates: &[ArrivalCertificateRecord],
) -> Option<Vec<u8>> {
    let mut pool = PropositionBytePool::with_capacity(
        settled_predicates.len() + arrival_certificates.len().saturating_mul(4),
        (settled_predicates.len() + arrival_certificates.len()).saturating_mul(64),
    );
    let mut next_expected_new_id = 0usize;
    let mut body = Writer::with_capacity(256);
    let mut prop_bytes = Vec::with_capacity(128);
    let mut intern_prop =
        |prop: &Proposition, pool: &mut PropositionBytePool| -> Result<usize, CodecError> {
            prop_bytes.clear();
            let mut prop_writer = Writer::with_bytes(std::mem::take(&mut prop_bytes));
            let res = write_compact_proposition(&mut prop_writer, prop);
            prop_bytes = prop_writer.finish();
            res?;
            pool.intern(&prop_bytes)
        };

    write_usize(&mut body, settled_predicates.len()).ok()?;
    for (block, predicate) in settled_predicates {
        write_uleb128(&mut body, block.get());
        let pool_index = intern_prop(predicate, &mut pool).ok()?;
        write_hybrid_pool_index(&mut body, pool_index, &mut next_expected_new_id).ok()?;
    }

    write_usize(&mut body, arrival_certificates.len()).ok()?;
    let mut previous_assumptions: Vec<usize> = Vec::new();
    let mut previous_axioms: Vec<usize> = Vec::new();
    let mut scratch_indices: Vec<usize> = Vec::new();
    for cert in arrival_certificates {
        write_uleb128(&mut body, cert.obligation.get());
        body.u8(u8::from(cert.has_erased_arguments));
        write_usize(&mut body, cert.edge_scalar_arguments.len()).ok()?;
        for &arg in cert.edge_scalar_arguments.iter() {
            write_uleb128(&mut body, arg.get());
        }
        let goal_index = intern_prop(&cert.goal, &mut pool).ok()?;
        write_hybrid_pool_index(&mut body, goal_index, &mut next_expected_new_id).ok()?;

        scratch_indices.clear();
        scratch_indices.reserve(cert.assumptions.len());
        for assumption in cert.assumptions.iter() {
            scratch_indices.push(intern_prop(assumption, &mut pool).ok()?);
        }
        write_hypothesis_pool_refs_from_indices(
            &mut body,
            &scratch_indices,
            &mut next_expected_new_id,
            &mut previous_assumptions,
        )
        .ok()?;

        scratch_indices.clear();
        scratch_indices.reserve(cert.axioms.len());
        for axiom in cert.axioms.iter() {
            scratch_indices.push(intern_prop(axiom, &mut pool).ok()?);
        }
        write_hypothesis_pool_refs_from_indices(
            &mut body,
            &scratch_indices,
            &mut next_expected_new_id,
            &mut previous_axioms,
        )
        .ok()?;

        write_oracle_proof_evidence(
            &mut body,
            &cert.goal,
            &cert.assumptions,
            &cert.axioms,
            &cert.proof_evidence,
        )
        .ok()?;
    }

    let body_bytes = body.finish();
    let mut output = Writer::with_capacity(pool.raw_bytes().len() + body_bytes.len() + 16);
    write_usize(&mut output, pool.len()).ok()?;
    output.bytes(pool.raw_bytes());
    output.bytes(&body_bytes);
    Some(output.finish())
}

/// Decodes one machine's compressed join-witness blob produced by
/// [`encode_join_witness_blob`], failing closed (`None`) on any malformed data.
pub fn decode_join_witness_blob(
    blob: &[u8],
) -> Option<(
    Arc<[(BlockId, Proposition)]>,
    Arc<[ArrivalCertificateRecord]>,
)> {
    with_seal_decode_scratch(|scratch| {
        let mut reader = Reader::new_untracked(blob);
        let pool = decode_proposition_pool(&mut reader, scratch).ok()?;
        let pool_len = pool.propositions.len();
        let mut next_expected_new_id = 0usize;

        let settled_count = read_bounded_count(&mut reader, 2).ok()?;
        let mut settled = Vec::with_capacity(settled_count);
        for _ in 0..settled_count {
            let block = BlockId::new(read_uleb128(&mut reader).ok()?)?;
            let prop_index =
                read_hybrid_pool_index(&mut reader, pool_len, &mut next_expected_new_id).ok()?;
            settled.push((block, pool.propositions[prop_index].clone()));
        }

        let cert_count = read_bounded_count(&mut reader, 4).ok()?;
        let mut certs = Vec::with_capacity(cert_count);
        let mut previous_assumptions: Vec<usize> = Vec::new();
        let mut previous_axioms: Vec<usize> = Vec::new();
        for _ in 0..cert_count {
            let obligation = ObligationId::new(read_uleb128(&mut reader).ok()?)?;
            let has_erased_arguments = match reader.u8().ok()? {
                0 => false,
                1 => true,
                _ => return None,
            };
            let arg_count = read_bounded_count(&mut reader, 1).ok()?;
            let mut args = Vec::with_capacity(arg_count);
            for _ in 0..arg_count {
                args.push(ValueId::new(read_uleb128(&mut reader).ok()?)?);
            }
            let goal_index =
                read_hybrid_pool_index(&mut reader, pool_len, &mut next_expected_new_id).ok()?;
            let goal = pool.propositions[goal_index].clone();

            let assumption_indices = read_hypothesis_pool_refs(
                &mut reader,
                pool_len,
                &mut next_expected_new_id,
                &mut previous_assumptions,
            )
            .ok()?;
            let assumptions: Arc<[Proposition]> = assumption_indices
                .into_iter()
                .map(|index| pool.propositions[index].clone())
                .collect();

            let axiom_indices = read_hypothesis_pool_refs(
                &mut reader,
                pool_len,
                &mut next_expected_new_id,
                &mut previous_axioms,
            )
            .ok()?;
            let axioms: Arc<[Proposition]> = axiom_indices
                .into_iter()
                .map(|index| pool.propositions[index].clone())
                .collect();

            let proof_evidence = read_oracle_proof_evidence(
                &mut reader,
                &goal,
                &assumptions,
                &axioms,
                &mut scratch.prop_scratch,
                &mut scratch.scalar_scratch,
                &mut scratch.integer_scratch,
            )
            .ok()?;

            certs.push(ArrivalCertificateRecord {
                obligation,
                edge_scalar_arguments: args.into_boxed_slice(),
                has_erased_arguments,
                goal,
                assumptions,
                axioms,
                proof_evidence,
            });
        }
        if reader.remaining() != 0 {
            return None;
        }
        Some((Arc::from(settled), Arc::from(certs)))
    })
}

/// Compresses one machine's Pass 1 verified `(goal, used_assumptions, used_axioms)`
/// judgments into a deduplicated proposition-pool blob (no `ProofNode` AST and
/// no oracle bitstream) for fail-closed Pass 2 `EvidenceMode::None` carry.
pub fn encode_verified_goals_blob(
    entries: &[(&Proposition, &[Proposition], &[Proposition])],
) -> Option<Vec<u8>> {
    if entries.is_empty() {
        return Some(Vec::new());
    }
    let mut pool = PropositionBytePool::with_capacity(
        entries.len().saturating_mul(3),
        entries.len().saturating_mul(96),
    );
    let mut next_expected_new_id = 0usize;
    let mut body = Writer::with_capacity(entries.len().saturating_mul(16).max(64));
    let mut prop_bytes = Vec::with_capacity(128);
    let mut intern_prop =
        |proposition: &Proposition, pool: &mut PropositionBytePool| -> Result<usize, CodecError> {
            prop_bytes.clear();
            let mut prop_writer = Writer::with_bytes(std::mem::take(&mut prop_bytes));
            let write_result = write_compact_proposition(&mut prop_writer, proposition);
            prop_bytes = prop_writer.finish();
            write_result?;
            pool.intern(&prop_bytes)
        };

    write_usize(&mut body, entries.len()).ok()?;
    let mut previous_assumptions: Vec<usize> = Vec::new();
    let mut previous_axioms: Vec<usize> = Vec::new();
    let mut scratch_indices: Vec<usize> = Vec::new();
    for &(goal, assumptions, axioms) in entries {
        let goal_index = intern_prop(goal, &mut pool).ok()?;
        write_hybrid_pool_index(&mut body, goal_index, &mut next_expected_new_id).ok()?;

        scratch_indices.clear();
        scratch_indices.reserve(assumptions.len());
        for assumption in assumptions {
            scratch_indices.push(intern_prop(assumption, &mut pool).ok()?);
        }
        write_hypothesis_pool_refs_from_indices(
            &mut body,
            &scratch_indices,
            &mut next_expected_new_id,
            &mut previous_assumptions,
        )
        .ok()?;

        scratch_indices.clear();
        scratch_indices.reserve(axioms.len());
        for axiom in axioms {
            scratch_indices.push(intern_prop(axiom, &mut pool).ok()?);
        }
        write_hypothesis_pool_refs_from_indices(
            &mut body,
            &scratch_indices,
            &mut next_expected_new_id,
            &mut previous_axioms,
        )
        .ok()?;
    }

    let body_bytes = body.finish();
    let mut output = Writer::with_capacity(pool.raw_bytes().len() + body_bytes.len() + 16);
    write_usize(&mut output, pool.len()).ok()?;
    output.bytes(pool.raw_bytes());
    output.bytes(&body_bytes);
    Some(output.finish())
}

/// Decodes one machine's compressed Pass 1 verified-goal blob produced by
/// [`encode_verified_goals_blob`], failing closed (`None`) on any malformed data.
pub fn decode_verified_goals_blob(
    blob: &[u8],
) -> Option<Vec<(Proposition, Vec<Proposition>, Vec<Proposition>)>> {
    if blob.is_empty() {
        return Some(Vec::new());
    }
    with_seal_decode_scratch(|scratch| {
        let mut reader = Reader::new_untracked(blob);
        let pool = decode_proposition_pool(&mut reader, scratch).ok()?;
        let pool_len = pool.propositions.len();
        let mut next_expected_new_id = 0usize;

        let entry_count = read_bounded_count(&mut reader, 3).ok()?;
        let mut decoded = Vec::with_capacity(entry_count);
        let mut previous_assumptions: Vec<usize> = Vec::new();
        let mut previous_axioms: Vec<usize> = Vec::new();
        for _ in 0..entry_count {
            let goal_index =
                read_hybrid_pool_index(&mut reader, pool_len, &mut next_expected_new_id).ok()?;
            let goal = pool.propositions[goal_index].clone();

            let assumption_indices = read_hypothesis_pool_refs(
                &mut reader,
                pool_len,
                &mut next_expected_new_id,
                &mut previous_assumptions,
            )
            .ok()?;
            let assumptions: Vec<Proposition> = assumption_indices
                .into_iter()
                .map(|index| pool.propositions[index].clone())
                .collect();

            let axiom_indices = read_hypothesis_pool_refs(
                &mut reader,
                pool_len,
                &mut next_expected_new_id,
                &mut previous_axioms,
            )
            .ok()?;
            let axioms: Vec<Proposition> = axiom_indices
                .into_iter()
                .map(|index| pool.propositions[index].clone())
                .collect();

            decoded.push((goal, assumptions, axioms));
        }
        if reader.remaining() != 0 {
            return None;
        }
        Some(decoded)
    })
}

#[derive(Debug)]
struct OwnedMachineSealBlobs {
    valid: bool,
    module: TerminalPsiIdentity,
    spans: Box<[(u32, usize, usize)]>,
    data: Box<[u8]>,
}

impl OwnedMachineSealBlobs {
    fn span(&self, slot: usize) -> Option<(u32, &[u8], TerminalPsiIdentity)> {
        if !self.valid {
            return None;
        }
        let &(seal_count, start, len) = self.spans.get(slot)?;
        let slice = self.data.get(start..start.checked_add(len)?)?;
        Some((seal_count, slice, self.module))
    }

    fn decode_machine_seals(&self, slot: usize) -> Option<Vec<ObligationEvidenceSeal>> {
        let (seal_count, slice, expected_module) = self.span(slot)?;
        if seal_count == 0 {
            return slice.is_empty().then(Vec::new);
        }
        let mut seals = Vec::with_capacity(seal_count as usize);
        let identity = crate::obligation_evidence::read_seals(slice, |seal| {
            seals.push(seal);
            Ok(())
        })
        .ok()?;
        if identity != expected_module || seals.len() != seal_count as usize || !owned(slot, &seals)
        {
            return None;
        }
        Some(seals)
    }
}

/// Compact columnar storage for a decoded Mode A (`source_digest == [0; 32]`)
/// Section 6 modular proof ledger. Retains only the validated unpacked body and
/// flat `u32` span/CSR indices, eliminating eager per-seal payload materialization,
/// SHA-256 hashing, and per-machine `PSIOEVD\0` re-encoding.
#[derive(Debug)]
struct ModularColumnarData {
    unpacked: Box<[u8]>,
    pool_and_columns_start: usize,
    shared: Option<SharedRows>,
    pool_spans: Box<[(u32, u32)]>,
    machine_seal_starts: Box<[u32]>,
    obligations: Box<[ObligationId]>,
    identities: Box<[EvidenceIdentity]>,
    markers: Box<[terminal_psi::ProofSystemMarker]>,
    bit_spans: Box<[(u32, u32)]>,
    literal_spans: Box<[(u32, u32)]>,
    goal_indices: Box<[u32]>,
    assumption_offsets: Box<[u32]>,
    assumption_indices: Box<[u32]>,
    axiom_offsets: Box<[u32]>,
    axiom_indices: Box<[u32]>,
    streams_validated: bool,
}

impl ModularColumnarData {
    fn machine_count(&self) -> usize {
        self.machine_seal_starts.len().saturating_sub(1)
    }

    fn seal_count(&self, slot: usize) -> Option<u32> {
        let start = *self.machine_seal_starts.get(slot)?;
        let end = *self.machine_seal_starts.get(slot + 1)?;
        end.checked_sub(start)?
            .checked_add(self.shared.as_ref().map_or(0, |shared| shared.counts[slot]))
    }

    fn decode_machine_seals(&self, slot: usize) -> Option<Vec<ObligationEvidenceSeal>> {
        let start = *self.machine_seal_starts.get(slot)? as usize;
        let end = *self.machine_seal_starts.get(slot + 1)? as usize;
        if start == end && self.shared.is_none() {
            return Some(Vec::new());
        }
        let machine = MachineId::new(u64::try_from(slot).ok()?.checked_add(1)?)?;
        let mut seals = materialize_modular_machine_seals(
            machine,
            start..end,
            &self.unpacked,
            &self.pool_spans,
            &self.obligations,
            &self.identities,
            &self.markers,
            &self.bit_spans,
            &self.literal_spans,
            &self.goal_indices,
            &self.assumption_offsets,
            &self.assumption_indices,
            &self.axiom_offsets,
            &self.axiom_indices,
            self.streams_validated,
        )
        .ok()?;
        if let Some(shared) = &self.shared {
            shared.append(slot, &mut seals)?;
        }
        if seals.len() != self.seal_count(slot)? as usize || !owned(slot, &seals) {
            return None;
        }
        Some(seals)
    }
}

#[derive(Debug)]
enum MachineSealBlobs {
    /// Owned per-machine compressed `PSIOEVD\0` blobs packed contiguously in
    /// `data`; `spans[slot] = (seal_count, start, len)`. `valid == false` only
    /// when a caller constructed a ledger from malformed seals (causing
    /// `encode()` to fail closed with `None`).
    Owned(Arc<OwnedMachineSealBlobs>),
    /// Zero-copy verified slice over a BLAKE3-verified Mode B Section 6 `.psi`
    /// buffer; individual machine blobs decode lazily on demand.
    Mapped {
        storage: MappedLedgerStorage,
        module: TerminalPsiIdentity,
        spans: Box<[(u32, usize, usize)]>,
    },
    /// Compact columnar backing decoded directly from a Mode A Section 6
    /// modular ledger without eager `PSIOEVD\0` re-compression.
    ModularColumnar(Arc<ModularColumnarData>),
}

impl MachineSealBlobs {
    fn machine_count(&self) -> usize {
        match self {
            Self::Owned(owned_blobs) => owned_blobs.spans.len(),
            Self::Mapped { spans, .. } => spans.len(),
            Self::ModularColumnar(data) => data.machine_count(),
        }
    }

    fn is_valid(&self) -> bool {
        match self {
            Self::Owned(owned_blobs) => owned_blobs.valid,
            Self::Mapped { .. } | Self::ModularColumnar(_) => true,
        }
    }

    fn seal_count(&self, slot: usize) -> Option<u32> {
        match self {
            Self::Owned(owned_blobs) => {
                if !owned_blobs.valid {
                    return None;
                }
                owned_blobs.spans.get(slot).map(|&(count, _, _)| count)
            }
            Self::Mapped { spans, .. } => spans.get(slot).map(|&(count, _, _)| count),
            Self::ModularColumnar(data) => data.seal_count(slot),
        }
    }

    fn span(&self, slot: usize) -> Option<(u32, &[u8], TerminalPsiIdentity)> {
        match self {
            Self::Owned(owned_blobs) => owned_blobs.span(slot),
            Self::Mapped {
                storage,
                module,
                spans,
            } => {
                let &(seal_count, file_offset, len) = spans.get(slot)?;
                let slice = storage
                    .as_bytes()
                    .get(file_offset..file_offset.checked_add(len)?)?;
                Some((seal_count, slice, *module))
            }
            Self::ModularColumnar(_) => None,
        }
    }

    fn total_blob_bytes(&self) -> usize {
        match self {
            Self::Owned(owned_blobs) => owned_blobs.data.len(),
            Self::Mapped { spans, .. } => spans.iter().map(|&(_, _, len)| len).sum(),
            Self::ModularColumnar(data) => data.unpacked.len(),
        }
    }

    fn clear(&mut self) {
        let count = self.machine_count();
        *self = Self::Owned(Arc::new(OwnedMachineSealBlobs {
            valid: true,
            module: placeholder_identity(),
            spans: vec![(0, 0, 0); count].into_boxed_slice(),
            data: Box::default(),
        }));
    }

    fn decode_machine_seals(&self, slot: usize) -> Option<Vec<ObligationEvidenceSeal>> {
        match self {
            Self::Owned(owned_blobs) => owned_blobs.decode_machine_seals(slot),
            Self::Mapped { .. } => {
                let (seal_count, slice, expected_module) = self.span(slot)?;
                if seal_count == 0 {
                    return slice.is_empty().then(Vec::new);
                }
                let mut seals = Vec::with_capacity(seal_count as usize);
                let identity = crate::obligation_evidence::read_seals(slice, |seal| {
                    seals.push(seal);
                    Ok(())
                })
                .ok()?;
                if identity != expected_module
                    || seals.len() != seal_count as usize
                    || !owned(slot, &seals)
                {
                    return None;
                }
                Some(seals)
            }
            Self::ModularColumnar(data) => data.decode_machine_seals(slot),
        }
    }
}

#[derive(Debug)]
pub struct ProofLedger {
    pub index: ProofIndex,
    blobs: MachineSealBlobs,
    /// Optional canonical `record_storage` companion for shipped stdlib Build `.psi`.
    pub build_companion: Option<Vec<u8>>,
    publication_evidence: Option<Arc<LazyPublicationEvidence>>,
}

impl ProofLedger {
    pub fn new(index: ProofIndex, evidence: Vec<Vec<ObligationEvidenceSeal>>) -> Self {
        let count = index.machines.len();
        let placeholder = placeholder_identity();
        if evidence.len() != count {
            return Self {
                index,
                blobs: MachineSealBlobs::Owned(Arc::new(OwnedMachineSealBlobs {
                    valid: false,
                    module: placeholder,
                    spans: vec![(0, 0, 0); evidence.len()].into_boxed_slice(),
                    data: Box::default(),
                })),
                build_companion: None,
                publication_evidence: None,
            };
        }
        let encoded: Vec<Option<(u32, Vec<u8>)>> = terminal_semantics::ordered_work::map_batches(
            evidence.into_iter().enumerate().collect(),
            |(slot, seals)| encode_machine_seals_blob(slot, &seals),
        );
        Self::from_encoded_slots(index, encoded)
    }

    /// Constructs a `ProofLedger` directly from already-compressed per-machine
    /// `(seal_count, psioevd_blob)` pairs produced inline as each machine
    /// completes Pass 1 discharge.
    pub fn from_compressed_blobs(index: ProofIndex, blobs: Vec<(u32, Vec<u8>)>) -> Option<Self> {
        if blobs.len() != index.machines.len() {
            return None;
        }
        let mut spans = Vec::with_capacity(blobs.len());
        let total_bytes: usize = blobs.iter().map(|(_, blob)| blob.len()).sum();
        let mut data = Vec::with_capacity(total_bytes);
        for (seal_count, blob) in blobs {
            if (seal_count == 0) != blob.is_empty() {
                return None;
            }
            if seal_count != 0 && !valid_psioevd_header(&blob, seal_count, None) {
                return None;
            }
            let start = data.len();
            let len = blob.len();
            data.extend_from_slice(&blob);
            spans.push((seal_count, start, len));
        }
        Some(Self {
            index,
            blobs: MachineSealBlobs::Owned(Arc::new(OwnedMachineSealBlobs {
                valid: true,
                module: placeholder_identity(),
                spans: spans.into_boxed_slice(),
                data: data.into_boxed_slice(),
            })),
            build_companion: None,
            publication_evidence: None,
        })
    }

    fn from_encoded_slots(index: ProofIndex, encoded: Vec<Option<(u32, Vec<u8>)>>) -> Self {
        let placeholder = placeholder_identity();
        let mut valid = true;
        let mut spans = Vec::with_capacity(encoded.len());
        let mut total_bytes = 0usize;
        for entry in &encoded {
            match entry {
                Some((_, blob)) => total_bytes = total_bytes.saturating_add(blob.len()),
                None => valid = false,
            }
        }
        if !valid {
            return Self {
                index,
                blobs: MachineSealBlobs::Owned(Arc::new(OwnedMachineSealBlobs {
                    valid: false,
                    module: placeholder,
                    spans: vec![(0, 0, 0); encoded.len()].into_boxed_slice(),
                    data: Box::default(),
                })),
                build_companion: None,
                publication_evidence: None,
            };
        }
        let mut data = Vec::with_capacity(total_bytes);
        for entry in encoded {
            let (seal_count, blob) = entry.expect("validated above");
            let start = data.len();
            let len = blob.len();
            data.extend_from_slice(&blob);
            spans.push((seal_count, start, len));
        }
        Self {
            index,
            blobs: MachineSealBlobs::Owned(Arc::new(OwnedMachineSealBlobs {
                valid: true,
                module: placeholder,
                spans: spans.into_boxed_slice(),
                data: data.into_boxed_slice(),
            })),
            build_companion: None,
            publication_evidence: None,
        }
    }

    /// Number of machine evidence slots covered by this ledger.
    pub fn machine_count(&self) -> usize {
        self.blobs.machine_count()
    }

    /// Number of candidate proof seals recorded for `slot`.
    pub fn machine_seal_count(&self, slot: usize) -> Option<u32> {
        self.blobs.seal_count(slot)
    }

    /// Creates a zero-copy verified [`MappedProofLedger`] view over this ledger
    /// when it matches `expected_compiler`, carries no Build companion, and has
    /// valid backing seals.
    pub fn to_mapped_proof_ledger(&self, expected_compiler: Digest) -> Option<MappedProofLedger> {
        if self.index.compiler_binary_identity != expected_compiler
            || !self.blobs.is_valid()
            || self.build_companion.is_some()
            || self.blobs.machine_count() != self.index.machines.len()
        {
            return None;
        }
        let count = self.index.machines.len();
        let mut machines = Vec::with_capacity(count);
        let backing = match &self.blobs {
            MachineSealBlobs::Owned(owned_blobs) => {
                for (slot, key) in self.index.machines.iter().enumerate() {
                    let &(seal_count, start, byte_len) = owned_blobs.spans.get(slot)?;
                    machines.push(MappedMachineSealSpan {
                        identity_hash: key.identity_hash,
                        abi_hash: key.abi_hash,
                        content_sha256: key.content_sha256,
                        seal_count,
                        file_offset: start,
                        byte_len,
                    });
                }
                MappedProofBacking::OwnedBlobs(Arc::clone(owned_blobs))
            }
            MachineSealBlobs::Mapped {
                storage,
                module,
                spans,
            } => {
                for (slot, key) in self.index.machines.iter().enumerate() {
                    let &(seal_count, file_offset, byte_len) = spans.get(slot)?;
                    machines.push(MappedMachineSealSpan {
                        identity_hash: key.identity_hash,
                        abi_hash: key.abi_hash,
                        content_sha256: key.content_sha256,
                        seal_count,
                        file_offset,
                        byte_len,
                    });
                }
                MappedProofBacking::StdlibAligned {
                    storage: storage.clone(),
                    module_identity: *module,
                }
            }
            MachineSealBlobs::ModularColumnar(data) => {
                for (slot, key) in self.index.machines.iter().enumerate() {
                    let seal_count = data.seal_count(slot)?;
                    machines.push(MappedMachineSealSpan {
                        identity_hash: key.identity_hash,
                        abi_hash: key.abi_hash,
                        content_sha256: key.content_sha256,
                        seal_count,
                        file_offset: 0,
                        byte_len: 0,
                    });
                }
                MappedProofBacking::ModularColumnar(Arc::clone(data))
            }
        };
        Some(MappedProofLedger {
            backing,
            compiler_binary_identity: self.index.compiler_binary_identity,
            source_digest: self.index.source_digest,
            machines: machines.into_boxed_slice(),
        })
    }

    /// Drops all per-machine proof seals while keeping `index` and
    /// `build_companion` intact (used by shipped stdlib Build `.psi` emission).
    pub fn clear_evidence(&mut self) {
        self.blobs.clear();
    }

    /// Lazily decodes and verifies the candidate proof seals for one machine slot.
    pub fn decode_machine_seals(&self, slot: usize) -> Option<Vec<ObligationEvidenceSeal>> {
        self.blobs.decode_machine_seals(slot)
    }

    /// Decodes every machine's proof seals (used by tests and inspection tools).
    pub fn decode_all_seals(&self) -> Option<Vec<Vec<ObligationEvidenceSeal>>> {
        let count = self.machine_count();
        if !self.blobs.is_valid() {
            return None;
        }
        if count < 64
            || std::thread::available_parallelism().map_or(1, |workers| workers.get()) <= 1
        {
            let mut out = Vec::with_capacity(count);
            for slot in 0..count {
                out.push(self.decode_machine_seals(slot)?);
            }
            return Some(out);
        }
        const DECODE_CHUNK_SLOTS: usize = 64;
        let ranges: Vec<std::ops::Range<usize>> = (0..count)
            .step_by(DECODE_CHUNK_SLOTS)
            .map(|start| start..(start + DECODE_CHUNK_SLOTS).min(count))
            .collect();
        let decoded_chunks = terminal_semantics::ordered_work::map_batches(ranges, |range| {
            let mut chunk = Vec::with_capacity(range.len());
            for slot in range {
                chunk.push(self.decode_machine_seals(slot)?);
            }
            Some(chunk)
        });
        let mut out = Vec::with_capacity(count);
        for chunk in decoded_chunks {
            out.extend(chunk?);
        }
        Some(out)
    }

    /// Attach raw, BLAKE3-verified Section 4 `PSIOEVD\0` bytes from the same
    /// prior `.psi` artifact for lazy post-optimization candidate lookup.
    pub fn with_publication_evidence(
        mut self,
        raw_psioevd: Box<[u8]>,
        module: TerminalPsiIdentity,
    ) -> Self {
        if self.publication_evidence.is_none() {
            self.publication_evidence = Some(Arc::new(LazyPublicationEvidence::new(
                raw_psioevd,
                module,
                self.index.machines.len(),
            )));
        }
        self
    }

    /// Lazily decodes and verifies the attached Section 4 `PSIOEVD\0` seals on
    /// first demand and returns the sorted seals for `machine_slot`.
    pub fn publication_evidence(&self, machine_slot: usize) -> Option<&[ObligationEvidenceSeal]> {
        self.publication_evidence
            .as_ref()?
            .machine_seals(machine_slot)
    }
}

/// Verified per-machine entry inside a [`MappedProofLedger`] covering either
/// a zero-copy Mode B stdlib `.psi` artifact (`source_digest != [0; 32]`) or a
/// compact Mode A user-package modular `.psi` artifact (`source_digest == [0; 32]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MappedMachineSealSpan {
    pub identity_hash: Digest,
    pub abi_hash: Digest,
    pub content_sha256: Digest,
    pub seal_count: u32,
    pub file_offset: usize,
    pub byte_len: usize,
}

#[derive(Clone, Debug)]
enum MappedLedgerStorage {
    Mmap(Arc<MappedPsiFile>),
    Owned(Arc<[u8]>),
}

impl MappedLedgerStorage {
    fn as_bytes(&self) -> &[u8] {
        match self {
            Self::Mmap(mapped) => mapped.as_bytes(),
            Self::Owned(bytes) => bytes.as_ref(),
        }
    }
}

#[derive(Debug)]
enum MappedProofBacking {
    /// Mode B (`source_digest != [0; 32]`): zero-copy OS `mmap` / owned slice
    /// over 64-byte-aligned 128-byte rows + per-machine `PSIOEVD\0` blobs.
    StdlibAligned {
        storage: MappedLedgerStorage,
        module_identity: TerminalPsiIdentity,
    },
    /// Mode A (`source_digest == [0; 32]`): compact lazy columnar backing
    /// decoded from an ordinary modular user-package `.psi` artifact.
    ModularColumnar(Arc<ModularColumnarData>),
    /// In-process compressed per-machine `PSIOEVD\0` blobs converted zero-copy
    /// from an owned [`ProofLedger`].
    OwnedBlobs(Arc<OwnedMachineSealBlobs>),
}

/// Verified lazy handle to a Section 6 `.psi` proof ledger supporting both
/// shipped Mode B stdlib artifacts (`source_digest != [0; 32]`) and ordinary
/// Mode A user-package dependency artifacts (`source_digest == [0; 32]`).
///
/// Validates whole-file BLAKE3, compiler binary identity, module identity,
/// envelope bounds, and per-machine metadata up front while deferring
/// per-machine seal materialization until Stage 06 matches a machine by
/// `identity_hash` or `(abi_hash, content_sha256)`.
#[derive(Debug)]
pub struct MappedProofLedger {
    backing: MappedProofBacking,
    compiler_binary_identity: Digest,
    source_digest: Digest,
    machines: Box<[MappedMachineSealSpan]>,
}

impl MappedProofLedger {
    /// Opens a verified lazy handle over a memory-mapped Format 332 Product
    /// `.psi` artifact (Mode A user-package modular ledger when
    /// `expected_source_digest` is `None`, or Mode B shipped stdlib ledger when
    /// `Some(digest)`) after verifying whole-file BLAKE3, compiler binary
    /// identity, module identity, optional live source digest, and absence of a
    /// Build companion without eagerly decoding per-machine proof seals.
    pub fn open_verified_with_source_digest(
        mapped: Arc<MappedPsiFile>,
        prefix: usize,
        module: TerminalPsiIdentity,
        expected_compiler: Digest,
        expected_source_digest: Option<Digest>,
    ) -> Option<Self> {
        Self::parse_verified(
            MappedLedgerStorage::Mmap(mapped),
            prefix,
            module,
            expected_compiler,
            expected_source_digest,
        )
    }

    /// In-memory equivalent of [`Self::open_verified_with_source_digest`] over
    /// an owned byte buffer.
    pub fn from_owned_verified_with_source_digest(
        bytes: Arc<[u8]>,
        prefix: usize,
        module: TerminalPsiIdentity,
        expected_compiler: Digest,
        expected_source_digest: Option<Digest>,
    ) -> Option<Self> {
        Self::parse_verified(
            MappedLedgerStorage::Owned(bytes),
            prefix,
            module,
            expected_compiler,
            expected_source_digest,
        )
    }

    /// Verifies and opens a lazy [`MappedProofLedger`] directly from borrowed
    /// artifact prefix sections and Section 6 (`ledger_section`) by streaming
    /// BLAKE3 across the sections without copying or concatenating Sections 1..5.
    pub fn open_verified_sections(
        prefix_sections: &[&[u8]],
        ledger_section: &[u8],
        module: TerminalPsiIdentity,
        expected_compiler: Digest,
        expected_source_digest: Option<Digest>,
    ) -> Option<Self> {
        if expected_source_digest == Some([0; 32]) {
            return None;
        }
        let prefix_len = prefix_sections
            .iter()
            .try_fold(0usize, |total, section| total.checked_add(section.len()))?;
        let (ledger_payload, commitment) =
            ledger_section.split_at_checked(ledger_section.len().checked_sub(32)?)?;
        let mut hasher = blake3::Hasher::new();
        for section in prefix_sections {
            hasher.update(section);
        }
        hasher.update(ledger_payload);
        if hasher.finalize().as_bytes() != commitment {
            return None;
        }
        let mut cursor = Cursor::new(ledger_payload);
        let header = parse_ledger_header_from_cursor(&mut cursor, module)?;
        if header.compiler_binary_identity != expected_compiler {
            return None;
        }
        Self::finish_verified_from_section(
            publication_rows(prefix_sections),
            MappedLedgerStorage::Owned(Arc::from(ledger_section)),
            prefix_len,
            ledger_payload,
            cursor,
            header,
            module,
            expected_compiler,
            expected_source_digest,
        )
    }

    /// Opens a verified zero-copy `mmap` handle over a shipped Mode B stdlib
    /// `.psi` artifact.
    pub fn open_verified(
        mapped: Arc<MappedPsiFile>,
        prefix: usize,
        module: TerminalPsiIdentity,
        expected_compiler: Digest,
        expected_source_digest: Digest,
    ) -> Option<Self> {
        Self::open_verified_with_source_digest(
            mapped,
            prefix,
            module,
            expected_compiler,
            Some(expected_source_digest),
        )
    }

    /// In-memory equivalent of [`Self::open_verified`] over an owned byte buffer.
    pub fn from_owned_verified(
        bytes: Arc<[u8]>,
        prefix: usize,
        module: TerminalPsiIdentity,
        expected_compiler: Digest,
        expected_source_digest: Digest,
    ) -> Option<Self> {
        Self::from_owned_verified_with_source_digest(
            bytes,
            prefix,
            module,
            expected_compiler,
            Some(expected_source_digest),
        )
    }

    /// Opens a verified lazy handle over any Format 332 Product `.psi` artifact.
    pub fn open_verified_artifact(
        mapped: Arc<MappedPsiFile>,
        prefix: usize,
        module: TerminalPsiIdentity,
        expected_compiler: Digest,
    ) -> Option<Self> {
        Self::open_verified_with_source_digest(mapped, prefix, module, expected_compiler, None)
    }

    /// In-memory equivalent of [`Self::open_verified_artifact`] over an owned
    /// byte buffer.
    pub fn from_owned_verified_artifact(
        bytes: Arc<[u8]>,
        prefix: usize,
        module: TerminalPsiIdentity,
        expected_compiler: Digest,
    ) -> Option<Self> {
        Self::from_owned_verified_with_source_digest(bytes, prefix, module, expected_compiler, None)
    }

    fn parse_verified(
        storage: MappedLedgerStorage,
        prefix: usize,
        module: TerminalPsiIdentity,
        expected_compiler: Digest,
        expected_source_digest: Option<Digest>,
    ) -> Option<Self> {
        if expected_source_digest == Some([0; 32]) {
            return None;
        }
        let parsed = {
            let (payload, cursor, header) =
                parse_verified_ledger_header(storage.as_bytes(), prefix, module)?;
            if header.compiler_binary_identity != expected_compiler {
                return None;
            }
            Self::parse_verified_body(
                publication_rows(&[payload.get(..prefix)?]),
                0,
                payload,
                payload.len().checked_sub(prefix)?,
                cursor,
                header,
                expected_source_digest,
            )?
        };
        Some(Self::from_parsed_verified_body(
            storage,
            module,
            expected_compiler,
            parsed,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn finish_verified_from_section(
        publication: Option<&[u8]>,
        storage: MappedLedgerStorage,
        prefix_len: usize,
        ledger_payload: &[u8],
        cursor: Cursor<'_>,
        header: ParsedLedgerHeader,
        module: TerminalPsiIdentity,
        expected_compiler: Digest,
        expected_source_digest: Option<Digest>,
    ) -> Option<Self> {
        let parsed = Self::parse_verified_body(
            publication,
            prefix_len,
            ledger_payload,
            ledger_payload.len(),
            cursor,
            header,
            expected_source_digest,
        )?;
        Some(Self::from_parsed_verified_body(
            storage,
            module,
            expected_compiler,
            parsed,
        ))
    }

    fn parse_verified_body(
        publication: Option<&[u8]>,
        payload_base_offset: usize,
        section_payload: &[u8],
        section_len: usize,
        mut cursor: Cursor<'_>,
        header: ParsedLedgerHeader,
        expected_source_digest: Option<Digest>,
    ) -> Option<ParsedVerifiedBody> {
        match expected_source_digest {
            Some(expected_digest) => {
                if header.source_digest != expected_digest {
                    return None;
                }
                let machines = parse_stdlib_aligned_spans(
                    payload_base_offset,
                    section_payload,
                    &mut cursor,
                    header.count,
                )?;
                Some(ParsedVerifiedBody::StdlibAligned {
                    source_digest: expected_digest,
                    machines,
                })
            }
            None if header.source_digest != [0; 32] => {
                let machines = parse_stdlib_aligned_spans(
                    payload_base_offset,
                    section_payload,
                    &mut cursor,
                    header.count,
                )?;
                Some(ParsedVerifiedBody::StdlibAligned {
                    source_digest: header.source_digest,
                    machines,
                })
            }
            None => {
                let parsed =
                    parse_modular_columnar(section_len, &mut cursor, header, false, publication)?;
                if parsed.build_companion.is_some() {
                    return None;
                }
                let mut machines = Vec::with_capacity(parsed.index.machines.len());
                for (slot, key) in parsed.index.machines.iter().enumerate() {
                    let seal_count = parsed.data.seal_count(slot)?;
                    machines.push(MappedMachineSealSpan {
                        identity_hash: key.identity_hash,
                        abi_hash: key.abi_hash,
                        content_sha256: key.content_sha256,
                        seal_count,
                        file_offset: 0,
                        byte_len: 0,
                    });
                }
                Some(ParsedVerifiedBody::ModularColumnar {
                    data: Arc::new(parsed.data),
                    machines: machines.into_boxed_slice(),
                })
            }
        }
    }

    fn from_parsed_verified_body(
        storage: MappedLedgerStorage,
        module: TerminalPsiIdentity,
        expected_compiler: Digest,
        parsed: ParsedVerifiedBody,
    ) -> Self {
        match parsed {
            ParsedVerifiedBody::StdlibAligned {
                source_digest,
                machines,
            } => Self {
                backing: MappedProofBacking::StdlibAligned {
                    storage,
                    module_identity: module,
                },
                compiler_binary_identity: expected_compiler,
                source_digest,
                machines,
            },
            ParsedVerifiedBody::ModularColumnar { data, machines } => Self {
                backing: MappedProofBacking::ModularColumnar(data),
                compiler_binary_identity: expected_compiler,
                source_digest: [0; 32],
                machines,
            },
        }
    }

    pub const fn compiler_binary_identity(&self) -> Digest {
        self.compiler_binary_identity
    }

    pub const fn source_digest(&self) -> Digest {
        self.source_digest
    }

    pub fn machines(&self) -> &[MappedMachineSealSpan] {
        &self.machines
    }

    /// Decodes and validates the candidate proof seals for one matched machine
    /// slot lazily on demand.
    pub fn decode_machine_seals(&self, slot: usize) -> Option<Vec<ObligationEvidenceSeal>> {
        let span = *self.machines.get(slot)?;
        if span.seal_count == 0 {
            return Some(Vec::new());
        }
        match &self.backing {
            MappedProofBacking::StdlibAligned {
                storage,
                module_identity,
            } => {
                if span.byte_len == 0 {
                    return None;
                }
                let slice = storage
                    .as_bytes()
                    .get(span.file_offset..span.file_offset.checked_add(span.byte_len)?)?;
                let mut seals = Vec::with_capacity(span.seal_count as usize);
                let identity = crate::obligation_evidence::read_seals(slice, |seal| {
                    seals.push(seal);
                    Ok(())
                })
                .ok()?;
                if identity != *module_identity
                    || seals.len() != span.seal_count as usize
                    || !owned(slot, &seals)
                {
                    return None;
                }
                Some(seals)
            }
            MappedProofBacking::ModularColumnar(data) => data.decode_machine_seals(slot),
            MappedProofBacking::OwnedBlobs(owned_blobs) => owned_blobs.decode_machine_seals(slot),
        }
    }
}

enum ParsedVerifiedBody {
    StdlibAligned {
        source_digest: Digest,
        machines: Box<[MappedMachineSealSpan]>,
    },
    ModularColumnar {
        data: Arc<ModularColumnarData>,
        machines: Box<[MappedMachineSealSpan]>,
    },
}

fn parse_stdlib_aligned_spans(
    payload_base_offset: usize,
    section_payload: &[u8],
    cursor: &mut Cursor<'_>,
    count: usize,
) -> Option<Box<[MappedMachineSealSpan]>> {
    let (keys, row_spans, expected_blob_offset) =
        read_stdlib_machine_rows(payload_base_offset, section_payload, cursor, count)?;
    skip_csr_graph(cursor, count)?;
    skip_csr_graph(cursor, count)?;
    if cursor.u32().ok()? != 0 {
        return None;
    }
    let seals_start = section_payload.len().checked_sub(cursor.remaining())?;
    if u64::try_from(cursor.remaining()).ok()? != expected_blob_offset {
        return None;
    }
    keys.into_iter()
        .zip(row_spans)
        .map(|(key, (seal_count, rel_offset, byte_len))| {
            let file_offset = seals_start.checked_add(rel_offset)?;
            if file_offset.checked_add(byte_len)? > section_payload.len() {
                return None;
            }
            Some(MappedMachineSealSpan {
                identity_hash: key.identity_hash,
                abi_hash: key.abi_hash,
                content_sha256: key.content_sha256,
                seal_count,
                file_offset,
                byte_len,
            })
        })
        .collect::<Option<Vec<_>>>()
        .map(Vec::into_boxed_slice)
}

struct ParsedLedgerHeader {
    module: TerminalPsiIdentity,
    count: usize,
    compiler_binary_identity: Digest,
    declarations_digest: Digest,
    source_digest: Digest,
}

fn parse_ledger_header_from_cursor(
    cursor: &mut Cursor<'_>,
    module: TerminalPsiIdentity,
) -> Option<ParsedLedgerHeader> {
    if cursor.take(8).ok()? != MAGIC || cursor.u32().ok()? != REVISION {
        return None;
    }
    let count = cursor.u32().ok()? as usize;
    let compiler_binary_identity: Digest = cursor.array().ok()?;
    let declarations_digest: Digest = cursor.array().ok()?;
    let source_digest: Digest = cursor.array().ok()?;
    let vocabulary_marker = VocabularyMarker::new(u16::from_le_bytes(cursor.array().ok()?))?;
    let program_fingerprint = crate::SemanticFingerprint::from_bytes(cursor.array().ok()?);
    if vocabulary_marker != module.vocabulary_marker
        || program_fingerprint != module.program_fingerprint
    {
        return None;
    }
    Some(ParsedLedgerHeader {
        module,
        count,
        compiler_binary_identity,
        declarations_digest,
        source_digest,
    })
}

fn parse_verified_ledger_header<'bytes>(
    bytes: &'bytes [u8],
    prefix: usize,
    module: TerminalPsiIdentity,
) -> Option<(&'bytes [u8], Cursor<'bytes>, ParsedLedgerHeader)> {
    let (payload, commitment) = bytes.split_at_checked(bytes.len().checked_sub(32)?)?;
    if blake3::hash(payload).as_bytes() != commitment {
        return None;
    }
    let mut cursor = Cursor::new(payload.get(prefix..)?);
    let header = parse_ledger_header_from_cursor(&mut cursor, module)?;
    Some((payload, cursor, header))
}

fn write_ledger_header(
    bytes: &mut Vec<u8>,
    index: &ProofIndex,
    module: TerminalPsiIdentity,
) -> Option<()> {
    bytes.extend_from_slice(MAGIC);
    bytes.extend_from_slice(&REVISION.to_le_bytes());
    bytes.extend_from_slice(&u32::try_from(index.machines.len()).ok()?.to_le_bytes());
    bytes.extend_from_slice(&index.compiler_binary_identity);
    bytes.extend_from_slice(&index.declarations_digest);
    bytes.extend_from_slice(&index.source_digest);
    bytes.extend_from_slice(&module.vocabulary_marker.get().to_le_bytes());
    bytes.extend_from_slice(module.program_fingerprint.as_bytes());
    Some(())
}

type StdlibRowSpans = Vec<(u32, usize, usize)>;

fn read_stdlib_machine_rows(
    payload_base_offset: usize,
    section_payload: &[u8],
    cursor: &mut Cursor<'_>,
    count: usize,
) -> Option<(Vec<MachineKey>, StdlibRowSpans, u64)> {
    let absolute_offset =
        payload_base_offset.checked_add(section_payload.len().checked_sub(cursor.remaining())?)?;
    let padding = absolute_offset.wrapping_neg() % 64;
    if cursor.take(padding).ok()?.iter().any(|&byte| byte != 0)
        || count > cursor.remaining() / STDLIB_ROW_BYTES
    {
        return None;
    }
    let mut machines = Vec::with_capacity(count);
    let mut row_spans = Vec::with_capacity(count);
    let mut expected_seal_index = 0u32;
    let mut expected_blob_offset = 0u64;
    for slot in 0..count {
        if cursor.u64().ok()? != slot as u64 + 1 || cursor.u32().ok()? != expected_seal_index {
            return None;
        }
        let seal_count = cursor.u32().ok()?;
        expected_seal_index = expected_seal_index.checked_add(seal_count)?;
        let abi_hash = cursor.array().ok()?;
        let content_sha256 = cursor.array().ok()?;
        let identity_hash = cursor.array().ok()?;
        let seal_blob_offset = cursor.u64().ok()?;
        let seal_blob_len = cursor.u32().ok()?;
        let reserved = cursor.u32().ok()?;
        if reserved != 0
            || seal_blob_offset != expected_blob_offset
            || (seal_count == 0) != (seal_blob_len == 0)
        {
            return None;
        }
        expected_blob_offset = expected_blob_offset.checked_add(u64::from(seal_blob_len))?;
        machines.push(MachineKey {
            abi_hash,
            content_sha256,
            identity_hash,
        });
        row_spans.push((
            seal_count,
            usize::try_from(seal_blob_offset).ok()?,
            usize::try_from(seal_blob_len).ok()?,
        ));
    }
    Some((machines, row_spans, expected_blob_offset))
}

fn canonical_callers(callers: &[u32], count: usize) -> bool {
    callers.iter().all(|&caller| (caller as usize) < count)
        && callers.windows(2).all(|pair| pair[0] < pair[1])
}

fn write_delta_graph(writer: &mut Writer, graph: &[Vec<u32>], count: usize) -> Option<()> {
    if graph.len() != count {
        return None;
    }
    for callers in graph {
        if !canonical_callers(callers, count) {
            return None;
        }
        write_usize(writer, callers.len()).ok()?;
        let mut previous: Option<u32> = None;
        for &caller in callers {
            let delta = match previous {
                None => caller,
                Some(prev) => caller.checked_sub(prev)?.checked_sub(1)?,
            };
            write_uleb128(writer, u64::from(delta));
            previous = Some(caller);
        }
    }
    Some(())
}

fn read_delta_graph(reader: &mut Reader<'_>, count: usize) -> Option<Vec<Vec<u32>>> {
    let mut graph = Vec::with_capacity(count);
    for _ in 0..count {
        let caller_count = read_bounded_count(reader, 1).ok()?;
        if caller_count > count {
            return None;
        }
        let mut callers = Vec::with_capacity(caller_count);
        let mut previous: Option<u32> = None;
        for _ in 0..caller_count {
            let delta = u32::try_from(read_uleb128(reader).ok()?).ok()?;
            let caller = match previous {
                None => delta,
                Some(prev) => prev.checked_add(1)?.checked_add(delta)?,
            };
            if (caller as usize) >= count {
                return None;
            }
            callers.push(caller);
            previous = Some(caller);
        }
        graph.push(callers);
    }
    Some(graph)
}

fn write_csr_graph(bytes: &mut Vec<u8>, graph: &[Vec<u32>], count: usize) -> Option<()> {
    if graph.len() != count {
        return None;
    }
    let mut offset = 0u32;
    bytes.extend(offset.to_le_bytes());
    for callers in graph {
        if !canonical_callers(callers, count) {
            return None;
        }
        offset = offset.checked_add(u32::try_from(callers.len()).ok()?)?;
        bytes.extend(offset.to_le_bytes());
    }
    for &caller in graph.iter().flatten() {
        bytes.extend(caller.to_le_bytes());
    }
    Some(())
}

fn read_csr_graph(cursor: &mut Cursor<'_>, count: usize) -> Option<Vec<Vec<u32>>> {
    if cursor.u32().ok()? != 0 {
        return None;
    }
    let mut offsets = Cursor::new(cursor.take(count.checked_mul(4)?).ok()?);
    let mut graph = Vec::with_capacity(count);
    let mut start = 0;
    for _ in 0..count {
        let end = offsets.u32().ok()? as usize;
        let length = end.checked_sub(start)?;
        if length > count || length > cursor.remaining() / 4 {
            return None;
        }
        let callers = (0..length)
            .map(|_| cursor.u32().ok())
            .collect::<Option<Vec<_>>>()?;
        if !canonical_callers(&callers, count) {
            return None;
        }
        graph.push(callers);
        start = end;
    }
    Some(graph)
}

fn skip_csr_graph(cursor: &mut Cursor<'_>, count: usize) -> Option<()> {
    if cursor.u32().ok()? != 0 {
        return None;
    }
    let mut offsets = Cursor::new(cursor.take(count.checked_mul(4)?).ok()?);
    let mut start = 0usize;
    for _ in 0..count {
        let end = offsets.u32().ok()? as usize;
        let length = end.checked_sub(start)?;
        if length > count {
            return None;
        }
        start = end;
    }
    let caller_bytes = start.checked_mul(4)?;
    let _ = cursor.take(caller_bytes).ok()?;
    Some(())
}

fn owned(slot: usize, seals: &[ObligationEvidenceSeal]) -> bool {
    seals
        .iter()
        .all(|seal| seal.machine.get() == slot as u64 + 1)
        && seals
            .windows(2)
            .all(|pair| pair[0].obligation < pair[1].obligation)
}

impl ProofLedger {
    /// Return only the Section 6 suffix. Commits BLAKE3 over the exact original
    /// preceding sections plus Section 6 without joining the preceding sections.
    pub fn encode(&self, sections: &[&[u8]], module: TerminalPsiIdentity) -> Option<Vec<u8>> {
        let count = self.index.machines.len();
        if !self.blobs.is_valid() || self.blobs.machine_count() != count {
            return None;
        }
        if let Some(companion) = &self.build_companion
            && companion.is_empty()
        {
            return None;
        }
        let mut digest = blake3::Hasher::new();
        let mut prefix = 0usize;
        for section in sections {
            digest.update(section);
            prefix = prefix.checked_add(section.len())?;
        }
        if self.index.source_digest != [0; 32] {
            return self.encode_stdlib_mapped(prefix, &mut digest, module);
        }
        self.encode_modular_columnar(&mut digest, module, publication_rows(sections))
    }

    fn encode_stdlib_mapped(
        &self,
        prefix: usize,
        digest: &mut blake3::Hasher,
        module: TerminalPsiIdentity,
    ) -> Option<Vec<u8>> {
        let count = self.index.machines.len();
        let total_seal_bytes = self.blobs.total_blob_bytes();
        let mut bytes = Vec::with_capacity(
            HEADER_BYTES
                + 64
                + count.saturating_mul(STDLIB_ROW_BYTES)
                + self.build_companion.as_ref().map_or(0, Vec::len)
                + total_seal_bytes
                + 64,
        );
        write_ledger_header(&mut bytes, &self.index, module)?;
        bytes.resize(bytes.len() + (prefix + bytes.len()).wrapping_neg() % 64, 0);

        // When converting a decoded Mode A columnar ledger into a Mode B stdlib
        // ledger (e.g. caller set `source_digest` after decoding), encode each
        // non-empty slot's `PSIOEVD\0` blob once so row offsets and payloads agree.
        let converted_blobs: Option<Vec<(u32, Vec<u8>)>> =
            if matches!(self.blobs, MachineSealBlobs::ModularColumnar(_)) {
                let mut out = Vec::with_capacity(count);
                for slot in 0..count {
                    let seals = self.blobs.decode_machine_seals(slot)?;
                    out.push(encode_machine_seals_blob(slot, &seals)?);
                }
                Some(out)
            } else {
                None
            };
        let slot_blob = |slot: usize| -> Option<(u32, &[u8])> {
            match &converted_blobs {
                Some(blobs) => {
                    let (seal_count, blob) = blobs.get(slot)?;
                    Some((*seal_count, blob.as_slice()))
                }
                None => {
                    let (seal_count, blob, _) = self.blobs.span(slot)?;
                    Some((seal_count, blob))
                }
            }
        };

        let mut first_seal = 0u32;
        let mut seal_blob_offset = 0u64;
        for (slot, key) in self.index.machines.iter().enumerate() {
            let (seal_count, blob) = slot_blob(slot)?;
            let blob_len = u32::try_from(blob.len()).ok()?;
            if (seal_count == 0) != (blob_len == 0) {
                return None;
            }
            if seal_count != 0 && !valid_psioevd_header(blob, seal_count, None) {
                return None;
            }
            bytes.extend_from_slice(&(slot as u64 + 1).to_le_bytes());
            bytes.extend_from_slice(&first_seal.to_le_bytes());
            bytes.extend_from_slice(&seal_count.to_le_bytes());
            bytes.extend_from_slice(&key.abi_hash);
            bytes.extend_from_slice(&key.content_sha256);
            bytes.extend_from_slice(&key.identity_hash);
            bytes.extend_from_slice(&seal_blob_offset.to_le_bytes());
            bytes.extend_from_slice(&blob_len.to_le_bytes());
            bytes.extend_from_slice(&0u32.to_le_bytes());
            first_seal = first_seal.checked_add(seal_count)?;
            seal_blob_offset = seal_blob_offset.checked_add(u64::from(blob_len))?;
        }
        write_csr_graph(&mut bytes, &self.index.abi_rev, count)?;
        write_csr_graph(&mut bytes, &self.index.body_rev, count)?;
        let companion = self.build_companion.as_deref().unwrap_or(&[]);
        bytes.extend_from_slice(&u32::try_from(companion.len()).ok()?.to_le_bytes());
        bytes.extend_from_slice(companion);
        let vocab_bytes = module.vocabulary_marker.get().to_le_bytes();
        let fingerprint_bytes = module.program_fingerprint.as_bytes();
        for slot in 0..count {
            let (seal_count, blob) = slot_blob(slot)?;
            if seal_count == 0 {
                continue;
            }
            let blob_start = bytes.len();
            bytes.extend_from_slice(blob);
            // Patch only the 34-byte `TerminalPsiIdentity` header inside the
            // already-compressed `PSIOEVD\0` blob (bytes 10..44); compressed
            // row bytes depend solely on `(machine, obligation, payload, fingerprint)`.
            bytes[blob_start + 10..blob_start + 12].copy_from_slice(&vocab_bytes);
            bytes[blob_start + 12..blob_start + 44].copy_from_slice(fingerprint_bytes);
        }
        bytes.extend_from_slice(digest.update(&bytes).finalize().as_bytes());
        Some(bytes)
    }

    fn encode_modular_columnar(
        &self,
        digest: &mut blake3::Hasher,
        module: TerminalPsiIdentity,
        publication: Option<&[u8]>,
    ) -> Option<Vec<u8>> {
        let count = self.index.machines.len();
        let identities = self
            .index
            .machines
            .iter()
            .filter(|key| key.identity_hash != [0; 32])
            .count();
        let mask_bytes = if identities == 0 {
            0
        } else {
            count.div_ceil(8)
        };
        let size = (HEADER_BYTES + 1)
            .checked_add(count.checked_mul(MODULAR_BASE_KEY_BYTES)?)?
            .checked_add(mask_bytes)?
            .checked_add(identities.checked_mul(32)?)?;
        let mut header = Vec::with_capacity(size);
        write_ledger_header(&mut header, &self.index, module)?;
        header.push(if identities == 0 { 0 } else { NOMINAL_LOOKUP });
        for key in &self.index.machines {
            header.extend_from_slice(&key.abi_hash);
            header.extend_from_slice(&key.content_sha256);
        }
        if identities != 0 {
            let start = header.len();
            header.resize(start + mask_bytes, 0);
            for (slot, key) in self.index.machines.iter().enumerate() {
                if key.identity_hash != [0; 32] {
                    header[start + slot / 8] |= 1 << (slot % 8);
                    header.extend_from_slice(&key.identity_hash);
                }
            }
        }

        if !self.blobs.is_valid() {
            return None;
        }
        let companion = self.build_companion.as_deref().unwrap_or(&[]);
        let mut counts_and_graphs =
            Writer::with_capacity(companion.len().saturating_add(count.saturating_mul(8)) + 8);
        write_usize(&mut counts_and_graphs, companion.len()).ok()?;
        counts_and_graphs.bytes(companion);

        // Fast path: when already backed by a validated canonical Mode A
        // columnar buffer, append its immutable canonical pool + columns tail
        // directly in one bulk copy without unpacking or re-interning seals.
        if let MachineSealBlobs::ModularColumnar(data) = &self.blobs {
            if let Some(rows) = &data.shared {
                if publication? != rows.publication.raw_bytes() {
                    return None;
                }
                header[HEADER_BYTES] |= shared::SHARED;
            }
            for machine_slot in 0..count {
                let seal_count = data.machine_seal_starts[machine_slot + 1]
                    - data.machine_seal_starts[machine_slot];
                write_usize(&mut counts_and_graphs, seal_count as usize).ok()?;
            }
            write_delta_graph(&mut counts_and_graphs, &self.index.abi_rev, count)?;
            write_delta_graph(&mut counts_and_graphs, &self.index.body_rev, count)?;
            let tail = data.unpacked.get(data.pool_and_columns_start..)?;
            let mut body = Writer::with_capacity(
                counts_and_graphs
                    .as_bytes()
                    .len()
                    .saturating_add(tail.len()),
            );
            body.bytes(counts_and_graphs.as_bytes());
            body.bytes(tail);
            let mut writer = Writer::with_bytes(header);
            crate::packed::write(&mut writer, body.as_bytes()).ok()?;
            let mut bytes = writer.finish();
            bytes.extend_from_slice(digest.update(&bytes).finalize().as_bytes());
            return Some(bytes);
        }

        let mut total_seals = 0usize;
        for machine_slot in 0..count {
            let (seal_count, blob_slice, _) = self.blobs.span(machine_slot)?;
            if (seal_count == 0) != blob_slice.is_empty() {
                return None;
            }
            total_seals = total_seals.checked_add(seal_count as usize)?;
        }
        let mut projection = match publication {
            Some(raw) => Some(Projection::new(raw, module, count)?),
            None => None,
        };
        let mut local_counts = vec![0u32; count];

        let mut pool =
            PropositionBytePool::with_capacity(total_seals, total_seals.saturating_mul(16));
        let mut next_expected_new_id = 0usize;
        let mut prev_assumptions = Vec::new();
        let mut prev_axioms = Vec::new();
        let mut local_to_global = Vec::new();
        let mut scratch_indices = Vec::new();

        let mut obligation_deltas_col = Writer::with_capacity(total_seals);
        let mut identities_col = Writer::with_capacity(total_seals);
        let mut markers_col = Writer::with_capacity(total_seals);
        let mut bit_lens_col = Writer::with_capacity(total_seals.saturating_mul(2));
        let mut literal_lens_col = Writer::with_capacity(total_seals.saturating_mul(2));
        let mut pool_refs_col = Writer::with_capacity(total_seals.saturating_mul(8));
        let mut bits_column = Vec::with_capacity(total_seals.saturating_mul(16));
        let mut literals_column = Vec::with_capacity(total_seals.saturating_mul(16));

        const LEDGER_ENCODE_WAVE_MACHINES: usize = 512;
        const LEDGER_UNPACK_CHUNK: usize = 16;
        let parallel_workers =
            std::thread::available_parallelism().map_or(1, |workers| workers.get());

        for wave_start in (0..count).step_by(LEDGER_ENCODE_WAVE_MACHINES) {
            let wave_end = (wave_start + LEDGER_ENCODE_WAVE_MACHINES).min(count);
            let mut wave_tasks = Vec::with_capacity(wave_end - wave_start);
            for machine_slot in wave_start..wave_end {
                let (seal_count, blob_slice, expected_module) = self.blobs.span(machine_slot)?;
                if seal_count != 0 {
                    wave_tasks.push((machine_slot, seal_count, blob_slice, expected_module));
                }
            }
            if wave_tasks.is_empty() {
                continue;
            }
            fn unpack_chunk(
                chunk: &[(usize, u32, &[u8], TerminalPsiIdentity)],
            ) -> Option<Vec<crate::obligation_evidence::codec::SealColumns>> {
                chunk
                    .iter()
                    .map(|&(machine_slot, seal_count, blob_slice, expected_module)| {
                        index_seal_columns(
                            Some(machine_slot),
                            seal_count,
                            blob_slice,
                            expected_module,
                        )
                        .ok()
                    })
                    .collect()
            }
            let unpacked_machines =
                if parallel_workers > 1 && wave_tasks.len() >= LEDGER_UNPACK_CHUNK {
                    let chunks: Vec<&[(usize, u32, &[u8], TerminalPsiIdentity)]> =
                        wave_tasks.chunks(LEDGER_UNPACK_CHUNK).collect();
                    let chunk_results =
                        terminal_semantics::ordered_work::map_batches(chunks, unpack_chunk);
                    let mut flattened = Vec::with_capacity(wave_tasks.len());
                    for chunk_result in chunk_results {
                        flattened.extend(chunk_result?);
                    }
                    flattened
                } else {
                    unpack_chunk(&wave_tasks)?
                };

            for machine in unpacked_machines {
                let unpacked_bytes = machine.unpacked.as_ref();
                let slot = usize::try_from(machine.machines.first()?.get() - 1).ok()?;
                local_to_global.clear();
                local_to_global.resize(machine.pool_spans.len(), usize::MAX);
                // Assign global IDs only to propositions still reached after projection.
                let mut intern = |local: u32| -> Option<usize> {
                    let mapped = local_to_global.get_mut(local as usize)?;
                    if *mapped == usize::MAX {
                        let (start, end) = machine.pool_spans[local as usize];
                        *mapped = pool
                            .intern(&unpacked_bytes[start as usize..end as usize])
                            .ok()?;
                    }
                    Some(*mapped)
                };
                let mut previous = 0;
                for (seal_index, &local_goal) in machine.goal_indices.iter().enumerate() {
                    let obligation = machine.obligations[seal_index];
                    if projection
                        .as_mut()
                        .is_some_and(|p| p.take(slot, obligation, machine.fingerprints[seal_index]))
                    {
                        continue;
                    }
                    local_counts[slot] += 1;
                    write_uleb128(&mut obligation_deltas_col, obligation.get() - 1 - previous);
                    previous = obligation.get();
                    write_uleb128(
                        &mut identities_col,
                        machine.identities[seal_index].get() - 1,
                    );
                    write_uleb128(
                        &mut markers_col,
                        u64::from(machine.markers[seal_index].get() - 1),
                    );
                    let (start, end) = machine.bit_spans[seal_index];
                    write_uleb128(&mut bit_lens_col, u64::from(end - start));
                    bits_column.extend_from_slice(&unpacked_bytes[start as usize..end as usize]);
                    let (start, end) = machine.literal_spans[seal_index];
                    write_uleb128(&mut literal_lens_col, u64::from(end - start));
                    literals_column
                        .extend_from_slice(&unpacked_bytes[start as usize..end as usize]);
                    let global_goal = intern(local_goal)?;
                    write_hybrid_pool_index(
                        &mut pool_refs_col,
                        global_goal,
                        &mut next_expected_new_id,
                    )
                    .ok()?;

                    for (offsets, indices, previous) in [
                        (
                            &machine.assumption_offsets,
                            &machine.assumption_indices,
                            &mut prev_assumptions,
                        ),
                        (
                            &machine.axiom_offsets,
                            &machine.axiom_indices,
                            &mut prev_axioms,
                        ),
                    ] {
                        let start = offsets[seal_index] as usize;
                        let end = offsets[seal_index + 1] as usize;
                        scratch_indices.clear();
                        scratch_indices.reserve(end - start);
                        for &local_index in &indices[start..end] {
                            scratch_indices.push(intern(local_index)?);
                        }
                        write_hypothesis_pool_refs_from_indices(
                            &mut pool_refs_col,
                            &scratch_indices,
                            &mut next_expected_new_id,
                            previous,
                        )
                        .ok()?;
                    }
                }
            }
        }

        for local in local_counts {
            write_usize(&mut counts_and_graphs, local as usize).ok()?;
        }
        write_delta_graph(&mut counts_and_graphs, &self.index.abi_rev, count)?;
        write_delta_graph(&mut counts_and_graphs, &self.index.body_rev, count)?;
        if let Some(projection) = projection {
            projection.write(&mut header[HEADER_BYTES], &mut counts_and_graphs)?;
        }
        let pool_raw_bytes = pool.raw_bytes();
        let mut body = Writer::with_capacity(
            counts_and_graphs
                .as_bytes()
                .len()
                .saturating_add(pool_raw_bytes.len())
                .saturating_add(obligation_deltas_col.as_bytes().len())
                .saturating_add(identities_col.as_bytes().len())
                .saturating_add(markers_col.as_bytes().len())
                .saturating_add(bit_lens_col.as_bytes().len())
                .saturating_add(literal_lens_col.as_bytes().len())
                .saturating_add(pool_refs_col.as_bytes().len())
                .saturating_add(bits_column.len())
                .saturating_add(literals_column.len())
                .saturating_add(16),
        );
        body.bytes(counts_and_graphs.as_bytes());
        write_usize(&mut body, pool.len()).ok()?;
        body.bytes(pool_raw_bytes);
        body.bytes(obligation_deltas_col.as_bytes());
        body.bytes(identities_col.as_bytes());
        body.bytes(markers_col.as_bytes());
        body.bytes(bit_lens_col.as_bytes());
        body.bytes(literal_lens_col.as_bytes());
        body.bytes(pool_refs_col.as_bytes());
        body.bytes(&bits_column);
        body.bytes(&literals_column);

        let mut writer = Writer::with_bytes(header);
        crate::packed::write(&mut writer, body.as_bytes()).ok()?;
        let mut bytes = writer.finish();
        bytes.extend_from_slice(digest.update(&bytes).finalize().as_bytes());
        Some(bytes)
    }

    pub fn decode(bytes: &[u8], prefix: usize, module: TerminalPsiIdentity) -> Option<Self> {
        Self::decode_storage(MappedLedgerStorage::Owned(Arc::from(bytes)), prefix, module)
    }

    /// Zero-copy lazy decode over an already-owned `Arc<[u8]>` buffer.
    pub fn decode_owned(
        bytes: Arc<[u8]>,
        prefix: usize,
        module: TerminalPsiIdentity,
    ) -> Option<Self> {
        Self::decode_storage(MappedLedgerStorage::Owned(bytes), prefix, module)
    }

    /// Zero-copy lazy decode over a memory-mapped Format 332 `.psi` file.
    pub fn decode_mapped(
        mapped: Arc<MappedPsiFile>,
        prefix: usize,
        module: TerminalPsiIdentity,
    ) -> Option<Self> {
        Self::decode_storage(MappedLedgerStorage::Mmap(mapped), prefix, module)
    }

    fn decode_storage(
        storage: MappedLedgerStorage,
        prefix: usize,
        module: TerminalPsiIdentity,
    ) -> Option<Self> {
        let header = {
            let (_, _, header) = parse_verified_ledger_header(storage.as_bytes(), prefix, module)?;
            header
        };
        if header.source_digest != [0; 32] {
            return Self::decode_stdlib_mapped(storage, prefix, header, module);
        }
        let bytes = storage.as_bytes();
        let (payload, _) = bytes.split_at_checked(bytes.len().checked_sub(32)?)?;
        let section = payload.get(prefix..)?;
        let mut cursor = Cursor::new(section.get(HEADER_BYTES..)?);
        Self::decode_modular_columnar(
            section.len(),
            &mut cursor,
            header,
            publication_rows(&[payload.get(..prefix)?]),
        )
    }

    fn decode_stdlib_mapped(
        storage: MappedLedgerStorage,
        prefix: usize,
        header: ParsedLedgerHeader,
        module: TerminalPsiIdentity,
    ) -> Option<Self> {
        let (index, build_companion, spans) = {
            let bytes = storage.as_bytes();
            let (payload, _) = bytes.split_at_checked(bytes.len().checked_sub(32)?)?;
            let section = payload.get(prefix..)?;
            let mut cursor = Cursor::new(section.get(HEADER_BYTES..)?);
            let (machines, row_spans, expected_blob_offset) =
                read_stdlib_machine_rows(0, payload, &mut cursor, header.count)?;
            let abi_rev = read_csr_graph(&mut cursor, header.count)?;
            let body_rev = read_csr_graph(&mut cursor, header.count)?;
            let companion_len = cursor.u32().ok()? as usize;
            let build_companion = if companion_len == 0 {
                None
            } else {
                Some(cursor.take(companion_len).ok()?.to_vec())
            };
            let seals_start = payload.len().checked_sub(cursor.remaining())?;
            let seals_bytes = cursor.take(cursor.remaining()).ok()?;
            if u64::try_from(seals_bytes.len()).ok()? != expected_blob_offset {
                return None;
            }
            let mut spans = Vec::with_capacity(header.count);
            for (seal_count, rel_offset, byte_len) in row_spans {
                let file_offset = seals_start.checked_add(rel_offset)?;
                let end = file_offset.checked_add(byte_len)?;
                if end > payload.len() {
                    return None;
                }
                if seal_count != 0
                    && !valid_psioevd_header(
                        payload.get(file_offset..end)?,
                        seal_count,
                        Some(module),
                    )
                {
                    return None;
                }
                spans.push((seal_count, file_offset, byte_len));
            }
            (
                ProofIndex {
                    compiler_binary_identity: header.compiler_binary_identity,
                    declarations_digest: header.declarations_digest,
                    source_digest: header.source_digest,
                    machines,
                    abi_rev,
                    body_rev,
                },
                build_companion,
                spans.into_boxed_slice(),
            )
        };
        Some(Self {
            index,
            blobs: MachineSealBlobs::Mapped {
                storage,
                module,
                spans,
            },
            build_companion,
            publication_evidence: None,
        })
    }

    fn decode_modular_columnar(
        section_len: usize,
        cursor: &mut Cursor<'_>,
        header: ParsedLedgerHeader,
        publication: Option<&[u8]>,
    ) -> Option<Self> {
        let parsed = parse_modular_columnar(section_len, cursor, header, true, publication)?;
        Some(Self {
            index: parsed.index,
            publication_evidence: parsed
                .data
                .shared
                .as_ref()
                .map(|shared| Arc::clone(&shared.publication)),
            blobs: MachineSealBlobs::ModularColumnar(Arc::new(parsed.data)),
            build_companion: parsed.build_companion,
        })
    }
}

struct ParsedModularColumnar {
    index: ProofIndex,
    build_companion: Option<Vec<u8>>,
    data: ModularColumnarData,
}

fn parse_modular_columnar(
    section_len: usize,
    cursor: &mut Cursor<'_>,
    header: ParsedLedgerHeader,
    eager_validate_streams: bool,
    publication: Option<&[u8]>,
) -> Option<ParsedModularColumnar> {
    let count = header.count;
    let flags = cursor.take(1).ok()?[0];
    if flags & !(shared::SHARED | NOMINAL_LOOKUP) != 0
        || count > cursor.remaining() / MODULAR_BASE_KEY_BYTES
    {
        return None;
    }
    let mut machines = Vec::with_capacity(count);
    for _ in 0..count {
        machines.push(MachineKey {
            abi_hash: cursor.array().ok()?,
            content_sha256: cursor.array().ok()?,
            identity_hash: [0; 32],
        });
    }
    if flags & NOMINAL_LOOKUP != 0 {
        let mask = cursor.take(count.div_ceil(8)).ok()?;
        if !mask.iter().any(|byte| *byte != 0)
            || (!count.is_multiple_of(8) && mask.last()? >> (count % 8) != 0)
        {
            return None;
        }
        for (slot, machine) in machines.iter_mut().enumerate() {
            if mask[slot / 8] & (1 << (slot % 8)) != 0 {
                machine.identity_hash = cursor.array().ok()?;
                if machine.identity_hash == [0; 32] {
                    return None;
                }
            }
        }
    }
    let packed_slice = cursor.take(cursor.remaining()).ok()?;
    let mut packed_reader = Reader::new_untracked(packed_slice);
    let mut account = crate::LoadAccount::open(Default::default(), section_len).ok()?;
    let unpacked_raw = crate::packed::read(&mut packed_reader, &mut account).ok()?;
    if packed_reader.remaining() != 0 {
        return None;
    }
    let unpacked: Box<[u8]> = Box::from(unpacked_raw.as_ref());
    drop(unpacked_raw);
    if unpacked.len() > u32::MAX as usize {
        return None;
    }

    let (
        build_companion,
        abi_rev,
        body_rev,
        pool_and_columns_start,
        shared,
        pool_spans,
        machine_seal_starts,
        obligations,
        identities,
        markers,
        bit_spans,
        literal_spans,
        goal_indices,
        assumption_offsets,
        assumption_indices,
        axiom_offsets,
        axiom_indices,
    ) = {
        let mut body_reader = Reader::new_untracked(&unpacked);
        let companion_len = read_bounded_count(&mut body_reader, 1).ok()?;
        let build_companion = if companion_len == 0 {
            None
        } else {
            Some(body_reader.take(companion_len).ok()?.to_vec())
        };
        if count > body_reader.remaining() {
            return None;
        }
        let mut machine_seal_starts = Vec::with_capacity(count + 1);
        machine_seal_starts.push(0u32);
        let mut total_seals = 0usize;
        for _ in 0..count {
            let seal_count = read_usize(&mut body_reader).ok()?;
            total_seals = total_seals.checked_add(seal_count)?;
            machine_seal_starts.push(u32::try_from(total_seals).ok()?);
        }
        let abi_rev = read_delta_graph(&mut body_reader, count)?;
        let body_rev = read_delta_graph(&mut body_reader, count)?;
        let pool_and_columns_start = body_reader.offset();
        let shared = if flags & shared::SHARED != 0 {
            Some(SharedRows::read(
                &mut body_reader,
                publication?,
                header.module,
                count,
            )?)
        } else {
            None
        };

        let (pool_spans, eager_propositions) = if eager_validate_streams {
            let decoded = with_seal_decode_scratch(|scratch| {
                decode_proposition_pool(&mut body_reader, scratch)
            })
            .ok()?;
            let spans = decoded
                .spans
                .into_iter()
                .map(|(start, end)| Some((u32::try_from(start).ok()?, u32::try_from(end).ok()?)))
                .collect::<Option<Vec<_>>>()?
                .into_boxed_slice();
            (spans, Some(decoded.propositions))
        } else {
            let spans = with_seal_decode_scratch(|scratch| {
                decode_proposition_pool_spans(&mut body_reader, scratch)
            })
            .ok()?;
            (spans, None)
        };
        let pool_len = pool_spans.len();
        if total_seals > body_reader.remaining() / 8 {
            return None;
        }

        let mut obligations = Vec::with_capacity(total_seals);
        for slot in 0..count {
            let seal_count = (machine_seal_starts[slot + 1] - machine_seal_starts[slot]) as usize;
            let mut previous_obligation: Option<u64> = None;
            for _ in 0..seal_count {
                let delta = read_uleb128(&mut body_reader).ok()?;
                let obligation_raw = match previous_obligation {
                    None => delta.checked_add(1)?,
                    Some(prev) => prev.checked_add(1)?.checked_add(delta)?,
                };
                previous_obligation = Some(obligation_raw);
                obligations.push(ObligationId::new(obligation_raw)?);
            }
        }
        let mut identities = Vec::with_capacity(total_seals);
        for _ in 0..total_seals {
            let raw = read_uleb128(&mut body_reader).ok()?.checked_add(1)?;
            identities.push(EvidenceIdentity::new(raw)?);
        }
        let markers = read_marker_column(&mut body_reader, total_seals)
            .ok()?
            .into_boxed_slice();
        let (bit_ranges, total_bit_bytes) =
            read_len_ranges_column(&mut body_reader, total_seals).ok()?;
        let (literal_ranges, total_literal_bytes) =
            read_len_ranges_column(&mut body_reader, total_seals).ok()?;

        let mut goal_indices = Vec::with_capacity(total_seals);
        let mut assumption_offsets = Vec::with_capacity(total_seals + 1);
        let mut assumption_indices = Vec::new();
        let mut axiom_offsets = Vec::with_capacity(total_seals + 1);
        let mut axiom_indices = Vec::new();
        assumption_offsets.push(0u32);
        axiom_offsets.push(0u32);
        let mut next_expected_new_id = 0usize;
        let mut previous_assumptions = Vec::new();
        let mut previous_axioms = Vec::new();
        for _ in 0..total_seals {
            let goal_index = crate::obligation_evidence::codec::read_hybrid_pool_index(
                &mut body_reader,
                pool_len,
                &mut next_expected_new_id,
            )
            .ok()?;
            goal_indices.push(u32::try_from(goal_index).ok()?);
            for (previous, indices, offsets) in [
                (
                    &mut previous_assumptions,
                    &mut assumption_indices,
                    &mut assumption_offsets,
                ),
                (&mut previous_axioms, &mut axiom_indices, &mut axiom_offsets),
            ] {
                read_hypothesis_pool_refs_into_csr(
                    &mut body_reader,
                    pool_len,
                    &mut next_expected_new_id,
                    previous,
                    indices,
                )
                .ok()?;
                offsets.push(u32::try_from(indices.len()).ok()?);
            }
        }
        if next_expected_new_id != pool_len {
            return None;
        }
        let bits_base = body_reader.offset();
        let _ = body_reader.take(total_bit_bytes).ok()?;
        let literals_base = body_reader.offset();
        let _ = body_reader.take(total_literal_bytes).ok()?;
        if body_reader.remaining() != 0 {
            return None;
        }

        let bit_spans = bit_ranges
            .into_iter()
            .map(|range| {
                Some((
                    u32::try_from(bits_base.checked_add(range.start)?).ok()?,
                    u32::try_from(bits_base.checked_add(range.end)?).ok()?,
                ))
            })
            .collect::<Option<Vec<_>>>()?
            .into_boxed_slice();
        let literal_spans = literal_ranges
            .into_iter()
            .map(|range| {
                Some((
                    u32::try_from(literals_base.checked_add(range.start)?).ok()?,
                    u32::try_from(literals_base.checked_add(range.end)?).ok()?,
                ))
            })
            .collect::<Option<Vec<_>>>()?
            .into_boxed_slice();

        if let Some(propositions) = eager_propositions.as_deref() {
            validate_modular_columnar_streams(
                &unpacked,
                propositions,
                &goal_indices,
                &assumption_offsets,
                &assumption_indices,
                &axiom_offsets,
                &axiom_indices,
                &bit_spans,
                &literal_spans,
            )
            .ok()?;
        }

        (
            build_companion,
            abi_rev,
            body_rev,
            pool_and_columns_start,
            shared,
            pool_spans,
            machine_seal_starts.into_boxed_slice(),
            obligations.into_boxed_slice(),
            identities.into_boxed_slice(),
            markers,
            bit_spans,
            literal_spans,
            goal_indices.into_boxed_slice(),
            assumption_offsets.into_boxed_slice(),
            assumption_indices.into_boxed_slice(),
            axiom_offsets.into_boxed_slice(),
            axiom_indices.into_boxed_slice(),
        )
    };

    if let Some(rows) = &shared {
        for (slot, &imported) in rows.counts.iter().enumerate() {
            (machine_seal_starts[slot + 1] - machine_seal_starts[slot]).checked_add(imported)?;
        }
        if eager_validate_streams {
            rows.valid_partition(&machine_seal_starts, &obligations)?;
        }
    }
    Some(ParsedModularColumnar {
        index: ProofIndex {
            compiler_binary_identity: header.compiler_binary_identity,
            declarations_digest: header.declarations_digest,
            source_digest: header.source_digest,
            machines,
            abi_rev,
            body_rev,
        },
        build_companion,
        data: ModularColumnarData {
            unpacked,
            pool_and_columns_start,
            shared,
            pool_spans,
            machine_seal_starts,
            obligations,
            identities,
            markers,
            bit_spans,
            literal_spans,
            goal_indices,
            assumption_offsets,
            assumption_indices,
            axiom_offsets,
            axiom_indices,
            streams_validated: eager_validate_streams,
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm, ScalarType, ValueId,
    };
    use terminal_psi::{
        PrimitiveJudgment, ProofEvidenceEnvelope, ProofNode, ProofRule, ProofSystemMarker,
    };

    fn make_seal(
        machine: u64,
        obligation: u64,
        goal: &Proposition,
        assumptions: &[Proposition],
        identity: u64,
        rule: ProofRule,
    ) -> ObligationEvidenceSeal {
        ObligationEvidenceSeal::seal(
            MachineId::new(machine).unwrap(),
            ObligationId::new(obligation).unwrap(),
            goal,
            assumptions,
            &[],
            &ProofEvidenceEnvelope {
                identity: EvidenceIdentity::new(identity).unwrap(),
                proof_system_marker: ProofSystemMarker::CURRENT,
                proof: ProofNode {
                    conclusion: goal.clone(),
                    rule,
                },
            },
        )
        .unwrap()
    }

    fn fixture(source_digest: Digest) -> ProofLedger {
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let goal = Proposition::LessOrEqual(
            ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u64_type)),
            ScalarTerm::integer(u64_type, IntegerValue::Unsigned(10)).unwrap(),
        );
        let seal = make_seal(
            1,
            7,
            &goal,
            std::slice::from_ref(&goal),
            1,
            ProofRule::Assumption { index: 0 },
        );
        let truth_seal = make_seal(
            2,
            3,
            &Proposition::Truth,
            &[],
            2,
            ProofRule::Primitive(PrimitiveJudgment::Truth),
        );
        ProofLedger::new(
            ProofIndex {
                compiler_binary_identity: [1; 32],
                declarations_digest: [2; 32],
                source_digest,
                machines: vec![
                    MachineKey {
                        abi_hash: [3; 32],
                        content_sha256: [4; 32],
                        identity_hash: [6; 32],
                    },
                    MachineKey {
                        abi_hash: [7; 32],
                        content_sha256: [8; 32],
                        identity_hash: [9; 32],
                    },
                ],
                abi_rev: vec![vec![1], vec![]],
                body_rev: vec![vec![], vec![0]],
            },
            vec![vec![seal], vec![truth_seal]],
        )
    }

    fn module() -> TerminalPsiIdentity {
        TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: crate::SemanticFingerprint::from_bytes([7; 32]),
        }
    }

    #[test]
    fn projected_publication_rows_preserve_ownership_order_and_lazy_reads() {
        let base = fixture([0; 32]);
        let mut expected = base.decode_all_seals().unwrap();
        let truth = |machine, obligation, identity| {
            make_seal(
                machine,
                obligation,
                &Proposition::Truth,
                &[],
                identity,
                ProofRule::Primitive(PrimitiveJudgment::Truth),
            )
        };
        expected[0].push(truth(1, 1, 12));
        expected[0].swap(0, 1);
        expected[0].push(truth(1, 11, 13));
        let ledger = ProofLedger::new(base.index, expected.clone());
        let published = [
            truth(2, 3, 77),
            expected[0][1].clone(),
            expected[0][2].clone(),
        ];
        let mut body = Writer::default();
        crate::obligation_evidence::codec::write_seal_chunks(&mut body, module(), vec![&published])
            .unwrap();
        let mut publication = vec![0; 8];
        publication.extend_from_slice(body.as_bytes());
        let mut header = vec![0; 43];
        header[..10].copy_from_slice(b"PSIART\0\0\x05\0");
        header[27..35].copy_from_slice(&(publication.len() as u64).to_le_bytes());
        let prefix = [header.as_slice(), publication.as_slice()];
        let suffix = ledger.encode(&prefix, module()).unwrap();
        assert_eq!(suffix[HEADER_BYTES], shared::SHARED | NOMINAL_LOOKUP);
        let mapped =
            MappedProofLedger::open_verified_sections(&prefix, &suffix, module(), [1; 32], None)
                .unwrap();
        let MappedProofBacking::ModularColumnar(data) = &mapped.backing else {
            panic!("expected modular ledger")
        };
        let shared = data.shared.as_ref().unwrap();
        assert_eq!(shared.counts.as_ref(), [2, 0]);
        assert_eq!(shared.bits.as_ref(), [6]);
        assert_eq!(data.obligations.len(), 2);
        assert_eq!(mapped.decode_machine_seals(1).unwrap(), expected[1]);
        assert!(!shared.publication.is_indexed());
        assert_eq!(mapped.decode_machine_seals(0).unwrap(), expected[0]);
        assert!(shared.publication.is_indexed());
        let mut file = prefix.concat();
        let offset = file.len();
        file.extend_from_slice(&suffix);
        let reopened = ProofLedger::decode(&file, offset, module()).unwrap();
        assert_eq!(reopened.decode_all_seals().unwrap(), expected);
        assert_eq!(reopened.publication_evidence(1).unwrap(), &published[..1]);
        assert_eq!(reopened.encode(&prefix, module()).unwrap(), suffix);
        let read_projection = |body: &[u8]| {
            SharedRows::read(
                &mut Reader::new_untracked(body),
                &publication[8..],
                module(),
                2,
            )
        };
        assert!(read_projection(&[0x86, 2, 0]).is_none());
        assert!(read_projection(&[6, 1, 0]).is_none());
        assert!(
            read_projection(&[6, 1, 1])
                .unwrap()
                .valid_partition(&data.machine_seal_starts, &data.obligations)
                .is_none()
        );
        let mut wrong = prefix.concat();
        wrong[43] = 1;
        assert!(reopened.encode(&[&wrong], module()).is_none());
    }

    #[test]
    fn sparse_lookup_preserves_machine_slots_and_rejects_noncanonical_rows() {
        let prefix = b"published artifact";
        let mut ledger = fixture([0; 32]);
        ledger.index.machines[0].identity_hash = [0; 32];
        let suffix = ledger.encode(&[prefix], module()).unwrap();
        let file = [prefix.as_slice(), &suffix].concat();
        let flags = prefix.len() + HEADER_BYTES;
        let mask = flags + 1 + 2 * MODULAR_BASE_KEY_BYTES;
        assert_eq!(file[flags], NOMINAL_LOOKUP);
        assert_eq!(file[mask], 2);
        assert_eq!(
            file[mask + 1..mask + 33],
            ledger.index.machines[1].identity_hash
        );
        let decode = |input: &[u8]| ProofLedger::decode(input, prefix.len(), module());
        assert_eq!(decode(&file).unwrap().index, ledger.index);
        let open = |bytes: Vec<u8>| {
            MappedProofLedger::from_owned_verified_artifact(
                bytes.into(),
                prefix.len(),
                module(),
                [1; 32],
            )
        };
        let mapped = open(file.clone()).unwrap();
        assert_eq!(mapped.machines().len(), ledger.index.machines.len());
        for (span, key) in mapped.machines().iter().zip(&ledger.index.machines) {
            assert_eq!(span.identity_hash, key.identity_hash);
            assert_eq!(span.abi_hash, key.abi_hash);
            assert_eq!(span.content_sha256, key.content_sha256);
        }
        for (position, value, length) in [
            (flags, 1, 1),
            (mask, 0, 1),
            (mask, 130, 1),
            (mask + 1, 0, 32),
        ] {
            let mut damaged = file.clone();
            damaged[position..position + length].fill(value);
            let (body, commitment) = damaged.split_at_mut(file.len() - 32);
            commitment.copy_from_slice(blake3::hash(body).as_bytes());
            assert!(decode(&damaged).is_none());
            assert!(open(damaged).is_none());
        }
        ledger.index.machines[1].identity_hash = [0; 32];
        let suffix = ledger.encode(&[prefix], module()).unwrap();
        assert_eq!(suffix[HEADER_BYTES], 0);
        assert_eq!(suffix.len() + 33, file.len() - prefix.len());
    }

    #[test]
    fn modular_columnar_ledger_commits_every_byte_and_rejects_rehashed_tamper() {
        let prefix = b"published artifact";
        let ledger = fixture([0; 32]);
        let suffix = ledger.encode(&[prefix], module()).unwrap();
        let mut file = [prefix.as_slice(), &suffix].concat();
        let decode = |input: &[u8]| ProofLedger::decode(input, prefix.len(), module());
        let received = decode(&file).unwrap();
        assert_eq!(received.index, ledger.index);
        assert_eq!(
            received.decode_all_seals().unwrap(),
            ledger.decode_all_seals().unwrap()
        );
        assert_eq!(received.build_companion, None);
        assert_eq!(received.encode(&[prefix], module()).unwrap(), suffix);
        assert_eq!(&file[prefix.len()..prefix.len() + 8], b"PSIALN\0\0");
        assert_eq!(
            &file[prefix.len() + 8..prefix.len() + 12],
            &4u32.to_le_bytes()
        );
        for position in 0..file.len() {
            assert!(decode(&file[..position]).is_none());
            file[position] ^= 1;
            assert!(decode(&file).is_none());
            file[position] ^= 1;
        }
        let section_start = prefix.len();
        let packed_start = section_start + HEADER_BYTES + 2 + 2 * (MODULAR_BASE_KEY_BYTES + 32);
        for position in [
            section_start,
            section_start + 8,
            section_start + 12,
            section_start + 112,
            section_start + 114,
            section_start + HEADER_BYTES,
            packed_start,
            file.len() - 33,
        ] {
            let mut damaged = file.clone();
            damaged[position] ^= 0x55;
            let (body, commitment) = damaged.split_at_mut(file.len() - 32);
            commitment.copy_from_slice(blake3::hash(body).as_bytes());
            assert!(
                decode(&damaged).is_none(),
                "rehashed tamper at offset {position} must fail closed"
            );
        }
    }

    #[test]
    fn mapped_stdlib_ledger_opens_lazily_and_decodes_oracle_seals_per_machine() {
        let prefix = b"published stdlib artifact";
        let source_digest = [0xab; 32];
        let ledger = fixture(source_digest);
        let suffix = ledger.encode(&[prefix], module()).unwrap();
        let file = [prefix.as_slice(), &suffix].concat();

        let full = ProofLedger::decode(&file, prefix.len(), module()).unwrap();
        assert_eq!(full.index, ledger.index);
        assert_eq!(
            full.decode_all_seals().unwrap(),
            ledger.decode_all_seals().unwrap()
        );

        let open = |compiler, digest| {
            MappedProofLedger::from_owned_verified(
                Arc::from(file.clone()),
                prefix.len(),
                module(),
                compiler,
                digest,
            )
        };
        let mapped = open([1; 32], source_digest).unwrap();
        assert_eq!(mapped.machines().len(), 2);
        assert_eq!(mapped.machines()[0].identity_hash, [6; 32]);
        assert_eq!(mapped.machines()[1].identity_hash, [9; 32]);
        for slot in 0..2 {
            assert_eq!(
                mapped.decode_machine_seals(slot).unwrap(),
                ledger.decode_machine_seals(slot).unwrap()
            );
        }
        // Wrong compiler identity, wrong source digest, or zero source digest fail closed.
        for (compiler, digest) in [
            ([99; 32], source_digest),
            ([1; 32], [0xcc; 32]),
            ([1; 32], [0; 32]),
        ] {
            assert!(open(compiler, digest).is_none());
        }
    }

    #[test]
    fn modular_columnar_wave_encode_matches_decode_and_rejects_corrupt_machine_blobs() {
        let machine_count = 80usize;
        let mut machines = Vec::with_capacity(machine_count);
        let mut evidence = Vec::with_capacity(machine_count);
        for slot in 0..machine_count {
            machines.push(MachineKey {
                abi_hash: [slot as u8; 32],
                content_sha256: [(slot as u8).wrapping_add(1); 32],
                identity_hash: [(slot as u8).wrapping_add(2); 32],
            });
            if slot % 5 == 0 {
                evidence.push(Vec::new());
                continue;
            }
            let machine = (slot + 1) as u64;
            evidence.push(vec![
                make_seal(
                    machine,
                    1,
                    &Proposition::Truth,
                    &[Proposition::Truth],
                    1,
                    ProofRule::Assumption { index: 0 },
                ),
                make_seal(
                    machine,
                    4,
                    &Proposition::Truth,
                    &[Proposition::Truth],
                    2,
                    ProofRule::Primitive(PrimitiveJudgment::Truth),
                ),
            ]);
        }
        let index = ProofIndex {
            compiler_binary_identity: [1; 32],
            declarations_digest: [2; 32],
            source_digest: [0; 32],
            machines,
            abi_rev: vec![Vec::new(); machine_count],
            body_rev: vec![Vec::new(); machine_count],
        };
        let ledger = ProofLedger::new(index.clone(), evidence.clone());
        let prefix = b"wave-stream-prefix";
        let encoded = ledger.encode(&[prefix], module()).unwrap();
        let combined = [prefix.as_slice(), &encoded].concat();
        let decoded = ProofLedger::decode(&combined, prefix.len(), module()).unwrap();
        assert_eq!(decoded.index, ledger.index);
        assert_eq!(decoded.decode_all_seals().unwrap(), evidence);
        assert_eq!(decoded.encode(&[prefix], module()).unwrap(), encoded);

        let build_blobs_with_slot1 = |replacement: (u32, Vec<u8>)| {
            evidence
                .iter()
                .enumerate()
                .map(|(slot, machine_seals)| {
                    if slot == 1 {
                        replacement.clone()
                    } else {
                        encode_machine_seals_blob(slot, machine_seals).unwrap()
                    }
                })
                .collect::<Vec<_>>()
        };

        // Fail-closed: corrupting a compressed machine blob or swapping slot ownership must reject in `encode()`.
        let (seal_count, mut corrupt_blob) = encode_machine_seals_blob(1, &evidence[1]).unwrap();
        *corrupt_blob.last_mut().unwrap() ^= 0xff;
        let slot2_blob = encode_machine_seals_blob(2, &evidence[2]).unwrap();
        for (replacement, label) in [
            (
                (seal_count, corrupt_blob),
                "corrupted compressed machine blob must fail closed on encode",
            ),
            (
                slot2_blob,
                "machine blob placed in mismatched slot must fail closed on encode",
            ),
        ] {
            let bad = ProofLedger::from_compressed_blobs(
                index.clone(),
                build_blobs_with_slot1(replacement),
            )
            .unwrap();
            assert!(bad.encode(&[prefix], module()).is_none(), "{label}");
        }
    }

    #[test]
    fn join_witness_blob_round_trips_and_rejects_tampering() {
        use semantic_vocabulary::{
            BlockId, EvidenceIdentity, IntegerSign, IntegerType, IntegerValue, ObligationId,
            Proposition, ScalarTerm, ScalarType, ValueId,
        };
        use terminal_psi::{ProofEvidenceEnvelope, ProofNode, ProofRule, ProofSystemMarker};

        let i32_type = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
        let first_value = ValueId::new(1).unwrap();
        let second_value = ValueId::new(2).unwrap();
        let first_term = ScalarTerm::value(first_value, i32_type);
        let second_term = ScalarTerm::value(second_value, i32_type);
        let zero_term = ScalarTerm::integer(
            IntegerType::new(IntegerSign::Signed, 32).unwrap(),
            IntegerValue::Signed(0),
        )
        .unwrap();
        let predicate = Proposition::Equal(first_term.clone(), zero_term.clone());
        let assumption = Proposition::Equal(second_term.clone(), zero_term);
        let proof_node = ProofNode {
            conclusion: predicate.clone(),
            rule: ProofRule::Assumption { index: 0 },
        };
        let settled = vec![
            (BlockId::new(2).unwrap(), predicate.clone()),
            (BlockId::new(3).unwrap(), assumption.clone()),
        ];
        let certificates = vec![
            ArrivalCertificateRecord {
                obligation: ObligationId::new(11).unwrap(),
                edge_scalar_arguments: vec![first_value, second_value].into_boxed_slice(),
                has_erased_arguments: false,
                goal: predicate.clone(),
                assumptions: Arc::from([predicate.clone(), assumption.clone()]),
                axioms: Arc::from([assumption.clone()]),
                proof_evidence: ProofEvidenceEnvelope {
                    identity: EvidenceIdentity::new(7).unwrap(),
                    proof_system_marker: ProofSystemMarker::CURRENT,
                    proof: proof_node.clone(),
                },
            },
            ArrivalCertificateRecord {
                obligation: ObligationId::new(12).unwrap(),
                edge_scalar_arguments: Box::default(),
                has_erased_arguments: true,
                goal: predicate.clone(),
                assumptions: Arc::from([predicate, assumption]),
                axioms: Arc::from([]),
                proof_evidence: ProofEvidenceEnvelope {
                    identity: EvidenceIdentity::new(8).unwrap(),
                    proof_system_marker: ProofSystemMarker::CURRENT,
                    proof: proof_node,
                },
            },
        ];

        let encoded = encode_join_witness_blob(&settled, &certificates)
            .expect("valid join witness encodes cleanly");
        let (decoded_settled, decoded_certificates) =
            decode_join_witness_blob(&encoded).expect("encoded join witness decodes cleanly");
        assert_eq!(decoded_settled.as_ref(), settled.as_slice());
        assert_eq!(decoded_certificates.as_ref(), certificates.as_slice());

        // Fail-closed: trailing bytes, truncation, and flipped payload bits must reject.
        let mut with_trailing = encoded.clone();
        with_trailing.push(0);
        assert!(decode_join_witness_blob(&with_trailing).is_none());
        assert!(decode_join_witness_blob(&encoded[..encoded.len() - 1]).is_none());
        let mut flipped = encoded;
        *flipped.last_mut().unwrap() ^= 0xff;
        assert!(decode_join_witness_blob(&flipped).is_none());
    }

    #[test]
    fn mapped_proof_ledger_supports_user_modular_and_stdlib_artifacts_and_fails_closed() {
        let prefix = b"user-package-artifact";
        let modular = fixture([0; 32]);
        let modular_suffix = modular.encode(&[prefix], module()).unwrap();
        let modular_file = [prefix.as_slice(), &modular_suffix].concat();

        let mapped_modular = MappedProofLedger::from_owned_verified_artifact(
            Arc::from(modular_file.clone()),
            prefix.len(),
            module(),
            [1; 32],
        )
        .unwrap();
        assert_eq!(mapped_modular.compiler_binary_identity(), [1; 32]);
        assert_eq!(mapped_modular.source_digest(), [0; 32]);
        assert_eq!(mapped_modular.machines().len(), 2);
        assert_eq!(mapped_modular.machines()[0].identity_hash, [6; 32]);
        assert_eq!(mapped_modular.machines()[0].abi_hash, [3; 32]);
        assert_eq!(mapped_modular.machines()[0].content_sha256, [4; 32]);
        assert_eq!(mapped_modular.machines()[0].seal_count, 1);
        assert_eq!(mapped_modular.machines()[1].identity_hash, [9; 32]);
        assert_eq!(mapped_modular.machines()[1].abi_hash, [7; 32]);
        assert_eq!(mapped_modular.machines()[1].content_sha256, [8; 32]);
        for slot in 0..2 {
            assert_eq!(
                mapped_modular.decode_machine_seals(slot).unwrap(),
                modular.decode_machine_seals(slot).unwrap()
            );
        }

        // Foreign compiler identity fails closed.
        assert!(
            MappedProofLedger::from_owned_verified_artifact(
                Arc::from(modular_file.clone()),
                prefix.len(),
                module(),
                [99; 32],
            )
            .is_none()
        );

        // Mode A artifact with a Build companion is rejected as a Product proof ledger.
        let mut with_companion = fixture([0; 32]);
        with_companion.build_companion = Some(vec![1, 2, 3]);
        let companion_file = [
            prefix.as_slice(),
            &with_companion.encode(&[prefix], module()).unwrap(),
        ]
        .concat();
        assert!(
            MappedProofLedger::from_owned_verified_artifact(
                Arc::from(companion_file),
                prefix.len(),
                module(),
                [1; 32],
            )
            .is_none()
        );

        // Zero-copy conversion from decoded ModularColumnar, Owned, and Mapped ledgers.
        let decoded_modular = ProofLedger::decode(&modular_file, prefix.len(), module()).unwrap();
        let converted_modular = decoded_modular.to_mapped_proof_ledger([1; 32]).unwrap();
        let converted_owned = modular.to_mapped_proof_ledger([1; 32]).unwrap();
        for converted in [&converted_modular, &converted_owned] {
            assert_eq!(converted.machines().len(), 2);
            for slot in 0..2 {
                assert_eq!(
                    converted.decode_machine_seals(slot).unwrap(),
                    modular.decode_machine_seals(slot).unwrap()
                );
            }
        }
        assert!(decoded_modular.to_mapped_proof_ledger([99; 32]).is_none());

        // Mode B stdlib artifact also opens via the generalized artifact API.
        let stdlib = fixture([0xab; 32]);
        let stdlib_file = [
            prefix.as_slice(),
            &stdlib.encode(&[prefix], module()).unwrap(),
        ]
        .concat();
        let mapped_stdlib = MappedProofLedger::from_owned_verified_artifact(
            Arc::from(stdlib_file.clone()),
            prefix.len(),
            module(),
            [1; 32],
        )
        .unwrap();
        assert_eq!(mapped_stdlib.source_digest(), [0xab; 32]);
        for slot in 0..2 {
            assert_eq!(
                mapped_stdlib.decode_machine_seals(slot).unwrap(),
                stdlib.decode_machine_seals(slot).unwrap()
            );
        }
        let decoded_stdlib = ProofLedger::decode(&stdlib_file, prefix.len(), module()).unwrap();
        let converted_stdlib = decoded_stdlib.to_mapped_proof_ledger([1; 32]).unwrap();
        for slot in 0..2 {
            assert_eq!(
                converted_stdlib.decode_machine_seals(slot).unwrap(),
                stdlib.decode_machine_seals(slot).unwrap()
            );
        }
    }

    #[test]
    fn modular_columnar_rehashed_oracle_bitstream_tamper_fails_closed() {
        let prefix = b"oracle-tamper-prefix";
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let goal = Proposition::LessOrEqual(
            ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u64_type)),
            ScalarTerm::integer(u64_type, IntegerValue::Unsigned(10)).unwrap(),
        );
        // Two assumptions force a non-empty choice bitstream so flipping bits
        // corrupts the canonical oracle stream cleanly.
        let seal = make_seal(
            1,
            7,
            &goal,
            &[Proposition::Truth, goal.clone()],
            1,
            ProofRule::Assumption { index: 1 },
        );
        let ledger = ProofLedger::new(
            ProofIndex {
                compiler_binary_identity: [1; 32],
                declarations_digest: [2; 32],
                source_digest: [0; 32],
                machines: vec![MachineKey {
                    abi_hash: [3; 32],
                    content_sha256: [4; 32],
                    identity_hash: [6; 32],
                }],
                abi_rev: vec![Vec::new()],
                body_rev: vec![Vec::new()],
            },
            vec![vec![seal]],
        );
        let suffix = ledger.encode(&[prefix], module()).unwrap();
        let file = [prefix.as_slice(), &suffix].concat();
        let decoded = ProofLedger::decode(&file, prefix.len(), module()).unwrap();
        let MachineSealBlobs::ModularColumnar(data) = &decoded.blobs else {
            panic!("expected ModularColumnar backing");
        };
        // Corrupt the first oracle bitstream byte inside the unpacked body,
        // re-pack canonically, and recompute BLAKE3 to test deep fail-closed checks.
        let mut tampered_unpacked = data.unpacked.to_vec();
        let (bit_start, bit_end) = data.bit_spans[0];
        assert!(bit_end > bit_start);
        tampered_unpacked[bit_start as usize] ^= 0xff;
        let header_end = prefix.len() + HEADER_BYTES + 2 + (MODULAR_BASE_KEY_BYTES + 32);
        let mut writer = Writer::with_bytes(file[prefix.len()..header_end].to_vec());
        crate::packed::write(&mut writer, &tampered_unpacked).unwrap();
        let mut section = writer.finish();
        let mut hasher = blake3::Hasher::new();
        hasher.update(prefix);
        hasher.update(&section);
        section.extend_from_slice(hasher.finalize().as_bytes());
        let tampered_file = [prefix.as_slice(), &section].concat();

        // Eager `ProofLedger::decode` rejects the tampered oracle bitstream up front.
        assert!(ProofLedger::decode(&tampered_file, prefix.len(), module()).is_none());
        // Lazy `MappedProofLedger` rejects the tampered slot on demand.
        if let Some(mapped) = MappedProofLedger::from_owned_verified_artifact(
            Arc::from(tampered_file),
            prefix.len(),
            module(),
            [1; 32],
        ) {
            assert!(mapped.decode_machine_seals(0).is_none());
        }
    }

    #[test]
    fn verified_goals_blob_roundtrip_and_malformed_input_fails_closed() {
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let left_value = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u64_type));
        let limit_ten = ScalarTerm::integer(u64_type, IntegerValue::Unsigned(10)).unwrap();
        let limit_twenty = ScalarTerm::integer(u64_type, IntegerValue::Unsigned(20)).unwrap();
        let goal_first = Proposition::LessThan(left_value.clone(), limit_twenty);
        let assumption_first = Proposition::LessThan(left_value.clone(), limit_ten.clone());
        let axiom_first = Proposition::Equal(left_value, limit_ten);

        assert_eq!(encode_verified_goals_blob(&[]).unwrap(), Vec::<u8>::new());
        assert_eq!(decode_verified_goals_blob(&[]).unwrap(), Vec::new());

        let assumptions_first = [assumption_first.clone()];
        let axioms_first = [axiom_first.clone()];
        let entries = [
            (
                &goal_first,
                assumptions_first.as_slice(),
                axioms_first.as_slice(),
            ),
            (&Proposition::Truth, &[][..], &[][..]),
        ];
        let encoded = encode_verified_goals_blob(&entries).expect("encode verified goals");
        let decoded = decode_verified_goals_blob(&encoded).expect("decode verified goals");
        assert_eq!(
            decoded,
            vec![
                (goal_first, vec![assumption_first], vec![axiom_first]),
                (Proposition::Truth, Vec::new(), Vec::new()),
            ]
        );

        let mut trailing = encoded.clone();
        trailing.push(0);
        assert!(decode_verified_goals_blob(&trailing).is_none());
        assert!(decode_verified_goals_blob(&encoded[..encoded.len() - 1]).is_none());
    }

    #[test]
    fn open_verified_sections_streams_blake3_across_mode_a_and_mode_b_without_concatenation() {
        let prefix_part_a = b"PSIART\x00\x00header-bytes-";
        let prefix_part_b = b"non-64-aligned-semantic-section-payload-12345";
        let seal = make_seal(
            1,
            3,
            &Proposition::Truth,
            &[],
            1,
            ProofRule::Primitive(PrimitiveJudgment::Truth),
        );
        for (source_digest, expected_source) in [([0; 32], None), ([0x77; 32], Some([0x77; 32]))] {
            let ledger = ProofLedger::new(
                ProofIndex {
                    compiler_binary_identity: [0x11; 32],
                    declarations_digest: [0x22; 32],
                    source_digest,
                    machines: vec![MachineKey {
                        abi_hash: [0x33; 32],
                        content_sha256: [0x44; 32],
                        identity_hash: [0x66; 32],
                    }],
                    abi_rev: vec![Vec::new()],
                    body_rev: vec![Vec::new()],
                },
                vec![vec![seal.clone()]],
            );
            let sections: [&[u8]; 2] = [prefix_part_a, prefix_part_b];
            let ledger_section = ledger.encode(&sections, module()).unwrap();
            let opened = MappedProofLedger::open_verified_sections(
                &sections,
                &ledger_section,
                module(),
                [0x11; 32],
                expected_source,
            )
            .expect("verified sections open cleanly without concatenating prefix");
            assert_eq!(opened.source_digest(), source_digest);
            assert_eq!(opened.machines().len(), 1);
            assert_eq!(opened.decode_machine_seals(0), Some(vec![seal.clone()]));

            // Wrong compiler fails closed.
            assert!(
                MappedProofLedger::open_verified_sections(
                    &sections,
                    &ledger_section,
                    module(),
                    [0x12; 32],
                    expected_source,
                )
                .is_none()
            );

            // Tampered prefix section fails closed via streaming BLAKE3 check.
            let mut tampered_b = prefix_part_b.to_vec();
            tampered_b[0] ^= 0x01;
            assert!(
                MappedProofLedger::open_verified_sections(
                    &[prefix_part_a.as_slice(), tampered_b.as_slice()],
                    &ledger_section,
                    module(),
                    [0x11; 32],
                    expected_source,
                )
                .is_none()
            );
        }
    }
}
