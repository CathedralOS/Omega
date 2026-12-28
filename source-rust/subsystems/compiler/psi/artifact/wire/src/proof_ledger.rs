//! Optional source-checking certificates after the canonical PSIART sections
//! (Section 6 `PSIALN\0\0` revision 4: unified compact Oracle-PCC columnar
//! layout for ordinary modular `.psi` artifacts and aligned per-machine
//! `PSIOEVD\0` format-3 Oracle-PCC spans for zero-copy `mmap` shipped stdlib
//! Format 330 artifacts). No decoded value here represents a successful judgment.

use std::sync::Arc;

use semantic_vocabulary::{EvidenceIdentity, MachineId, ObligationId};
use terminal_psi::{ProofSystemMarker, VocabularyMarker};
use wire::{crypto::blake3, cursor::Cursor};

use psi_callable_encoding::oracle_bitstream::{
    read_bounded_count, read_uleb128, read_usize, write_uleb128, write_usize,
};

use crate::obligation_evidence::codec::{
    ParsedSealRow, PropositionBytePool, decode_proposition_pool, read_hybrid_pool_index,
    read_hypothesis_pool_refs, unpack_machine_psioevd_columns,
    validate_and_materialize_pooled_seals, with_seal_decode_scratch, write_hybrid_pool_index,
    write_hypothesis_pool_refs_from_indices,
};
use crate::{
    CodecError, MappedPsiFile, ObligationEvidenceSeal, Reader, TerminalPsiIdentity, Writer,
};

const MAGIC: &[u8; 8] = b"PSIALN\0\0";
const REVISION: u32 = 4;
const STDLIB_ROW_BYTES: usize = 128;
const MODULAR_BASE_KEY_BYTES: usize = 64;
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
    /// digest for explicit shipped stdlib Format 330 artifacts.
    pub source_digest: Digest,
    /// Slot zero is MachineId 1. Both graphs map callee to caller slots.
    pub machines: Vec<MachineKey>,
    pub abi_rev: Vec<Vec<u32>>,
    pub body_rev: Vec<Vec<u32>>,
}

#[derive(Debug)]
struct LazyPublicationEvidence {
    raw_psioevd: Box<[u8]>,
    module: TerminalPsiIdentity,
    decoded: std::sync::OnceLock<Option<Vec<Vec<ObligationEvidenceSeal>>>>,
}

impl LazyPublicationEvidence {
    fn new(raw_psioevd: Box<[u8]>, module: TerminalPsiIdentity) -> Self {
        Self {
            raw_psioevd,
            module,
            decoded: std::sync::OnceLock::new(),
        }
    }

    fn machine_seals(
        &self,
        machine_slot: usize,
        machine_count: usize,
    ) -> Option<&[ObligationEvidenceSeal]> {
        let buckets = self
            .decoded
            .get_or_init(|| {
                let mut grouped: Vec<Vec<ObligationEvidenceSeal>> =
                    (0..machine_count).map(|_| Vec::new()).collect();
                let identity = crate::obligation_evidence::read_seals(&self.raw_psioevd, |seal| {
                    let slot = usize::try_from(
                        seal.machine
                            .get()
                            .checked_sub(1)
                            .ok_or(CodecError::NonCanonicalEncoding)?,
                    )
                    .map_err(|_| CodecError::NonCanonicalEncoding)?;
                    let bucket = grouped
                        .get_mut(slot)
                        .ok_or(CodecError::NonCanonicalEncoding)?;
                    bucket.push(seal);
                    Ok(())
                })
                .ok()?;
                if identity != self.module {
                    return None;
                }
                for (slot, seals) in grouped.iter_mut().enumerate() {
                    seals.sort_unstable_by_key(|seal| seal.obligation);
                    if !owned(slot, seals) {
                        return None;
                    }
                }
                Some(grouped)
            })
            .as_ref()?;
        buckets.get(machine_slot).map(Vec::as_slice)
    }
}

const PSIOEVD_MAGIC: &[u8; 8] = b"PSIOEVD\0";
const PSIOEVD_FORMAT_MARKER: u16 = 3;
const PSIOEVD_HEADER_BYTES: usize = 48;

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

#[derive(Debug)]
enum MachineSealBlobs {
    /// Owned per-machine compressed `PSIOEVD\0` blobs packed contiguously in
    /// `data`; `spans[slot] = (seal_count, start, len)`. `valid == false` only
    /// when a caller constructed a ledger from malformed seals (causing
    /// `encode()` to fail closed with `None`).
    Owned {
        valid: bool,
        module: TerminalPsiIdentity,
        spans: Box<[(u32, usize, usize)]>,
        data: Vec<u8>,
    },
    /// Zero-copy verified slice over a BLAKE3-verified Section 6 `.psi` buffer;
    /// individual machine blobs decode lazily on demand.
    Mapped {
        storage: MappedLedgerStorage,
        module: TerminalPsiIdentity,
        spans: Box<[(u32, usize, usize)]>,
    },
}

impl MachineSealBlobs {
    fn machine_count(&self) -> usize {
        match self {
            Self::Owned { spans, .. } | Self::Mapped { spans, .. } => spans.len(),
        }
    }

    fn is_valid(&self) -> bool {
        match self {
            Self::Owned { valid, .. } => *valid,
            Self::Mapped { .. } => true,
        }
    }

    fn span(&self, slot: usize) -> Option<(u32, &[u8], TerminalPsiIdentity)> {
        match self {
            Self::Owned {
                valid,
                module,
                spans,
                data,
            } => {
                if !*valid {
                    return None;
                }
                let &(seal_count, start, len) = spans.get(slot)?;
                let slice = data.get(start..start.checked_add(len)?)?;
                Some((seal_count, slice, *module))
            }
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
        }
    }

    fn total_blob_bytes(&self) -> usize {
        match self {
            Self::Owned { data, .. } => data.len(),
            Self::Mapped { spans, .. } => spans.iter().map(|&(_, _, len)| len).sum(),
        }
    }

    fn clear(&mut self) {
        let count = self.machine_count();
        *self = Self::Owned {
            valid: true,
            module: placeholder_identity(),
            spans: vec![(0, 0, 0); count].into_boxed_slice(),
            data: Vec::new(),
        };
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

#[derive(Debug)]
pub struct ProofLedger {
    pub index: ProofIndex,
    blobs: MachineSealBlobs,
    /// Optional canonical `record_storage` companion for shipped stdlib Build `.psi`.
    pub build_companion: Option<Vec<u8>>,
    publication_evidence: Option<LazyPublicationEvidence>,
}

impl ProofLedger {
    pub fn new(index: ProofIndex, evidence: Vec<Vec<ObligationEvidenceSeal>>) -> Self {
        let count = index.machines.len();
        let placeholder = placeholder_identity();
        if evidence.len() != count {
            return Self {
                index,
                blobs: MachineSealBlobs::Owned {
                    valid: false,
                    module: placeholder,
                    spans: vec![(0, 0, 0); evidence.len()].into_boxed_slice(),
                    data: Vec::new(),
                },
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
            blobs: MachineSealBlobs::Owned {
                valid: true,
                module: placeholder_identity(),
                spans: spans.into_boxed_slice(),
                data,
            },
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
                blobs: MachineSealBlobs::Owned {
                    valid: false,
                    module: placeholder,
                    spans: vec![(0, 0, 0); encoded.len()].into_boxed_slice(),
                    data: Vec::new(),
                },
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
            blobs: MachineSealBlobs::Owned {
                valid: true,
                module: placeholder,
                spans: spans.into_boxed_slice(),
                data,
            },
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
        self.blobs.span(slot).map(|(count, _, _)| count)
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
        self.publication_evidence = Some(LazyPublicationEvidence::new(raw_psioevd, module));
        self
    }

    /// Lazily decodes and verifies the attached Section 4 `PSIOEVD\0` seals on
    /// first demand and returns the sorted seals for `machine_slot`.
    pub fn publication_evidence(&self, machine_slot: usize) -> Option<&[ObligationEvidenceSeal]> {
        self.publication_evidence
            .as_ref()?
            .machine_seals(machine_slot, self.index.machines.len())
    }
}

/// Verified per-machine byte span inside a memory-mapped Format 330 stdlib
/// Product `.psi` artifact's Section 6 proof ledger.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MappedMachineSealSpan {
    pub identity_hash: Digest,
    pub seal_count: u32,
    pub file_offset: usize,
    pub byte_len: usize,
}

#[derive(Debug)]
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

/// Zero-copy verified handle to a shipped Format 330 stdlib Product proof ledger.
///
/// Validates whole-file BLAKE3, compiler binary identity, live source digest,
/// module identity, envelope bounds, and every 128-byte aligned machine row up
/// front while deferring per-machine `PSIOEVD\0` format-3 Oracle-PCC seal
/// decoding until Stage 06 actually matches a machine by `identity_hash`.
#[derive(Debug)]
pub struct MappedStdlibLedger {
    storage: MappedLedgerStorage,
    compiler_binary_identity: Digest,
    source_digest: Digest,
    module_identity: TerminalPsiIdentity,
    machines: Vec<MappedMachineSealSpan>,
}

impl MappedStdlibLedger {
    /// Opens a verified zero-copy `mmap` handle over `mapped` after checking
    /// whole-file BLAKE3, compiler identity, live source digest, and absence of
    /// a Build companion without eagerly decoding per-machine proof seals.
    pub fn open_verified(
        mapped: Arc<MappedPsiFile>,
        prefix: usize,
        module: TerminalPsiIdentity,
        expected_compiler: Digest,
        expected_source_digest: Digest,
    ) -> Option<Self> {
        Self::parse_verified(
            MappedLedgerStorage::Mmap(mapped),
            prefix,
            module,
            expected_compiler,
            expected_source_digest,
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
        Self::parse_verified(
            MappedLedgerStorage::Owned(bytes),
            prefix,
            module,
            expected_compiler,
            expected_source_digest,
        )
    }

    fn parse_verified(
        storage: MappedLedgerStorage,
        prefix: usize,
        module: TerminalPsiIdentity,
        expected_compiler: Digest,
        expected_source_digest: Digest,
    ) -> Option<Self> {
        if expected_source_digest == [0; 32] {
            return None;
        }
        let machines = {
            let bytes = storage.as_bytes();
            let (payload, commitment) = bytes.split_at_checked(bytes.len().checked_sub(32)?)?;
            if blake3::hash(payload).as_bytes() != commitment {
                return None;
            }
            let mut cursor = Cursor::new(payload.get(prefix..)?);
            if cursor.take(8).ok()? != MAGIC || cursor.u32().ok()? != REVISION {
                return None;
            }
            let count = cursor.u32().ok()? as usize;
            let compiler_binary_identity: Digest = cursor.array().ok()?;
            let _declarations_digest: Digest = cursor.array().ok()?;
            let source_digest: Digest = cursor.array().ok()?;
            let raw_vocabulary = u16::from_le_bytes(cursor.array().ok()?);
            let vocabulary_marker = VocabularyMarker::new(raw_vocabulary)?;
            let program_fingerprint = crate::SemanticFingerprint::from_bytes(cursor.array().ok()?);
            if compiler_binary_identity != expected_compiler
                || source_digest != expected_source_digest
                || vocabulary_marker != module.vocabulary_marker
                || program_fingerprint != module.program_fingerprint
            {
                return None;
            }
            let padding = (payload.len() - cursor.remaining()).wrapping_neg() % 64;
            if cursor.take(padding).ok()?.iter().any(|&byte| byte != 0)
                || count > cursor.remaining() / STDLIB_ROW_BYTES
            {
                return None;
            }
            let mut raw_rows: Vec<(Digest, u32, usize, usize)> = Vec::with_capacity(count);
            let mut expected_seal_index = 0u32;
            let mut expected_blob_offset = 0u64;
            for slot in 0..count {
                if cursor.u64().ok()? != slot as u64 + 1
                    || cursor.u32().ok()? != expected_seal_index
                {
                    return None;
                }
                let seal_count = cursor.u32().ok()?;
                expected_seal_index = expected_seal_index.checked_add(seal_count)?;
                let _abi_hash: Digest = cursor.array().ok()?;
                let _content_sha256: Digest = cursor.array().ok()?;
                let identity_hash: Digest = cursor.array().ok()?;
                let seal_blob_offset = cursor.u64().ok()?;
                let seal_blob_len = cursor.u32().ok()?;
                let reserved = cursor.u32().ok()?;
                if reserved != 0
                    || seal_blob_offset != expected_blob_offset
                    || (seal_count == 0) != (seal_blob_len == 0)
                {
                    return None;
                }
                expected_blob_offset =
                    expected_blob_offset.checked_add(u64::from(seal_blob_len))?;
                raw_rows.push((
                    identity_hash,
                    seal_count,
                    usize::try_from(seal_blob_offset).ok()?,
                    usize::try_from(seal_blob_len).ok()?,
                ));
            }
            skip_csr_graph(&mut cursor, count)?;
            skip_csr_graph(&mut cursor, count)?;
            let companion_len = cursor.u32().ok()? as usize;
            if companion_len != 0 {
                return None;
            }
            let seals_start = payload.len().checked_sub(cursor.remaining())?;
            let seals_len = cursor.remaining();
            if u64::try_from(seals_len).ok()? != expected_blob_offset {
                return None;
            }
            raw_rows
                .into_iter()
                .map(|(identity_hash, seal_count, rel_offset, byte_len)| {
                    let file_offset = seals_start.checked_add(rel_offset)?;
                    let end = file_offset.checked_add(byte_len)?;
                    if end > payload.len() {
                        return None;
                    }
                    Some(MappedMachineSealSpan {
                        identity_hash,
                        seal_count,
                        file_offset,
                        byte_len,
                    })
                })
                .collect::<Option<Vec<_>>>()?
        };
        Some(Self {
            storage,
            compiler_binary_identity: expected_compiler,
            source_digest: expected_source_digest,
            module_identity: module,
            machines,
        })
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
    /// slot directly from the read-only OS `mmap` slice (`PSIOEVD\0` format 3).
    pub fn decode_machine_seals(&self, slot: usize) -> Option<Vec<ObligationEvidenceSeal>> {
        let span = *self.machines.get(slot)?;
        if span.seal_count == 0 || span.byte_len == 0 {
            return Some(Vec::new());
        }
        let slice = self
            .storage
            .as_bytes()
            .get(span.file_offset..span.file_offset.checked_add(span.byte_len)?)?;
        let mut seals = Vec::with_capacity(span.seal_count as usize);
        let identity = crate::obligation_evidence::read_seals(slice, |seal| {
            seals.push(seal);
            Ok(())
        })
        .ok()?;
        if identity != self.module_identity
            || seals.len() != span.seal_count as usize
            || !owned(slot, &seals)
        {
            return None;
        }
        Some(seals)
    }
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
        self.encode_modular_columnar(&mut digest, module)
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
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&REVISION.to_le_bytes());
        bytes.extend_from_slice(&u32::try_from(count).ok()?.to_le_bytes());
        bytes.extend_from_slice(&self.index.compiler_binary_identity);
        bytes.extend_from_slice(&self.index.declarations_digest);
        bytes.extend_from_slice(&self.index.source_digest);
        bytes.extend_from_slice(&module.vocabulary_marker.get().to_le_bytes());
        bytes.extend_from_slice(module.program_fingerprint.as_bytes());
        bytes.resize(bytes.len() + (prefix + bytes.len()).wrapping_neg() % 64, 0);

        let mut first_seal = 0u32;
        let mut seal_blob_offset = 0u64;
        for (slot, key) in self.index.machines.iter().enumerate() {
            let (seal_count, blob, _) = self.blobs.span(slot)?;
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
            let (seal_count, blob, _) = self.blobs.span(slot)?;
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
    ) -> Option<Vec<u8>> {
        let count = self.index.machines.len();
        let has_identity_hashes = self
            .index
            .machines
            .iter()
            .any(|key| key.identity_hash != [0; 32]);
        let key_stride = if has_identity_hashes {
            MODULAR_BASE_KEY_BYTES + 32
        } else {
            MODULAR_BASE_KEY_BYTES
        };

        let mut header = Vec::with_capacity(HEADER_BYTES + 1 + count.saturating_mul(key_stride));
        header.extend_from_slice(MAGIC);
        header.extend_from_slice(&REVISION.to_le_bytes());
        header.extend_from_slice(&u32::try_from(count).ok()?.to_le_bytes());
        header.extend_from_slice(&self.index.compiler_binary_identity);
        header.extend_from_slice(&self.index.declarations_digest);
        header.extend_from_slice(&self.index.source_digest);
        header.extend_from_slice(&module.vocabulary_marker.get().to_le_bytes());
        header.extend_from_slice(module.program_fingerprint.as_bytes());
        header.push(u8::from(has_identity_hashes));
        for key in &self.index.machines {
            header.extend_from_slice(&key.abi_hash);
            header.extend_from_slice(&key.content_sha256);
            if has_identity_hashes {
                header.extend_from_slice(&key.identity_hash);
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
        let mut total_seals = 0usize;
        for machine_slot in 0..count {
            let (seal_count, blob_slice, _) = self.blobs.span(machine_slot)?;
            if (seal_count == 0) != blob_slice.is_empty() {
                return None;
            }
            total_seals = total_seals.checked_add(seal_count as usize)?;
            write_usize(&mut counts_and_graphs, seal_count as usize).ok()?;
        }
        write_delta_graph(&mut counts_and_graphs, &self.index.abi_rev, count)?;
        write_delta_graph(&mut counts_and_graphs, &self.index.body_rev, count)?;

        let mut pool =
            PropositionBytePool::with_capacity(total_seals, total_seals.saturating_mul(16));
        let mut next_expected_new_id = 0usize;
        let mut prev_assumptions = Vec::new();
        let mut prev_axioms = Vec::new();
        let mut local_to_global = Vec::new();
        let mut scratch_indices = Vec::new();

        let mut obligation_deltas_col = Vec::with_capacity(total_seals);
        let mut identities_col = Vec::with_capacity(total_seals);
        let mut markers_col = Vec::with_capacity(total_seals);
        let mut bit_lens_col = Vec::with_capacity(total_seals.saturating_mul(2));
        let mut literal_lens_col = Vec::with_capacity(total_seals.saturating_mul(2));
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
            let unpacked_machines =
                if parallel_workers > 1 && wave_tasks.len() >= LEDGER_UNPACK_CHUNK {
                    let chunks: Vec<&[(usize, u32, &[u8], TerminalPsiIdentity)]> =
                        wave_tasks.chunks(LEDGER_UNPACK_CHUNK).collect();
                    let chunk_results =
                        terminal_semantics::ordered_work::map_batches(chunks, |chunk| {
                            let mut unpacked_chunk = Vec::with_capacity(chunk.len());
                            for &(machine_slot, seal_count, blob_slice, expected_module) in chunk {
                                unpacked_chunk.push(
                                    unpack_machine_psioevd_columns(
                                        machine_slot,
                                        seal_count,
                                        blob_slice,
                                        expected_module,
                                    )
                                    .ok()?,
                                );
                            }
                            Some(unpacked_chunk)
                        });
                    let mut flattened = Vec::with_capacity(wave_tasks.len());
                    for chunk_result in chunk_results {
                        flattened.extend(chunk_result?);
                    }
                    flattened
                } else {
                    let mut serial_unpacked = Vec::with_capacity(wave_tasks.len());
                    for (machine_slot, seal_count, blob_slice, expected_module) in wave_tasks {
                        serial_unpacked.push(
                            unpack_machine_psioevd_columns(
                                machine_slot,
                                seal_count,
                                blob_slice,
                                expected_module,
                            )
                            .ok()?,
                        );
                    }
                    serial_unpacked
                };

            for machine in unpacked_machines {
                let unpacked_bytes = machine.unpacked.as_ref();
                // Each machine's canonical local proposition pool is already in
                // exact first-seen order (`next_expected_new_id == pool_len`),
                // so interning the local pool once preserves the exact global
                // first-seen order while avoiding per-reference rehashing.
                local_to_global.clear();
                local_to_global.reserve(machine.pool_spans.len());
                for &(span_start, span_end) in machine.pool_spans.iter() {
                    let raw_prop = &unpacked_bytes[span_start as usize..span_end as usize];
                    local_to_global.push(pool.intern(raw_prop).ok()?);
                }

                obligation_deltas_col.extend_from_slice(&machine.obligation_deltas);
                identities_col.extend_from_slice(&machine.identities_minus_one);
                markers_col.extend_from_slice(
                    &unpacked_bytes
                        [machine.markers_span.0 as usize..machine.markers_span.1 as usize],
                );
                bit_lens_col.extend_from_slice(
                    &unpacked_bytes
                        [machine.bit_lens_span.0 as usize..machine.bit_lens_span.1 as usize],
                );
                literal_lens_col.extend_from_slice(
                    &unpacked_bytes[machine.literal_lens_span.0 as usize
                        ..machine.literal_lens_span.1 as usize],
                );
                bits_column.extend_from_slice(
                    &unpacked_bytes[machine.bits_span.0 as usize..machine.bits_span.1 as usize],
                );
                literals_column.extend_from_slice(
                    &unpacked_bytes
                        [machine.literals_span.0 as usize..machine.literals_span.1 as usize],
                );

                for (seal_index, &local_goal) in machine.goal_indices.iter().enumerate() {
                    let global_goal = local_to_global[local_goal as usize];
                    write_hybrid_pool_index(
                        &mut pool_refs_col,
                        global_goal,
                        &mut next_expected_new_id,
                    )
                    .ok()?;

                    let assumption_start = machine.assumption_offsets[seal_index] as usize;
                    let assumption_end = machine.assumption_offsets[seal_index + 1] as usize;
                    scratch_indices.clear();
                    scratch_indices.reserve(assumption_end - assumption_start);
                    for &local_idx in &machine.assumption_indices[assumption_start..assumption_end]
                    {
                        scratch_indices.push(local_to_global[local_idx as usize]);
                    }
                    write_hypothesis_pool_refs_from_indices(
                        &mut pool_refs_col,
                        &scratch_indices,
                        &mut next_expected_new_id,
                        &mut prev_assumptions,
                    )
                    .ok()?;

                    let axiom_start = machine.axiom_offsets[seal_index] as usize;
                    let axiom_end = machine.axiom_offsets[seal_index + 1] as usize;
                    scratch_indices.clear();
                    scratch_indices.reserve(axiom_end - axiom_start);
                    for &local_idx in &machine.axiom_indices[axiom_start..axiom_end] {
                        scratch_indices.push(local_to_global[local_idx as usize]);
                    }
                    write_hypothesis_pool_refs_from_indices(
                        &mut pool_refs_col,
                        &scratch_indices,
                        &mut next_expected_new_id,
                        &mut prev_axioms,
                    )
                    .ok()?;
                }
            }
        }

        let pool_raw_bytes = pool.raw_bytes();
        let mut body = Writer::with_capacity(
            counts_and_graphs
                .as_bytes()
                .len()
                .saturating_add(pool_raw_bytes.len())
                .saturating_add(obligation_deltas_col.len())
                .saturating_add(identities_col.len())
                .saturating_add(markers_col.len())
                .saturating_add(bit_lens_col.len())
                .saturating_add(literal_lens_col.len())
                .saturating_add(pool_refs_col.as_bytes().len())
                .saturating_add(bits_column.len())
                .saturating_add(literals_column.len())
                .saturating_add(16),
        );
        body.bytes(counts_and_graphs.as_bytes());
        write_usize(&mut body, pool.len()).ok()?;
        body.bytes(pool_raw_bytes);
        body.bytes(&obligation_deltas_col);
        body.bytes(&identities_col);
        body.bytes(&markers_col);
        body.bytes(&bit_lens_col);
        body.bytes(&literal_lens_col);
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

    /// Zero-copy lazy decode over a memory-mapped Format 330 `.psi` file.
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
        let (source_digest, count, compiler_binary_identity, declarations_digest) = {
            let bytes = storage.as_bytes();
            let (payload, commitment) = bytes.split_at_checked(bytes.len().checked_sub(32)?)?;
            if blake3::hash(payload).as_bytes() != commitment {
                return None;
            }
            let section = payload.get(prefix..)?;
            let mut cursor = Cursor::new(section);
            if cursor.take(8).ok()? != MAGIC || cursor.u32().ok()? != REVISION {
                return None;
            }
            let count = cursor.u32().ok()? as usize;
            let compiler_binary_identity = cursor.array().ok()?;
            let declarations_digest = cursor.array().ok()?;
            let source_digest: Digest = cursor.array().ok()?;
            let raw_vocabulary = u16::from_le_bytes(cursor.array().ok()?);
            let vocabulary_marker = VocabularyMarker::new(raw_vocabulary)?;
            let program_fingerprint = crate::SemanticFingerprint::from_bytes(cursor.array().ok()?);
            if vocabulary_marker != module.vocabulary_marker
                || program_fingerprint != module.program_fingerprint
            {
                return None;
            }
            (
                source_digest,
                count,
                compiler_binary_identity,
                declarations_digest,
            )
        };
        if source_digest != [0; 32] {
            return Self::decode_stdlib_mapped(
                storage,
                prefix,
                count,
                compiler_binary_identity,
                declarations_digest,
                source_digest,
                module,
            );
        }
        let bytes = storage.as_bytes();
        let (payload, _) = bytes.split_at_checked(bytes.len().checked_sub(32)?)?;
        let section = payload.get(prefix..)?;
        let mut cursor = Cursor::new(section.get(HEADER_BYTES..)?);
        Self::decode_modular_columnar(
            section.len(),
            &mut cursor,
            count,
            compiler_binary_identity,
            declarations_digest,
            source_digest,
        )
    }

    fn decode_stdlib_mapped(
        storage: MappedLedgerStorage,
        prefix: usize,
        count: usize,
        compiler_binary_identity: Digest,
        declarations_digest: Digest,
        source_digest: Digest,
        module: TerminalPsiIdentity,
    ) -> Option<Self> {
        let (index, build_companion, spans) = {
            let bytes = storage.as_bytes();
            let (payload, _) = bytes.split_at_checked(bytes.len().checked_sub(32)?)?;
            let section = payload.get(prefix..)?;
            let mut cursor = Cursor::new(section.get(HEADER_BYTES..)?);
            let padding = (payload.len() - cursor.remaining()).wrapping_neg() % 64;
            if cursor.take(padding).ok()?.iter().any(|&byte| byte != 0)
                || count > cursor.remaining() / STDLIB_ROW_BYTES
            {
                return None;
            }
            let mut machines = Vec::with_capacity(count);
            let mut row_spans: Vec<(u32, usize, usize)> = Vec::with_capacity(count);
            let mut expected_seal_index = 0u32;
            let mut expected_blob_offset = 0u64;
            for slot in 0..count {
                if cursor.u64().ok()? != slot as u64 + 1
                    || cursor.u32().ok()? != expected_seal_index
                {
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
                expected_blob_offset =
                    expected_blob_offset.checked_add(u64::from(seal_blob_len))?;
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
            let abi_rev = read_csr_graph(&mut cursor, count)?;
            let body_rev = read_csr_graph(&mut cursor, count)?;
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
            let mut spans = Vec::with_capacity(count);
            for (seal_count, rel_offset, byte_len) in row_spans {
                let file_offset = seals_start.checked_add(rel_offset)?;
                let end = file_offset.checked_add(byte_len)?;
                if end > payload.len() {
                    return None;
                }
                if seal_count != 0 {
                    let blob = payload.get(file_offset..end)?;
                    if !valid_psioevd_header(blob, seal_count, Some(module)) {
                        return None;
                    }
                }
                spans.push((seal_count, file_offset, byte_len));
            }
            (
                ProofIndex {
                    compiler_binary_identity,
                    declarations_digest,
                    source_digest,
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
        count: usize,
        compiler_binary_identity: Digest,
        declarations_digest: Digest,
        source_digest: Digest,
    ) -> Option<Self> {
        let has_identity_hashes = match cursor.take(1).ok()?[0] {
            0 => false,
            1 => true,
            _ => return None,
        };
        let key_stride = if has_identity_hashes {
            MODULAR_BASE_KEY_BYTES + 32
        } else {
            MODULAR_BASE_KEY_BYTES
        };
        if count > cursor.remaining() / key_stride {
            return None;
        }
        let mut machines = Vec::with_capacity(count);
        let mut saw_nonzero_identity = false;
        for _ in 0..count {
            let abi_hash = cursor.array().ok()?;
            let content_sha256 = cursor.array().ok()?;
            let identity_hash = if has_identity_hashes {
                let hash: Digest = cursor.array().ok()?;
                if hash != [0; 32] {
                    saw_nonzero_identity = true;
                }
                hash
            } else {
                [0; 32]
            };
            machines.push(MachineKey {
                abi_hash,
                content_sha256,
                identity_hash,
            });
        }
        if has_identity_hashes && !saw_nonzero_identity {
            return None;
        }
        let packed_slice = cursor.take(cursor.remaining()).ok()?;
        let mut packed_reader = Reader::new_untracked(packed_slice);
        let mut account = crate::LoadAccount::open(Default::default(), section_len).ok()?;
        let unpacked = crate::packed::read(&mut packed_reader, &mut account).ok()?;
        if packed_reader.remaining() != 0 {
            return None;
        }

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
        let mut machine_lengths = Vec::with_capacity(count);
        let mut total_seals = 0usize;
        for _ in 0..count {
            let seal_count = read_usize(&mut body_reader).ok()?;
            total_seals = total_seals.checked_add(seal_count)?;
            machine_lengths.push(seal_count);
        }
        let abi_rev = read_delta_graph(&mut body_reader, count)?;
        let body_rev = read_delta_graph(&mut body_reader, count)?;
        let pool =
            with_seal_decode_scratch(|scratch| decode_proposition_pool(&mut body_reader, scratch))
                .ok()?;
        let pool_len = pool.propositions.len();
        if total_seals > body_reader.remaining() / 8 {
            return None;
        }

        let mut seal_machines = Vec::with_capacity(total_seals);
        let mut seal_obligations = Vec::with_capacity(total_seals);
        for (slot, &seal_count) in machine_lengths.iter().enumerate() {
            let machine = MachineId::new(u64::try_from(slot).ok()?.checked_add(1)?)?;
            let mut previous_obligation: Option<u64> = None;
            for _ in 0..seal_count {
                let delta = read_uleb128(&mut body_reader).ok()?;
                let obligation_raw = match previous_obligation {
                    None => delta.checked_add(1)?,
                    Some(prev) => prev.checked_add(1)?.checked_add(delta)?,
                };
                previous_obligation = Some(obligation_raw);
                seal_machines.push(machine);
                seal_obligations.push(ObligationId::new(obligation_raw)?);
            }
        }
        let mut identities = Vec::with_capacity(total_seals);
        for _ in 0..total_seals {
            let raw = read_uleb128(&mut body_reader).ok()?.checked_add(1)?;
            identities.push(EvidenceIdentity::new(raw)?);
        }
        let mut markers = Vec::with_capacity(total_seals);
        for _ in 0..total_seals {
            let raw = u16::try_from(read_uleb128(&mut body_reader).ok()?.checked_add(1)?).ok()?;
            markers.push(ProofSystemMarker::new(raw)?);
        }
        let mut bit_ranges = Vec::with_capacity(total_seals);
        let mut total_bit_bytes = 0usize;
        for _ in 0..total_seals {
            let bit_len = read_usize(&mut body_reader).ok()?;
            let bit_end = total_bit_bytes.checked_add(bit_len)?;
            bit_ranges.push(total_bit_bytes..bit_end);
            total_bit_bytes = bit_end;
        }
        let mut literal_ranges = Vec::with_capacity(total_seals);
        let mut total_literal_bytes = 0usize;
        for _ in 0..total_seals {
            let literal_len = read_usize(&mut body_reader).ok()?;
            let literal_end = total_literal_bytes.checked_add(literal_len)?;
            literal_ranges.push(total_literal_bytes..literal_end);
            total_literal_bytes = literal_end;
        }

        let mut rows = Vec::with_capacity(total_seals);
        let mut next_expected_new_id = 0usize;
        let mut prev_assumptions = Vec::new();
        let mut prev_axioms = Vec::new();
        for index in 0..total_seals {
            let goal_idx =
                read_hybrid_pool_index(&mut body_reader, pool_len, &mut next_expected_new_id)
                    .ok()?;
            let assumption_indices = read_hypothesis_pool_refs(
                &mut body_reader,
                pool_len,
                &mut next_expected_new_id,
                &mut prev_assumptions,
            )
            .ok()?;
            let axiom_indices = read_hypothesis_pool_refs(
                &mut body_reader,
                pool_len,
                &mut next_expected_new_id,
                &mut prev_axioms,
            )
            .ok()?;
            rows.push(ParsedSealRow {
                machine: seal_machines[index],
                obligation: seal_obligations[index],
                goal_idx,
                assumption_indices,
                axiom_indices,
                identity: identities[index],
                proof_system_marker: markers[index],
                bit_range: bit_ranges[index].clone(),
                literal_range: literal_ranges[index].clone(),
            });
        }
        if next_expected_new_id != pool_len {
            return None;
        }
        let bits_column = body_reader.take(total_bit_bytes).ok()?;
        let literals_column = body_reader.take(total_literal_bytes).ok()?;
        if body_reader.remaining() != 0 {
            return None;
        }

        let flat_seals = validate_and_materialize_pooled_seals(
            &unpacked,
            &pool,
            &rows,
            bits_column,
            literals_column,
            None,
        )
        .ok()?;
        let mut seal_iter = flat_seals.into_iter();
        let mut evidence = Vec::with_capacity(count);
        for (slot, seal_count) in machine_lengths.into_iter().enumerate() {
            let mut bucket = Vec::with_capacity(seal_count);
            for _ in 0..seal_count {
                bucket.push(seal_iter.next()?);
            }
            if !owned(slot, &bucket) {
                return None;
            }
            evidence.push(bucket);
        }
        if seal_iter.next().is_some() {
            return None;
        }
        let mut ledger = Self::new(
            ProofIndex {
                compiler_binary_identity,
                declarations_digest,
                source_digest,
                machines,
                abi_rev,
                body_rev,
            },
            evidence,
        );
        ledger.build_companion = build_companion;
        Some(ledger)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm, ScalarType, ValueId,
    };
    use terminal_psi::{PrimitiveJudgment, ProofEvidenceEnvelope, ProofNode, ProofRule};

    fn fixture(source_digest: Digest) -> ProofLedger {
        let goal = Proposition::LessOrEqual(
            ScalarTerm::value(
                ValueId::new(1).unwrap(),
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
            ),
            ScalarTerm::integer(
                IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                IntegerValue::Unsigned(10),
            )
            .unwrap(),
        );
        let seal = ObligationEvidenceSeal::seal(
            MachineId::new(1).unwrap(),
            ObligationId::new(7).unwrap(),
            &goal,
            std::slice::from_ref(&goal),
            &[],
            &ProofEvidenceEnvelope {
                identity: EvidenceIdentity::new(1).unwrap(),
                proof_system_marker: ProofSystemMarker::CURRENT,
                proof: ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                },
            },
        )
        .unwrap();
        let truth_seal = ObligationEvidenceSeal::seal(
            MachineId::new(2).unwrap(),
            ObligationId::new(3).unwrap(),
            &Proposition::Truth,
            &[],
            &[],
            &ProofEvidenceEnvelope {
                identity: EvidenceIdentity::new(2).unwrap(),
                proof_system_marker: ProofSystemMarker::CURRENT,
                proof: ProofNode {
                    conclusion: Proposition::Truth,
                    rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
                },
            },
        )
        .unwrap();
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
        let packed_start = section_start + HEADER_BYTES + 1 + 2 * (MODULAR_BASE_KEY_BYTES + 32);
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

        let mapped = MappedStdlibLedger::from_owned_verified(
            Arc::from(file.clone()),
            prefix.len(),
            module(),
            [1; 32],
            source_digest,
        )
        .unwrap();
        assert_eq!(mapped.machines().len(), 2);
        assert_eq!(mapped.machines()[0].identity_hash, [6; 32]);
        assert_eq!(mapped.machines()[1].identity_hash, [9; 32]);
        assert_eq!(
            mapped.decode_machine_seals(0).unwrap(),
            ledger.decode_machine_seals(0).unwrap()
        );
        assert_eq!(
            mapped.decode_machine_seals(1).unwrap(),
            ledger.decode_machine_seals(1).unwrap()
        );

        // Wrong compiler identity, wrong source digest, or zero source digest fail closed.
        assert!(
            MappedStdlibLedger::from_owned_verified(
                Arc::from(file.clone()),
                prefix.len(),
                module(),
                [99; 32],
                source_digest,
            )
            .is_none()
        );
        assert!(
            MappedStdlibLedger::from_owned_verified(
                Arc::from(file.clone()),
                prefix.len(),
                module(),
                [1; 32],
                [0xcc; 32],
            )
            .is_none()
        );
        assert!(
            MappedStdlibLedger::from_owned_verified(
                Arc::from(file),
                prefix.len(),
                module(),
                [1; 32],
                [0; 32],
            )
            .is_none()
        );
    }

    #[test]
    fn modular_columnar_wave_encode_matches_decode_and_rejects_corrupt_machine_blobs() {
        use semantic_vocabulary::{EvidenceIdentity, MachineId, ObligationId, Proposition};
        use terminal_psi::{
            PrimitiveJudgment, ProofEvidenceEnvelope, ProofNode, ProofRule, ProofSystemMarker,
        };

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
            let machine_id = MachineId::new((slot + 1) as u64).unwrap();
            let first_seal = ObligationEvidenceSeal::seal(
                machine_id,
                ObligationId::new(1).unwrap(),
                &Proposition::Truth,
                &[Proposition::Truth],
                &[],
                &ProofEvidenceEnvelope {
                    identity: EvidenceIdentity::new(1).unwrap(),
                    proof_system_marker: ProofSystemMarker::CURRENT,
                    proof: ProofNode {
                        conclusion: Proposition::Truth,
                        rule: ProofRule::Assumption { index: 0 },
                    },
                },
            )
            .unwrap();
            let second_seal = ObligationEvidenceSeal::seal(
                machine_id,
                ObligationId::new(4).unwrap(),
                &Proposition::Truth,
                &[Proposition::Truth],
                &[],
                &ProofEvidenceEnvelope {
                    identity: EvidenceIdentity::new(2).unwrap(),
                    proof_system_marker: ProofSystemMarker::CURRENT,
                    proof: ProofNode {
                        conclusion: Proposition::Truth,
                        rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
                    },
                },
            )
            .unwrap();
            evidence.push(vec![first_seal, second_seal]);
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

        // Fail-closed: corrupting a compressed machine blob passed to
        // `from_compressed_blobs` must reject in `encode()`.
        let (seal_count, mut corrupt_blob) = encode_machine_seals_blob(1, &evidence[1]).unwrap();
        let last_index = corrupt_blob.len() - 1;
        corrupt_blob[last_index] ^= 0xff;
        let mut blobs = Vec::with_capacity(machine_count);
        for (slot, machine_seals) in evidence.iter().enumerate() {
            if slot == 1 {
                blobs.push((seal_count, corrupt_blob.clone()));
            } else {
                blobs.push(encode_machine_seals_blob(slot, machine_seals).unwrap());
            }
        }
        let bad_ledger = ProofLedger::from_compressed_blobs(index.clone(), blobs).unwrap();
        assert!(
            bad_ledger.encode(&[prefix], module()).is_none(),
            "corrupted compressed machine blob must fail closed on encode"
        );

        // Fail-closed: swapped slot ownership (`blob` from slot 2 placed in slot 1) must fail closed.
        let (slot2_count, slot2_blob) = encode_machine_seals_blob(2, &evidence[2]).unwrap();
        let mut swapped_blobs = Vec::with_capacity(machine_count);
        for (slot, machine_seals) in evidence.iter().enumerate() {
            if slot == 1 {
                swapped_blobs.push((slot2_count, slot2_blob.clone()));
            } else {
                swapped_blobs.push(encode_machine_seals_blob(slot, machine_seals).unwrap());
            }
        }
        let swapped_ledger = ProofLedger::from_compressed_blobs(index, swapped_blobs).unwrap();
        assert!(
            swapped_ledger.encode(&[prefix], module()).is_none(),
            "machine blob placed in mismatched slot must fail closed on encode"
        );
    }
}
