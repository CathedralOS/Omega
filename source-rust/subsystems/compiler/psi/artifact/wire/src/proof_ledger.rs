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
    ParsedSealRow, PropositionBytePool, decode_proposition_pool, parse_raw_seal_parts,
    read_hybrid_pool_index, read_hypothesis_pool_refs, validate_and_materialize_pooled_seals,
    with_seal_decode_scratch, write_hybrid_pool_index, write_hypothesis_pool_refs,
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

#[derive(Debug)]
pub struct ProofLedger {
    pub index: ProofIndex,
    pub evidence: Vec<Vec<ObligationEvidenceSeal>>,
    /// Optional canonical `record_storage` companion for shipped stdlib Build `.psi`.
    pub build_companion: Option<Vec<u8>>,
    publication_evidence: Option<LazyPublicationEvidence>,
}

impl ProofLedger {
    pub fn new(index: ProofIndex, evidence: Vec<Vec<ObligationEvidenceSeal>>) -> Self {
        Self {
            index,
            evidence,
            build_companion: None,
            publication_evidence: None,
        }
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
        if self.evidence.len() != count {
            return None;
        }
        if let Some(companion) = &self.build_companion
            && companion.is_empty()
        {
            return None;
        }
        for (slot, seals) in self.evidence.iter().enumerate() {
            if !owned(slot, seals) {
                return None;
            }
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
        let encoded_blobs: Vec<Option<Vec<u8>>> = terminal_semantics::ordered_work::map_batches(
            self.evidence.iter().collect(),
            |seals| {
                if seals.is_empty() {
                    return Some(Vec::new());
                }
                let mut writer = Writer::default();
                crate::obligation_evidence::codec::write_seal_chunks(
                    &mut writer,
                    module,
                    vec![seals.as_slice()],
                )
                .ok()?;
                Some(writer.finish())
            },
        );
        let blobs: Vec<Vec<u8>> = encoded_blobs.into_iter().collect::<Option<Vec<_>>>()?;
        let total_seal_bytes: usize = blobs.iter().map(Vec::len).sum();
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
        for (slot, ((key, seals), blob)) in self
            .index
            .machines
            .iter()
            .zip(&self.evidence)
            .zip(&blobs)
            .enumerate()
        {
            let seal_count = u32::try_from(seals.len()).ok()?;
            let blob_len = u32::try_from(blob.len()).ok()?;
            if (seal_count == 0) != (blob_len == 0) {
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
        for blob in &blobs {
            bytes.extend_from_slice(blob);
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

        let total_seals: usize = self.evidence.iter().map(Vec::len).sum();
        let mut pool = PropositionBytePool::new();
        let mut next_expected_new_id = 0usize;
        let mut prev_assumptions = Vec::new();
        let mut prev_axioms = Vec::new();
        let companion = self.build_companion.as_deref().unwrap_or(&[]);
        let mut counts_and_graphs =
            Writer::with_capacity(companion.len().saturating_add(count.saturating_mul(8)) + 8);
        write_usize(&mut counts_and_graphs, companion.len()).ok()?;
        counts_and_graphs.bytes(companion);
        for seals in &self.evidence {
            write_usize(&mut counts_and_graphs, seals.len()).ok()?;
        }
        write_delta_graph(&mut counts_and_graphs, &self.index.abi_rev, count)?;
        write_delta_graph(&mut counts_and_graphs, &self.index.body_rev, count)?;

        let mut obligation_deltas_col = Writer::with_capacity(total_seals);
        let mut identities_col = Writer::with_capacity(total_seals);
        let mut markers_col = Writer::with_capacity(total_seals);
        let mut bit_lens_col = Writer::with_capacity(total_seals.saturating_mul(2));
        let mut literal_lens_col = Writer::with_capacity(total_seals.saturating_mul(2));
        let mut pool_refs_col = Writer::with_capacity(total_seals.saturating_mul(8));
        let mut bits_column = Vec::with_capacity(total_seals.saturating_mul(16));
        let mut literals_column = Vec::with_capacity(total_seals.saturating_mul(16));

        for seals in &self.evidence {
            let mut previous_obligation: Option<u64> = None;
            for seal in seals {
                let raw = parse_raw_seal_parts(seal).ok()?;
                let obligation_raw = seal.obligation.get();
                let obligation_delta = match previous_obligation {
                    None => obligation_raw.checked_sub(1)?,
                    Some(prev) => obligation_raw.checked_sub(prev)?.checked_sub(1)?,
                };
                previous_obligation = Some(obligation_raw);
                write_uleb128(&mut obligation_deltas_col, obligation_delta);
                write_uleb128(&mut identities_col, raw.identity.get() - 1);
                write_uleb128(
                    &mut markers_col,
                    u64::from(raw.proof_system_marker.get() - 1),
                );
                write_usize(&mut bit_lens_col, raw.bit_bytes.len()).ok()?;
                write_usize(&mut literal_lens_col, raw.literal_bytes.len()).ok()?;

                let goal_idx = pool.intern(raw.goal_bytes).ok()?;
                write_hybrid_pool_index(&mut pool_refs_col, goal_idx, &mut next_expected_new_id)
                    .ok()?;
                write_hypothesis_pool_refs(
                    &mut pool_refs_col,
                    &raw.assumption_slices,
                    &mut pool,
                    &mut next_expected_new_id,
                    &mut prev_assumptions,
                )
                .ok()?;
                write_hypothesis_pool_refs(
                    &mut pool_refs_col,
                    &raw.axiom_slices,
                    &mut pool,
                    &mut next_expected_new_id,
                    &mut prev_axioms,
                )
                .ok()?;
                bits_column.extend_from_slice(raw.bit_bytes);
                literals_column.extend_from_slice(raw.literal_bytes);
            }
        }

        let pool_bytes_est: usize = pool.entries().iter().map(|entry| entry.len()).sum();
        let mut body = Writer::with_capacity(
            counts_and_graphs
                .as_bytes()
                .len()
                .saturating_add(pool_bytes_est)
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
        write_usize(&mut body, pool.entries().len()).ok()?;
        for entry in pool.entries() {
            body.bytes(entry);
        }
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

        if source_digest != [0; 32] {
            return Self::decode_stdlib_mapped(
                payload.len(),
                &mut cursor,
                count,
                compiler_binary_identity,
                declarations_digest,
                source_digest,
                module,
            );
        }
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
        payload_len: usize,
        cursor: &mut Cursor<'_>,
        count: usize,
        compiler_binary_identity: Digest,
        declarations_digest: Digest,
        source_digest: Digest,
        module: TerminalPsiIdentity,
    ) -> Option<Self> {
        let padding = (payload_len - cursor.remaining()).wrapping_neg() % 64;
        if cursor.take(padding).ok()?.iter().any(|&byte| byte != 0)
            || count > cursor.remaining() / STDLIB_ROW_BYTES
        {
            return None;
        }
        let mut machines = Vec::with_capacity(count);
        let mut spans: Vec<(u32, usize, usize)> = Vec::with_capacity(count);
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
            spans.push((
                seal_count,
                usize::try_from(seal_blob_offset).ok()?,
                usize::try_from(seal_blob_len).ok()?,
            ));
        }
        let abi_rev = read_csr_graph(cursor, count)?;
        let body_rev = read_csr_graph(cursor, count)?;
        let companion_len = cursor.u32().ok()? as usize;
        let build_companion = if companion_len == 0 {
            None
        } else {
            Some(cursor.take(companion_len).ok()?.to_vec())
        };
        let seals_bytes = cursor.take(cursor.remaining()).ok()?;
        if u64::try_from(seals_bytes.len()).ok()? != expected_blob_offset {
            return None;
        }
        let mut evidence = Vec::with_capacity(count);
        for (slot, (seal_count, rel_offset, byte_len)) in spans.into_iter().enumerate() {
            if seal_count == 0 {
                evidence.push(Vec::new());
                continue;
            }
            let slice = seals_bytes.get(rel_offset..rel_offset.checked_add(byte_len)?)?;
            let mut bucket = Vec::with_capacity(seal_count as usize);
            let identity = crate::obligation_evidence::read_seals(slice, |seal| {
                bucket.push(seal);
                Ok(())
            })
            .ok()?;
            if identity != module || bucket.len() != seal_count as usize || !owned(slot, &bucket) {
                return None;
            }
            evidence.push(bucket);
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
        assert_eq!(received.evidence, ledger.evidence);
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
        assert_eq!(full.evidence, ledger.evidence);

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
        assert_eq!(mapped.decode_machine_seals(0).unwrap(), ledger.evidence[0]);
        assert_eq!(mapped.decode_machine_seals(1).unwrap(), ledger.evidence[1]);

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
}
