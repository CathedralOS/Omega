//! Optional source-checking certificates after the canonical PSIART sections.
//! No decoded value here represents a successful judgment.
use crate::{CodecError, MappedPsiFile, ObligationEvidenceSeal, TerminalPsiIdentity, Writer};
use std::sync::Arc;
use wire::{crypto::blake3, cursor::Cursor};

const MAGIC: &[u8; 8] = b"PSIALN\0\0";
const REVISION: u32 = 3;
const ROW_BYTES: usize = 128;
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
/// envelope bounds, and every 128-byte aligned machine row up front while
/// deferring per-machine `PSIOEVD\0` seal decoding until Stage 06 actually
/// matches a machine by `identity_hash`.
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
            if compiler_binary_identity != expected_compiler
                || source_digest != expected_source_digest
            {
                return None;
            }
            let padding = (payload.len() - cursor.remaining()).wrapping_neg() % 64;
            if cursor.take(padding).ok()?.iter().any(|&byte| byte != 0)
                || count > cursor.remaining() / ROW_BYTES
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
            skip_graph(&mut cursor, count)?;
            skip_graph(&mut cursor, count)?;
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
    /// slot directly from the read-only OS `mmap` slice.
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

fn write_graph(bytes: &mut Vec<u8>, graph: &[Vec<u32>], count: usize) -> Option<()> {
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

fn read_graph(cursor: &mut Cursor<'_>, count: usize) -> Option<Vec<Vec<u32>>> {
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

fn skip_graph(cursor: &mut Cursor<'_>, count: usize) -> Option<()> {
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
    /// Return only the suffix. Hash the exact original sections without joining them.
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
        let encoded_blobs: Vec<Option<Vec<u8>>> = terminal_semantics::ordered_work::map_batches(
            self.evidence.iter().collect(),
            |seals| {
                if seals.is_empty() {
                    return Some(Vec::new());
                }
                let mut writer = Writer::default();
                crate::obligation_evidence::write_seal_chunks(
                    &mut writer,
                    module,
                    vec![seals.as_slice()],
                )
                .ok()?;
                Some(writer.finish())
            },
        );
        let blobs: Vec<Vec<u8>> = encoded_blobs.into_iter().collect::<Option<Vec<_>>>()?;

        let mut digest = blake3::Hasher::new();
        let mut prefix = 0usize;
        for section in sections {
            digest.update(section);
            prefix = prefix.checked_add(section.len())?;
        }
        let total_seal_bytes: usize = blobs.iter().map(Vec::len).sum();
        let mut bytes = Vec::with_capacity(
            256 + count.saturating_mul(ROW_BYTES)
                + self.build_companion.as_ref().map_or(0, Vec::len)
                + total_seal_bytes
                + 64,
        );
        bytes.extend_from_slice(MAGIC);
        bytes.extend(REVISION.to_le_bytes());
        bytes.extend(u32::try_from(count).ok()?.to_le_bytes());
        bytes.extend(self.index.compiler_binary_identity);
        bytes.extend(self.index.declarations_digest);
        bytes.extend(self.index.source_digest);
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
            bytes.extend((slot as u64 + 1).to_le_bytes());
            bytes.extend(first_seal.to_le_bytes());
            bytes.extend(seal_count.to_le_bytes());
            bytes.extend(key.abi_hash);
            bytes.extend(key.content_sha256);
            bytes.extend(key.identity_hash);
            bytes.extend(seal_blob_offset.to_le_bytes());
            bytes.extend(blob_len.to_le_bytes());
            bytes.extend(0u32.to_le_bytes());
            first_seal = first_seal.checked_add(seal_count)?;
            seal_blob_offset = seal_blob_offset.checked_add(u64::from(blob_len))?;
        }
        write_graph(&mut bytes, &self.index.abi_rev, count)?;
        write_graph(&mut bytes, &self.index.body_rev, count)?;
        match &self.build_companion {
            None => bytes.extend(0u32.to_le_bytes()),
            Some(companion) => {
                bytes.extend(u32::try_from(companion.len()).ok()?.to_le_bytes());
                bytes.extend_from_slice(companion);
            }
        }
        for blob in &blobs {
            bytes.extend_from_slice(blob);
        }
        bytes.extend(*digest.update(&bytes).finalize().as_bytes());
        Some(bytes)
    }

    pub fn decode(bytes: &[u8], prefix: usize, module: TerminalPsiIdentity) -> Option<Self> {
        let (payload, commitment) = bytes.split_at_checked(bytes.len().checked_sub(32)?)?;
        if blake3::hash(payload).as_bytes() != commitment {
            return None;
        }
        let mut cursor = Cursor::new(payload.get(prefix..)?);
        if cursor.take(8).ok()? != MAGIC || cursor.u32().ok()? != REVISION {
            return None;
        }
        let count = cursor.u32().ok()? as usize;
        let compiler_binary_identity = cursor.array().ok()?;
        let declarations_digest = cursor.array().ok()?;
        let source_digest = cursor.array().ok()?;
        let padding = (payload.len() - cursor.remaining()).wrapping_neg() % 64;
        if cursor.take(padding).ok()?.iter().any(|&byte| byte != 0)
            || count > cursor.remaining() / ROW_BYTES
        {
            return None;
        }
        let mut machines = Vec::with_capacity(count);
        let mut row_spans: Vec<(u32, usize, usize)> = Vec::with_capacity(count);
        let mut offset = 0u32;
        let mut expected_blob_offset = 0u64;
        for slot in 0..count {
            if cursor.u64().ok()? != slot as u64 + 1 || cursor.u32().ok()? != offset {
                return None;
            }
            let length = cursor.u32().ok()?;
            offset = offset.checked_add(length)?;
            machines.push(MachineKey {
                abi_hash: cursor.array().ok()?,
                content_sha256: cursor.array().ok()?,
                identity_hash: cursor.array().ok()?,
            });
            let seal_blob_offset = cursor.u64().ok()?;
            let seal_blob_len = cursor.u32().ok()?;
            let reserved = cursor.u32().ok()?;
            if reserved != 0
                || seal_blob_offset != expected_blob_offset
                || (length == 0) != (seal_blob_len == 0)
            {
                return None;
            }
            expected_blob_offset = expected_blob_offset.checked_add(u64::from(seal_blob_len))?;
            row_spans.push((
                length,
                usize::try_from(seal_blob_offset).ok()?,
                usize::try_from(seal_blob_len).ok()?,
            ));
        }
        let abi_rev = read_graph(&mut cursor, count)?;
        let body_rev = read_graph(&mut cursor, count)?;
        let companion_len = cursor.u32().ok()? as usize;
        let build_companion = if companion_len == 0 {
            None
        } else {
            Some(cursor.take(companion_len).ok()?.to_vec())
        };
        let seals_region = cursor.take(cursor.remaining()).ok()?;
        if u64::try_from(seals_region.len()).ok()? != expected_blob_offset {
            return None;
        }
        let mut evidence: Vec<Vec<ObligationEvidenceSeal>> = Vec::with_capacity(count);
        for (slot, &(seal_count, rel_offset, byte_len)) in row_spans.iter().enumerate() {
            if seal_count == 0 {
                evidence.push(Vec::new());
                continue;
            }
            let slice = seals_region.get(rel_offset..rel_offset.checked_add(byte_len)?)?;
            let mut seals = Vec::with_capacity(seal_count as usize);
            let identity = crate::obligation_evidence::read_seals(slice, |seal| {
                seals.push(seal);
                Ok(())
            })
            .ok()?;
            if identity != module || seals.len() != seal_count as usize || !owned(slot, &seals) {
                return None;
            }
            evidence.push(seals);
        }
        Some(Self {
            index: ProofIndex {
                compiler_binary_identity,
                declarations_digest,
                source_digest,
                machines,
                abi_rev,
                body_rev,
            },
            evidence,
            build_companion,
            publication_evidence: None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> ProofLedger {
        ProofLedger::new(
            ProofIndex {
                compiler_binary_identity: [1; 32],
                declarations_digest: [2; 32],
                source_digest: [5; 32],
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
            vec![
                vec![
                    ObligationEvidenceSeal::seal(
                        semantic_vocabulary::MachineId::new(1).unwrap(),
                        semantic_vocabulary::ObligationId::new(4).unwrap(),
                        &semantic_vocabulary::Proposition::Truth,
                        &[],
                        &[],
                        &terminal_psi::ProofEvidenceEnvelope {
                            identity: semantic_vocabulary::EvidenceIdentity::new(4).unwrap(),
                            proof_system_marker: terminal_psi::ProofSystemMarker::CURRENT,
                            proof: terminal_psi::ProofNode {
                                conclusion: semantic_vocabulary::Proposition::Truth,
                                rule: terminal_psi::ProofRule::Primitive(
                                    terminal_psi::PrimitiveJudgment::Truth,
                                ),
                            },
                        },
                    )
                    .unwrap(),
                ],
                Vec::new(),
            ],
        )
    }

    #[test]
    fn round_trips_aligned_ledger_and_rejects_damage() {
        let prefix = b"envelope-prefix";
        let module = TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([9; 32]),
        };
        let ledger = fixture();
        let suffix = ledger.encode(&[prefix], module).unwrap();
        let mut full = prefix.to_vec();
        full.extend(&suffix);
        let decoded = ProofLedger::decode(&full, prefix.len(), module).unwrap();
        assert_eq!(decoded.index, ledger.index);
        assert_eq!(decoded.evidence, ledger.evidence);
        assert_eq!(decoded.build_companion, None);

        // Zero-copy lazy handle decodes only requested machine slots.
        let mapped = MappedStdlibLedger::from_owned_verified(
            Arc::from(full.as_slice()),
            prefix.len(),
            module,
            [1; 32],
            [5; 32],
        )
        .unwrap();
        assert_eq!(mapped.machines().len(), 2);
        assert_eq!(mapped.decode_machine_seals(0).unwrap(), ledger.evidence[0]);
        assert_eq!(mapped.decode_machine_seals(1).unwrap(), ledger.evidence[1]);
        assert!(
            MappedStdlibLedger::from_owned_verified(
                Arc::from(full.as_slice()),
                prefix.len(),
                module,
                [0xee; 32],
                [5; 32],
            )
            .is_none()
        );
        assert!(
            MappedStdlibLedger::from_owned_verified(
                Arc::from(full.as_slice()),
                prefix.len(),
                module,
                [1; 32],
                [0xee; 32],
            )
            .is_none()
        );

        for position in [
            0,
            prefix.len(),
            prefix.len() + 16,
            prefix.len() + 80,
            full.len() - 1,
        ] {
            let mut damaged = full.clone();
            damaged[position] ^= 1;
            assert!(ProofLedger::decode(&damaged, prefix.len(), module).is_none());
            assert!(
                MappedStdlibLedger::from_owned_verified(
                    Arc::from(damaged.as_slice()),
                    prefix.len(),
                    module,
                    [1; 32],
                    [5; 32],
                )
                .is_none()
            );
        }
        assert!(ProofLedger::decode(&full[..full.len() - 1], prefix.len(), module).is_none());
    }

    #[test]
    fn round_trips_build_companion_and_rejects_empty_companion() {
        let prefix = b"build-envelope";
        let module = TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([7; 32]),
        };
        let mut ledger = fixture();
        ledger.build_companion = Some(b"canonical-companion-payload".to_vec());
        let suffix = ledger.encode(&[prefix], module).unwrap();
        let mut full = prefix.to_vec();
        full.extend(&suffix);
        let decoded = ProofLedger::decode(&full, prefix.len(), module).unwrap();
        assert_eq!(
            decoded.build_companion.as_deref(),
            Some(b"canonical-companion-payload".as_slice())
        );
        // Product lazy handle must fail closed on a Build artifact carrying a companion.
        assert!(
            MappedStdlibLedger::from_owned_verified(
                Arc::from(full.as_slice()),
                prefix.len(),
                module,
                [1; 32],
                [5; 32],
            )
            .is_none()
        );

        ledger.build_companion = Some(Vec::new());
        assert!(ledger.encode(&[prefix], module).is_none());
    }
}
