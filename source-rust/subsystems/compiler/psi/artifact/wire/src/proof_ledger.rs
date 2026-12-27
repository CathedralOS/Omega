//! Optional source-checking certificates after the canonical PSIART sections.
//! No decoded value here represents a successful judgment.
use crate::{CodecError, ObligationEvidenceSeal, TerminalPsiIdentity, Writer};
use wire::{crypto::blake3, cursor::Cursor};

const MAGIC: &[u8; 8] = b"PSIALN\0\0";
const REVISION: u32 = 2;
const ROW_BYTES: usize = 128;
type Digest = [u8; 32];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MachineKey {
    pub abi_hash: Digest,
    pub content_sha256: Digest,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofIndex {
    pub compiler_binary_identity: Digest,
    pub declarations_digest: Digest,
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
    publication_evidence: Option<LazyPublicationEvidence>,
}

impl ProofLedger {
    pub fn new(index: ProofIndex, evidence: Vec<Vec<ObligationEvidenceSeal>>) -> Self {
        Self {
            index,
            evidence,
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
        let mut digest = blake3::Hasher::new();
        let mut prefix = 0usize;
        for section in sections {
            digest.update(section);
            prefix = prefix.checked_add(section.len())?;
        }
        let mut bytes = MAGIC.to_vec();
        bytes.extend(REVISION.to_le_bytes());
        bytes.extend(u32::try_from(count).ok()?.to_le_bytes());
        bytes.extend(self.index.compiler_binary_identity);
        bytes.extend(self.index.declarations_digest);
        bytes.resize(bytes.len() + (prefix + bytes.len()).wrapping_neg() % 64, 0);
        let mut first_seal = 0u32;
        for (slot, (key, seals)) in self.index.machines.iter().zip(&self.evidence).enumerate() {
            if !owned(slot, seals) {
                return None;
            }
            bytes.extend((slot as u64 + 1).to_le_bytes());
            bytes.extend(first_seal.to_le_bytes());
            bytes.extend(u32::try_from(seals.len()).ok()?.to_le_bytes());
            bytes.extend(key.abi_hash);
            bytes.extend(key.content_sha256);
            bytes.extend([0; 48]);
            first_seal = first_seal.checked_add(u32::try_from(seals.len()).ok()?)?;
        }
        write_graph(&mut bytes, &self.index.abi_rev, count)?;
        write_graph(&mut bytes, &self.index.body_rev, count)?;
        let mut writer = Writer::with_bytes(bytes);
        let chunks = self
            .evidence
            .iter()
            .flat_map(|seals| seals.chunks(64))
            .collect();
        crate::obligation_evidence::write_seal_chunks(&mut writer, module, chunks).ok()?;
        let mut bytes = writer.finish();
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
        let padding = (payload.len() - cursor.remaining()).wrapping_neg() % 64;
        if cursor.take(padding).ok()?.iter().any(|&byte| byte != 0)
            || count > cursor.remaining() / ROW_BYTES
        {
            return None;
        }
        let mut machines = Vec::with_capacity(count);
        let mut lengths = Vec::with_capacity(count);
        let mut offset = 0u32;
        for slot in 0..count {
            if cursor.u64().ok()? != slot as u64 + 1 || cursor.u32().ok()? != offset {
                return None;
            }
            let length = cursor.u32().ok()?;
            offset = offset.checked_add(length)?;
            lengths.push(length);
            machines.push(MachineKey {
                abi_hash: cursor.array().ok()?,
                content_sha256: cursor.array().ok()?,
            });
            if cursor.take(48).ok()? != [0; 48] {
                return None;
            }
        }
        let abi_rev = read_graph(&mut cursor, count)?;
        let body_rev = read_graph(&mut cursor, count)?;
        let mut evidence: Vec<Vec<ObligationEvidenceSeal>> =
            (0..count).map(|_| Vec::new()).collect();
        let mut slot = 0;
        let mut accepted = 0u32;
        let identity =
            crate::obligation_evidence::read_seals(cursor.take(cursor.remaining()).ok()?, |seal| {
                while slot < count && evidence[slot].len() == lengths[slot] as usize {
                    slot += 1;
                }
                if slot == count {
                    return Err(CodecError::NonCanonicalEncoding);
                }
                evidence[slot].push(seal);
                accepted += 1;
                Ok(())
            })
            .ok()?;
        if identity != module
            || accepted != offset
            || evidence
                .iter()
                .enumerate()
                .any(|(owner, seals)| !owned(owner, seals))
        {
            return None;
        }
        Some(Self::new(
            ProofIndex {
                compiler_binary_identity,
                declarations_digest,
                machines,
                abi_rev,
                body_rev,
            },
            evidence,
        ))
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
                machines: vec![
                    MachineKey {
                        abi_hash: [3; 32],
                        content_sha256: [4; 32]
                    };
                    2
                ],
                abi_rev: vec![vec![1], vec![]],
                body_rev: vec![vec![], vec![0]],
            },
            vec![Vec::new(), Vec::new()],
        )
    }

    fn module() -> TerminalPsiIdentity {
        TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: crate::SemanticFingerprint::from_bytes([7; 32]),
        }
    }

    #[test]
    fn commits_every_byte_and_checks_machine_ids_and_csr_even_after_rehashing() {
        let prefix = b"published artifact";
        let suffix = fixture().encode(&[prefix], module()).unwrap();
        let mut file = [prefix.as_slice(), &suffix].concat();
        let decode = |input: &[u8]| ProofLedger::decode(input, prefix.len(), module());
        let received = decode(&file).unwrap();
        assert_eq!(received.index, fixture().index);
        assert_eq!(received.encode(&[prefix], module()).unwrap(), suffix);
        assert_eq!(&file[128..136], &1u64.to_le_bytes());
        for position in 0..file.len() {
            assert!(decode(&file[..position]).is_none());
            file[position] ^= 1;
            assert!(decode(&file).is_none());
            file[position] ^= 1;
        }
        for position in [127, 128, 256, 384, 388, 396] {
            let mut damaged = file.clone();
            damaged[position] = 9;
            let (body, commitment) = damaged.split_at_mut(file.len() - 32);
            commitment.copy_from_slice(blake3::hash(body).as_bytes());
            assert!(decode(&damaged).is_none());
        }
    }
}
