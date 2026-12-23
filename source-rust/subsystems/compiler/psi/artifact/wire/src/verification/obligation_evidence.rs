// Evidence seals: the canonical bytes and SHA-256 fingerprint of one obligation's
// accepted evidence, so a later stage can verify that a fact it consumes came with
// proof evidence the proof kernel accepted (`wiki/drafts/designs/stage_trust.md`,
// rule 2).
//
// Each `ObligationEvidenceSeal` pairs `(machine, obligation, goal, assumptions,
// axioms, proof_evidence)` with a domain-separated SHA-256 fingerprint (`DOMAIN`)
// over their canonical wire encoding. `EvidenceSeals` binds a copy-on-write
// `EvidenceSealList` (`Arc<Vec<_>>`) to a `TerminalPsiIdentity` so seals from one
// build can never be reattached to a different module. Companion wire records use
// the separate `PSIOEVD\0` magic (`OPERATION_EVIDENCE_FORMAT_MARKER = 1`) and
// encode/verify in weighted parallel chunks (`weighted_seal_ranges`) when worker
// threads are available.
//
// `EvidenceSealValidator` reconstructs the expected execution goals per machine
// (`MachineEvidenceGoals`) once and checks that every seal's `(machine, obligation)`
// is unique, owned by exactly one `ExecutionSite`, matches the reconstructed
// proposition, and has an intact fingerprint. `project_for_machines` validates the
// entire bundle — including dormant machines — before filtering to a selected subset
// so projection can never hide a damaged, duplicate, or foreign seal.
//
// Scope boundary: decoding and validation check canonical wire shape, fingerprints,
// and module-site correspondence only; they never replay the proof kernel and grant
// no truth, execution, or host-trust authority. Receiving owners separately
// authorize the artifact and attach checked facts to their exact sites.
//
// Provenance: unit tests for seal integrity and proof-rule wire round-trips live in
// `obligation_evidence/tests.rs`; machine projection and site-ownership tests live
// in `obligation_evidence/projection_tests.rs`; parallel precheck and Stage 06
// digest tests live in `precheck_tests` at the bottom of this file.

#[cfg(test)]
use semantic_vocabulary::OperationId;
use semantic_vocabulary::{
    MachineId, ObligationId, PlaceId, Proposition, StructuralPlaceKind, StructuralTypeId,
};
use terminal_psi::{ExecutionSite, ProofEvidenceEnvelope};

use crate::CodecError;
use crate::semantic_module::{Reader, Writer, decode_proposition, encode_proposition};
use crate::wire_fields::Field;
use crate::wire_fields::wire::{bounded_count, decode_canonical};

const DOMAIN: &[u8] = b"psi-obligation-evidence-fingerprint\0";

/// One accepted obligation's evidence and its fingerprint.
///
/// Separate from the semantic module's bytes. An optional companion record
/// preserves it for later attachment to the exact authorized artifact.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObligationEvidenceSeal {
    pub machine: MachineId,
    pub obligation: ObligationId,
    pub goal: Proposition,
    /// The kernel's assumptions, in the order the proof evidence cites them.
    pub assumptions: Vec<Proposition>,
    /// The kernel's semantic axioms, in the order the proof evidence cites them.
    pub axioms: Vec<Proposition>,
    pub proof_evidence: ProofEvidenceEnvelope,
    pub fingerprint: [u8; 32],
}

impl ObligationEvidenceSeal {
    /// Seals accepted evidence, computing its fingerprint.
    pub fn seal(
        machine: MachineId,
        obligation: ObligationId,
        goal: Proposition,
        assumptions: Vec<Proposition>,
        axioms: Vec<Proposition>,
        proof_evidence: ProofEvidenceEnvelope,
    ) -> Result<Self, CodecError> {
        let mut seal = Self {
            machine,
            obligation,
            goal,
            assumptions,
            axioms,
            proof_evidence,
            fingerprint: [0; 32],
        };
        seal.fingerprint = seal.recompute()?;
        Ok(seal)
    }

    /// The fingerprint of the seal's parts as they are now.
    pub fn recompute(&self) -> Result<[u8; 32], CodecError> {
        let mut writer = Writer::default();
        write_operation_evidence_seal_parts(&mut writer, self)?;
        let bytes = writer.finish();
        let mut digest = crate::digest_encoder::DomainDigestEncoder::new(DOMAIN);
        let length = u64::try_from(bytes.len()).map_err(|_| CodecError::NonCanonicalEncoding)?;
        digest.raw(&length.to_le_bytes());
        digest.raw(&bytes);
        Ok(digest.finish())
    }

    /// Whether the stored fingerprint is the fingerprint of the stored parts.
    pub fn intact(&self) -> Result<bool, CodecError> {
        Ok(self.recompute()? == self.fingerprint)
    }
}

/// Domain separation tag for compact 32-byte Stage 06 non-sealed obligation evidence digests.
pub const STAGE06_OBLIGATION_EVIDENCE_DIGEST_DOMAIN: &[u8] =
    b"omega.stage06-obligation-evidence.v1\0";

/// Computes a canonical, domain-separated 32-byte digest for a kernel-proved
/// Stage 06 obligation `(machine, obligation, goal, proof_evidence)` before
/// heavyweight proof trees are released.
///
/// The digest commits to canonical wire bytes without storing `ProofNode` ASTs
/// and grants no execution or host trust authority (Firewall B).
pub fn stage06_obligation_evidence_digest(
    machine: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    proof_evidence: &ProofEvidenceEnvelope,
) -> Result<[u8; 32], CodecError> {
    let mut writer = Writer::default();
    writer.id(machine);
    writer.id(obligation);
    encode_proposition(&mut writer, goal)?;
    ProofEvidence::write(&mut writer, proof_evidence)?;
    let encoded = writer.finish();
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(STAGE06_OBLIGATION_EVIDENCE_DIGEST_DOMAIN);
    let length = u64::try_from(encoded.len()).map_err(|_| CodecError::NonCanonicalEncoding)?;
    digest.raw(&length.to_le_bytes());
    digest.raw(&encoded);
    let finished = digest.finish();
    if finished == [0u8; 32] {
        return Err(CodecError::NonCanonicalEncoding);
    }
    Ok(finished)
}

/// Copy-on-write shared list of evidence seals. Cloning is an O(1) `Arc`
/// bump, avoiding deep clones of proof trees across checked-program
/// publication and folded-entry rebinding while preserving value semantics.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EvidenceSealList(std::sync::Arc<Vec<ObligationEvidenceSeal>>);

impl EvidenceSealList {
    pub fn new(seals: Vec<ObligationEvidenceSeal>) -> Self {
        Self(std::sync::Arc::new(seals))
    }

    pub fn as_slice(&self) -> &[ObligationEvidenceSeal] {
        self.0.as_slice()
    }

    pub fn make_mut(&mut self) -> &mut Vec<ObligationEvidenceSeal> {
        std::sync::Arc::make_mut(&mut self.0)
    }

    pub fn into_vec(self) -> Vec<ObligationEvidenceSeal> {
        std::sync::Arc::unwrap_or_clone(self.0)
    }

    pub fn ptr_eq(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0)
    }
}

impl std::ops::Deref for EvidenceSealList {
    type Target = [ObligationEvidenceSeal];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.0.as_slice()
    }
}

impl std::ops::DerefMut for EvidenceSealList {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        std::sync::Arc::make_mut(&mut self.0).as_mut_slice()
    }
}

impl From<Vec<ObligationEvidenceSeal>> for EvidenceSealList {
    fn from(seals: Vec<ObligationEvidenceSeal>) -> Self {
        Self::new(seals)
    }
}

impl PartialEq<Vec<ObligationEvidenceSeal>> for EvidenceSealList {
    fn eq(&self, other: &Vec<ObligationEvidenceSeal>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl PartialEq<[ObligationEvidenceSeal]> for EvidenceSealList {
    fn eq(&self, other: &[ObligationEvidenceSeal]) -> bool {
        self.as_slice() == other
    }
}

impl PartialEq<&[ObligationEvidenceSeal]> for EvidenceSealList {
    fn eq(&self, other: &&[ObligationEvidenceSeal]) -> bool {
        self.as_slice() == *other
    }
}

impl<'a> IntoIterator for &'a EvidenceSealList {
    type Item = &'a ObligationEvidenceSeal;
    type IntoIter = std::slice::Iter<'a, ObligationEvidenceSeal>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<'a> IntoIterator for &'a mut EvidenceSealList {
    type Item = &'a mut ObligationEvidenceSeal;
    type IntoIter = std::slice::IterMut<'a, ObligationEvidenceSeal>;

    fn into_iter(self) -> Self::IntoIter {
        self.make_mut().iter_mut()
    }
}

impl IntoIterator for EvidenceSealList {
    type Item = ObligationEvidenceSeal;
    type IntoIter = std::vec::IntoIter<ObligationEvidenceSeal>;

    fn into_iter(self) -> Self::IntoIter {
        self.into_vec().into_iter()
    }
}

impl EvidenceSealList {
    pub fn shares_storage(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0)
    }
}

/// The seals produced beside one in-memory module, bound to that module's
/// identity. A consumer attaches them only to the module they name, so seals
/// from an earlier build never reach a different module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvidenceSeals {
    pub module: crate::TerminalPsiIdentity,
    pub seals: EvidenceSealList,
}

impl EvidenceSeals {
    pub fn for_module(
        module: &terminal_psi::TerminalModule,
        seals: impl Into<EvidenceSealList>,
    ) -> Result<Self, CodecError> {
        Ok(Self {
            module: crate::terminal_psi_identity(module)?,
            seals: seals.into(),
        })
    }
}

const OPERATION_EVIDENCE_MAGIC: &[u8; 8] = b"PSIOEVD\0";
const OPERATION_EVIDENCE_FORMAT_MARKER: u16 = 1;

fn write_operation_evidence_seal_parts(
    writer: &mut Writer,
    seal: &ObligationEvidenceSeal,
) -> Result<(), CodecError> {
    writer.id(seal.machine);
    writer.id(seal.obligation);
    encode_proposition(writer, &seal.goal)?;
    for list in [&seal.assumptions, &seal.axioms] {
        writer.len("evidence hypotheses", list.len())?;
        for proposition in list {
            encode_proposition(writer, proposition)?;
        }
    }
    ProofEvidence::write(writer, &seal.proof_evidence)
}

/// Encodes operation evidence as a separate companion to the semantic module.
/// The fingerprints bind recorded parts; they grant no truth or execution
/// authority. This record does not change the semantic module's bytes.
pub fn encode_operation_evidence(evidence: &EvidenceSeals) -> Result<Vec<u8>, CodecError> {
    let header_bytes = OPERATION_EVIDENCE_MAGIC.len() + 2 + 2 + 32 + 4;
    let estimated_bytes = header_bytes.saturating_add(evidence.seals.len().saturating_mul(128));
    let mut writer = Writer::with_capacity(estimated_bytes);
    encode_operation_evidence_into(evidence, &mut writer)?;
    Ok(writer.finish())
}

/// Estimates encoded bytes for one evidence seal including its proof tree so
/// parallel chunking avoids heavy stragglers and chunk buffers avoid reallocs.
fn estimate_seal_bytes(seal: &ObligationEvidenceSeal) -> usize {
    let hypotheses = seal.assumptions.len().saturating_add(seal.axioms.len());
    let proof_bytes =
        psi_callable_encoding::proof_evidence::estimate_proof_evidence_bytes(&seal.proof_evidence);
    160usize
        .saturating_add(hypotheses.saturating_mul(160))
        .saturating_add(proof_bytes)
}

/// Partitions `seals` into contiguous, order-preserving `(range, est_bytes)`
/// entries balanced by estimated encoded byte size across `workers * 8` chunks.
fn weighted_seal_ranges(
    seals: &[ObligationEvidenceSeal],
    workers: usize,
) -> Vec<(std::ops::Range<usize>, usize)> {
    const MAX_SEALS_PER_CHUNK: usize = 128;
    if seals.is_empty() {
        return Vec::new();
    }
    let target_chunks = workers.saturating_mul(16).clamp(1, seals.len());
    let weights: Vec<usize> = if workers > 1 && seals.len() >= 128 {
        use worker_budget::prelude::*;
        seals.par_iter().map(estimate_seal_bytes).collect()
    } else {
        seals.iter().map(estimate_seal_bytes).collect()
    };
    let total_weight: usize = weights
        .iter()
        .fold(0usize, |total, &weight| total.saturating_add(weight));
    let target_weight = total_weight.div_ceil(target_chunks).max(1);
    let mut ranges = Vec::with_capacity(target_chunks + 4);
    let mut start = 0usize;
    while start < weights.len() {
        let mut end = start;
        let mut weight = 0usize;
        while end < weights.len() && (end - start) < MAX_SEALS_PER_CHUNK {
            let seal_weight = weights[end];
            if end > start && weight.saturating_add(seal_weight) > target_weight {
                break;
            }
            weight = weight.saturating_add(seal_weight);
            end += 1;
            if weight >= target_weight {
                break;
            }
        }
        ranges.push((start..end, weight));
        start = end;
    }
    ranges
}

fn encode_and_verify_seal(
    out: &mut Writer,
    seal: &ObligationEvidenceSeal,
) -> Result<(), CodecError> {
    let start = out.as_bytes().len();
    write_operation_evidence_seal_parts(out, seal)?;
    let bytes = &out.as_bytes()[start..];
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(DOMAIN);
    let length = u64::try_from(bytes.len()).map_err(|_| CodecError::NonCanonicalEncoding)?;
    digest.raw(&length.to_le_bytes());
    digest.raw(bytes);
    if digest.finish() != seal.fingerprint {
        return Err(CodecError::MalformedMathematicalProofEvidence(
            "operation evidence seal fingerprint mismatch",
        ));
    }
    out.bytes(&seal.fingerprint);
    Ok(())
}

fn encode_operation_evidence_into(
    evidence: &EvidenceSeals,
    writer: &mut Writer,
) -> Result<(), CodecError> {
    let encode_and_verify_chunk =
        |seals: &[ObligationEvidenceSeal], estimated_bytes: usize| -> Result<Vec<u8>, CodecError> {
            let mut out = Writer::with_capacity(estimated_bytes);
            for seal in seals {
                encode_and_verify_seal(&mut out, seal)?;
            }
            Ok(out.finish())
        };
    writer.bytes(OPERATION_EVIDENCE_MAGIC);
    writer.u16(OPERATION_EVIDENCE_FORMAT_MARKER);
    writer.u16(evidence.module.vocabulary_marker.get());
    writer.bytes(evidence.module.program_fingerprint.as_bytes());
    writer.len("operation evidence seals", evidence.seals.len())?;
    let workers = worker_budget::current_workers();
    if workers > 1 && evidence.seals.len() >= 16 {
        use worker_budget::prelude::*;
        let ranges = weighted_seal_ranges(evidence.seals.as_slice(), workers);
        // Dispatch heaviest chunks first (LPT), then reassemble in original order.
        let mut work: Vec<(usize, std::ops::Range<usize>, usize)> = ranges
            .into_iter()
            .enumerate()
            .map(|(index, (range, estimated_bytes))| (index, range, estimated_bytes))
            .collect();
        work.sort_unstable_by(|left, right| {
            right.2.cmp(&left.2).then_with(|| left.0.cmp(&right.0))
        });
        let mut encoded: Vec<(usize, Vec<u8>)> = work
            .into_par_iter()
            .map(|(index, range, estimated_bytes)| {
                let bytes = encode_and_verify_chunk(&evidence.seals[range], estimated_bytes)?;
                Ok((index, bytes))
            })
            .collect::<Result<Vec<_>, CodecError>>()?;
        encoded.sort_unstable_by_key(|(index, _)| *index);
        let total_bytes: usize = encoded.iter().map(|(_, chunk)| chunk.len()).sum();
        writer.reserve_exact(total_bytes);
        for (_, chunk) in encoded {
            writer.bytes(&chunk);
        }
    } else {
        for seal in evidence.seals.as_slice() {
            encode_and_verify_seal(writer, seal)?;
        }
    }
    Ok(())
}

/// Decodes canonical companion data and checks its recorded fingerprints.
/// Receipt does not require proof-kernel replay (`wiki/spec/terminal-psi/product.md`,
/// "Publication and separate consumption") and does not authorize the artifact.
/// The receiving owner must separately authorize that artifact and validate
/// the seals against its exact module, execution sites and goals.
pub fn decode_operation_evidence(bytes: &[u8]) -> Result<EvidenceSeals, CodecError> {
    decode_canonical(
        bytes,
        |reader| {
            if reader.take(OPERATION_EVIDENCE_MAGIC.len())? != OPERATION_EVIDENCE_MAGIC {
                return Err(CodecError::InvalidMagic);
            }
            let marker = reader.u16()?;
            if marker != OPERATION_EVIDENCE_FORMAT_MARKER {
                return Err(CodecError::UnsupportedFormatMarker(marker));
            }
            let marker = reader.u16()?;
            let vocabulary_marker = terminal_psi::VocabularyMarker::new(marker)
                .ok_or(CodecError::UnsupportedVocabularyMarker(marker))?;
            let module = crate::TerminalPsiIdentity {
                vocabulary_marker,
                program_fingerprint: crate::SemanticFingerprint::from_bytes(reader.array()?),
            };
            // Each row has two u64 identities and a 32-byte fingerprint, before
            // any goal, hypotheses or proof evidence bytes. Bound allocation by
            // that minimum, just as the shared term-table decoder does.
            let count = bounded_count(reader, 8 + 8 + 32)?;
            let mut seals = Vec::with_capacity(count);
            for _ in 0..count {
                seals.push(ObligationEvidenceSeal {
                    machine: reader.id("operation evidence machine")?,
                    obligation: reader.id("operation evidence obligation")?,
                    goal: decode_proposition(reader)?,
                    assumptions: read_operation_evidence_hypotheses(reader)?,
                    axioms: read_operation_evidence_hypotheses(reader)?,
                    proof_evidence: ProofEvidence::read(reader)?,
                    fingerprint: reader.array()?,
                });
            }
            let evidence = EvidenceSeals {
                module,
                seals: EvidenceSealList::new(seals),
            };
            Ok(evidence)
        },
        encode_operation_evidence,
    )
}

fn read_operation_evidence_hypotheses(
    reader: &mut Reader<'_>,
) -> Result<Vec<Proposition>, CodecError> {
    // A proposition has at least its u32 term count and one row tag.
    let count = bounded_count(reader, 5)?;
    (0..count).map(|_| decode_proposition(reader)).collect()
}

/// Why in-memory evidence cannot be attached to the requested module or scope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvidenceSealValidationError {
    Codec(CodecError),
    ModuleIdentityMismatch,
    UnknownSelectedMachine(MachineId),
    DuplicateSeal {
        machine: MachineId,
        obligation: ObligationId,
    },
    /// No unique execution site owns this seal's obligation.
    UnownedSeal {
        machine: MachineId,
        obligation: ObligationId,
    },
    SealMismatch {
        machine: MachineId,
        site: ExecutionSite,
        obligation: ObligationId,
    },
}

impl std::fmt::Display for EvidenceSealValidationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "cannot attach obligation evidence: {self:?}")
    }
}

impl std::error::Error for EvidenceSealValidationError {}

impl From<CodecError> for EvidenceSealValidationError {
    fn from(error: CodecError) -> Self {
        Self::Codec(error)
    }
}

/// The canonical encoder checked every fingerprint in this immutable bundle.
/// A consumer still checks that each seal belongs to its module and operation.
#[derive(Clone, Debug)]
pub struct EncodedOperationEvidence {
    evidence: std::sync::Arc<EvidenceSeals>,
}

impl EncodedOperationEvidence {
    pub fn encode(evidence: std::sync::Arc<EvidenceSeals>) -> Result<(Self, Vec<u8>), CodecError> {
        let bytes = encode_operation_evidence(&evidence)?;
        Ok((Self { evidence }, bytes))
    }

    pub fn encode_into_bytes(
        evidence: std::sync::Arc<EvidenceSeals>,
        out: &mut Vec<u8>,
    ) -> Result<Self, CodecError> {
        let mut writer = Writer::with_bytes(std::mem::take(out));
        let result = encode_operation_evidence_into(&evidence, &mut writer);
        *out = writer.finish();
        result?;
        Ok(Self { evidence })
    }

    /// Rebinds an already-verified seal bundle to a new `TerminalPsiIdentity`
    /// in O(1) when both bundles share the exact immutable seal storage.
    pub fn rebind_module(&self, new_evidence: std::sync::Arc<EvidenceSeals>) -> Option<Self> {
        self.evidence
            .seals
            .shares_storage(&new_evidence.seals)
            .then_some(Self {
                evidence: new_evidence,
            })
    }

    pub fn evidence(&self) -> &std::sync::Arc<EvidenceSeals> {
        &self.evidence
    }

    pub fn validator<'module, 'seals>(
        &'seals self,
        module: &'module terminal_psi::TerminalModule,
    ) -> EvidenceSealValidator<'module, 'seals> {
        let mut validator = EvidenceSealValidator::new(module, &self.evidence.seals);
        validator.prechecked_intact = PrecheckedIntact::AllIntact;
        validator
    }

    pub fn project_for_machines(
        &self,
        identity: crate::TerminalPsiIdentity,
        module: &terminal_psi::TerminalModule,
        selected: &[MachineId],
    ) -> Result<std::sync::Arc<EvidenceSeals>, EvidenceSealValidationError> {
        let selected =
            self.evidence
                .validate_projection_scope(identity, module, selected, || {
                    EvidenceSealValidator::validate_all_seals(module, &self.evidence.seals, true)
                })?;
        Ok(EvidenceSeals::project_validated(&self.evidence, &selected))
    }
}

fn contains_machine_id(sorted_ids: &[MachineId], target: MachineId) -> bool {
    let Some(&first) = sorted_ids.first() else {
        return false;
    };
    if target <= first {
        return target == first;
    }
    let last_index = sorted_ids.len() - 1;
    let last = sorted_ids[last_index];
    if target >= last {
        return target == last;
    }
    if last_index <= 1 {
        return false;
    }
    if let Some(slot) = target
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted_ids.get(slot) == Some(&target)
    {
        return true;
    }
    if let Some(offset) = target
        .get()
        .checked_sub(first.get())
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted_ids.get(offset) == Some(&target)
    {
        return true;
    }
    sorted_ids[1..last_index].binary_search(&target).is_ok()
}

fn contains_machine_in_slice(
    sorted_machines: &[terminal_psi::TerminalMachine],
    target: MachineId,
) -> bool {
    let Some(first) = sorted_machines.first() else {
        return false;
    };
    if target <= first.id {
        return target == first.id;
    }
    let last_index = sorted_machines.len() - 1;
    let last = &sorted_machines[last_index];
    if target >= last.id {
        return target == last.id;
    }
    if last_index <= 1 {
        return false;
    }
    if let Some(slot) = target
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted_machines
            .get(slot)
            .is_some_and(|candidate| candidate.id == target)
    {
        return true;
    }
    if let Some(offset) = target
        .get()
        .checked_sub(first.id.get())
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted_machines
            .get(offset)
            .is_some_and(|candidate| candidate.id == target)
    {
        return true;
    }
    sorted_machines[1..last_index]
        .binary_search_by_key(&target, |machine| machine.id)
        .is_ok()
}

impl EvidenceSeals {
    fn validate_projection_scope(
        &self,
        module_identity: crate::TerminalPsiIdentity,
        module: &terminal_psi::TerminalModule,
        selected: &[MachineId],
        validate: impl FnOnce() -> Result<(), EvidenceSealValidationError>,
    ) -> Result<Vec<MachineId>, EvidenceSealValidationError> {
        if self.module != module_identity {
            return Err(EvidenceSealValidationError::ModuleIdentityMismatch);
        }
        validate()?;
        if selected.is_empty() {
            return Ok(Vec::new());
        }
        if module.machines.is_sorted_by_key(|machine| machine.id) {
            for &machine in selected {
                if !contains_machine_in_slice(&module.machines, machine) {
                    return Err(EvidenceSealValidationError::UnknownSelectedMachine(machine));
                }
            }
        } else {
            let mut available = module
                .machines
                .iter()
                .map(|machine| machine.id)
                .collect::<Vec<_>>();
            available.sort_unstable();
            for &machine in selected {
                if !contains_machine_id(&available, machine) {
                    return Err(EvidenceSealValidationError::UnknownSelectedMachine(machine));
                }
            }
        }
        let mut selected = selected.to_vec();
        if selected.len() > 1 {
            if !selected.is_sorted() {
                selected.sort_unstable();
            }
            selected.dedup();
        }
        Ok(selected)
    }

    fn clone_retained_seals(&self, selected: &[MachineId]) -> Vec<ObligationEvidenceSeal> {
        if self.seals.len() >= 16 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            self.seals
                .par_iter()
                .filter(|seal| contains_machine_id(selected, seal.machine))
                .cloned()
                .collect()
        } else {
            self.seals
                .iter()
                .filter(|seal| contains_machine_id(selected, seal.machine))
                .cloned()
                .collect()
        }
    }

    /// Validates the complete bundle before selecting one native machine scope.
    /// Dormant evidence must be valid too: filtering cannot hide a damaged,
    /// duplicated or foreign seal. Projection preserves the original module
    /// identity and all retained seal coordinates and fingerprints.
    pub fn project_for_machines(
        &self,
        module: &terminal_psi::TerminalModule,
        selected: &[MachineId],
    ) -> Result<Self, EvidenceSealValidationError> {
        let identity = crate::terminal_psi_identity(module)?;
        let selected = self.validate_projection_scope(identity, module, selected, || {
            EvidenceSealValidator::validate_all_seals(module, &self.seals, false)
        })?;
        let seals = if self
            .seals
            .iter()
            .all(|seal| contains_machine_id(&selected, seal.machine))
        {
            self.seals.clone()
        } else {
            EvidenceSealList::new(self.clone_retained_seals(&selected))
        };
        Ok(Self {
            module: self.module,
            seals,
        })
    }

    fn project_validated(
        evidence: &std::sync::Arc<Self>,
        selected: &[MachineId],
    ) -> std::sync::Arc<Self> {
        if evidence
            .seals
            .iter()
            .all(|seal| contains_machine_id(selected, seal.machine))
        {
            return std::sync::Arc::clone(evidence);
        }
        std::sync::Arc::new(Self {
            module: evidence.module,
            seals: EvidenceSealList::new(evidence.clone_retained_seals(selected)),
        })
    }
}

struct ExecutionEvidenceGoal {
    site: ExecutionSite,
    obligation: ObligationId,
    proposition: Option<Proposition>,
}

fn unique_by_id<T, Id: Ord>(rows: &[T], id: Id, key: impl Fn(&T) -> Id) -> Option<&T> {
    let first = rows.first()?;
    let first_key = key(first);
    if id < first_key {
        return None;
    }
    if id == first_key {
        return rows
            .get(1)
            .is_none_or(|next| key(next) != id)
            .then_some(first);
    }
    let last_index = rows.len() - 1;
    let last = &rows[last_index];
    let last_key = key(last);
    if id > last_key {
        return None;
    }
    if id == last_key {
        return (key(&rows[last_index - 1]) != id).then_some(last);
    }
    if last_index <= 1 {
        return None;
    }
    let position = 1 + rows[1..last_index].partition_point(|row| key(row) < id);
    let row = &rows[position];
    (key(row) == id && rows.get(position + 1).is_none_or(|next| key(next) != id)).then_some(row)
}

// Evidence queries share one sorted declaration roster across machines. Each
// view resolves only its result and element before checking their relation.
fn structural_types_by_id<'types, 'index>(
    types: &'types [terminal_psi::StructuralTypeDeclaration],
    index: &'index std::sync::OnceLock<Vec<&'types terminal_psi::StructuralTypeDeclaration>>,
) -> &'index [&'types terminal_psi::StructuralTypeDeclaration] {
    index.get_or_init(|| {
        let mut rows = types.iter().collect::<Vec<_>>();
        if rows.len() > 1 && !rows.is_sorted_by_key(|row| row.id) {
            rows.sort_unstable_by_key(|row| row.id);
        }
        rows
    })
}

fn machine_place_types(
    machine: &terminal_psi::TerminalMachine,
) -> Vec<(PlaceId, Option<StructuralTypeId>)> {
    let mut parameters = machine
        .structural_parameters
        .iter()
        .map(|parameter| {
            (
                parameter.place,
                StructuralPlaceKind::Parameter {
                    position: parameter.position,
                },
                Some(parameter.structural_type),
            )
        })
        .collect::<Vec<_>>();
    for block in &machine.blocks {
        parameters.extend(block.structural_parameters.iter().enumerate().map(
            |(position, parameter)| {
                (
                    parameter.place,
                    StructuralPlaceKind::BlockParameter {
                        block: block.id,
                        position: parameter.position,
                    },
                    (usize::try_from(parameter.position).ok() == Some(position))
                        .then_some(parameter.structural_type),
                )
            },
        ));
    }
    if parameters.len() > 1 && !parameters.is_sorted_by_key(|(place, _, _)| *place) {
        parameters.sort_unstable_by_key(|(place, _, _)| *place);
    }
    let mut places = machine
        .structural_places
        .iter()
        .map(|place| {
            let declaration = match place.kind {
                StructuralPlaceKind::Parameter { .. }
                | StructuralPlaceKind::BlockParameter { .. } => {
                    unique_by_id(&parameters, place.id, |(id, _, _)| *id)
                        .filter(|(_, kind, _)| *kind == place.kind)
                        .and_then(|(_, _, ty)| *ty)
                }
                StructuralPlaceKind::Result => machine
                    .result
                    .structural()
                    .filter(|result| result.place == place.id)
                    .map(|result| result.structural_type),
                StructuralPlaceKind::OperationResult { .. }
                | StructuralPlaceKind::ByteSequenceLiteral { .. }
                | StructuralPlaceKind::ProviderAttachment { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. } => {
                    place.kind.produced_structural_type()
                }
            };
            (place.id, declaration)
        })
        .collect::<Vec<_>>();
    if places.len() > 1 && !places.is_sorted_by_key(|(place, _)| *place) {
        places.sort_unstable_by_key(|(place, _)| *place);
    }
    places
}

/// The receiving-range goal of a restricted primitive store: the destination
/// parameter's, or else the initialized local's, declared qualifications
/// select the restriction that the stored value must meet.
fn primitive_store_range_goal(
    machine: &terminal_psi::TerminalMachine,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    structural_domains: &[terminal_psi::StructuralDomainDeclaration],
    destination: PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
    value: semantic_vocabulary::ValueId,
) -> Option<Proposition> {
    let (root, whole, projected, additional) =
        if let Some(parameter) = machine.structural_parameter(destination) {
            (
                parameter.structural_type,
                parameter.qualifications.as_slice(),
                parameter.projected_qualifications.as_slice(),
                parameter.additional_input_qualifications.as_slice(),
            )
        } else {
            let result = machine
                .operations()
                .filter_map(|producer| producer.result.structural())
                .find(|result| result.place == destination)?;
            (
                result.structural_type,
                result.qualifications.as_slice(),
                result.projected_qualifications.as_slice(),
                result.additional_input_qualifications.as_slice(),
            )
        };
    let restriction = terminal_semantics::primitive_store_restriction(
        structural_types.iter(),
        structural_domains.iter(),
        root,
        whole,
        projected,
        additional,
        path,
    )??;
    terminal_semantics::scalar_field_requirement(&restriction, value)
}

struct MachineEvidenceGoals<'module> {
    machine: &'module terminal_psi::TerminalMachine,
    sites: Vec<ExecutionSite>, // Sorted execution sites (operations + blocks) in `machine`.
    goals: Vec<ExecutionEvidenceGoal>, // Sorted by `obligation`; `proposition: None` marks a malformed path that still claims ownership.
}

impl<'module> MachineEvidenceGoals<'module> {
    fn new(
        machine: &'module terminal_psi::TerminalMachine,
        module: &'module terminal_psi::TerminalModule,
        indexed_types: &std::sync::OnceLock<Vec<&'module terminal_psi::StructuralTypeDeclaration>>,
    ) -> Self {
        let structural_types = &module.types.structural_types;
        let structural_domains = &module.types.structural_domains;
        let scalar_applications = &module.scalars.scalar_applications;
        let types = terminal_semantics::SortedValueTypes::new(
            crate::foundation_validation::values(machine)
                .map(|value| (value.id, value.scalar_type))
                .collect(),
        );
        let site_count = machine.blocks.len()
            + machine
                .blocks
                .iter()
                .map(|block| block.operations.len())
                .sum::<usize>();
        let mut sites = Vec::with_capacity(site_count);
        let mut goals = Vec::new();
        let mut places = None;
        for operation in machine.operations() {
            let site = ExecutionSite::Operation(operation.id);
            sites.push(site);
            if let Some(types) = &types
                && let Ok(Some((obligation, proposition))) =
                    terminal_semantics::operation_safety_goal(operation, types)
            {
                goals.push(ExecutionEvidenceGoal {
                    site,
                    obligation,
                    proposition: Some(proposition),
                });
            }
            if let terminal_psi::OperationKind::EstablishReference {
                source,
                storage:
                    Some(terminal_psi::ReferenceStorageView {
                        window_end: Some((_, obligation)),
                        ..
                    }),
            } = &operation.kind
            {
                use terminal_semantics::ValueTypes;
                let proposition = (|| {
                    let places = places.get_or_insert_with(|| machine_place_types(machine));
                    let root = unique_by_id(places, source.place, |(place, _)| *place)?.1?;
                    let types = types.as_ref()?;
                    terminal_semantics::reference_byte_window_goal(module, root, operation, |id| {
                        types.value_type(id)
                    })
                    .ok()
                    .map(|(_, goal)| goal)
                })();
                goals.push(ExecutionEvidenceGoal {
                    site,
                    obligation: *obligation,
                    proposition,
                });
            }
            // A shared whole-representation view owns its converted-count
            // goal, which needs the source collection's element layout and an
            // authenticated u64 count measurement.
            if let terminal_psi::OperationKind::EstablishElementView {
                source,
                element,
                region:
                    region @ terminal_psi::ElementViewRegion::WholeRepresentation {
                        source_length,
                        obligation,
                    },
                ..
            } = &operation.kind
            {
                let proposition = (|| {
                    use terminal_semantics::ValueTypes;
                    let count = semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            64,
                        )
                        .ok()?,
                    );
                    if types.as_ref()?.value_type(*source_length) != Some(count) {
                        return None;
                    }
                    let declarations = structural_types_by_id(structural_types, indexed_types);
                    let result = operation.result.as_structural()?;
                    let result_type =
                        *unique_by_id(declarations, result.structural_type, |row| row.id)?;
                    let element_type = *unique_by_id(declarations, *element, |row| row.id)?;
                    terminal_semantics::collection_backing(
                        [result_type, element_type].into_iter(),
                        result_type.id,
                        element_type.id,
                    )?;
                    let places = places.get_or_insert_with(|| machine_place_types(machine));
                    let root = unique_by_id(places, source.place, |(place, _)| *place)?.1?;
                    let collection = terminal_semantics::runtime_structural_path_tip(
                        structural_types.iter(),
                        root,
                        &source.path,
                    )?;
                    terminal_semantics::whole_representation_region_goal(
                        structural_types.iter(),
                        &collection.shape,
                        *element,
                        *region,
                        source.access,
                    )
                })();
                goals.push(ExecutionEvidenceGoal {
                    site,
                    obligation: *obligation,
                    proposition,
                });
            }
            // A primitive store into a restricted scalar owes the receiving
            // range, stated over the stored value exactly as the checker
            // formed it from the destination's declared qualifications.
            if let terminal_psi::OperationKind::WriteOnlyPrimitiveStore {
                destination,
                path,
                value,
                range_obligation: Some(obligation),
            } = &operation.kind
            {
                goals.push(ExecutionEvidenceGoal {
                    site,
                    obligation: *obligation,
                    proposition: primitive_store_range_goal(
                        machine,
                        structural_types,
                        structural_domains,
                        *destination,
                        path,
                        *value,
                    ),
                });
            }
        }
        sites.extend(
            machine
                .blocks
                .iter()
                .map(|block| ExecutionSite::Block(block.id)),
        );
        // These reads execute at their owner's exact point. In particular a
        // discriminator is read once before selecting any outgoing case edge.
        let projections =
            machine
                .blocks
                .iter()
                .flat_map(|block| {
                    block
                        .operations
                        .iter()
                        .enumerate()
                        .flat_map(move |(position, operation)| {
                            operation.kind.structural_projections().into_iter().map(
                                move |projection| {
                                    (
                                        ExecutionSite::Operation(operation.id),
                                        &block.operations[..position],
                                        projection,
                                    )
                                },
                            )
                        })
                })
                .chain(machine.blocks.iter().flat_map(|block| {
                    block
                        .terminator
                        .storage_uses()
                        .into_iter()
                        .map(move |projection| {
                            (
                                ExecutionSite::Block(block.id),
                                block.operations.as_slice(),
                                projection,
                            )
                        })
                }));
        for (site, preceding, projection) in projections {
            let mut indices = projection
                .path
                .iter()
                .filter_map(terminal_psi::StructuralPathSegment::runtime_index)
                .peekable();
            if indices.peek().is_none() {
                continue;
            }
            let first = goals.len();
            let places = places.get_or_insert_with(|| machine_place_types(machine));
            let root =
                unique_by_id(places, projection.root, |(place, _)| *place).and_then(|(_, ty)| *ty);
            let valid = root.zip(types.as_ref()).is_some_and(|(root, types)| {
                let indexed_types = structural_types_by_id(structural_types, indexed_types);
                terminal_semantics::visit_runtime_index_goals(
                    structural_types.iter(),
                    |id| unique_by_id(indexed_types, id, |row| row.id).copied(),
                    root,
                    projection.path,
                    types,
                    |application| {
                        scalar_applications
                            .declaration(application)
                            .and_then(|declaration| declaration.scalar_type())
                    },
                    |prefix| {
                        terminal_semantics::preceding_collection_length(
                            preceding,
                            projection.root,
                            prefix,
                            terminal_semantics::runtime_structural_field(
                                structural_types.iter(),
                                root,
                                prefix,
                            )
                            .map(|field| field.id),
                        )
                    },
                    |obligation, proposition| {
                        goals.push(ExecutionEvidenceGoal {
                            site,
                            obligation,
                            proposition: Some(proposition),
                        })
                    },
                )
                .is_ok()
            });
            if !valid {
                // A malformed path cannot corroborate a seal or disappear
                // as a competing owner of the same obligation.
                goals.truncate(first);
                goals.extend(indices.map(|(_, obligation)| ExecutionEvidenceGoal {
                    site,
                    obligation,
                    proposition: None,
                }));
            }
        }
        if sites.len() > 1 && !sites.is_sorted() {
            sites.sort_unstable();
        }
        if goals.len() > 1 && !goals.is_sorted_by_key(|row| row.obligation) {
            goals.sort_unstable_by_key(|row| row.obligation);
        }
        Self {
            machine,
            sites,
            goals,
        }
    }

    fn names_one_site(&self, site: ExecutionSite) -> bool {
        unique_by_id(&self.sites, site, |site| *site).is_some()
    }

    fn obligation(&self, obligation: ObligationId) -> Option<&ExecutionEvidenceGoal> {
        unique_by_id(&self.goals, obligation, |row| row.obligation)
    }
}

enum PrecheckedIntact {
    Unchecked,
    AllIntact,
    PerSeal(Vec<Option<bool>>),
}

enum SealGroup<'a> {
    Range(std::ops::Range<usize>),
    Indices(&'a [usize]),
}

/// Borrows seals and their original semantic module. Goal reconstruction is
/// shared by whole-bundle projection and receiving operation-fact attachment.
/// This checks correspondence and fingerprints, never kernel derivations.
///
/// Construction indexes the operation goals once per machine with evidence. A
/// receiver may validate only its consumed seals and retain its own unmatched
/// seal refusal; projection must call `validate_all` before dropping any row.
pub struct EvidenceSealValidator<'module, 'seals> {
    seals: &'seals [ObligationEvidenceSeal],
    /// Empty when `seals` is already sorted by `(machine, obligation)` (identity order).
    order: Vec<usize>,
    machines: Vec<MachineEvidenceGoals<'module>>, // Sorted by `machine.id`; built only for machines referenced by `seals`.
    prechecked_intact: PrecheckedIntact, // Avoids re-hashing seals already verified at encode or `precheck_intact`.
}

impl<'module, 'seals> EvidenceSealValidator<'module, 'seals> {
    pub fn new(
        module: &'module terminal_psi::TerminalModule,
        seals: &'seals [ObligationEvidenceSeal],
    ) -> Self {
        if seals.is_empty() {
            return Self {
                seals,
                order: Vec::new(),
                machines: Vec::new(),
                prechecked_intact: PrecheckedIntact::Unchecked,
            };
        }
        let seals_sorted = seals.is_sorted_by_key(|seal| (seal.machine, seal.obligation));
        let order = if seals_sorted {
            Vec::new()
        } else {
            let mut order = (0..seals.len()).collect::<Vec<_>>();
            order.sort_unstable_by_key(|&position| {
                let seal = &seals[position];
                (seal.machine, seal.obligation, position)
            });
            order
        };
        let mut selected = Vec::new();
        if order.is_empty() {
            for seal in seals {
                if selected.last() != Some(&seal.machine) {
                    selected.push(seal.machine);
                }
            }
        } else {
            for &position in &order {
                let machine = seals[position].machine;
                if selected.last() != Some(&machine) {
                    selected.push(machine);
                }
            }
        }
        let indexed_types = std::sync::OnceLock::new();
        let selected_machines = module
            .machines
            .iter()
            .filter(|machine| contains_machine_id(&selected, machine.id))
            .collect::<Vec<_>>();
        let build = |machine: &'module terminal_psi::TerminalMachine| {
            MachineEvidenceGoals::new(machine, module, &indexed_types)
        };
        let mut machines: Vec<_> =
            if selected_machines.len() > 1 && worker_budget::current_workers() > 1 {
                use worker_budget::prelude::*;
                selected_machines.into_par_iter().map(build).collect()
            } else {
                selected_machines.into_iter().map(build).collect()
            };
        if machines.len() > 1 && !machines.is_sorted_by_key(|row| row.machine.id) {
            machines.sort_unstable_by_key(|row| row.machine.id);
        }
        Self {
            seals,
            order,
            machines,
            prechecked_intact: PrecheckedIntact::Unchecked,
        }
    }

    /// Precomputes `ObligationEvidenceSeal::intact` across seals in parallel so
    /// single-machine consumers with many obligations do not re-encode and hash
    /// every seal sequentially on one thread. Error precedence is preserved by
    /// deferring any codec failure to the site that queries that seal.
    pub fn precheck_intact(&mut self) {
        if !matches!(self.prechecked_intact, PrecheckedIntact::Unchecked)
            || self.seals.len() < 16
            || worker_budget::current_workers() <= 1
        {
            return;
        }
        use worker_budget::prelude::*;
        let results = self
            .seals
            .par_iter()
            .map(|seal| seal.intact().ok())
            .collect();
        self.prechecked_intact = PrecheckedIntact::PerSeal(results);
    }

    fn machine(&self, machine: MachineId) -> Option<&MachineEvidenceGoals<'module>> {
        unique_by_id(&self.machines, machine, |row| row.machine.id)
    }

    /// Validates every seal against `module` without retaining
    /// `MachineEvidenceGoals` across all machines simultaneously.
    pub fn validate_all_seals(
        module: &terminal_psi::TerminalModule,
        seals: &[ObligationEvidenceSeal],
        already_intact: bool,
    ) -> Result<(), EvidenceSealValidationError> {
        if seals.is_empty() {
            return Ok(());
        }
        let seals_sorted = seals.is_sorted_by_key(|seal| (seal.machine, seal.obligation));
        let order = if seals_sorted {
            for pair in seals.windows(2) {
                if (pair[0].machine, pair[0].obligation) == (pair[1].machine, pair[1].obligation) {
                    return Err(EvidenceSealValidationError::DuplicateSeal {
                        machine: pair[0].machine,
                        obligation: pair[0].obligation,
                    });
                }
            }
            Vec::new()
        } else {
            let mut order = (0..seals.len()).collect::<Vec<_>>();
            order.sort_unstable_by_key(|&position| {
                let seal = &seals[position];
                (seal.machine, seal.obligation, position)
            });
            for pair in order.windows(2) {
                let first = &seals[pair[0]];
                let second = &seals[pair[1]];
                if (first.machine, first.obligation) == (second.machine, second.obligation) {
                    return Err(EvidenceSealValidationError::DuplicateSeal {
                        machine: first.machine,
                        obligation: first.obligation,
                    });
                }
            }
            order
        };
        let machines_sorted = module.machines.is_sorted_by_key(|machine| machine.id);
        let sorted_machines: Vec<&terminal_psi::TerminalMachine> = if machines_sorted {
            Vec::new()
        } else {
            let mut machines: Vec<_> = module.machines.iter().collect();
            machines.sort_unstable_by_key(|machine| machine.id);
            machines
        };
        let indexed_types = std::sync::OnceLock::new();
        let mut groups = Vec::new();
        if order.is_empty() {
            let mut start = 0;
            while start < seals.len() {
                let machine = seals[start].machine;
                let mut end = start + 1;
                while end < seals.len() && seals[end].machine == machine {
                    end += 1;
                }
                groups.push((machine, SealGroup::Range(start..end)));
                start = end;
            }
        } else {
            let mut start = 0;
            while start < order.len() {
                let machine = seals[order[start]].machine;
                let mut end = start + 1;
                while end < order.len() && seals[order[end]].machine == machine {
                    end += 1;
                }
                groups.push((machine, SealGroup::Indices(&order[start..end])));
                start = end;
            }
        }
        let workers = worker_budget::current_workers();
        let prechecked_intact: Option<Vec<Result<bool, CodecError>>> =
            if !already_intact && seals.len() >= 16 && workers > 1 {
                use worker_budget::prelude::*;
                let ranges = weighted_seal_ranges(seals, workers);
                let chunk_results: Vec<Vec<Result<bool, CodecError>>> = ranges
                    .into_par_iter()
                    .map(|(range, _)| {
                        seals[range]
                            .iter()
                            .map(ObligationEvidenceSeal::intact)
                            .collect()
                    })
                    .collect();
                let mut flat = Vec::with_capacity(seals.len());
                for chunk in chunk_results {
                    flat.extend(chunk);
                }
                Some(flat)
            } else {
                None
            };
        let validate_group = |(machine_id, group): (MachineId, SealGroup<'_>)| -> Option<(usize, EvidenceSealValidationError)> {
            let lowered = if machines_sorted {
                unique_by_id(&module.machines, machine_id, |m| m.id)
            } else {
                unique_by_id(&sorted_machines, machine_id, |m| m.id).copied()
            };
            let Some(lowered) = lowered else {
                let first_pos = match group {
                    SealGroup::Range(range) => range.start,
                    SealGroup::Indices(positions) => {
                        positions.iter().copied().min().expect("nonempty group")
                    }
                };
                let seal = &seals[first_pos];
                return Some((
                    first_pos,
                    EvidenceSealValidationError::UnownedSeal {
                        machine: seal.machine,
                        obligation: seal.obligation,
                    },
                ));
            };
            let goals = MachineEvidenceGoals::new(lowered, module, &indexed_types);
            let mut best_error: Option<(usize, EvidenceSealValidationError)> = None;
            let mut check_position = |position: usize| {
                if best_error
                    .as_ref()
                    .is_some_and(|(best_pos, _)| *best_pos <= position)
                {
                    return;
                }
                let seal = &seals[position];
                let Some(goal) = goals.obligation(seal.obligation) else {
                    best_error = Some((
                        position,
                        EvidenceSealValidationError::UnownedSeal {
                            machine: seal.machine,
                            obligation: seal.obligation,
                        },
                    ));
                    return;
                };
                let site = goal.site;
                let intact = if already_intact {
                    true
                } else if let Some(cached) = &prechecked_intact {
                    match &cached[position] {
                        Ok(intact) => *intact,
                        Err(err) => {
                            best_error = Some((position, err.clone().into()));
                            return;
                        }
                    }
                } else {
                    match seal.intact() {
                        Ok(intact) => intact,
                        Err(err) => {
                            best_error = Some((position, err.into()));
                            return;
                        }
                    }
                };
                if !goals.names_one_site(site)
                    || goal.proposition.as_ref() != Some(&seal.goal)
                    || !intact
                {
                    best_error = Some((
                        position,
                        EvidenceSealValidationError::SealMismatch {
                            machine: seal.machine,
                            site,
                            obligation: seal.obligation,
                        },
                    ));
                }
            };
            match group {
                SealGroup::Range(range) => {
                    for position in range {
                        check_position(position);
                    }
                }
                SealGroup::Indices(positions) => {
                    for &position in positions {
                        check_position(position);
                    }
                }
            }
            best_error
        };
        let first_error = if groups.len() > 1 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            groups
                .into_par_iter()
                .filter_map(validate_group)
                .min_by_key(|(pos, _)| *pos)
        } else {
            groups
                .into_iter()
                .filter_map(validate_group)
                .min_by_key(|(pos, _)| *pos)
        };
        if let Some((_, error)) = first_error {
            return Err(error);
        }
        Ok(())
    }

    pub fn validate_all(&self) -> Result<(), EvidenceSealValidationError> {
        if self.order.is_empty() {
            for pair in self.seals.windows(2) {
                if (pair[0].machine, pair[0].obligation) == (pair[1].machine, pair[1].obligation) {
                    return Err(EvidenceSealValidationError::DuplicateSeal {
                        machine: pair[0].machine,
                        obligation: pair[0].obligation,
                    });
                }
            }
        } else {
            for pair in self.order.windows(2) {
                let first = &self.seals[pair[0]];
                let second = &self.seals[pair[1]];
                if (first.machine, first.obligation) == (second.machine, second.obligation) {
                    return Err(EvidenceSealValidationError::DuplicateSeal {
                        machine: first.machine,
                        obligation: first.obligation,
                    });
                }
            }
        }
        let check_one = |position: usize, seal: &ObligationEvidenceSeal| {
            let site = self
                .machine(seal.machine)
                .and_then(|machine| machine.obligation(seal.obligation))
                .map(|goal| goal.site)
                .ok_or(EvidenceSealValidationError::UnownedSeal {
                    machine: seal.machine,
                    obligation: seal.obligation,
                })?;
            self.validate_at(position, site).map(|_| ())
        };
        if self.seals.len() >= 64 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            if let Some(error) = self
                .seals
                .par_iter()
                .enumerate()
                .find_map_first(|(position, seal)| check_one(position, seal).err())
            {
                return Err(error);
            }
        } else {
            for (position, seal) in self.seals.iter().enumerate() {
                check_one(position, seal)?;
            }
        }
        Ok(())
    }

    /// Returns the original seal index and fingerprint, or absence when this
    /// operation has no seal. The caller still accounts for every consumed
    /// seal, so a duplicate or otherwise unconsumed row cannot disappear.
    pub fn fingerprint(
        &self,
        machine: MachineId,
        site: impl Into<ExecutionSite>,
        obligation: ObligationId,
    ) -> Result<Option<(usize, [u8; 32])>, EvidenceSealValidationError> {
        if self.seals.is_empty() {
            return Ok(None);
        }
        let site = site.into();
        let coordinate = (machine, obligation);
        let position = if self.order.is_empty() {
            let first_coord = (self.seals[0].machine, self.seals[0].obligation);
            if coordinate < first_coord {
                return Ok(None);
            }
            if coordinate == first_coord {
                0
            } else {
                let last_index = self.seals.len() - 1;
                let last_coord = (
                    self.seals[last_index].machine,
                    self.seals[last_index].obligation,
                );
                if coordinate > last_coord {
                    return Ok(None);
                }
                if coordinate == last_coord {
                    let prev_seal = &self.seals[last_index - 1];
                    if (prev_seal.machine, prev_seal.obligation) < coordinate {
                        last_index
                    } else {
                        1 + self.seals[1..last_index]
                            .partition_point(|seal| (seal.machine, seal.obligation) < coordinate)
                    }
                } else if last_index <= 1 {
                    return Ok(None);
                } else {
                    let candidate_pos = 1 + self.seals[1..last_index]
                        .partition_point(|seal| (seal.machine, seal.obligation) < coordinate);
                    let seal = &self.seals[candidate_pos];
                    if (seal.machine, seal.obligation) != coordinate {
                        return Ok(None);
                    }
                    candidate_pos
                }
            }
        } else {
            let first_pos = self.order[0];
            let first_seal = &self.seals[first_pos];
            let first_coord = (first_seal.machine, first_seal.obligation);
            if coordinate < first_coord {
                return Ok(None);
            }
            if coordinate == first_coord {
                first_pos
            } else {
                let last_index = self.order.len() - 1;
                let last_pos = self.order[last_index];
                let last_seal = &self.seals[last_pos];
                let last_coord = (last_seal.machine, last_seal.obligation);
                if coordinate > last_coord {
                    return Ok(None);
                }
                if coordinate == last_coord {
                    let prev_seal = &self.seals[self.order[last_index - 1]];
                    if (prev_seal.machine, prev_seal.obligation) < coordinate {
                        last_pos
                    } else {
                        let ordered = 1 + self.order[1..last_index].partition_point(|&position| {
                            let seal = &self.seals[position];
                            (seal.machine, seal.obligation) < coordinate
                        });
                        self.order[ordered]
                    }
                } else if last_index <= 1 {
                    return Ok(None);
                } else {
                    let ordered = 1 + self.order[1..last_index].partition_point(|&position| {
                        let seal = &self.seals[position];
                        (seal.machine, seal.obligation) < coordinate
                    });
                    let candidate_pos = self.order[ordered];
                    let seal = &self.seals[candidate_pos];
                    if (seal.machine, seal.obligation) != coordinate {
                        return Ok(None);
                    }
                    candidate_pos
                }
            }
        };
        self.validate_at(position, site)
            .map(|fingerprint| Some((position, fingerprint)))
    }

    fn validate_at(
        &self,
        position: usize,
        site: ExecutionSite,
    ) -> Result<[u8; 32], EvidenceSealValidationError> {
        let seal = &self.seals[position];
        let mismatch = || EvidenceSealValidationError::SealMismatch {
            machine: seal.machine,
            site,
            obligation: seal.obligation,
        };
        let machine = self.machine(seal.machine).ok_or_else(mismatch)?;
        let goal = machine.obligation(seal.obligation).ok_or_else(mismatch)?;
        let intact = match &self.prechecked_intact {
            PrecheckedIntact::AllIntact => true,
            PrecheckedIntact::PerSeal(cached) => match cached[position] {
                Some(intact) => intact,
                None => seal.intact()?,
            },
            PrecheckedIntact::Unchecked => seal.intact()?,
        };
        if goal.site != site
            || !machine.names_one_site(site)
            || goal.proposition.as_ref() != Some(&seal.goal)
            || !intact
        {
            return Err(mismatch());
        }
        Ok(seal.fingerprint)
    }
}

pub(crate) use psi_callable_encoding::proof_evidence::ProofEvidence;
pub use psi_callable_encoding::proof_evidence::canonical_proof_evidence_bytes;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod projection_tests;

#[cfg(test)]
mod precheck_tests {
    use super::*;
    use semantic_vocabulary::{
        ContractId, EvidenceIdentity, IntegerSign, IntegerType, IntegerValue, ScalarType, ValueId,
    };
    use terminal_psi::{
        Operation, OperationKind, OperationResult, ProofNode, ProofRule, TerminalModule,
        ValueDeclaration,
    };

    #[test]
    fn parallel_intact_precheck_matches_on_demand_validation_for_valid_and_tampered_seals() {
        let machine = MachineId::new(1).unwrap();
        let mut module = TerminalModule::for_entry(machine);
        let scalar_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let mut body = crate::semantic_module::entry_tests::unit_machine(machine);
        body.declaration = None;
        body.contract.id = ContractId::new(1).unwrap();
        let mut operations = Vec::new();
        let mut next_value_id = 1_u64;
        let mut next_operation_id = 1_u64;
        let mut obligations = Vec::new();
        for obligation_index in 1..=20_u64 {
            let left_operand = ValueDeclaration {
                id: ValueId::new(next_value_id).unwrap(),
                scalar_type,
                qualifications: Default::default(),
            };
            next_value_id += 1;
            let right_operand = ValueDeclaration {
                id: ValueId::new(next_value_id).unwrap(),
                scalar_type,
                qualifications: Default::default(),
            };
            next_value_id += 1;
            let addition_result = ValueDeclaration {
                id: ValueId::new(next_value_id).unwrap(),
                scalar_type,
                qualifications: Default::default(),
            };
            next_value_id += 1;
            let obligation_id = ObligationId::new(obligation_index).unwrap();
            let addition_operation_id = OperationId::new(next_operation_id + 2).unwrap();
            operations.push(Operation::unsuspended(
                OperationId::new(next_operation_id).unwrap(),
                OperationResult::Scalar(left_operand),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(obligation_index.into()),
                },
            ));
            operations.push(Operation::unsuspended(
                OperationId::new(next_operation_id + 1).unwrap(),
                OperationResult::Scalar(right_operand),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(1),
                },
            ));
            operations.push(Operation::unsuspended(
                addition_operation_id,
                OperationResult::Scalar(addition_result),
                OperationKind::ExactIntegerAdd {
                    left: left_operand.id,
                    right: right_operand.id,
                    obligation: obligation_id,
                },
            ));
            next_operation_id += 3;
            obligations.push((addition_operation_id, obligation_id));
        }
        body.blocks[0].operations = operations;
        let goals = MachineEvidenceGoals::new(&body, &module, &std::sync::OnceLock::new());
        let mut seals = Vec::new();
        for &(_, obligation_id) in &obligations {
            let goal = goals
                .obligation(obligation_id)
                .unwrap()
                .proposition
                .clone()
                .unwrap();
            seals.push(
                ObligationEvidenceSeal::seal(
                    machine,
                    obligation_id,
                    goal.clone(),
                    vec![goal.clone()],
                    Vec::new(),
                    ProofEvidenceEnvelope {
                        identity: EvidenceIdentity::new(obligation_id.get()).unwrap(),
                        proof_system_marker: terminal_psi::ProofSystemMarker::CURRENT,
                        proof: ProofNode {
                            conclusion: goal,
                            rule: ProofRule::Assumption { index: 0 },
                        },
                    },
                )
                .unwrap(),
            );
        }
        module.machines.push(body);

        let mut prechecked = EvidenceSealValidator::new(&module, &seals);
        assert!(prechecked.order.is_empty());
        prechecked.precheck_intact();
        assert_eq!(prechecked.validate_all(), Ok(()));
        assert_eq!(
            EvidenceSealValidator::validate_all_seals(&module, &seals, false),
            Ok(())
        );
        for (obligation_index, &(operation_id, obligation_id)) in obligations.iter().enumerate() {
            let actual_fingerprint = prechecked
                .fingerprint(
                    machine,
                    ExecutionSite::Operation(operation_id),
                    obligation_id,
                )
                .unwrap();
            assert_eq!(
                actual_fingerprint,
                Some((obligation_index, seals[obligation_index].fingerprint))
            );
        }

        // EncodedOperationEvidence::validator uses zero-alloc AllIntact cache and matches sorted lookup.
        let bundle =
            std::sync::Arc::new(EvidenceSeals::for_module(&module, seals.clone()).unwrap());
        let (encoded, _bytes) = EncodedOperationEvidence::encode(bundle).unwrap();
        let encoded_validator = encoded.validator(&module);
        assert!(matches!(
            encoded_validator.prechecked_intact,
            PrecheckedIntact::AllIntact
        ));
        assert!(encoded_validator.order.is_empty());
        assert_eq!(encoded_validator.validate_all(), Ok(()));

        // Reversed (unsorted) seals populate `order` and agree with sorted fast path.
        let mut reversed_seals = seals.clone();
        reversed_seals.reverse();
        let unsorted = EvidenceSealValidator::new(&module, &reversed_seals);
        assert_eq!(unsorted.order.len(), reversed_seals.len());
        assert_eq!(unsorted.validate_all(), Ok(()));
        assert_eq!(
            EvidenceSealValidator::validate_all_seals(&module, &reversed_seals, false),
            Ok(())
        );
        for (obligation_index, &(operation_id, obligation_id)) in obligations.iter().enumerate() {
            let expected_rev_index = seals.len() - 1 - obligation_index;
            assert_eq!(
                unsorted
                    .fingerprint(
                        machine,
                        ExecutionSite::Operation(operation_id),
                        obligation_id,
                    )
                    .unwrap(),
                Some((expected_rev_index, seals[obligation_index].fingerprint))
            );
        }

        // Duplicate seal on sorted fast path fails closed with DuplicateSeal.
        let mut dup_sorted = seals.clone();
        dup_sorted.push(seals.last().unwrap().clone());
        let dup_validator = EvidenceSealValidator::new(&module, &dup_sorted);
        assert!(dup_validator.order.is_empty());
        assert_eq!(
            dup_validator.validate_all(),
            Err(EvidenceSealValidationError::DuplicateSeal {
                machine,
                obligation: obligations.last().unwrap().1,
            })
        );
        assert_eq!(
            EvidenceSealValidator::validate_all_seals(&module, &dup_sorted, false),
            Err(EvidenceSealValidationError::DuplicateSeal {
                machine,
                obligation: obligations.last().unwrap().1,
            })
        );

        // Tampering with one seal's fingerprint must still fail with SealMismatch
        // when prechecked, without breaking valid sibling seals.
        seals[17].fingerprint[0] ^= 0xff;
        let mut tampered = EvidenceSealValidator::new(&module, &seals);
        tampered.precheck_intact();
        assert!(
            tampered
                .fingerprint(
                    machine,
                    ExecutionSite::Operation(obligations[0].0),
                    obligations[0].1,
                )
                .is_ok()
        );
        assert_eq!(
            tampered.fingerprint(
                machine,
                ExecutionSite::Operation(obligations[17].0),
                obligations[17].1,
            ),
            Err(EvidenceSealValidationError::SealMismatch {
                machine,
                site: ExecutionSite::Operation(obligations[17].0),
                obligation: obligations[17].1,
            })
        );
    }

    #[test]
    fn weighted_encoding_matches_serial_and_copy_on_write_isolates_mutations() {
        use semantic_vocabulary::{IntegerSign, IntegerType, ScalarTerm, ScalarType, ValueId};
        use terminal_psi::{ProofNode, ProofRule};

        let machine = MachineId::new(1).unwrap();
        let make_seal = |seal_index: u64, assumption_count: usize| -> ObligationEvidenceSeal {
            let obligation_id = ObligationId::new(seal_index + 1).unwrap();
            let assumption_type =
                ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
            let mut assumptions = Vec::with_capacity(assumption_count);
            for assumption_index in 0..assumption_count {
                let assumption_value = ScalarTerm::Value {
                    id: ValueId::new(assumption_index as u64 + 1).unwrap(),
                    scalar_type: assumption_type,
                };
                assumptions.push(Proposition::Equal(
                    assumption_value.clone(),
                    assumption_value,
                ));
            }
            let goal = assumptions.first().cloned().unwrap_or(Proposition::Truth);
            ObligationEvidenceSeal::seal(
                machine,
                obligation_id,
                goal.clone(),
                assumptions,
                Vec::new(),
                ProofEvidenceEnvelope {
                    identity: EvidenceIdentity::new(seal_index + 1).unwrap(),
                    proof_system_marker: terminal_psi::ProofSystemMarker::CURRENT,
                    proof: ProofNode {
                        conclusion: goal,
                        rule: ProofRule::Assumption { index: 0 },
                    },
                },
            )
            .unwrap()
        };

        // Skewed workload: 20 small seals + 8 heavy seals with 40 assumptions each.
        let mut seals = Vec::new();
        for seal_index in 0..20u64 {
            seals.push(make_seal(seal_index, 1));
        }
        for seal_index in 20..28u64 {
            seals.push(make_seal(seal_index, 40));
        }
        let module = TerminalModule::for_entry(machine);
        let evidence = EvidenceSeals::for_module(&module, seals).unwrap();

        // Clone shares backing Arc; mutating the clone detaches via copy-on-write.
        let mut cloned = evidence.clone();
        assert!(evidence.seals.ptr_eq(&cloned.seals));
        cloned.seals[0].fingerprint[0] ^= 1;
        assert!(!evidence.seals.ptr_eq(&cloned.seals));
        assert!(encode_operation_evidence(&cloned).is_err());

        // Weighted parallel encoding matches serial encoding byte-for-byte.
        let serial_bytes = encode_operation_evidence(&evidence).unwrap();
        let budget = worker_budget::ExecutionBudget::with_workers(4).unwrap();
        let parallel_bytes = budget.run(|| encode_operation_evidence(&evidence).unwrap());
        assert_eq!(parallel_bytes, serial_bytes);
        let decoded = decode_operation_evidence(&parallel_bytes).unwrap();
        assert_eq!(decoded, evidence);

        // Negative twin in parallel: tampering one heavy seal rejects encoding.
        let mut tampered = evidence.clone();
        tampered.seals[25].fingerprint[31] ^= 0x80;
        let tampered_result = budget.run(|| encode_operation_evidence(&tampered));
        assert!(tampered_result.is_err());
    }

    #[test]
    fn stage06_obligation_evidence_digest_is_deterministic_non_zero_and_sensitive() {
        use semantic_vocabulary::EvidenceIdentity;
        use terminal_psi::{ProofNode, ProofRule};

        let machine = MachineId::new(1).unwrap();
        let obligation_one = ObligationId::new(1).unwrap();
        let obligation_two = ObligationId::new(2).unwrap();
        let proof_one = ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(1).unwrap(),
            proof_system_marker: terminal_psi::ProofSystemMarker::CURRENT,
            proof: ProofNode {
                conclusion: Proposition::Truth,
                rule: ProofRule::Assumption { index: 0 },
            },
        };
        let digest_one = stage06_obligation_evidence_digest(
            machine,
            obligation_one,
            &Proposition::Truth,
            &proof_one,
        )
        .unwrap();
        let digest_one_repeat = stage06_obligation_evidence_digest(
            machine,
            obligation_one,
            &Proposition::Truth,
            &proof_one,
        )
        .unwrap();
        let digest_two = stage06_obligation_evidence_digest(
            machine,
            obligation_two,
            &Proposition::Truth,
            &proof_one,
        )
        .unwrap();
        assert_ne!(digest_one, [0u8; 32]);
        assert_eq!(digest_one, digest_one_repeat);
        assert_ne!(digest_one, digest_two);

        // Domain-separated from ObligationEvidenceSeal fingerprint.
        let seal = ObligationEvidenceSeal::seal(
            machine,
            obligation_one,
            Proposition::Truth,
            Vec::new(),
            Vec::new(),
            proof_one,
        )
        .unwrap();
        assert_ne!(digest_one, seal.fingerprint);
    }
}
