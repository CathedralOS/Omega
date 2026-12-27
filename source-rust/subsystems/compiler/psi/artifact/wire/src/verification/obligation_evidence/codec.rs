use semantic_vocabulary::{MachineId, Proposition};

use crate::CodecError;
use crate::semantic_module::{Reader, Writer, encode_proposition};
use crate::wire_fields::Field;
use crate::wire_fields::wire::bounded_count;

use super::{
    DOMAIN, EncodedOperationEvidence, EvidenceSealList, EvidenceSealValidationError,
    EvidenceSealValidator, EvidenceSeals, ObligationEvidenceParts, ObligationEvidenceSeal,
    PrecheckedIntact, ProofEvidence,
};

const OPERATION_EVIDENCE_MAGIC: &[u8; 8] = b"PSIOEVD\0";
const OPERATION_EVIDENCE_FORMAT_MARKER: u16 = 2;

pub(super) fn write_operation_evidence_payload_parts(
    writer: &mut Writer,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof_evidence: &terminal_psi::ProofEvidenceEnvelope,
) -> Result<u32, CodecError> {
    let payload_start = writer.as_bytes().len();
    encode_proposition(writer, goal)?;
    let goal_end = u32::try_from(writer.as_bytes().len() - payload_start)
        .map_err(|_| CodecError::NonCanonicalEncoding)?;
    for list in [assumptions, axioms] {
        writer.len("evidence hypotheses", list.len())?;
        for proposition in list {
            encode_proposition(writer, proposition)?;
        }
    }
    ProofEvidence::write(writer, proof_evidence)?;
    Ok(goal_end)
}

pub(super) fn decode_operation_evidence_goal(bytes: &[u8]) -> Result<Proposition, CodecError> {
    with_seal_decode_scratch(|scratch| {
        let mut reader = Reader::new_untracked(bytes);
        let goal = psi_declaration_encoding::terms::proposition::decode_proposition_with_scratch(
            &mut reader,
            &mut scratch.prop_scratch,
            &mut scratch.scalar_scratch,
            &mut scratch.integer_scratch,
        )?;
        if reader.remaining() != 0 {
            return Err(CodecError::TrailingBytes(reader.remaining()));
        }
        Ok(goal)
    })
}

pub(super) fn decode_operation_evidence_payload_parts(
    payload: &[u8],
) -> Result<ObligationEvidenceParts, CodecError> {
    with_seal_decode_scratch(|scratch| {
        let SealDecodeScratch {
            prop_scratch,
            scalar_scratch,
            integer_scratch,
            proof_scratch,
            assumption_spans,
            axiom_spans,
        } = scratch;
        let mut reader = Reader::new_untracked(payload);
        let goal_start = reader.offset();
        let goal = psi_declaration_encoding::terms::proposition::decode_proposition_with_scratch(
            &mut reader,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
        )?;
        let goal_end = reader.offset();
        assumption_spans.clear();
        axiom_spans.clear();
        let (assumptions, axioms) = if reader.consume_zeros::<8>() {
            (Vec::new(), Vec::new())
        } else {
            (
                read_operation_evidence_hypotheses(
                    &mut reader,
                    prop_scratch,
                    scalar_scratch,
                    integer_scratch,
                    assumption_spans,
                )?,
                read_operation_evidence_hypotheses(
                    &mut reader,
                    prop_scratch,
                    scalar_scratch,
                    integer_scratch,
                    axiom_spans,
                )?,
            )
        };
        let seal_slices = psi_callable_encoding::proof_evidence::SealPropositionSlices {
            bytes: payload,
            goal_span: (goal_start, goal_end),
            goal: &goal,
            assumption_spans,
            assumptions: &assumptions,
            axiom_spans,
            axioms: &axioms,
        };
        let proof_evidence = ProofEvidence::read_in_with_seal_slices(
            &mut reader,
            proof_scratch,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
            Some(&seal_slices),
        )?;
        if reader.remaining() != 0 {
            return Err(CodecError::TrailingBytes(reader.remaining()));
        }
        Ok(ObligationEvidenceParts {
            goal,
            assumptions,
            axioms,
            proof_evidence,
        })
    })
}

/// Exact encoded byte length for one evidence seal record.
fn estimate_seal_bytes(seal: &ObligationEvidenceSeal) -> usize {
    16usize
        .saturating_add(seal.payload.len())
        .saturating_add(32)
}

/// Encodes operation evidence as a separate companion to the semantic module.
/// The fingerprints bind recorded parts; they grant no truth or execution
/// authority. This record does not change the semantic module's bytes.
pub fn encode_operation_evidence(evidence: &EvidenceSeals) -> Result<Vec<u8>, CodecError> {
    let mut writer = Writer::default();
    encode_operation_evidence_into(evidence, &mut writer)?;
    Ok(writer.finish())
}

/// Verify the fingerprint of the exact row bytes before appending it.
fn encode_and_verify_seal(
    out: &mut Writer,
    base_digest: &crate::digest_encoder::DomainDigestEncoder,
    seal: &ObligationEvidenceSeal,
) -> Result<(), CodecError> {
    let total_len = 16usize
        .checked_add(seal.payload.len())
        .ok_or(CodecError::NonCanonicalEncoding)?;
    let length = u64::try_from(total_len).map_err(|_| CodecError::NonCanonicalEncoding)?;
    let machine_bytes = seal.machine.get().to_le_bytes();
    let obligation_bytes = seal.obligation.get().to_le_bytes();
    let mut digest = base_digest.clone();
    digest.raw(&length.to_le_bytes());
    digest.raw(&machine_bytes);
    digest.raw(&obligation_bytes);
    digest.raw(&seal.payload);
    if digest.finish() != seal.fingerprint {
        return Err(CodecError::MalformedMathematicalProofEvidence(
            "operation evidence seal fingerprint mismatch",
        ));
    }
    out.bytes(&machine_bytes);
    out.bytes(&obligation_bytes);
    out.bytes(&seal.payload);
    out.bytes(&seal.fingerprint);
    Ok(())
}

fn encode_operation_evidence_into(
    evidence: &EvidenceSeals,
    writer: &mut Writer,
) -> Result<(), CodecError> {
    write_seal_chunks(writer, evidence.module, evidence.seals.chunks(64).collect())
}

pub(crate) fn write_seal_chunks(
    writer: &mut Writer,
    module: crate::TerminalPsiIdentity,
    chunks: Vec<&[ObligationEvidenceSeal]>,
) -> Result<(), CodecError> {
    let total_seals: usize = chunks.iter().map(|chunk| chunk.len()).sum();
    writer.bytes(OPERATION_EVIDENCE_MAGIC);
    writer.u16(OPERATION_EVIDENCE_FORMAT_MARKER);
    writer.u16(module.vocabulary_marker.get());
    writer.bytes(module.program_fingerprint.as_bytes());
    writer.len("operation evidence seals", total_seals)?;
    let base_digest = crate::digest_encoder::DomainDigestEncoder::new(DOMAIN);
    // Avoid worker-pool dispatch and intermediate chunk copies for small seal
    // sets; coalesce tiny per-machine slices into balanced batches when large.
    let single_threaded = total_seals < 256
        || chunks.len() <= 1
        || std::thread::available_parallelism().map_or(1, |count| count.get()) <= 1;
    if single_threaded {
        let estimated = chunks.iter().fold(0usize, |total, chunk| {
            chunk.iter().fold(total, |acc, seal| {
                acc.saturating_add(estimate_seal_bytes(seal))
            })
        });
        let mut rows = Writer::with_capacity(estimated);
        for chunk in chunks {
            for seal in chunk {
                encode_and_verify_seal(&mut rows, &base_digest, seal)?;
            }
        }
        return crate::packed::write(writer, rows.as_bytes());
    }
    const TARGET_BATCH_SEALS: usize = 256;
    let mut batches: Vec<std::ops::Range<usize>> = Vec::new();
    let mut batch_start = 0usize;
    let mut batch_seals = 0usize;
    for (chunk_index, chunk) in chunks.iter().enumerate() {
        if chunk.is_empty() {
            continue;
        }
        if batch_seals > 0 && batch_seals + chunk.len() > TARGET_BATCH_SEALS {
            batches.push(batch_start..chunk_index);
            batch_start = chunk_index;
            batch_seals = 0;
        }
        batch_seals += chunk.len();
    }
    if batch_start < chunks.len() && batch_seals > 0 {
        batches.push(batch_start..chunks.len());
    }
    let slice_batches: Vec<&[&[ObligationEvidenceSeal]]> =
        batches.into_iter().map(|range| &chunks[range]).collect();
    // Fingerprints bind individual rows. Packing binds the concatenation,
    // so chunk boundaries must disappear before the dictionary sees them.
    let encoded_batches = terminal_semantics::ordered_work::map_batches(slice_batches, |batch| {
        let estimated = batch.iter().fold(0usize, |total, chunk| {
            chunk.iter().fold(total, |acc, seal| {
                acc.saturating_add(estimate_seal_bytes(seal))
            })
        });
        let mut rows = Writer::with_capacity(estimated);
        for chunk in batch {
            for seal in *chunk {
                encode_and_verify_seal(&mut rows, &base_digest, seal)?;
            }
        }
        Ok::<_, CodecError>(rows.finish())
    });
    let mut rows = Vec::with_capacity(
        encoded_batches
            .iter()
            .filter_map(|batch| batch.as_ref().ok())
            .map(Vec::len)
            .sum(),
    );
    for batch in encoded_batches {
        rows.extend_from_slice(&batch?);
    }
    crate::packed::write(writer, &rows)
}

/// Decodes canonical companion data and checks its recorded fingerprints.
/// Receipt does not require proof-kernel replay (`wiki/spec/terminal-psi/product.md`,
/// "Publication and separate consumption") and does not authorize the artifact.
/// The receiving owner must separately authorize that artifact and validate
/// the seals against its exact module, execution sites and goals.
pub fn decode_operation_evidence(bytes: &[u8]) -> Result<EvidenceSeals, CodecError> {
    let mut seals = Vec::new();
    let module = read_seals(bytes, |seal| {
        seals.push(seal);
        Ok(())
    })?;
    Ok(EvidenceSeals {
        module,
        seals: EvidenceSealList::new(seals),
    })
}

struct SealDecodeScratch {
    prop_scratch: psi_declaration_encoding::terms::table::TermTableScratch<Proposition>,
    scalar_scratch:
        psi_declaration_encoding::terms::table::TermTableScratch<semantic_vocabulary::ScalarTerm>,
    integer_scratch: psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::IntegerMathTerm,
    >,
    proof_scratch: psi_callable_encoding::proof_evidence::ProofNodeScratch,
    assumption_spans: Vec<(usize, usize)>,
    axiom_spans: Vec<(usize, usize)>,
}

impl SealDecodeScratch {
    fn new() -> Self {
        Self {
            prop_scratch: psi_declaration_encoding::terms::table::TermTableScratch::new(),
            scalar_scratch: psi_declaration_encoding::terms::table::TermTableScratch::new(),
            integer_scratch: psi_declaration_encoding::terms::table::TermTableScratch::new(),
            proof_scratch: psi_callable_encoding::proof_evidence::ProofNodeScratch::new(),
            assumption_spans: Vec::new(),
            axiom_spans: Vec::new(),
        }
    }
}

thread_local! {
    static SEAL_DECODE_SCRATCH: std::cell::RefCell<Option<SealDecodeScratch>> =
        const { std::cell::RefCell::new(None) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = SEAL_DECODE_SCRATCH.try_with(|slot| {
        if let Ok(mut borrowed) = slot.try_borrow_mut() {
            *borrowed = None;
        }
    });
}

fn with_seal_decode_scratch<ResultValue>(
    run: impl FnOnce(&mut SealDecodeScratch) -> ResultValue,
) -> ResultValue {
    struct ScratchGuard {
        scratch: Option<SealDecodeScratch>,
    }

    impl Drop for ScratchGuard {
        fn drop(&mut self) {
            if let Some(scratch) = self.scratch.take() {
                let _ = SEAL_DECODE_SCRATCH.try_with(|slot| {
                    if let Ok(mut borrowed) = slot.try_borrow_mut() {
                        *borrowed = Some(scratch);
                    }
                });
            }
        }
    }

    let scratch = SEAL_DECODE_SCRATCH
        .try_with(|slot| {
            slot.try_borrow_mut()
                .ok()
                .and_then(|mut borrowed| borrowed.take())
        })
        .ok()
        .flatten()
        .unwrap_or_else(SealDecodeScratch::new);
    let mut guard = ScratchGuard {
        scratch: Some(scratch),
    };
    run(guard.scratch.as_mut().expect("seal decode scratch"))
}

// Ledger rows have a final machine owner. Move each verified row into that
// owner immediately instead of first assembling a second flat seal vector.
pub(crate) fn read_seals(
    bytes: &[u8],
    mut accept: impl FnMut(ObligationEvidenceSeal) -> Result<(), CodecError>,
) -> Result<crate::TerminalPsiIdentity, CodecError> {
    let mut reader = Reader::new_untracked(bytes);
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
    let count = reader.count()? as usize;
    let mut account = crate::LoadAccount::open(Default::default(), bytes.len())?;
    let rows = crate::packed::read(&mut reader, &mut account)?;
    if reader.remaining() != 0 {
        return Err(CodecError::TrailingBytes(reader.remaining()));
    }
    let mut reader = Reader::new_untracked(&rows);
    // Each row has two u64 identities and a 32-byte fingerprint, before
    // any goal, hypotheses or proof evidence bytes. Bound allocation by
    // that minimum, just as the shared term-table decoder does.
    if count > reader.remaining() / (8 + 8 + 32) {
        return Err(CodecError::UnexpectedEnd);
    }
    let base_digest = crate::digest_encoder::DomainDigestEncoder::new(DOMAIN);
    with_seal_decode_scratch(|scratch| {
        let SealDecodeScratch {
            prop_scratch,
            scalar_scratch,
            integer_scratch,
            proof_scratch,
            assumption_spans,
            axiom_spans,
        } = scratch;
        for _ in 0..count {
            let parts_start = reader.offset();
            let (machine, obligation) = if let Some(chunk) = reader.peek_chunk::<16>()
                && let Some(machine) = MachineId::new(u64::from_le_bytes([
                    chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
                ]))
                && let Some(obligation) =
                    semantic_vocabulary::ObligationId::new(u64::from_le_bytes([
                        chunk[8], chunk[9], chunk[10], chunk[11], chunk[12], chunk[13], chunk[14],
                        chunk[15],
                    ])) {
                reader.skip(16);
                (machine, obligation)
            } else {
                (
                    reader.id("operation evidence machine")?,
                    reader.id("operation evidence obligation")?,
                )
            };
            let goal_start = reader.offset();
            let goal =
                psi_declaration_encoding::terms::proposition::decode_proposition_with_scratch(
                    &mut reader,
                    prop_scratch,
                    scalar_scratch,
                    integer_scratch,
                )?;
            let goal_end = reader.offset();
            assumption_spans.clear();
            axiom_spans.clear();
            let (assumptions, axioms) = if reader.consume_zeros::<8>() {
                (Vec::new(), Vec::new())
            } else {
                (
                    read_operation_evidence_hypotheses(
                        &mut reader,
                        prop_scratch,
                        scalar_scratch,
                        integer_scratch,
                        assumption_spans,
                    )?,
                    read_operation_evidence_hypotheses(
                        &mut reader,
                        prop_scratch,
                        scalar_scratch,
                        integer_scratch,
                        axiom_spans,
                    )?,
                )
            };
            let seal_slices = psi_callable_encoding::proof_evidence::SealPropositionSlices {
                bytes: &rows,
                goal_span: (goal_start, goal_end),
                goal: &goal,
                assumption_spans,
                assumptions: &assumptions,
                axiom_spans,
                axioms: &axioms,
            };
            let _proof_evidence = ProofEvidence::read_in_with_seal_slices(
                &mut reader,
                proof_scratch,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                Some(&seal_slices),
            )?;
            let parts_end = reader.offset();
            let fingerprint = reader.array()?;
            let raw_parts = &rows[parts_start..parts_end];
            let mut digest = base_digest.clone();
            let length =
                u64::try_from(raw_parts.len()).map_err(|_| CodecError::NonCanonicalEncoding)?;
            digest.raw(&length.to_le_bytes());
            digest.raw(raw_parts);
            if digest.finish() != fingerprint {
                return Err(CodecError::MalformedMathematicalProofEvidence(
                    "operation evidence seal fingerprint mismatch",
                ));
            }
            let goal_end_offset = u32::try_from(goal_end - goal_start)
                .map_err(|_| CodecError::NonCanonicalEncoding)?;
            let payload = rows[goal_start..parts_end].to_vec().into_boxed_slice();
            accept(ObligationEvidenceSeal {
                machine,
                obligation,
                payload,
                goal_end: goal_end_offset,
                fingerprint,
            })?;
        }
        Ok::<(), CodecError>(())
    })?;
    if reader.remaining() != 0 {
        return Err(CodecError::TrailingBytes(reader.remaining()));
    }
    Ok(module)
}

#[inline]
fn read_operation_evidence_hypotheses(
    reader: &mut Reader<'_>,
    prop_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<Proposition>,
    scalar_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::ScalarTerm,
    >,
    integer_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::IntegerMathTerm,
    >,
    spans: &mut Vec<(usize, usize)>,
) -> Result<Vec<Proposition>, CodecError> {
    // A proposition has at least its u32 term count and one row tag.
    let count = bounded_count(reader, 5)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let mut propositions = Vec::with_capacity(count);
    spans.reserve(count);
    for _ in 0..count {
        let start = reader.offset();
        let proposition =
            psi_declaration_encoding::terms::proposition::decode_proposition_with_scratch(
                reader,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
            )?;
        let end = reader.offset();
        spans.push((start, end));
        propositions.push(proposition);
    }
    Ok(propositions)
}

/// Why in-memory evidence cannot be attached to the requested module or scope.
impl EncodedOperationEvidence {
    /// Only the canonical decoder can attest that received rows already
    /// passed both the spelling check and their fingerprint check.
    pub fn decode(bytes: &[u8]) -> Result<Self, CodecError> {
        Ok(Self {
            evidence: std::sync::Arc::new(decode_operation_evidence(bytes)?),
            validated_module: Default::default(),
        })
    }

    pub fn encode(evidence: std::sync::Arc<EvidenceSeals>) -> Result<(Self, Vec<u8>), CodecError> {
        let bytes = encode_operation_evidence(&evidence)?;
        Ok((
            Self {
                evidence,
                validated_module: std::sync::Arc::new(std::sync::OnceLock::new()),
            },
            bytes,
        ))
    }

    pub fn encode_into_bytes(
        evidence: std::sync::Arc<EvidenceSeals>,
        out: &mut Vec<u8>,
    ) -> Result<Self, CodecError> {
        let mut writer = Writer::with_bytes(std::mem::take(out));
        let result = encode_operation_evidence_into(&evidence, &mut writer);
        *out = writer.finish();
        result?;
        Ok(Self {
            evidence,
            validated_module: std::sync::Arc::new(std::sync::OnceLock::new()),
        })
    }

    /// Rebinds an already-verified seal bundle to a new `TerminalPsiIdentity`
    /// in O(1) when both bundles share the exact immutable seal storage.
    pub fn rebind_module(&self, new_evidence: std::sync::Arc<EvidenceSeals>) -> Option<Self> {
        self.evidence
            .seals
            .shares_storage(&new_evidence.seals)
            .then(|| Self {
                evidence: new_evidence,
                validated_module: std::sync::Arc::new(std::sync::OnceLock::new()),
            })
    }

    pub fn evidence(&self) -> &std::sync::Arc<EvidenceSeals> {
        &self.evidence
    }

    /// Validates every seal in this immutable bundle against the canonical
    /// module identified by `identity`, running the full streaming validation
    /// at most once for this bundle.
    pub fn validate_all(
        &self,
        module: &terminal_psi::TerminalModule,
        identity: crate::TerminalPsiIdentity,
    ) -> Result<(), EvidenceSealValidationError> {
        if self.evidence.module != identity {
            return Err(EvidenceSealValidationError::ModuleIdentityMismatch);
        }
        self.validated_module
            .get_or_init(|| {
                EvidenceSealValidator::validate_all_seals(module, &self.evidence.seals, true)
            })
            .clone()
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
                    self.validate_all(module, identity)
                })?;
        Ok(EvidenceSeals::project_validated(&self.evidence, &selected))
    }
}

pub(super) fn contains_machine_id(sorted_ids: &[MachineId], target: MachineId) -> bool {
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
        self.seals
            .iter()
            .filter(|seal| contains_machine_id(selected, seal.machine))
            .cloned()
            .collect()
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
