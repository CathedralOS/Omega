// Oracle-PCC `PSIOEVD\0` (format marker 3) companion codec, shared deduplicated
// proposition pool with relative first-seen delta indexing, columnar metadata,
// constant-RAM streaming validation, and online proof-kernel verification adapter.

use semantic_vocabulary::{
    EvidenceIdentity, IntegerMathTerm, MachineId, ObligationId, Proposition, PropositionContext,
    ScalarTerm,
};
use terminal_psi::ProofSystemMarker;

use psi_callable_encoding::oracle_bitstream::{
    ChildSlot, OracleRuleHeader, OracleStreamDecoder, SubstitutionOrderMode, child_decode_context,
    parse_oracle_envelope_slices, read_bounded_count, read_compact_proposition,
    read_oracle_proof_evidence, read_uleb128, read_usize, validate_oracle_proof_streams,
    write_compact_proposition, write_oracle_proof_evidence, write_uleb128, write_usize,
};
use psi_declaration_encoding::terms::table::TermTableScratch;

use crate::CodecError;
use crate::semantic_module::{Reader, Writer};

use super::{
    DOMAIN, EncodedOperationEvidence, EvidenceSealList, EvidenceSealValidationError,
    EvidenceSealValidator, EvidenceSeals, ObligationEvidenceParts, ObligationEvidenceSeal,
    PrecheckedIntact,
};

const OPERATION_EVIDENCE_MAGIC: &[u8; 8] = b"PSIOEVD\0";
const OPERATION_EVIDENCE_FORMAT_MARKER: u16 = 3;

/// Decoded hypotheses and zero-copy oracle bitstream slices for one
/// [`ObligationEvidenceSeal`], avoiding syntactic `ProofNode` AST allocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SealHypothesesAndOracle<'seal> {
    pub assumptions: Vec<Proposition>,
    pub axioms: Vec<Proposition>,
    pub identity: EvidenceIdentity,
    pub proof_system_marker: ProofSystemMarker,
    pub bit_bytes: &'seal [u8],
    pub literal_bytes: &'seal [u8],
}

/// Zero-copy raw byte slices extracted from one canonical
/// [`ObligationEvidenceSeal::payload`] without decoding `Proposition` ASTs.
pub(crate) struct RawSealParts<'payload> {
    pub(crate) goal_bytes: &'payload [u8],
    pub(crate) assumption_slices: Vec<&'payload [u8]>,
    pub(crate) axiom_slices: Vec<&'payload [u8]>,
    pub(crate) identity: EvidenceIdentity,
    pub(crate) proof_system_marker: ProofSystemMarker,
    pub(crate) bit_bytes: &'payload [u8],
    pub(crate) literal_bytes: &'payload [u8],
}

/// Open-addressed canonical first-seen interner over encoded `Proposition` byte
/// slices (zero `HashMap` usage, O(1) amortized lookup).
pub(crate) struct PropositionBytePool<'bytes> {
    entries: Vec<&'bytes [u8]>,
    buckets: Vec<u32>,
}

impl<'bytes> PropositionBytePool<'bytes> {
    pub(crate) fn new() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }

    #[inline]
    fn hash_bytes(bytes: &[u8]) -> u64 {
        let mut hash = 0xcbf2_9ce4_8422_2325u64;
        for &byte in bytes {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        hash ^ (hash >> 33)
    }

    fn grow(&mut self) {
        let next_capacity = (self.buckets.len() * 2).max(64);
        let mask = next_capacity - 1;
        let mut buckets = vec![0u32; next_capacity];
        for (entry_index, raw) in self.entries.iter().enumerate() {
            let mut slot = (Self::hash_bytes(raw) as usize) & mask;
            while buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            buckets[slot] = (entry_index + 1) as u32;
        }
        self.buckets = buckets;
    }

    pub(crate) fn intern(&mut self, raw: &'bytes [u8]) -> Result<usize, CodecError> {
        if self.entries.len() * 10 >= self.buckets.len() * 7 {
            self.grow();
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (Self::hash_bytes(raw) as usize) & mask;
        loop {
            let stored = self.buckets[slot];
            if stored == 0 {
                let entry_index = self.entries.len();
                let stored_id = u32::try_from(entry_index + 1)
                    .map_err(|_| CodecError::CollectionTooLong("proposition pool"))?;
                self.entries.push(raw);
                self.buckets[slot] = stored_id;
                return Ok(entry_index);
            }
            let existing_index = (stored - 1) as usize;
            if self.entries[existing_index] == raw {
                return Ok(existing_index);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    pub(crate) fn entries(&self) -> &[&'bytes [u8]] {
        &self.entries
    }
}

/// Decoded unique proposition pool with both validated `Proposition`s and their
/// exact canonical wire byte spans inside the unpacked buffer.
pub(crate) struct DecodedPropositionPool {
    pub(crate) propositions: Vec<Proposition>,
    pub(crate) spans: Vec<(usize, usize)>,
}

/// Decodes the canonical deduplicated `Proposition` pool once, validating each
/// unique proposition under `scratch`.
pub(crate) fn decode_proposition_pool(
    reader: &mut Reader<'_>,
    scratch: &mut SealDecodeScratch,
) -> Result<DecodedPropositionPool, CodecError> {
    // Each compact proposition requires at least 1 wire byte (`Truth`/`Falsehood`).
    let pool_count = read_bounded_count(reader, 1)?;
    let mut propositions = Vec::with_capacity(pool_count);
    let mut spans = Vec::with_capacity(pool_count);
    for _ in 0..pool_count {
        let start = reader.offset();
        let proposition = read_compact_proposition(
            reader,
            &mut scratch.prop_scratch,
            &mut scratch.scalar_scratch,
            &mut scratch.integer_scratch,
        )?;
        let end = reader.offset();
        propositions.push(proposition);
        spans.push((start, end));
    }
    Ok(DecodedPropositionPool {
        propositions,
        spans,
    })
}

const RECENT_POOL_WINDOW: usize = 64;

/// Encodes a canonical first-seen pool index with hybrid recent/global coding:
///   - `0`: introduces the next fresh pool entry (`next_expected_new_id++`),
///   - `1..=64`: recent same-machine reuse (`next_expected_new_id - code`),
///   - `>= 65`: constant global pool ID (`code - 65`) so globally popular
///     propositions stay invariant across the file for LZ77 matching.
#[inline]
pub(crate) fn write_hybrid_pool_index(
    writer: &mut Writer,
    pool_index: usize,
    next_expected_new_id: &mut usize,
) -> Result<(), CodecError> {
    if pool_index > *next_expected_new_id {
        return Err(CodecError::NonCanonicalEncoding);
    }
    let distance = *next_expected_new_id - pool_index;
    if distance == 0 {
        *next_expected_new_id += 1;
        write_usize(writer, 0)
    } else if distance <= RECENT_POOL_WINDOW {
        write_usize(writer, distance)
    } else {
        let code = pool_index
            .checked_add(RECENT_POOL_WINDOW + 1)
            .ok_or(CodecError::NonCanonicalEncoding)?;
        write_usize(writer, code)
    }
}

/// Decodes a canonical hybrid pool index, strictly rejecting underflow, OOB
/// indices, and non-canonical global codes within `RECENT_POOL_WINDOW`.
#[inline]
pub(crate) fn read_hybrid_pool_index(
    reader: &mut Reader<'_>,
    pool_len: usize,
    next_expected_new_id: &mut usize,
) -> Result<usize, CodecError> {
    let code = read_usize(reader)?;
    let pool_index = if code == 0 {
        let fresh = *next_expected_new_id;
        if fresh >= pool_len {
            return Err(CodecError::NonCanonicalEncoding);
        }
        *next_expected_new_id += 1;
        fresh
    } else if code <= RECENT_POOL_WINDOW {
        let index = (*next_expected_new_id)
            .checked_sub(code)
            .ok_or(CodecError::NonCanonicalEncoding)?;
        if index >= pool_len {
            return Err(CodecError::NonCanonicalEncoding);
        }
        index
    } else {
        let index = code - (RECENT_POOL_WINDOW + 1);
        if index >= *next_expected_new_id
            || *next_expected_new_id - index <= RECENT_POOL_WINDOW
            || index >= pool_len
        {
            return Err(CodecError::NonCanonicalEncoding);
        }
        index
    };
    Ok(pool_index)
}

/// Encodes one hypothesis list (`assumptions` or `axioms`) with exact/prefix
/// reuse from `previous`:
///   - `0`: empty list,
///   - `1`: exact match to `previous` (non-empty),
///   - `2`: shared non-empty prefix (`shared_prefix - 1`, `tail_len`, `tail...`),
///   - `len + 2` (`>= 3`): disjoint non-empty list of length `len` (`tail...`).
pub(crate) fn write_hypothesis_pool_refs<'bytes>(
    writer: &mut Writer,
    slices: &[&'bytes [u8]],
    pool: &mut PropositionBytePool<'bytes>,
    next_expected_new_id: &mut usize,
    previous: &mut Vec<usize>,
) -> Result<(), CodecError> {
    if slices.is_empty() {
        write_usize(writer, 0)?;
        previous.clear();
        return Ok(());
    }
    let mut indices = Vec::with_capacity(slices.len());
    for &raw_slice in slices {
        indices.push(pool.intern(raw_slice)?);
    }
    if indices == *previous {
        write_usize(writer, 1)?;
        return Ok(());
    }
    let shared_prefix = previous
        .iter()
        .zip(&indices)
        .take_while(|(left, right)| left == right)
        .count();
    if shared_prefix > 0 {
        write_usize(writer, 2)?;
        write_usize(writer, shared_prefix - 1)?;
        let tail = &indices[shared_prefix..];
        write_usize(writer, tail.len())?;
        for &pool_idx in tail {
            write_hybrid_pool_index(writer, pool_idx, next_expected_new_id)?;
        }
    } else {
        let code = indices
            .len()
            .checked_add(2)
            .ok_or(CodecError::NonCanonicalEncoding)?;
        write_usize(writer, code)?;
        for &pool_idx in &indices {
            write_hybrid_pool_index(writer, pool_idx, next_expected_new_id)?;
        }
    }
    *previous = indices;
    Ok(())
}

/// Decodes one canonical prefix-shared hypothesis list, strictly rejecting
/// non-canonical aliases (`code == 1` on empty `previous`, `code == 2` with
/// full exact match, or `code >= 3` sharing element 0 with `previous`).
pub(crate) fn read_hypothesis_pool_refs(
    reader: &mut Reader<'_>,
    pool_len: usize,
    next_expected_new_id: &mut usize,
    previous: &mut Vec<usize>,
) -> Result<Vec<usize>, CodecError> {
    let code = read_usize(reader)?;
    let indices = match code {
        0 => Vec::new(),
        1 => {
            if previous.is_empty() {
                return Err(CodecError::NonCanonicalEncoding);
            }
            previous.clone()
        }
        2 => {
            let shared_prefix = read_usize(reader)?
                .checked_add(1)
                .ok_or(CodecError::NonCanonicalEncoding)?;
            if shared_prefix > previous.len() {
                return Err(CodecError::NonCanonicalEncoding);
            }
            let tail_len = read_bounded_count(reader, 1)?;
            if shared_prefix == previous.len() && tail_len == 0 {
                // Canonicality: exact match must use `code == 1`.
                return Err(CodecError::NonCanonicalEncoding);
            }
            let total_len = shared_prefix
                .checked_add(tail_len)
                .ok_or(CodecError::NonCanonicalEncoding)?;
            let mut result = Vec::with_capacity(total_len);
            result.extend_from_slice(&previous[..shared_prefix]);
            for _ in 0..tail_len {
                result.push(read_hybrid_pool_index(
                    reader,
                    pool_len,
                    next_expected_new_id,
                )?);
            }
            // Canonicality: shared prefix must be maximal.
            if shared_prefix < previous.len()
                && tail_len > 0
                && result[shared_prefix] == previous[shared_prefix]
            {
                return Err(CodecError::NonCanonicalEncoding);
            }
            result
        }
        disjoint_code => {
            let count = disjoint_code - 2;
            if count > reader.remaining() {
                return Err(CodecError::UnexpectedEnd);
            }
            let mut result = Vec::with_capacity(count);
            for _ in 0..count {
                result.push(read_hybrid_pool_index(
                    reader,
                    pool_len,
                    next_expected_new_id,
                )?);
            }
            if !previous.is_empty() && result[0] == previous[0] {
                return Err(CodecError::NonCanonicalEncoding);
            }
            result
        }
    };
    *previous = indices.clone();
    Ok(indices)
}

/// Writes one length-prefixed hypothesis list inside an `ObligationEvidenceSeal` payload.
fn write_payload_hypothesis_list(
    writer: &mut Writer,
    propositions: &[Proposition],
    scratch_bytes: &mut Vec<u8>,
) -> Result<(), CodecError> {
    write_usize(writer, propositions.len())?;
    for proposition in propositions {
        scratch_bytes.clear();
        let mut prop_writer = Writer::with_bytes(std::mem::take(scratch_bytes));
        write_compact_proposition(&mut prop_writer, proposition)?;
        let encoded = prop_writer.finish();
        write_usize(writer, encoded.len())?;
        writer.bytes(&encoded);
        *scratch_bytes = encoded;
    }
    Ok(())
}

/// Parses one length-prefixed hypothesis list from `seal.payload` into raw slices
/// (zero `Proposition` decoding).
fn parse_raw_payload_hypothesis_slices<'payload>(
    reader: &mut Reader<'payload>,
) -> Result<Vec<&'payload [u8]>, CodecError> {
    let count = read_bounded_count(reader, 2)?;
    let mut slices = Vec::with_capacity(count);
    for _ in 0..count {
        let byte_len = read_bounded_count(reader, 1)?;
        slices.push(reader.take(byte_len)?);
    }
    Ok(slices)
}

/// Decodes one length-prefixed hypothesis list from `seal.payload`.
fn decode_payload_hypothesis_list(
    reader: &mut Reader<'_>,
    prop_scratch: &mut TermTableScratch<Proposition>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
    integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
) -> Result<Vec<Proposition>, CodecError> {
    let count = read_bounded_count(reader, 2)?;
    let mut propositions = Vec::with_capacity(count);
    for _ in 0..count {
        let byte_len = read_bounded_count(reader, 1)?;
        let raw_slice = reader.take(byte_len)?;
        let mut prop_reader = Reader::new_untracked(raw_slice);
        let proposition = read_compact_proposition(
            &mut prop_reader,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
        )?;
        if prop_reader.remaining() != 0 {
            return Err(CodecError::TrailingBytes(prop_reader.remaining()));
        }
        propositions.push(proposition);
    }
    Ok(propositions)
}

/// Extracts raw canonical slices directly from `seal.payload` without decoding
/// any `Proposition` or `ProofNode` ASTs.
pub(crate) fn parse_raw_seal_parts<'payload>(
    seal: &'payload ObligationEvidenceSeal,
) -> Result<RawSealParts<'payload>, CodecError> {
    let goal_end = seal.goal_end as usize;
    let goal_bytes = seal
        .payload
        .get(..goal_end)
        .ok_or(CodecError::NonCanonicalEncoding)?;
    let rest = seal
        .payload
        .get(goal_end..)
        .ok_or(CodecError::NonCanonicalEncoding)?;
    let mut reader = Reader::new_untracked(rest);
    let assumption_slices = parse_raw_payload_hypothesis_slices(&mut reader)?;
    let axiom_slices = parse_raw_payload_hypothesis_slices(&mut reader)?;
    let envelope = parse_oracle_envelope_slices(&mut reader)?;
    if reader.remaining() != 0 {
        return Err(CodecError::TrailingBytes(reader.remaining()));
    }
    Ok(RawSealParts {
        goal_bytes,
        assumption_slices,
        axiom_slices,
        identity: envelope.identity,
        proof_system_marker: envelope.proof_system_marker,
        bit_bytes: envelope.bit_bytes,
        literal_bytes: envelope.literal_bytes,
    })
}

/// Rebuilds a canonical `ObligationEvidenceSeal` payload directly from validated
/// pool byte spans and oracle bitstream slices (zero `Proposition` re-encoding).
#[allow(clippy::too_many_arguments)]
pub(crate) fn assemble_seal_payload_from_pool(
    unpacked_bytes: &[u8],
    pool_spans: &[(usize, usize)],
    goal_idx: usize,
    assumption_indices: &[usize],
    axiom_indices: &[usize],
    identity: EvidenceIdentity,
    proof_system_marker: ProofSystemMarker,
    bit_bytes: &[u8],
    literal_bytes: &[u8],
) -> Result<(Box<[u8]>, u32), CodecError> {
    let (goal_start, goal_end_pos) = *pool_spans
        .get(goal_idx)
        .ok_or(CodecError::NonCanonicalEncoding)?;
    let goal_slice = &unpacked_bytes[goal_start..goal_end_pos];
    let goal_end = u32::try_from(goal_slice.len()).map_err(|_| CodecError::NonCanonicalEncoding)?;

    let estimated = goal_slice
        .len()
        .saturating_add(bit_bytes.len())
        .saturating_add(literal_bytes.len())
        .saturating_add(32);
    let mut writer = Writer::with_capacity(estimated);
    writer.bytes(goal_slice);
    write_usize(&mut writer, assumption_indices.len())?;
    for &pool_idx in assumption_indices {
        let (start, end) = *pool_spans
            .get(pool_idx)
            .ok_or(CodecError::NonCanonicalEncoding)?;
        let slice = &unpacked_bytes[start..end];
        write_usize(&mut writer, slice.len())?;
        writer.bytes(slice);
    }
    write_usize(&mut writer, axiom_indices.len())?;
    for &pool_idx in axiom_indices {
        let (start, end) = *pool_spans
            .get(pool_idx)
            .ok_or(CodecError::NonCanonicalEncoding)?;
        let slice = &unpacked_bytes[start..end];
        write_usize(&mut writer, slice.len())?;
        writer.bytes(slice);
    }
    write_uleb128(&mut writer, identity.get());
    writer.u16(proof_system_marker.get());
    write_usize(&mut writer, bit_bytes.len())?;
    writer.bytes(bit_bytes);
    write_usize(&mut writer, literal_bytes.len())?;
    writer.bytes(literal_bytes);
    Ok((writer.finish().into_boxed_slice(), goal_end))
}

#[inline]
pub(crate) fn compute_seal_fingerprint(
    base_digest: &crate::digest_encoder::DomainDigestEncoder,
    machine: MachineId,
    obligation: ObligationId,
    payload: &[u8],
) -> Result<[u8; 32], CodecError> {
    let total_len = 16usize
        .checked_add(payload.len())
        .ok_or(CodecError::NonCanonicalEncoding)?;
    let length = u64::try_from(total_len).map_err(|_| CodecError::NonCanonicalEncoding)?;
    let mut digest = base_digest.clone();
    digest.raw(&length.to_le_bytes());
    digest.raw(&machine.get().to_le_bytes());
    digest.raw(&obligation.get().to_le_bytes());
    digest.raw(payload);
    Ok(digest.finish())
}

pub(super) fn write_operation_evidence_payload_parts(
    writer: &mut Writer,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof_evidence: &terminal_psi::ProofEvidenceEnvelope,
) -> Result<u32, CodecError> {
    let payload_start = writer.as_bytes().len();
    write_compact_proposition(writer, goal)?;
    let goal_end = u32::try_from(writer.as_bytes().len() - payload_start)
        .map_err(|_| CodecError::NonCanonicalEncoding)?;
    let mut scratch_bytes = Vec::new();
    write_payload_hypothesis_list(writer, assumptions, &mut scratch_bytes)?;
    write_payload_hypothesis_list(writer, axioms, &mut scratch_bytes)?;
    write_oracle_proof_evidence(writer, goal, assumptions, axioms, proof_evidence)?;
    Ok(goal_end)
}

pub(super) fn decode_operation_evidence_goal(bytes: &[u8]) -> Result<Proposition, CodecError> {
    with_seal_decode_scratch(|scratch| {
        let mut reader = Reader::new_untracked(bytes);
        let goal = read_compact_proposition(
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

pub(super) fn decode_operation_evidence_hypotheses_and_oracle<'seal>(
    seal: &'seal ObligationEvidenceSeal,
) -> Result<SealHypothesesAndOracle<'seal>, CodecError> {
    let rest = seal
        .payload
        .get(seal.goal_end as usize..)
        .ok_or(CodecError::NonCanonicalEncoding)?;
    with_seal_decode_scratch(|scratch| {
        let mut reader = Reader::new_untracked(rest);
        let assumptions = decode_payload_hypothesis_list(
            &mut reader,
            &mut scratch.prop_scratch,
            &mut scratch.scalar_scratch,
            &mut scratch.integer_scratch,
        )?;
        let axioms = decode_payload_hypothesis_list(
            &mut reader,
            &mut scratch.prop_scratch,
            &mut scratch.scalar_scratch,
            &mut scratch.integer_scratch,
        )?;
        let envelope = parse_oracle_envelope_slices(&mut reader)?;
        if reader.remaining() != 0 {
            return Err(CodecError::TrailingBytes(reader.remaining()));
        }
        Ok(SealHypothesesAndOracle {
            assumptions,
            axioms,
            identity: envelope.identity,
            proof_system_marker: envelope.proof_system_marker,
            bit_bytes: envelope.bit_bytes,
            literal_bytes: envelope.literal_bytes,
        })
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
        } = scratch;
        let mut reader = Reader::new_untracked(payload);
        let goal =
            read_compact_proposition(&mut reader, prop_scratch, scalar_scratch, integer_scratch)?;
        let assumptions = decode_payload_hypothesis_list(
            &mut reader,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
        )?;
        let axioms = decode_payload_hypothesis_list(
            &mut reader,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
        )?;
        let proof_evidence = read_oracle_proof_evidence(
            &mut reader,
            &goal,
            &assumptions,
            &axioms,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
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

// ---------------------------------------------------------------------------
// Constant-RAM Online Oracle Proof-Kernel Adapter (`proof-admission`)
// ---------------------------------------------------------------------------

fn to_online_proof_rule(
    header: OracleRuleHeader,
) -> terminal_semantics::proof_admission::OnlineProofRule {
    use terminal_semantics::proof_admission::OnlineProofRule;
    match header {
        OracleRuleHeader::ValueEqualityTransport { equality_count } => {
            OnlineProofRule::ValueEqualityTransport { equality_count }
        }
        OracleRuleHeader::PredicateDenotation => OnlineProofRule::PredicateDenotation,
        OracleRuleHeader::Primitive(judgment) => OnlineProofRule::Primitive(judgment),
        OracleRuleHeader::SemanticAxiom { index } => OnlineProofRule::SemanticAxiom { index },
        OracleRuleHeader::Assumption { index } => OnlineProofRule::Assumption { index },
        OracleRuleHeader::ConjunctionIntroduction { count } => {
            OnlineProofRule::ConjunctionIntroduction { count }
        }
        OracleRuleHeader::ConjunctionElimination { conjunct } => {
            OnlineProofRule::ConjunctionElimination { conjunct }
        }
        OracleRuleHeader::DisjunctionIntroduction { index } => {
            OnlineProofRule::DisjunctionIntroduction { index }
        }
        OracleRuleHeader::DisjunctionElimination { branch_count } => {
            OnlineProofRule::DisjunctionElimination { branch_count }
        }
        OracleRuleHeader::ImplicationIntroduction => OnlineProofRule::ImplicationIntroduction,
        OracleRuleHeader::ImplicationElimination => OnlineProofRule::ImplicationElimination,
        OracleRuleHeader::EqualityTransitivity { right_first } => {
            OnlineProofRule::EqualityTransitivity { right_first }
        }
        OracleRuleHeader::EqualitySymmetry => OnlineProofRule::EqualitySymmetry,
        OracleRuleHeader::IntegerOrderWeakening => OnlineProofRule::IntegerOrderWeakening,
        OracleRuleHeader::IntegerOrderDiscreteness => OnlineProofRule::IntegerOrderDiscreteness,
        OracleRuleHeader::IntegerMathOrderTranslation { addend } => {
            OnlineProofRule::IntegerMathOrderTranslation { addend }
        }
        OracleRuleHeader::IntegerOrderAntisymmetry => OnlineProofRule::IntegerOrderAntisymmetry,
        OracleRuleHeader::IntegerSubtractOrder => OnlineProofRule::IntegerSubtractOrder,
        OracleRuleHeader::IntegerAddOrder => OnlineProofRule::IntegerAddOrder,
        OracleRuleHeader::IntegerSubtractAntitone => OnlineProofRule::IntegerSubtractAntitone,
        OracleRuleHeader::IntegerLessOrEqualTransitivity { right_first } => {
            OnlineProofRule::IntegerLessOrEqualTransitivity { right_first }
        }
        OracleRuleHeader::IntegerStrictOrderTransitivity { right_first } => {
            OnlineProofRule::IntegerStrictOrderTransitivity { right_first }
        }
        OracleRuleHeader::IntegerOrderSubstitution {
            endpoint,
            order_mode,
        } => OnlineProofRule::IntegerOrderSubstitution {
            endpoint,
            order_mode: order_mode as u8,
        },
        OracleRuleHeader::IntegerAffineBound { witness } => {
            OnlineProofRule::IntegerAffineBound { witness }
        }
        OracleRuleHeader::IntegerExactAddDefinitionBound { definition_axiom } => {
            OnlineProofRule::IntegerExactAddDefinitionBound { definition_axiom }
        }
        OracleRuleHeader::IntegerExactSubtractDefinitionBound { definition_axiom } => {
            OnlineProofRule::IntegerExactSubtractDefinitionBound { definition_axiom }
        }
        OracleRuleHeader::IntegerCastBound { witness } => {
            OnlineProofRule::IntegerCastBound { witness }
        }
        OracleRuleHeader::IntegerCorrelatedForbiddenRoots { witness } => {
            OnlineProofRule::IntegerCorrelatedForbiddenRoots { witness }
        }
        OracleRuleHeader::IntegerPowerOfTwoOrder => OnlineProofRule::IntegerPowerOfTwoOrder,
        OracleRuleHeader::IeeeFloatOrderChain { count } => {
            OnlineProofRule::IeeeFloatOrderChain { count }
        }
        OracleRuleHeader::FloatMeaningNormalization { count } => {
            OnlineProofRule::FloatMeaningNormalization { count }
        }
        OracleRuleHeader::FloatIntegerConversion { has_computed } => {
            OnlineProofRule::FloatIntegerConversion { has_computed }
        }
        OracleRuleHeader::IntegerFloatExact => OnlineProofRule::IntegerFloatExact,
        OracleRuleHeader::StructuralCaseExhaustion => OnlineProofRule::StructuralCaseExhaustion,
        OracleRuleHeader::IntegerMultiplyOrder => OnlineProofRule::IntegerMultiplyOrder,
        OracleRuleHeader::IntegerMathRemainderZero { count } => {
            OnlineProofRule::IntegerMathRemainderZero { count }
        }
    }
}

fn from_online_proof_rule(
    rule: &terminal_semantics::proof_admission::OnlineProofRule,
) -> Result<OracleRuleHeader, terminal_semantics::proof_admission::ProofError> {
    use terminal_semantics::proof_admission::OnlineProofRule;
    Ok(match rule {
        OnlineProofRule::ValueEqualityTransport { equality_count } => {
            OracleRuleHeader::ValueEqualityTransport {
                equality_count: *equality_count,
            }
        }
        OnlineProofRule::PredicateDenotation => OracleRuleHeader::PredicateDenotation,
        OnlineProofRule::Primitive(judgment) => OracleRuleHeader::Primitive(*judgment),
        OnlineProofRule::SemanticAxiom { index } => {
            OracleRuleHeader::SemanticAxiom { index: *index }
        }
        OnlineProofRule::Assumption { index } => OracleRuleHeader::Assumption { index: *index },
        OnlineProofRule::ConjunctionIntroduction { count } => {
            OracleRuleHeader::ConjunctionIntroduction { count: *count }
        }
        OnlineProofRule::ConjunctionElimination { conjunct } => {
            OracleRuleHeader::ConjunctionElimination {
                conjunct: *conjunct,
            }
        }
        OnlineProofRule::DisjunctionIntroduction { index } => {
            OracleRuleHeader::DisjunctionIntroduction { index: *index }
        }
        OnlineProofRule::DisjunctionElimination { branch_count } => {
            OracleRuleHeader::DisjunctionElimination {
                branch_count: *branch_count,
            }
        }
        OnlineProofRule::ImplicationIntroduction => OracleRuleHeader::ImplicationIntroduction,
        OnlineProofRule::ImplicationElimination => OracleRuleHeader::ImplicationElimination,
        OnlineProofRule::EqualityTransitivity { right_first } => {
            OracleRuleHeader::EqualityTransitivity {
                right_first: *right_first,
            }
        }
        OnlineProofRule::EqualitySymmetry => OracleRuleHeader::EqualitySymmetry,
        OnlineProofRule::IntegerOrderWeakening => OracleRuleHeader::IntegerOrderWeakening,
        OnlineProofRule::IntegerOrderDiscreteness => OracleRuleHeader::IntegerOrderDiscreteness,
        OnlineProofRule::IntegerMathOrderTranslation { addend } => {
            OracleRuleHeader::IntegerMathOrderTranslation {
                addend: std::sync::Arc::clone(addend),
            }
        }
        OnlineProofRule::IntegerOrderAntisymmetry => OracleRuleHeader::IntegerOrderAntisymmetry,
        OnlineProofRule::IntegerSubtractOrder => OracleRuleHeader::IntegerSubtractOrder,
        OnlineProofRule::IntegerAddOrder => OracleRuleHeader::IntegerAddOrder,
        OnlineProofRule::IntegerSubtractAntitone => OracleRuleHeader::IntegerSubtractAntitone,
        OnlineProofRule::IntegerLessOrEqualTransitivity { right_first } => {
            OracleRuleHeader::IntegerLessOrEqualTransitivity {
                right_first: *right_first,
            }
        }
        OnlineProofRule::IntegerStrictOrderTransitivity { right_first } => {
            OracleRuleHeader::IntegerStrictOrderTransitivity {
                right_first: *right_first,
            }
        }
        OnlineProofRule::IntegerOrderSubstitution {
            endpoint,
            order_mode,
        } => {
            let decoded_mode = SubstitutionOrderMode::from_choice(usize::from(*order_mode))
                .map_err(|_| {
                    terminal_semantics::proof_admission::ProofError::RulePremiseMismatch(
                        "malformed oracle proof bitstream",
                    )
                })?;
            OracleRuleHeader::IntegerOrderSubstitution {
                endpoint: *endpoint,
                order_mode: decoded_mode,
            }
        }
        OnlineProofRule::IntegerAffineBound { witness } => OracleRuleHeader::IntegerAffineBound {
            witness: std::sync::Arc::clone(witness),
        },
        OnlineProofRule::IntegerExactAddDefinitionBound { definition_axiom } => {
            OracleRuleHeader::IntegerExactAddDefinitionBound {
                definition_axiom: *definition_axiom,
            }
        }
        OnlineProofRule::IntegerExactSubtractDefinitionBound { definition_axiom } => {
            OracleRuleHeader::IntegerExactSubtractDefinitionBound {
                definition_axiom: *definition_axiom,
            }
        }
        OnlineProofRule::IntegerCastBound { witness } => OracleRuleHeader::IntegerCastBound {
            witness: std::sync::Arc::clone(witness),
        },
        OnlineProofRule::IntegerCorrelatedForbiddenRoots { witness } => {
            OracleRuleHeader::IntegerCorrelatedForbiddenRoots {
                witness: std::sync::Arc::clone(witness),
            }
        }
        OnlineProofRule::IntegerPowerOfTwoOrder => OracleRuleHeader::IntegerPowerOfTwoOrder,
        OnlineProofRule::IeeeFloatOrderChain { count } => {
            OracleRuleHeader::IeeeFloatOrderChain { count: *count }
        }
        OnlineProofRule::FloatMeaningNormalization { count } => {
            OracleRuleHeader::FloatMeaningNormalization { count: *count }
        }
        OnlineProofRule::FloatIntegerConversion { has_computed } => {
            OracleRuleHeader::FloatIntegerConversion {
                has_computed: *has_computed,
            }
        }
        OnlineProofRule::IntegerFloatExact => OracleRuleHeader::IntegerFloatExact,
        OnlineProofRule::StructuralCaseExhaustion => OracleRuleHeader::StructuralCaseExhaustion,
        OnlineProofRule::IntegerMultiplyOrder => OracleRuleHeader::IntegerMultiplyOrder,
        OnlineProofRule::IntegerMathRemainderZero { count } => {
            OracleRuleHeader::IntegerMathRemainderZero { count: *count }
        }
    })
}

struct OracleStreamAdapter<'wire, 'premises, 'scratch> {
    decoder: OracleStreamDecoder<'wire, 'premises>,
    scratch: &'scratch mut SealDecodeScratch,
}

impl terminal_semantics::proof_admission::OnlineProofStream for OracleStreamAdapter<'_, '_, '_> {
    fn next_root(
        &mut self,
        goal: &Proposition,
    ) -> Result<
        (
            Option<Proposition>,
            terminal_semantics::proof_admission::OnlineProofRule,
        ),
        terminal_semantics::proof_admission::ProofError,
    > {
        let (conclusion, header) = self
            .decoder
            .next_node(
                ChildSlot::Synthesized,
                Some(goal.clone()),
                None,
                &mut self.scratch.prop_scratch,
                &mut self.scratch.scalar_scratch,
                &mut self.scratch.integer_scratch,
            )
            .map_err(|_| {
                terminal_semantics::proof_admission::ProofError::RulePremiseMismatch(
                    "malformed oracle proof bitstream",
                )
            })?;
        Ok((conclusion, to_online_proof_rule(header)))
    }

    fn next_child(
        &mut self,
        parent_rule: &terminal_semantics::proof_admission::OnlineProofRule,
        parent_conclusion: Option<&Proposition>,
        prior_child_conclusions: &[&Proposition],
        position: usize,
    ) -> Result<
        (
            Option<Proposition>,
            terminal_semantics::proof_admission::OnlineProofRule,
        ),
        terminal_semantics::proof_admission::ProofError,
    > {
        let parent_header = from_online_proof_rule(parent_rule)?;
        let (slot, synthesized, child_hint) = child_decode_context(
            &parent_header,
            parent_conclusion,
            self.decoder.current_parent_endpoint_hint(),
            prior_child_conclusions,
            position,
        );
        let (conclusion, header) = self
            .decoder
            .next_node(
                slot,
                synthesized,
                child_hint,
                &mut self.scratch.prop_scratch,
                &mut self.scratch.scalar_scratch,
                &mut self.scratch.integer_scratch,
            )
            .map_err(|_| {
                terminal_semantics::proof_admission::ProofError::RulePremiseMismatch(
                    "malformed oracle proof bitstream",
                )
            })?;
        Ok((conclusion, to_online_proof_rule(header)))
    }

    fn finish_regular_node(
        &mut self,
        rule: &terminal_semantics::proof_admission::OnlineProofRule,
        conclusion: Option<Proposition>,
        child_conclusions: &[&Proposition],
    ) -> Result<Proposition, terminal_semantics::proof_admission::ProofError> {
        let header = from_online_proof_rule(rule)?;
        self.decoder
            .finish_regular_node(&header, conclusion, child_conclusions)
            .map_err(|_| {
                terminal_semantics::proof_admission::ProofError::RulePremiseMismatch(
                    "malformed oracle proof bitstream",
                )
            })
    }

    fn push_local_scope(&mut self, assumption: Option<Proposition>) {
        self.decoder.push_local_scope(assumption);
    }

    fn pop_local_scope(&mut self) {
        self.decoder.pop_local_scope();
    }

    fn finish(&mut self) -> Result<(), terminal_semantics::proof_admission::ProofError> {
        self.decoder.finish_exact().map_err(|_| {
            terminal_semantics::proof_admission::ProofError::RulePremiseMismatch(
                "malformed oracle proof bitstream",
            )
        })
    }
}

/// Verifies an oracle bitstream online through `proof-admission` in O(nodes)
/// time and O(depth) stack RAM with zero syntactic `ProofNode` tree allocation.
#[allow(clippy::too_many_arguments)]
pub(super) fn verify_operation_evidence_oracle_online(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    seal_axioms: &[Proposition],
    verified_axioms: &[Proposition],
    identity: EvidenceIdentity,
    proof_system_marker: ProofSystemMarker,
    bit_bytes: &[u8],
    literal_bytes: &[u8],
) -> Result<
    terminal_semantics::proof_admission::AcceptedFactRoute,
    terminal_semantics::proof_admission::EvidenceError,
> {
    with_seal_decode_scratch(|scratch| {
        let decoder = OracleStreamDecoder::new(assumptions, seal_axioms, bit_bytes, literal_bytes)
            .map_err(|_| {
                terminal_semantics::proof_admission::EvidenceError::ProofEvidence(
                    terminal_semantics::proof_admission::ProofError::RulePremiseMismatch(
                        "malformed oracle proof bitstream",
                    ),
                )
            })?;
        let mut adapter = OracleStreamAdapter { decoder, scratch };
        terminal_semantics::proof_admission::verify_online_proof_stream(
            context,
            goal,
            assumptions,
            verified_axioms,
            identity,
            proof_system_marker,
            &mut adapter,
        )
    })
}

// ---------------------------------------------------------------------------
// `PSIOEVD\0` Format Marker 3 Wire Encoder & Constant-RAM Streaming Decoder
// ---------------------------------------------------------------------------

/// Encodes operation evidence as a separate companion to the semantic module
/// using format marker 3 (deduplicated proposition pool + columnar relative-ID
/// raw SHA-256 fingerprints + packed columnar metadata and oracle PCC bitstreams).
pub fn encode_operation_evidence(evidence: &EvidenceSeals) -> Result<Vec<u8>, CodecError> {
    let mut writer = Writer::default();
    encode_operation_evidence_into(evidence, &mut writer)?;
    Ok(writer.finish())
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

    // Verify all seal fingerprints (parallelized when large).
    let single_threaded = total_seals < 256
        || chunks.len() <= 1
        || std::thread::available_parallelism().map_or(1, |count| count.get()) <= 1;
    if single_threaded {
        for chunk in &chunks {
            for seal in *chunk {
                if compute_seal_fingerprint(
                    &base_digest,
                    seal.machine,
                    seal.obligation,
                    &seal.payload,
                )? != seal.fingerprint
                {
                    return Err(CodecError::MalformedMathematicalProofEvidence(
                        "operation evidence seal fingerprint mismatch",
                    ));
                }
            }
        }
    } else {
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
        let checks = terminal_semantics::ordered_work::map_batches(slice_batches, |batch| {
            for chunk in batch {
                for seal in *chunk {
                    if compute_seal_fingerprint(
                        &base_digest,
                        seal.machine,
                        seal.obligation,
                        &seal.payload,
                    )? != seal.fingerprint
                    {
                        return Err(CodecError::MalformedMathematicalProofEvidence(
                            "operation evidence seal fingerprint mismatch",
                        ));
                    }
                }
            }
            Ok::<(), CodecError>(())
        });
        for result in checks {
            result?;
        }
    }

    // Build deduplicated proposition pool + columnar metadata/bits/literals.
    let mut pool = PropositionBytePool::new();
    let mut next_expected_new_id = 0usize;
    let mut prev_assumptions = Vec::new();
    let mut prev_axioms = Vec::new();
    let mut machines_col = Writer::with_capacity(total_seals.saturating_mul(2));
    let mut obligations_col = Writer::with_capacity(total_seals.saturating_mul(2));
    let mut identities_col = Writer::with_capacity(total_seals);
    let mut markers_col = Writer::with_capacity(total_seals);
    let mut bit_lens_col = Writer::with_capacity(total_seals.saturating_mul(2));
    let mut literal_lens_col = Writer::with_capacity(total_seals.saturating_mul(2));
    let mut pool_refs_col = Writer::with_capacity(total_seals.saturating_mul(8));
    let mut bits_column = Vec::with_capacity(total_seals.saturating_mul(16));
    let mut literals_column = Vec::with_capacity(total_seals.saturating_mul(16));
    let mut fingerprints = Vec::with_capacity(total_seals.saturating_mul(32));

    for chunk in &chunks {
        for seal in *chunk {
            let raw = parse_raw_seal_parts(seal)?;
            write_uleb128(&mut machines_col, seal.machine.get());
            write_uleb128(&mut obligations_col, seal.obligation.get());
            write_uleb128(&mut identities_col, raw.identity.get());
            write_uleb128(
                &mut markers_col,
                u64::from(raw.proof_system_marker.get() - 1),
            );
            write_usize(&mut bit_lens_col, raw.bit_bytes.len())?;
            write_usize(&mut literal_lens_col, raw.literal_bytes.len())?;

            let goal_idx = pool.intern(raw.goal_bytes)?;
            write_hybrid_pool_index(&mut pool_refs_col, goal_idx, &mut next_expected_new_id)?;
            write_hypothesis_pool_refs(
                &mut pool_refs_col,
                &raw.assumption_slices,
                &mut pool,
                &mut next_expected_new_id,
                &mut prev_assumptions,
            )?;
            write_hypothesis_pool_refs(
                &mut pool_refs_col,
                &raw.axiom_slices,
                &mut pool,
                &mut next_expected_new_id,
                &mut prev_axioms,
            )?;
            bits_column.extend_from_slice(raw.bit_bytes);
            literals_column.extend_from_slice(raw.literal_bytes);
            fingerprints.extend_from_slice(&seal.fingerprint);
        }
    }

    let pool_bytes_est: usize = pool.entries().iter().map(|entry| entry.len()).sum();
    let mut body = Writer::with_capacity(
        pool_bytes_est
            .saturating_add(machines_col.as_bytes().len())
            .saturating_add(obligations_col.as_bytes().len())
            .saturating_add(identities_col.as_bytes().len())
            .saturating_add(markers_col.as_bytes().len())
            .saturating_add(bit_lens_col.as_bytes().len())
            .saturating_add(literal_lens_col.as_bytes().len())
            .saturating_add(pool_refs_col.as_bytes().len())
            .saturating_add(bits_column.len())
            .saturating_add(literals_column.len())
            .saturating_add(16),
    );
    write_usize(&mut body, pool.entries().len())?;
    for entry in pool.entries() {
        body.bytes(entry);
    }
    body.bytes(machines_col.as_bytes());
    body.bytes(obligations_col.as_bytes());
    body.bytes(identities_col.as_bytes());
    body.bytes(markers_col.as_bytes());
    body.bytes(bit_lens_col.as_bytes());
    body.bytes(literal_lens_col.as_bytes());
    body.bytes(pool_refs_col.as_bytes());
    body.bytes(&bits_column);
    body.bytes(&literals_column);

    writer.bytes(&fingerprints);
    crate::packed::write(writer, body.as_bytes())?;
    Ok(())
}

/// Decodes canonical `PSIOEVD\0` format-3 companion data, streaming every oracle
/// certificate in constant RAM (zero `ProofNode` allocation) and verifying all
/// SHA-256 fingerprints.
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

pub(crate) struct SealDecodeScratch {
    pub(crate) prop_scratch: TermTableScratch<Proposition>,
    pub(crate) scalar_scratch: TermTableScratch<ScalarTerm>,
    pub(crate) integer_scratch: TermTableScratch<IntegerMathTerm>,
}

impl SealDecodeScratch {
    pub(crate) fn new() -> Self {
        Self {
            prop_scratch: TermTableScratch::new(),
            scalar_scratch: TermTableScratch::new(),
            integer_scratch: TermTableScratch::new(),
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

pub(crate) fn with_seal_decode_scratch<ResultValue>(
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

pub(crate) struct ParsedSealRow {
    pub(crate) machine: MachineId,
    pub(crate) obligation: ObligationId,
    pub(crate) goal_idx: usize,
    pub(crate) assumption_indices: Vec<usize>,
    pub(crate) axiom_indices: Vec<usize>,
    pub(crate) identity: EvidenceIdentity,
    pub(crate) proof_system_marker: ProofSystemMarker,
    pub(crate) bit_range: std::ops::Range<usize>,
    pub(crate) literal_range: std::ops::Range<usize>,
}

/// Validates oracle bitstreams and assembles [`ObligationEvidenceSeal`]s in
/// constant RAM per seal (zero `ProofNode` AST allocation), parallelizing
/// across worker batches when large. When `expected_fingerprints` is `Some`,
/// every seal's SHA-256 fingerprint is checked strictly against it; when `None`
/// (Section 6), the seal's fingerprint is computed fresh.
pub(crate) fn validate_and_materialize_pooled_seals(
    unpacked: &[u8],
    pool: &DecodedPropositionPool,
    rows: &[ParsedSealRow],
    bits_column: &[u8],
    literals_column: &[u8],
    expected_fingerprints: Option<&[u8]>,
) -> Result<Vec<ObligationEvidenceSeal>, CodecError> {
    let base_digest = crate::digest_encoder::DomainDigestEncoder::new(DOMAIN);
    let process_one = |row_index: usize,
                       row: &ParsedSealRow,
                       scratch: &mut SealDecodeScratch,
                       assumptions_buf: &mut Vec<Proposition>,
                       axioms_buf: &mut Vec<Proposition>|
     -> Result<ObligationEvidenceSeal, CodecError> {
        let goal = pool
            .propositions
            .get(row.goal_idx)
            .ok_or(CodecError::NonCanonicalEncoding)?;
        assumptions_buf.clear();
        for &pool_idx in &row.assumption_indices {
            assumptions_buf.push(
                pool.propositions
                    .get(pool_idx)
                    .ok_or(CodecError::NonCanonicalEncoding)?
                    .clone(),
            );
        }
        axioms_buf.clear();
        for &pool_idx in &row.axiom_indices {
            axioms_buf.push(
                pool.propositions
                    .get(pool_idx)
                    .ok_or(CodecError::NonCanonicalEncoding)?
                    .clone(),
            );
        }
        let bit_bytes = &bits_column[row.bit_range.clone()];
        let literal_bytes = &literals_column[row.literal_range.clone()];
        let _node_count = validate_oracle_proof_streams(
            goal,
            assumptions_buf,
            axioms_buf,
            bit_bytes,
            literal_bytes,
            &mut scratch.prop_scratch,
            &mut scratch.scalar_scratch,
            &mut scratch.integer_scratch,
        )?;
        let (payload, goal_end) = assemble_seal_payload_from_pool(
            unpacked,
            &pool.spans,
            row.goal_idx,
            &row.assumption_indices,
            &row.axiom_indices,
            row.identity,
            row.proof_system_marker,
            bit_bytes,
            literal_bytes,
        )?;
        let computed =
            compute_seal_fingerprint(&base_digest, row.machine, row.obligation, &payload)?;
        if let Some(raw_fps) = expected_fingerprints {
            let fp_offset = row_index * 32;
            let expected = &raw_fps[fp_offset..fp_offset + 32];
            if computed != expected {
                return Err(CodecError::MalformedMathematicalProofEvidence(
                    "operation evidence seal fingerprint mismatch",
                ));
            }
        }
        Ok(ObligationEvidenceSeal {
            machine: row.machine,
            obligation: row.obligation,
            payload,
            goal_end,
            fingerprint: computed,
        })
    };

    let single_threaded = rows.len() < 256
        || std::thread::available_parallelism().map_or(1, |count| count.get()) <= 1;
    if single_threaded {
        return with_seal_decode_scratch(|scratch| {
            let mut seals = Vec::with_capacity(rows.len());
            let mut assumptions_buf = Vec::new();
            let mut axioms_buf = Vec::new();
            for (row_index, row) in rows.iter().enumerate() {
                seals.push(process_one(
                    row_index,
                    row,
                    scratch,
                    &mut assumptions_buf,
                    &mut axioms_buf,
                )?);
            }
            Ok(seals)
        });
    }

    const BATCH_SIZE: usize = 256;
    let batches: Vec<(usize, &[ParsedSealRow])> = rows
        .chunks(BATCH_SIZE)
        .enumerate()
        .map(|(batch_index, slice)| (batch_index * BATCH_SIZE, slice))
        .collect();
    let results = terminal_semantics::ordered_work::map_batches(batches, |(base_index, slice)| {
        with_seal_decode_scratch(|scratch| {
            let mut batch_seals = Vec::with_capacity(slice.len());
            let mut assumptions_buf = Vec::new();
            let mut axioms_buf = Vec::new();
            for (local_index, row) in slice.iter().enumerate() {
                batch_seals.push(process_one(
                    base_index + local_index,
                    row,
                    scratch,
                    &mut assumptions_buf,
                    &mut axioms_buf,
                )?);
            }
            Ok::<_, CodecError>(batch_seals)
        })
    });
    let mut seals = Vec::with_capacity(rows.len());
    for batch_result in results {
        seals.extend(batch_result?);
    }
    Ok(seals)
}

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
    let raw_vocabulary = reader.u16()?;
    let vocabulary_marker = terminal_psi::VocabularyMarker::new(raw_vocabulary)
        .ok_or(CodecError::UnsupportedVocabularyMarker(raw_vocabulary))?;
    let module = crate::TerminalPsiIdentity {
        vocabulary_marker,
        program_fingerprint: crate::SemanticFingerprint::from_bytes(reader.array()?),
    };
    let count = reader.count()? as usize;
    let expected_fp_bytes = count
        .checked_mul(32)
        .ok_or(CodecError::NonCanonicalEncoding)?;
    let fingerprints = reader.take(expected_fp_bytes)?;
    let mut account = crate::LoadAccount::open(Default::default(), bytes.len())?;
    let unpacked = crate::packed::read(&mut reader, &mut account)?;
    if reader.remaining() != 0 {
        return Err(CodecError::TrailingBytes(reader.remaining()));
    }

    let mut body_reader = Reader::new_untracked(&unpacked);
    let pool =
        with_seal_decode_scratch(|scratch| decode_proposition_pool(&mut body_reader, scratch))?;
    let pool_len = pool.propositions.len();
    if count > body_reader.remaining() / 9 {
        return Err(CodecError::UnexpectedEnd);
    }

    let mut machines = Vec::with_capacity(count);
    for _ in 0..count {
        let raw = read_uleb128(&mut body_reader)?;
        machines.push(
            MachineId::new(raw).ok_or(CodecError::ZeroIdentity("operation evidence machine"))?,
        );
    }
    let mut obligations = Vec::with_capacity(count);
    for _ in 0..count {
        let raw = read_uleb128(&mut body_reader)?;
        obligations.push(
            ObligationId::new(raw)
                .ok_or(CodecError::ZeroIdentity("operation evidence obligation"))?,
        );
    }
    let mut identities = Vec::with_capacity(count);
    for _ in 0..count {
        let raw = read_uleb128(&mut body_reader)?;
        identities.push(
            EvidenceIdentity::new(raw)
                .ok_or(CodecError::ZeroIdentity("proof evidence identity"))?,
        );
    }
    let mut markers = Vec::with_capacity(count);
    for _ in 0..count {
        let raw = read_uleb128(&mut body_reader)?
            .checked_add(1)
            .and_then(|value| u16::try_from(value).ok())
            .ok_or(CodecError::NonCanonicalEncoding)?;
        markers.push(ProofSystemMarker::new(raw).ok_or(
            CodecError::MalformedStructuralFoundation("unsupported proof-system marker"),
        )?);
    }
    let mut bit_ranges = Vec::with_capacity(count);
    let mut total_bit_bytes = 0usize;
    for _ in 0..count {
        let bit_len = read_usize(&mut body_reader)?;
        let bit_end = total_bit_bytes
            .checked_add(bit_len)
            .ok_or(CodecError::NonCanonicalEncoding)?;
        bit_ranges.push(total_bit_bytes..bit_end);
        total_bit_bytes = bit_end;
    }
    let mut literal_ranges = Vec::with_capacity(count);
    let mut total_literal_bytes = 0usize;
    for _ in 0..count {
        let literal_len = read_usize(&mut body_reader)?;
        let literal_end = total_literal_bytes
            .checked_add(literal_len)
            .ok_or(CodecError::NonCanonicalEncoding)?;
        literal_ranges.push(total_literal_bytes..literal_end);
        total_literal_bytes = literal_end;
    }

    let mut rows = Vec::with_capacity(count);
    let mut next_expected_new_id = 0usize;
    let mut prev_assumptions = Vec::new();
    let mut prev_axioms = Vec::new();
    for index in 0..count {
        let goal_idx =
            read_hybrid_pool_index(&mut body_reader, pool_len, &mut next_expected_new_id)?;
        let assumption_indices = read_hypothesis_pool_refs(
            &mut body_reader,
            pool_len,
            &mut next_expected_new_id,
            &mut prev_assumptions,
        )?;
        let axiom_indices = read_hypothesis_pool_refs(
            &mut body_reader,
            pool_len,
            &mut next_expected_new_id,
            &mut prev_axioms,
        )?;
        rows.push(ParsedSealRow {
            machine: machines[index],
            obligation: obligations[index],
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
        return Err(CodecError::NonCanonicalEncoding);
    }
    let bits_column = body_reader.take(total_bit_bytes)?;
    let literals_column = body_reader.take(total_literal_bytes)?;
    if body_reader.remaining() != 0 {
        return Err(CodecError::TrailingBytes(body_reader.remaining()));
    }

    let seals = validate_and_materialize_pooled_seals(
        &unpacked,
        &pool,
        &rows,
        bits_column,
        literals_column,
        Some(fingerprints),
    )?;
    for seal in seals {
        accept(seal)?;
    }
    Ok(module)
}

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
        output_bytes: &mut Vec<u8>,
    ) -> Result<Self, CodecError> {
        let mut writer = Writer::with_bytes(std::mem::take(output_bytes));
        let result = encode_operation_evidence_into(&evidence, &mut writer);
        *output_bytes = writer.finish();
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
