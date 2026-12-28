// Oracle-Based Proof-Carrying Code (PCC) bitstream encoder, constant-RAM
// online streaming validator/decoder, and `proof-admission` stream adapter
// (Necula & Rahul, POPL '01: 0 bits when only 1 choice applies; exact
// `ceil(log2(N))` bits when `N` choices exist).
//
// Wire representation for one oracle proof certificate:
//   identity (uleb128, non-zero)
//   || proof_system_marker (u16 LE)
//   || bit_bytes_len (uleb128) || bit_bytes
//   || literal_bytes_len (uleb128) || literal_bytes
//
// Every finite choice is packed LSB-first into `bit_bytes`:
//   - Synthesized conclusion flag: 1 bit when the parent slot offers a
//     synthesized conclusion (0 bits otherwise). When set, the conclusion is
//     known before the rule tag, narrowing both the applicable rule menu and
//     applicable `PrimitiveJudgment` menu (0 bits whenever 1 choice applies)
//     and emitting 0 literal bytes for the conclusion.
//   - Rule tag: `ceil(log2(K))` bits over `applicable_rules(known_conclusion,
//     available_assumptions, available_axioms)`, excluding `Assumption` when
//     no assumptions are in scope and excluding axiom-citing rules when no
//     axioms are in scope.
//   - `PrimitiveJudgment`: `ceil(log2(M))` bits over
//     `applicable_primitive_judgments(known_conclusion)` (0 bits for `Truth`,
//     non-reflexive closed integer equality, and IEEE float/conversion goals).
//   - `Assumption` index: `ceil(log2(available_assumptions))` bits (0 bits when
//     only 1 assumption is in scope; fails closed when 0).
//   - `SemanticAxiom` / `IntegerExactAddDefinitionBound` /
//     `IntegerExactSubtractDefinitionBound` index: `ceil(log2(available_axioms))`
//     bits (0 bits when only 1 axiom is present; fails closed when 0).
//   - `IntegerOrderSubstitution`: 1 bit for `endpoint`, plus (when conclusion
//     is known top-down) a 3-way `order_mode` choice so `[relation, equality]`
//     synthesizes `equality` directly from `(parent, relation, endpoint)` in 0
//     literal bytes.
//   - `EqualityTransitivity` / `IntegerLessOrEqualTransitivity` /
//     `IntegerStrictOrderTransitivity`: 1 bit `right_first` when conclusion is
//     known top-down so decoding a leaf/bottom-up `right` child synthesizes
//     `left` in 0 literal bytes.
//   - `FloatIntegerConversion.computed`: 1 bit (2-way).
//   - `IntegerMathOrderTranslation.addend`: 1 bit when the addend can be
//     inferred directly from the parent conclusion (0 literal bytes on match).
//   - Conclusion mode (only when not already synthesized): dynamically
//     narrowed to modes actually available for the rule/cited premise (0 bits
//     when only `Explicit` applies; 0 literal bytes for `ForcedTruth`,
//     `Premise`, `LiftedPremise`, `LoweredPremise`, and `BottomUp` post-order
//     synthesis across 14 deterministic inference rules).
//
// Soundness / fail-closed invariants:
//   - Any out-of-range choice (`value >= choice_count`), zero-choice menu,
//     non-canonical mode/synthesis alias, truncated stream, non-zero trailing
//     pad bit in the final oracle byte, trailing unread byte in either stream,
//     or node count exceeding `MAX_ORACLE_PROOF_NODES` fails closed immediately.
//   - `validate_oracle_proof_streams` and `OracleStreamDecoder` stream pre-order
//     in O(nodes) time and O(depth) stack RAM with zero `ProofNode` AST
//     allocation and zero host recursion.

use std::sync::Arc;

use psi_declaration_encoding::terms::table::TermTableScratch;
use semantic_vocabulary::{
    BooleanWidth, EvidenceIdentity, IntegerCarrier, IntegerMathLiteral, IntegerMathTerm,
    IntegerSign, IntegerType, IntegerValue, IntegerWidth, Proposition, ScalarTerm, ScalarType,
    ValueId,
};
use terminal_psi::{
    CorrelatedAffineBranchWitness, CorrelatedAffineStepWitness, IntegerAffineWitness,
    IntegerCastChainWitness, IntegerCorrelatedForbiddenRootWitness, PrimitiveJudgment,
    ProofEvidenceEnvelope, ProofNode, ProofRule, ProofSystemMarker,
};

use crate::CodecError;
use crate::wire::{Reader, Writer};

/// Total `ProofRule` wire tags (`0..=35`).
pub const ORACLE_RULE_COUNT: usize = 36;
/// Total `PrimitiveJudgment` wire tags (`0..=5`).
pub const ORACLE_JUDGMENT_COUNT: usize = 6;
/// Hard node/step budget per oracle certificate to bound adversarial inputs.
pub const MAX_ORACLE_PROOF_NODES: usize = 1 << 20;

const ORACLE_MALFORMED: CodecError =
    CodecError::MalformedStructuralFoundation("malformed oracle proof bitstream");

// ---------------------------------------------------------------------------
// Exact `ceil(log2(N))` choice bit codec (0 bits when N <= 1)
// ---------------------------------------------------------------------------

/// Exact bit width needed to encode an `N`-way choice (`0` when `N <= 1`).
#[inline]
pub const fn choice_bit_width(choice_count: usize) -> u32 {
    if choice_count <= 1 {
        0
    } else {
        usize::BITS - (choice_count - 1).leading_zeros()
    }
}

/// LSB-first oracle bitstream writer.
#[derive(Default)]
pub struct OracleBitWriter {
    bytes: Vec<u8>,
    bit_offset: u32,
}

impl OracleBitWriter {
    #[inline]
    pub fn with_capacity(byte_capacity: usize) -> Self {
        Self {
            bytes: Vec::with_capacity(byte_capacity),
            bit_offset: 0,
        }
    }

    #[inline]
    pub fn write_choice(&mut self, value: usize, choice_count: usize) -> Result<(), CodecError> {
        if choice_count == 0 || value >= choice_count {
            return Err(ORACLE_MALFORMED);
        }
        let width = choice_bit_width(choice_count);
        if width > 0 {
            self.write_bits(value as u64, width);
        }
        Ok(())
    }

    #[inline]
    fn write_bits(&mut self, mut value: u64, mut width: u32) {
        while width > 0 {
            if self.bit_offset == 0 {
                self.bytes.push(0);
            }
            let room = 8 - self.bit_offset;
            let take = room.min(width);
            let mask = (1u64 << take) - 1;
            let last_index = self.bytes.len() - 1;
            self.bytes[last_index] |= ((value & mask) as u8) << self.bit_offset;
            value >>= take;
            width -= take;
            self.bit_offset = (self.bit_offset + take) & 7;
        }
    }

    #[inline]
    pub fn finish(self) -> Vec<u8> {
        self.bytes
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }
}

/// Online LSB-first oracle bitstream reader. Fails closed on zero-choice menus,
/// out-of-range choice values, premature EOF, non-zero trailing pad bits, or
/// unread trailing bytes.
pub struct OracleBitReader<'bits> {
    bytes: &'bits [u8],
    bit_position: usize,
    total_bits: usize,
}

impl<'bits> OracleBitReader<'bits> {
    #[inline]
    pub fn new(bytes: &'bits [u8]) -> Result<Self, CodecError> {
        let total_bits = bytes
            .len()
            .checked_mul(8)
            .ok_or(CodecError::NonCanonicalEncoding)?;
        Ok(Self {
            bytes,
            bit_position: 0,
            total_bits,
        })
    }

    #[inline]
    pub fn read_choice(&mut self, choice_count: usize) -> Result<usize, CodecError> {
        if choice_count == 0 {
            return Err(ORACLE_MALFORMED);
        }
        let width = choice_bit_width(choice_count);
        if width == 0 {
            return Ok(0);
        }
        let raw = self.read_bits(width)?;
        let value = usize::try_from(raw).map_err(|_| CodecError::NonCanonicalEncoding)?;
        if value >= choice_count {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(value)
    }

    #[inline]
    fn read_bits(&mut self, width: u32) -> Result<u64, CodecError> {
        let width_usize = width as usize;
        let end = self
            .bit_position
            .checked_add(width_usize)
            .ok_or(CodecError::UnexpectedEnd)?;
        if end > self.total_bits {
            return Err(CodecError::UnexpectedEnd);
        }
        let mut value = 0u64;
        let mut produced = 0u32;
        let mut remaining = width;
        while remaining > 0 {
            let byte_index = self.bit_position >> 3;
            let intra_byte = (self.bit_position & 7) as u32;
            let available = 8 - intra_byte;
            let take = available.min(remaining);
            let mask = ((1u16 << take) - 1) as u8;
            let chunk = (self.bytes[byte_index] >> intra_byte) & mask;
            value |= u64::from(chunk) << produced;
            self.bit_position += take as usize;
            produced += take;
            remaining -= take;
        }
        Ok(value)
    }

    /// Requires all remaining pad bits in the final byte to be zero and rejects
    /// any trailing unread bytes.
    #[inline]
    pub fn finish_exact(&mut self) -> Result<(), CodecError> {
        let remaining_in_byte = (8 - (self.bit_position & 7)) & 7;
        if remaining_in_byte != 0 && self.read_bits(remaining_in_byte as u32)? != 0 {
            return Err(CodecError::NonCanonicalEncoding);
        }
        if self.bit_position != self.total_bits {
            let trailing_bytes = (self.total_bits - self.bit_position) / 8;
            return Err(CodecError::TrailingBytes(trailing_bytes));
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Canonical unsigned LEB128 helpers
// ---------------------------------------------------------------------------

#[inline]
pub fn write_uleb128(writer: &mut Writer, mut value: u64) {
    while value >= 0x80 {
        writer.u8((value as u8 & 0x7f) | 0x80);
        value >>= 7;
    }
    writer.u8(value as u8);
}

#[inline]
pub fn read_uleb128(reader: &mut Reader<'_>) -> Result<u64, CodecError> {
    let mut value = 0u64;
    for shift in (0..64).step_by(7) {
        let byte = reader.u8()?;
        if (shift == 63 && byte > 1) || (shift != 0 && byte == 0) {
            return Err(CodecError::NonCanonicalEncoding);
        }
        value |= u64::from(byte & 0x7f) << shift;
        if byte < 0x80 {
            return Ok(value);
        }
    }
    Err(CodecError::NonCanonicalEncoding)
}

#[inline]
pub fn write_usize(writer: &mut Writer, value: usize) -> Result<(), CodecError> {
    let raw = u64::try_from(value).map_err(|_| CodecError::NonCanonicalEncoding)?;
    write_uleb128(writer, raw);
    Ok(())
}

#[inline]
pub fn read_usize(reader: &mut Reader<'_>) -> Result<usize, CodecError> {
    usize::try_from(read_uleb128(reader)?).map_err(|_| CodecError::NonCanonicalEncoding)
}

#[inline]
pub fn read_bounded_count(
    reader: &mut Reader<'_>,
    min_bytes_per_item: usize,
) -> Result<usize, CodecError> {
    let count = read_usize(reader)?;
    if min_bytes_per_item > 0 && count > reader.remaining() / min_bytes_per_item {
        return Err(CodecError::UnexpectedEnd);
    }
    Ok(count)
}

#[inline]
fn write_optional_usize(writer: &mut Writer, value: Option<usize>) -> Result<(), CodecError> {
    let encoded = match value {
        None => 0u64,
        Some(index) => u64::try_from(index)
            .ok()
            .and_then(|raw| raw.checked_add(1))
            .ok_or(CodecError::NonCanonicalEncoding)?,
    };
    write_uleb128(writer, encoded);
    Ok(())
}

#[inline]
fn read_optional_usize(reader: &mut Reader<'_>) -> Result<Option<usize>, CodecError> {
    let raw = read_uleb128(reader)?;
    if raw == 0 {
        return Ok(None);
    }
    let index = raw - 1;
    Ok(Some(
        usize::try_from(index).map_err(|_| CodecError::NonCanonicalEncoding)?,
    ))
}

// ---------------------------------------------------------------------------
// Compact direct ULEB128 Proposition / ScalarTerm / IntegerMathTerm codec
// ---------------------------------------------------------------------------

const MAX_COMPACT_TERM_DEPTH: usize = 32;
const COMPACT_FALLBACK_TAG: u8 = 0xff;

#[inline]
fn zigzag_encode_i64(value: i64) -> u64 {
    ((value << 1) ^ (value >> 63)) as u64
}

#[inline]
fn zigzag_decode_i64(encoded: u64) -> i64 {
    ((encoded >> 1) as i64) ^ (-((encoded & 1) as i64))
}

#[inline]
fn encode_compact_integer_type_tag(integer_type: IntegerType) -> Option<(u8, Option<u16>)> {
    match (
        integer_type.carrier(),
        integer_type.sign(),
        integer_type.width(),
    ) {
        (IntegerCarrier::Fixed, IntegerSign::Unsigned, Some(IntegerWidth::Bits(8))) => {
            Some((0, None))
        }
        (IntegerCarrier::Fixed, IntegerSign::Unsigned, Some(IntegerWidth::Bits(16))) => {
            Some((1, None))
        }
        (IntegerCarrier::Fixed, IntegerSign::Unsigned, Some(IntegerWidth::Bits(32))) => {
            Some((2, None))
        }
        (IntegerCarrier::Fixed, IntegerSign::Unsigned, Some(IntegerWidth::Bits(64))) => {
            Some((3, None))
        }
        (IntegerCarrier::Fixed, IntegerSign::Unsigned, Some(IntegerWidth::Bits(128))) => {
            Some((4, None))
        }
        (IntegerCarrier::Fixed, IntegerSign::Signed, Some(IntegerWidth::Bits(8))) => {
            Some((5, None))
        }
        (IntegerCarrier::Fixed, IntegerSign::Signed, Some(IntegerWidth::Bits(16))) => {
            Some((6, None))
        }
        (IntegerCarrier::Fixed, IntegerSign::Signed, Some(IntegerWidth::Bits(32))) => {
            Some((7, None))
        }
        (IntegerCarrier::Fixed, IntegerSign::Signed, Some(IntegerWidth::Bits(64))) => {
            Some((8, None))
        }
        (IntegerCarrier::Fixed, IntegerSign::Signed, Some(IntegerWidth::Bits(128))) => {
            Some((9, None))
        }
        (IntegerCarrier::Address, _, Some(IntegerWidth::Bits(64))) => Some((10, None)),
        (IntegerCarrier::Address, _, Some(IntegerWidth::Bits(32))) => Some((11, None)),
        (IntegerCarrier::Unbounded, IntegerSign::Unsigned, None) => Some((12, None)),
        (IntegerCarrier::Unbounded, IntegerSign::Signed, None) => Some((13, None)),
        (IntegerCarrier::Fixed, IntegerSign::Unsigned, Some(IntegerWidth::Bits(bits))) => {
            Some((14, Some(bits)))
        }
        (IntegerCarrier::Fixed, IntegerSign::Signed, Some(IntegerWidth::Bits(bits))) => {
            Some((15, Some(bits)))
        }
        (IntegerCarrier::Address, _, Some(IntegerWidth::Bits(bits))) => Some((16, Some(bits))),
        _ => None,
    }
}

#[inline]
fn write_compact_integer_type(
    writer: &mut Writer,
    integer_type: IntegerType,
) -> Result<(), CodecError> {
    let (tag, extra_bits) =
        encode_compact_integer_type_tag(integer_type).ok_or(CodecError::NonCanonicalEncoding)?;
    writer.u8(tag);
    if let Some(bits) = extra_bits {
        write_uleb128(writer, u64::from(bits));
    }
    Ok(())
}

#[inline]
fn read_compact_integer_type(reader: &mut Reader<'_>) -> Result<IntegerType, CodecError> {
    let tag = reader.u8()?;
    let result = match tag {
        0 => IntegerType::new(IntegerSign::Unsigned, 8),
        1 => IntegerType::new(IntegerSign::Unsigned, 16),
        2 => IntegerType::new(IntegerSign::Unsigned, 32),
        3 => IntegerType::new(IntegerSign::Unsigned, 64),
        4 => IntegerType::new(IntegerSign::Unsigned, 128),
        5 => IntegerType::new(IntegerSign::Signed, 8),
        6 => IntegerType::new(IntegerSign::Signed, 16),
        7 => IntegerType::new(IntegerSign::Signed, 32),
        8 => IntegerType::new(IntegerSign::Signed, 64),
        9 => IntegerType::new(IntegerSign::Signed, 128),
        10 => IntegerType::address(64),
        11 => IntegerType::address(32),
        12 => return Ok(IntegerType::unbounded(IntegerSign::Unsigned)),
        13 => return Ok(IntegerType::unbounded(IntegerSign::Signed)),
        14 => {
            let bits = u16::try_from(read_uleb128(reader)?)
                .map_err(|_| CodecError::NonCanonicalEncoding)?;
            if matches!(bits, 8 | 16 | 32 | 64 | 128) {
                return Err(CodecError::NonCanonicalEncoding);
            }
            IntegerType::new(IntegerSign::Unsigned, bits)
        }
        15 => {
            let bits = u16::try_from(read_uleb128(reader)?)
                .map_err(|_| CodecError::NonCanonicalEncoding)?;
            if matches!(bits, 8 | 16 | 32 | 64 | 128) {
                return Err(CodecError::NonCanonicalEncoding);
            }
            IntegerType::new(IntegerSign::Signed, bits)
        }
        16 => {
            let bits = u16::try_from(read_uleb128(reader)?)
                .map_err(|_| CodecError::NonCanonicalEncoding)?;
            if matches!(bits, 32 | 64) {
                return Err(CodecError::NonCanonicalEncoding);
            }
            IntegerType::address(bits)
        }
        _ => return Err(CodecError::NonCanonicalEncoding),
    };
    result.map_err(|_| CodecError::NonCanonicalEncoding)
}

#[inline]
fn can_encode_compact_scalar(term: &ScalarTerm, depth: usize) -> bool {
    if depth > MAX_COMPACT_TERM_DEPTH {
        return false;
    }
    match term {
        ScalarTerm::Value {
            scalar_type: ScalarType::Integer(int_ty),
            ..
        } => encode_compact_integer_type_tag(*int_ty).is_some(),
        ScalarTerm::Integer {
            scalar_type,
            value: IntegerValue::Unsigned(raw),
        } => {
            *raw <= u128::from(u64::MAX) && encode_compact_integer_type_tag(*scalar_type).is_some()
        }
        ScalarTerm::Integer {
            scalar_type,
            value: IntegerValue::Signed(raw),
        } => {
            *raw >= i128::from(i64::MIN)
                && *raw <= i128::from(i64::MAX)
                && encode_compact_integer_type_tag(*scalar_type).is_some()
        }
        ScalarTerm::Boolean(_)
        | ScalarTerm::Value {
            scalar_type: ScalarType::BooleanBits(_),
            ..
        }
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. } => true,
        ScalarTerm::IntegerEqual { scalar_type, .. }
        | ScalarTerm::IntegerLessThan { scalar_type, .. }
        | ScalarTerm::IntegerLessOrEqual { scalar_type, .. }
        | ScalarTerm::ExactIntegerAdd { scalar_type, .. }
        | ScalarTerm::ExactIntegerSubtract { scalar_type, .. }
        | ScalarTerm::ExactIntegerMultiply { scalar_type, .. }
        | ScalarTerm::ExactIntegerDivide { scalar_type, .. }
        | ScalarTerm::ExactIntegerRemainder { scalar_type, .. } => {
            encode_compact_integer_type_tag(*scalar_type).is_some()
        }
        ScalarTerm::IntegerWiden {
            source_type,
            target_type,
            ..
        }
        | ScalarTerm::IntegerExactCast {
            source_type,
            target_type,
            ..
        } => {
            encode_compact_integer_type_tag(*source_type).is_some()
                && encode_compact_integer_type_tag(*target_type).is_some()
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => false,
    }
}

pub fn write_compact_scalar_term(writer: &mut Writer, term: &ScalarTerm) -> Result<(), CodecError> {
    write_compact_scalar_term_inner(writer, term, 0)
}

fn write_compact_scalar_term_inner(
    writer: &mut Writer,
    term: &ScalarTerm,
    depth: usize,
) -> Result<(), CodecError> {
    if !can_encode_compact_scalar(term, depth) {
        writer.u8(COMPACT_FALLBACK_TAG);
        return psi_declaration_encoding::terms::scalar::encode_scalar_term(writer, term);
    }
    let next_depth = depth + 1;
    match term {
        ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(int_ty),
        } => {
            writer.u8(0);
            write_compact_integer_type(writer, *int_ty)?;
            write_uleb128(writer, id.get());
            Ok(())
        }
        ScalarTerm::Integer {
            scalar_type,
            value: IntegerValue::Unsigned(raw),
        } => {
            writer.u8(1);
            write_compact_integer_type(writer, *scalar_type)?;
            write_uleb128(writer, *raw as u64);
            Ok(())
        }
        ScalarTerm::Integer {
            scalar_type,
            value: IntegerValue::Signed(raw),
        } => {
            writer.u8(2);
            write_compact_integer_type(writer, *scalar_type)?;
            write_uleb128(writer, zigzag_encode_i64(*raw as i64));
            Ok(())
        }
        ScalarTerm::Boolean(false) => {
            writer.u8(3);
            Ok(())
        }
        ScalarTerm::Boolean(true) => {
            writer.u8(4);
            Ok(())
        }
        ScalarTerm::Value {
            id,
            scalar_type: ScalarType::BooleanBits(width),
        } => {
            writer.u8(5);
            write_uleb128(writer, u64::from(width.bits()));
            write_uleb128(writer, id.get());
            Ok(())
        }
        ScalarTerm::BooleanNot { operand } => {
            writer.u8(6);
            write_compact_scalar_term_inner(writer, operand, next_depth)
        }
        ScalarTerm::BooleanEqual { left, right } => {
            writer.u8(7);
            write_compact_scalar_term_inner(writer, left, next_depth)?;
            write_compact_scalar_term_inner(writer, right, next_depth)
        }
        ScalarTerm::IntegerEqual {
            scalar_type,
            left,
            right,
        } => {
            writer.u8(8);
            write_compact_integer_type(writer, *scalar_type)?;
            write_compact_scalar_term_inner(writer, left, next_depth)?;
            write_compact_scalar_term_inner(writer, right, next_depth)
        }
        ScalarTerm::IntegerLessThan {
            scalar_type,
            left,
            right,
        } => {
            writer.u8(9);
            write_compact_integer_type(writer, *scalar_type)?;
            write_compact_scalar_term_inner(writer, left, next_depth)?;
            write_compact_scalar_term_inner(writer, right, next_depth)
        }
        ScalarTerm::IntegerLessOrEqual {
            scalar_type,
            left,
            right,
        } => {
            writer.u8(10);
            write_compact_integer_type(writer, *scalar_type)?;
            write_compact_scalar_term_inner(writer, left, next_depth)?;
            write_compact_scalar_term_inner(writer, right, next_depth)
        }
        ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } => {
            writer.u8(11);
            write_compact_integer_type(writer, *scalar_type)?;
            write_compact_scalar_term_inner(writer, left, next_depth)?;
            write_compact_scalar_term_inner(writer, right, next_depth)
        }
        ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } => {
            writer.u8(12);
            write_compact_integer_type(writer, *scalar_type)?;
            write_compact_scalar_term_inner(writer, left, next_depth)?;
            write_compact_scalar_term_inner(writer, right, next_depth)
        }
        ScalarTerm::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        } => {
            writer.u8(13);
            write_compact_integer_type(writer, *scalar_type)?;
            write_compact_scalar_term_inner(writer, left, next_depth)?;
            write_compact_scalar_term_inner(writer, right, next_depth)
        }
        ScalarTerm::ExactIntegerDivide {
            scalar_type,
            left,
            right,
        } => {
            writer.u8(14);
            write_compact_integer_type(writer, *scalar_type)?;
            write_compact_scalar_term_inner(writer, left, next_depth)?;
            write_compact_scalar_term_inner(writer, right, next_depth)
        }
        ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        } => {
            writer.u8(15);
            write_compact_integer_type(writer, *scalar_type)?;
            write_compact_scalar_term_inner(writer, left, next_depth)?;
            write_compact_scalar_term_inner(writer, right, next_depth)
        }
        ScalarTerm::IntegerWiden {
            source_type,
            target_type,
            operand,
        } => {
            writer.u8(16);
            write_compact_integer_type(writer, *source_type)?;
            write_compact_integer_type(writer, *target_type)?;
            write_compact_scalar_term_inner(writer, operand, next_depth)
        }
        ScalarTerm::IntegerExactCast {
            source_type,
            target_type,
            operand,
        } => {
            writer.u8(17);
            write_compact_integer_type(writer, *source_type)?;
            write_compact_integer_type(writer, *target_type)?;
            write_compact_scalar_term_inner(writer, operand, next_depth)
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => Err(CodecError::NonCanonicalEncoding),
    }
}

pub fn read_compact_scalar_term(
    reader: &mut Reader<'_>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
) -> Result<ScalarTerm, CodecError> {
    read_compact_scalar_term_inner(reader, scalar_scratch, 0)
}

fn read_compact_scalar_term_inner(
    reader: &mut Reader<'_>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
    depth: usize,
) -> Result<ScalarTerm, CodecError> {
    let tag = reader.u8()?;
    if tag == COMPACT_FALLBACK_TAG {
        let term =
            psi_declaration_encoding::terms::scalar::decode_scalar_term_in(reader, scalar_scratch)?;
        if can_encode_compact_scalar(&term, depth) {
            return Err(CodecError::NonCanonicalEncoding);
        }
        return Ok(term);
    }
    if depth > MAX_COMPACT_TERM_DEPTH {
        return Err(CodecError::NonCanonicalEncoding);
    }
    let next_depth = depth + 1;
    match tag {
        0 => {
            let int_ty = read_compact_integer_type(reader)?;
            let id = ValueId::new(read_uleb128(reader)?)
                .ok_or(CodecError::ZeroIdentity("scalar value"))?;
            Ok(ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(int_ty),
            })
        }
        1 => {
            let scalar_type = read_compact_integer_type(reader)?;
            let raw = read_uleb128(reader)?;
            ScalarTerm::integer(scalar_type, IntegerValue::Unsigned(u128::from(raw)))
                .map_err(|_| CodecError::NonCanonicalEncoding)
        }
        2 => {
            let scalar_type = read_compact_integer_type(reader)?;
            let raw = zigzag_decode_i64(read_uleb128(reader)?);
            ScalarTerm::integer(scalar_type, IntegerValue::Signed(i128::from(raw)))
                .map_err(|_| CodecError::NonCanonicalEncoding)
        }
        3 => Ok(ScalarTerm::Boolean(false)),
        4 => Ok(ScalarTerm::Boolean(true)),
        5 => {
            let width =
                BooleanWidth::new(read_uleb128(reader)?).ok_or(CodecError::NonCanonicalEncoding)?;
            let id = ValueId::new(read_uleb128(reader)?)
                .ok_or(CodecError::ZeroIdentity("scalar value"))?;
            Ok(ScalarTerm::Value {
                id,
                scalar_type: ScalarType::BooleanBits(width),
            })
        }
        6 => Ok(ScalarTerm::BooleanNot {
            operand: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
        }),
        7 => Ok(ScalarTerm::BooleanEqual {
            left: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
            right: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
        }),
        8 => Ok(ScalarTerm::IntegerEqual {
            scalar_type: read_compact_integer_type(reader)?,
            left: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
            right: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
        }),
        9 => Ok(ScalarTerm::IntegerLessThan {
            scalar_type: read_compact_integer_type(reader)?,
            left: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
            right: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
        }),
        10 => Ok(ScalarTerm::IntegerLessOrEqual {
            scalar_type: read_compact_integer_type(reader)?,
            left: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
            right: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
        }),
        11 => Ok(ScalarTerm::ExactIntegerAdd {
            scalar_type: read_compact_integer_type(reader)?,
            left: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
            right: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
        }),
        12 => Ok(ScalarTerm::ExactIntegerSubtract {
            scalar_type: read_compact_integer_type(reader)?,
            left: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
            right: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
        }),
        13 => Ok(ScalarTerm::ExactIntegerMultiply {
            scalar_type: read_compact_integer_type(reader)?,
            left: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
            right: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
        }),
        14 => Ok(ScalarTerm::ExactIntegerDivide {
            scalar_type: read_compact_integer_type(reader)?,
            left: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
            right: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
        }),
        15 => Ok(ScalarTerm::ExactIntegerRemainder {
            scalar_type: read_compact_integer_type(reader)?,
            left: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
            right: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
        }),
        16 => Ok(ScalarTerm::IntegerWiden {
            source_type: read_compact_integer_type(reader)?,
            target_type: read_compact_integer_type(reader)?,
            operand: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
        }),
        17 => Ok(ScalarTerm::IntegerExactCast {
            source_type: read_compact_integer_type(reader)?,
            target_type: read_compact_integer_type(reader)?,
            operand: Box::new(read_compact_scalar_term_inner(
                reader,
                scalar_scratch,
                next_depth,
            )?),
        }),
        _ => Err(CodecError::NonCanonicalEncoding),
    }
}

#[inline]
fn can_encode_compact_math(term: &IntegerMathTerm, depth: usize) -> bool {
    if depth > MAX_COMPACT_TERM_DEPTH {
        return false;
    }
    match term {
        IntegerMathTerm::MathValue { source_type, .. } => {
            encode_compact_integer_type_tag(*source_type).is_some()
        }
        IntegerMathTerm::IntegerLiteral(_)
        | IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => true,
        IntegerMathTerm::Embed(_) => false,
    }
}

pub fn write_compact_integer_math_term(
    writer: &mut Writer,
    term: &IntegerMathTerm,
) -> Result<(), CodecError> {
    write_compact_integer_math_term_inner(writer, term, 0)
}

fn write_compact_integer_math_term_inner(
    writer: &mut Writer,
    term: &IntegerMathTerm,
    depth: usize,
) -> Result<(), CodecError> {
    if !can_encode_compact_math(term, depth) {
        writer.u8(COMPACT_FALLBACK_TAG);
        return psi_declaration_encoding::terms::integer::encode_integer_math_term(writer, term);
    }
    let next_depth = depth + 1;
    match term {
        IntegerMathTerm::MathValue { source_type, value } => {
            writer.u8(0);
            write_compact_integer_type(writer, *source_type)?;
            write_uleb128(writer, value.get());
            Ok(())
        }
        IntegerMathTerm::IntegerLiteral(literal) => {
            let mag = literal.magnitude();
            if mag <= u128::from(u64::MAX) {
                writer.u8(if literal.negative() { 2 } else { 1 });
                write_uleb128(writer, mag as u64);
            } else {
                writer.u8(3);
                writer.u8(u8::from(literal.negative()));
                write_uleb128(writer, mag as u64);
                write_uleb128(writer, (mag >> 64) as u64);
            }
            Ok(())
        }
        IntegerMathTerm::Add(left, right) => {
            writer.u8(4);
            write_compact_integer_math_term_inner(writer, left, next_depth)?;
            write_compact_integer_math_term_inner(writer, right, next_depth)
        }
        IntegerMathTerm::Subtract(left, right) => {
            writer.u8(5);
            write_compact_integer_math_term_inner(writer, left, next_depth)?;
            write_compact_integer_math_term_inner(writer, right, next_depth)
        }
        IntegerMathTerm::Multiply(left, right) => {
            writer.u8(6);
            write_compact_integer_math_term_inner(writer, left, next_depth)?;
            write_compact_integer_math_term_inner(writer, right, next_depth)
        }
        IntegerMathTerm::ShiftLeft { value, count } => {
            writer.u8(7);
            write_compact_integer_math_term_inner(writer, value, next_depth)?;
            write_compact_integer_math_term_inner(writer, count, next_depth)
        }
        IntegerMathTerm::Quotient(left, right) => {
            writer.u8(8);
            write_compact_integer_math_term_inner(writer, left, next_depth)?;
            write_compact_integer_math_term_inner(writer, right, next_depth)
        }
        IntegerMathTerm::Remainder(left, right) => {
            writer.u8(9);
            write_compact_integer_math_term_inner(writer, left, next_depth)?;
            write_compact_integer_math_term_inner(writer, right, next_depth)
        }
        IntegerMathTerm::Embed(_) => Err(CodecError::NonCanonicalEncoding),
    }
}

pub fn read_compact_integer_math_term(
    reader: &mut Reader<'_>,
    integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
) -> Result<IntegerMathTerm, CodecError> {
    read_compact_integer_math_term_inner(reader, integer_scratch, scalar_scratch, 0)
}

fn read_compact_integer_math_term_inner(
    reader: &mut Reader<'_>,
    integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
    depth: usize,
) -> Result<IntegerMathTerm, CodecError> {
    let tag = reader.u8()?;
    if tag == COMPACT_FALLBACK_TAG {
        let term = psi_declaration_encoding::terms::integer::decode_integer_math_term_in(
            reader,
            integer_scratch,
            scalar_scratch,
        )?;
        if can_encode_compact_math(&term, depth) {
            return Err(CodecError::NonCanonicalEncoding);
        }
        return Ok(term);
    }
    if depth > MAX_COMPACT_TERM_DEPTH {
        return Err(CodecError::NonCanonicalEncoding);
    }
    let next_depth = depth + 1;
    match tag {
        0 => {
            let source_type = read_compact_integer_type(reader)?;
            let value = ValueId::new(read_uleb128(reader)?)
                .ok_or(CodecError::ZeroIdentity("math integer value"))?;
            Ok(IntegerMathTerm::MathValue { source_type, value })
        }
        1 => {
            let mag = read_uleb128(reader)?;
            Ok(IntegerMathTerm::IntegerLiteral(
                IntegerMathLiteral::new(false, u128::from(mag))
                    .map_err(|_| CodecError::NonCanonicalEncoding)?,
            ))
        }
        2 => {
            let mag = read_uleb128(reader)?;
            Ok(IntegerMathTerm::IntegerLiteral(
                IntegerMathLiteral::new(true, u128::from(mag))
                    .map_err(|_| CodecError::NonCanonicalEncoding)?,
            ))
        }
        3 => {
            let neg_raw = reader.u8()?;
            let negative = match neg_raw {
                0 => false,
                1 => true,
                _ => return Err(CodecError::NonCanonicalEncoding),
            };
            let low = read_uleb128(reader)?;
            let high = read_uleb128(reader)?;
            if high == 0 {
                return Err(CodecError::NonCanonicalEncoding);
            }
            let mag = u128::from(low) | (u128::from(high) << 64);
            Ok(IntegerMathTerm::IntegerLiteral(
                IntegerMathLiteral::new(negative, mag)
                    .map_err(|_| CodecError::NonCanonicalEncoding)?,
            ))
        }
        4 => Ok(IntegerMathTerm::Add(
            Box::new(read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?),
            Box::new(read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?),
        )),
        5 => Ok(IntegerMathTerm::Subtract(
            Box::new(read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?),
            Box::new(read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?),
        )),
        6 => Ok(IntegerMathTerm::Multiply(
            Box::new(read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?),
            Box::new(read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?),
        )),
        7 => Ok(IntegerMathTerm::ShiftLeft {
            value: Box::new(read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?),
            count: Box::new(read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?),
        }),
        8 => Ok(IntegerMathTerm::Quotient(
            Box::new(read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?),
            Box::new(read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?),
        )),
        9 => Ok(IntegerMathTerm::Remainder(
            Box::new(read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?),
            Box::new(read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?),
        )),
        _ => Err(CodecError::NonCanonicalEncoding),
    }
}

#[inline]
fn can_encode_compact_proposition(proposition: &Proposition, depth: usize) -> bool {
    if depth > MAX_COMPACT_TERM_DEPTH {
        return false;
    }
    matches!(
        proposition,
        Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
    )
}

/// Encodes `proposition` in compact direct ULEB128 form (1–15 bytes for common
/// integer/equality propositions vs 64+ bytes in standalone DAG-table form),
/// escaping exotic or >32-deep variants via `0xFF` with strict canonicality.
pub fn write_compact_proposition(
    writer: &mut Writer,
    proposition: &Proposition,
) -> Result<(), CodecError> {
    write_compact_proposition_inner(writer, proposition, 0)
}

fn write_compact_proposition_inner(
    writer: &mut Writer,
    proposition: &Proposition,
    depth: usize,
) -> Result<(), CodecError> {
    if !can_encode_compact_proposition(proposition, depth) {
        writer.u8(COMPACT_FALLBACK_TAG);
        return psi_declaration_encoding::terms::proposition::encode_proposition(
            writer,
            proposition,
        );
    }
    let next_depth = depth + 1;
    match proposition {
        Proposition::Truth => {
            writer.u8(0);
            Ok(())
        }
        Proposition::Falsehood => {
            writer.u8(1);
            Ok(())
        }
        Proposition::Equal(left, right) => {
            writer.u8(2);
            write_compact_scalar_term_inner(writer, left, next_depth)?;
            write_compact_scalar_term_inner(writer, right, next_depth)
        }
        Proposition::LessThan(left, right) => {
            writer.u8(3);
            write_compact_scalar_term_inner(writer, left, next_depth)?;
            write_compact_scalar_term_inner(writer, right, next_depth)
        }
        Proposition::LessOrEqual(left, right) => {
            writer.u8(4);
            write_compact_scalar_term_inner(writer, left, next_depth)?;
            write_compact_scalar_term_inner(writer, right, next_depth)
        }
        Proposition::IntegerMathEqual(left, right) => {
            writer.u8(5);
            write_compact_integer_math_term_inner(writer, left, next_depth)?;
            write_compact_integer_math_term_inner(writer, right, next_depth)
        }
        Proposition::IntegerMathLessThan(left, right) => {
            writer.u8(6);
            write_compact_integer_math_term_inner(writer, left, next_depth)?;
            write_compact_integer_math_term_inner(writer, right, next_depth)
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            writer.u8(7);
            write_compact_integer_math_term_inner(writer, left, next_depth)?;
            write_compact_integer_math_term_inner(writer, right, next_depth)
        }
        Proposition::Conjunction(items) => {
            writer.u8(8);
            write_usize(writer, items.len())?;
            for item in items {
                write_compact_proposition_inner(writer, item, next_depth)?;
            }
            Ok(())
        }
        Proposition::Disjunction(items) => {
            writer.u8(9);
            write_usize(writer, items.len())?;
            for item in items {
                write_compact_proposition_inner(writer, item, next_depth)?;
            }
            Ok(())
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            writer.u8(10);
            write_compact_proposition_inner(writer, premise, next_depth)?;
            write_compact_proposition_inner(writer, conclusion, next_depth)
        }
        Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => Err(CodecError::NonCanonicalEncoding),
    }
}

/// Decodes one compact direct proposition, enforcing strict canonicality on
/// `0xFF` fallbacks and rejecting depth/count overflow.
pub fn read_compact_proposition(
    reader: &mut Reader<'_>,
    prop_scratch: &mut TermTableScratch<Proposition>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
    integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
) -> Result<Proposition, CodecError> {
    read_compact_proposition_inner(reader, prop_scratch, scalar_scratch, integer_scratch, 0)
}

fn read_compact_proposition_inner(
    reader: &mut Reader<'_>,
    prop_scratch: &mut TermTableScratch<Proposition>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
    integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
    depth: usize,
) -> Result<Proposition, CodecError> {
    let tag = reader.u8()?;
    if tag == COMPACT_FALLBACK_TAG {
        let proposition =
            psi_declaration_encoding::terms::proposition::decode_proposition_with_scratch(
                reader,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
            )?;
        if can_encode_compact_proposition(&proposition, depth) {
            return Err(CodecError::NonCanonicalEncoding);
        }
        return Ok(proposition);
    }
    if depth > MAX_COMPACT_TERM_DEPTH {
        return Err(CodecError::NonCanonicalEncoding);
    }
    let next_depth = depth + 1;
    match tag {
        0 => Ok(Proposition::Truth),
        1 => Ok(Proposition::Falsehood),
        2 => Ok(Proposition::Equal(
            read_compact_scalar_term_inner(reader, scalar_scratch, next_depth)?,
            read_compact_scalar_term_inner(reader, scalar_scratch, next_depth)?,
        )),
        3 => Ok(Proposition::LessThan(
            read_compact_scalar_term_inner(reader, scalar_scratch, next_depth)?,
            read_compact_scalar_term_inner(reader, scalar_scratch, next_depth)?,
        )),
        4 => Ok(Proposition::LessOrEqual(
            read_compact_scalar_term_inner(reader, scalar_scratch, next_depth)?,
            read_compact_scalar_term_inner(reader, scalar_scratch, next_depth)?,
        )),
        5 => Ok(Proposition::IntegerMathEqual(
            read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?,
            read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?,
        )),
        6 => Ok(Proposition::IntegerMathLessThan(
            read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?,
            read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?,
        )),
        7 => Ok(Proposition::IntegerMathLessOrEqual(
            read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?,
            read_compact_integer_math_term_inner(
                reader,
                integer_scratch,
                scalar_scratch,
                next_depth,
            )?,
        )),
        8 => {
            let count = read_bounded_count(reader, 1)?;
            let mut items = Vec::with_capacity(count);
            for _ in 0..count {
                items.push(read_compact_proposition_inner(
                    reader,
                    prop_scratch,
                    scalar_scratch,
                    integer_scratch,
                    next_depth,
                )?);
            }
            Ok(Proposition::Conjunction(items))
        }
        9 => {
            let count = read_bounded_count(reader, 1)?;
            let mut items = Vec::with_capacity(count);
            for _ in 0..count {
                items.push(read_compact_proposition_inner(
                    reader,
                    prop_scratch,
                    scalar_scratch,
                    integer_scratch,
                    next_depth,
                )?);
            }
            Ok(Proposition::Disjunction(items))
        }
        10 => Ok(Proposition::Implication {
            premise: Box::new(read_compact_proposition_inner(
                reader,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                next_depth,
            )?),
            conclusion: Box::new(read_compact_proposition_inner(
                reader,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                next_depth,
            )?),
        }),
        _ => Err(CodecError::NonCanonicalEncoding),
    }
}

// ---------------------------------------------------------------------------
// Rule tags and Necula-Rahul POPL '01 context-sensitive choice menus
// ---------------------------------------------------------------------------

// @Volatile: rule tags 0..=35 and judgment tags 0..=5 must stay aligned with
// `proof_evidence.rs` and `wire/encoding.md`.
#[inline]
pub fn proof_rule_tag(rule: &ProofRule) -> u8 {
    match rule {
        ProofRule::ValueEqualityTransport { .. } => 0,
        ProofRule::PredicateDenotation { .. } => 1,
        ProofRule::Primitive(_) => 2,
        ProofRule::SemanticAxiom { .. } => 3,
        ProofRule::Assumption { .. } => 4,
        ProofRule::ConjunctionIntroduction(_) => 5,
        ProofRule::ConjunctionElimination { .. } => 6,
        ProofRule::DisjunctionIntroduction { .. } => 7,
        ProofRule::DisjunctionElimination { .. } => 8,
        ProofRule::ImplicationIntroduction { .. } => 9,
        ProofRule::ImplicationElimination { .. } => 10,
        ProofRule::EqualityTransitivity { .. } => 11,
        ProofRule::EqualitySymmetry { .. } => 12,
        ProofRule::IntegerOrderWeakening { .. } => 13,
        ProofRule::IntegerOrderDiscreteness { .. } => 14,
        ProofRule::IntegerMathOrderTranslation { .. } => 15,
        ProofRule::IntegerOrderAntisymmetry { .. } => 16,
        ProofRule::IntegerSubtractOrder { .. } => 17,
        ProofRule::IntegerAddOrder { .. } => 18,
        ProofRule::IntegerSubtractAntitone { .. } => 19,
        ProofRule::IntegerLessOrEqualTransitivity { .. } => 20,
        ProofRule::IntegerStrictOrderTransitivity { .. } => 21,
        ProofRule::IntegerOrderSubstitution { .. } => 22,
        ProofRule::IntegerAffineBound { .. } => 23,
        ProofRule::IntegerExactAddDefinitionBound { .. } => 24,
        ProofRule::IntegerExactSubtractDefinitionBound { .. } => 25,
        ProofRule::IntegerCastBound { .. } => 26,
        ProofRule::IntegerCorrelatedForbiddenRoots { .. } => 27,
        ProofRule::IntegerPowerOfTwoOrder { .. } => 28,
        ProofRule::IeeeFloatOrderChain(_) => 29,
        ProofRule::FloatMeaningNormalization(_) => 30,
        ProofRule::FloatIntegerConversion { .. } => 31,
        ProofRule::IntegerFloatExact => 32,
        ProofRule::StructuralCaseExhaustion => 33,
        ProofRule::IntegerMultiplyOrder { .. } => 34,
        ProofRule::IntegerMathRemainderZero(_) => 35,
    }
}

#[inline]
pub fn primitive_judgment_tag(judgment: PrimitiveJudgment) -> u8 {
    match judgment {
        PrimitiveJudgment::Truth => 0,
        PrimitiveJudgment::ReflexiveEquality => 1,
        PrimitiveJudgment::ClosedIntegerRelation => 2,
        PrimitiveJudgment::IntegerCarrierBound => 3,
        PrimitiveJudgment::ClosedIeeeFloatRelation => 4,
        PrimitiveJudgment::ClosedFloatIntegerRelation => 5,
    }
}

#[inline]
pub fn primitive_judgment_from_tag(tag: u8) -> Result<PrimitiveJudgment, CodecError> {
    match tag {
        0 => Ok(PrimitiveJudgment::Truth),
        1 => Ok(PrimitiveJudgment::ReflexiveEquality),
        2 => Ok(PrimitiveJudgment::ClosedIntegerRelation),
        3 => Ok(PrimitiveJudgment::IntegerCarrierBound),
        4 => Ok(PrimitiveJudgment::ClosedIeeeFloatRelation),
        5 => Ok(PrimitiveJudgment::ClosedFloatIntegerRelation),
        _ => Err(CodecError::NonCanonicalEncoding),
    }
}

/// True for unscoped deterministic rules whose conclusion can be reconstructed
/// bottom-up purely from their children's conclusions in 0 literal bytes.
#[inline]
pub const fn supports_bottom_up(rule_tag: u8) -> bool {
    matches!(
        rule_tag,
        0 | 1 | 5 | 6 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 20 | 21 | 22
    )
}

/// True when `rule` typically produces 0 explicit literal bytes in a `Free`
/// slot (leaves citing scope/axioms/Truth, or bottom-up synthesizable rules).
#[inline]
fn is_zero_literal_free_rule(rule: &ProofRule) -> bool {
    if matches!(
        rule,
        ProofRule::Assumption { .. }
            | ProofRule::SemanticAxiom { .. }
            | ProofRule::Primitive(PrimitiveJudgment::Truth)
    ) {
        return true;
    }
    if let ProofRule::ConjunctionIntroduction(children) = rule {
        return !children.is_empty();
    }
    supports_bottom_up(proof_rule_tag(rule))
}

const ALL_RULE_TAGS: [u8; ORACLE_RULE_COUNT] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35,
];

const RULES_TRUTH: &[u8] = &[0, 1, 2, 3, 4, 6, 8, 10];
const RULES_FALSEHOOD: &[u8] = &[0, 1, 3, 4, 6, 8, 10, 27];
const RULES_GENERAL_ATOM: &[u8] = &[0, 1, 3, 4, 6, 8, 10];
const RULES_CONJUNCTION: &[u8] = &[0, 1, 3, 4, 5, 6, 8, 10];
const RULES_DISJUNCTION: &[u8] = &[0, 1, 3, 4, 6, 7, 8, 10, 27, 33];
const RULES_IMPLICATION: &[u8] = &[0, 1, 3, 4, 6, 8, 9, 10];
const RULES_EQUAL: &[u8] = &[0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 16, 23, 24, 25, 26, 27];
const RULES_INTEGER_MATH_EQUAL: &[u8] =
    &[0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 16, 23, 24, 25, 26, 27, 35];
const RULES_LESS_THAN: &[u8] = &[
    0, 1, 2, 3, 4, 6, 8, 10, 14, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 34,
];
const RULES_LESS_OR_EQUAL: &[u8] = &[
    0, 1, 2, 3, 4, 6, 8, 10, 13, 14, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 34,
];
const RULES_MATH_LESS_THAN: &[u8] = &[
    0, 1, 2, 3, 4, 6, 8, 10, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 34,
];
const RULES_MATH_LESS_OR_EQUAL: &[u8] = &[
    0, 1, 2, 3, 4, 6, 8, 10, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 34,
];
const RULES_IEEE_FLOAT: &[u8] = &[0, 1, 2, 3, 4, 6, 8, 10, 29, 30];
const RULES_FLOAT_CONVERSION: &[u8] = &[0, 1, 2, 3, 4, 6, 8, 10, 31];
const RULES_FLOAT_EXACT: &[u8] = &[0, 1, 3, 4, 6, 8, 10, 32];
const RULES_STRUCTURAL_CASE: &[u8] = &[0, 1, 3, 4, 6, 8, 10, 33];

fn candidate_rules_for_conclusion(known_conclusion: Option<&Proposition>) -> &'static [u8] {
    match known_conclusion {
        None => &ALL_RULE_TAGS,
        Some(Proposition::Truth) => RULES_TRUTH,
        Some(Proposition::Falsehood) => RULES_FALSEHOOD,
        Some(Proposition::Conjunction(_)) => RULES_CONJUNCTION,
        Some(Proposition::Disjunction(_)) => RULES_DISJUNCTION,
        Some(Proposition::Implication { .. }) => RULES_IMPLICATION,
        Some(Proposition::Equal(..)) => RULES_EQUAL,
        Some(Proposition::IntegerMathEqual(..)) => RULES_INTEGER_MATH_EQUAL,
        Some(Proposition::LessThan(..)) => RULES_LESS_THAN,
        Some(Proposition::LessOrEqual(..)) => RULES_LESS_OR_EQUAL,
        Some(Proposition::IntegerMathLessThan(..)) => RULES_MATH_LESS_THAN,
        Some(Proposition::IntegerMathLessOrEqual(..)) => RULES_MATH_LESS_OR_EQUAL,
        Some(
            Proposition::IeeeFloatComparison { .. } | Proposition::ScalarIeeeFloatComparison { .. },
        ) => RULES_IEEE_FLOAT,
        Some(Proposition::FloatIntegerConversion(_)) => RULES_FLOAT_CONVERSION,
        Some(
            Proposition::IeeeFloatIntegerExact { .. } | Proposition::IntegerIeeeFloatExact { .. },
        ) => RULES_FLOAT_EXACT,
        Some(Proposition::StructuralCaseMembership { .. }) => RULES_STRUCTURAL_CASE,
        Some(
            Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::ContentConservation(_)
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. },
        ) => RULES_GENERAL_ATOM,
    }
}

/// Fills `menu` with the exact applicable `ProofRule` tags given an optional
/// known conclusion and the counts of in-scope assumptions and semantic axioms.
fn applicable_rules(
    known_conclusion: Option<&Proposition>,
    available_assumptions: usize,
    available_axioms: usize,
) -> ([u8; ORACLE_RULE_COUNT], usize) {
    let base = candidate_rules_for_conclusion(known_conclusion);
    let mut menu = [0u8; ORACLE_RULE_COUNT];
    let mut menu_len = 0usize;
    for &rule_tag in base {
        if rule_tag == 4 && available_assumptions == 0 {
            continue;
        }
        if (rule_tag == 3 || rule_tag == 24 || rule_tag == 25) && available_axioms == 0 {
            continue;
        }
        menu[menu_len] = rule_tag;
        menu_len += 1;
    }
    (menu, menu_len)
}

/// Exact applicable `PrimitiveJudgment` tags for an optional known conclusion.
/// Returns a length-1 slice (0 bits!) whenever only 1 judgment can apply.
fn applicable_primitive_judgments(known_conclusion: Option<&Proposition>) -> &'static [u8] {
    match known_conclusion {
        None => &[0, 1, 2, 3, 4, 5],
        Some(Proposition::Truth) => &[0],
        Some(Proposition::Equal(left, right)) => {
            if left == right {
                &[1, 2]
            } else {
                &[2]
            }
        }
        Some(Proposition::IntegerMathEqual(left, right)) => {
            if left == right {
                &[1, 2]
            } else {
                &[2]
            }
        }
        Some(
            Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..),
        ) => &[2, 3],
        Some(
            Proposition::IeeeFloatComparison { .. } | Proposition::ScalarIeeeFloatComparison { .. },
        ) => &[4],
        Some(Proposition::FloatIntegerConversion(_)) => &[5],
        Some(
            Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. },
        ) => &[],
    }
}

// ---------------------------------------------------------------------------
// Decoded shallow rule header (zero child `Arc<ProofNode>` allocations!)
// ---------------------------------------------------------------------------

/// Child decode order and equality orientation for `IntegerOrderSubstitution`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SubstitutionOrderMode {
    /// Decode `[equality, relation]`; synthesize `relation` from `(parent, equality, endpoint)`.
    EqualityFirst = 0,
    /// Decode `[relation, equality]`; synthesize `equality = Eq(old_endpoint, new_endpoint)`.
    RelationFirstForward = 1,
    /// Decode `[relation, equality]`; synthesize `equality = Eq(new_endpoint, old_endpoint)`.
    RelationFirstReverse = 2,
}

impl SubstitutionOrderMode {
    #[inline]
    pub fn from_choice(choice: usize) -> Result<Self, CodecError> {
        match choice {
            0 => Ok(Self::EqualityFirst),
            1 => Ok(Self::RelationFirstForward),
            2 => Ok(Self::RelationFirstReverse),
            _ => Err(CodecError::NonCanonicalEncoding),
        }
    }

    #[inline]
    pub const fn is_relation_first(self) -> bool {
        matches!(
            self,
            Self::RelationFirstForward | Self::RelationFirstReverse
        )
    }
}

/// Decoded non-child parameters for one streamed oracle proof node.
#[derive(Clone, Debug)]
pub enum OracleRuleHeader {
    ValueEqualityTransport {
        equality_count: usize,
    },
    PredicateDenotation,
    Primitive(PrimitiveJudgment),
    SemanticAxiom {
        index: usize,
    },
    Assumption {
        index: usize,
    },
    ConjunctionIntroduction {
        count: usize,
    },
    ConjunctionElimination {
        conjunct: usize,
    },
    DisjunctionIntroduction {
        index: usize,
    },
    DisjunctionElimination {
        branch_count: usize,
    },
    ImplicationIntroduction,
    ImplicationElimination,
    EqualityTransitivity {
        right_first: bool,
    },
    EqualitySymmetry,
    IntegerOrderWeakening,
    IntegerOrderDiscreteness,
    IntegerMathOrderTranslation {
        addend: Arc<IntegerMathTerm>,
    },
    IntegerOrderAntisymmetry,
    IntegerSubtractOrder,
    IntegerAddOrder,
    IntegerSubtractAntitone,
    IntegerLessOrEqualTransitivity {
        right_first: bool,
    },
    IntegerStrictOrderTransitivity {
        right_first: bool,
    },
    IntegerOrderSubstitution {
        endpoint: usize,
        order_mode: SubstitutionOrderMode,
    },
    IntegerAffineBound {
        witness: Arc<IntegerAffineWitness>,
    },
    IntegerExactAddDefinitionBound {
        definition_axiom: usize,
    },
    IntegerExactSubtractDefinitionBound {
        definition_axiom: usize,
    },
    IntegerCastBound {
        witness: Arc<IntegerCastChainWitness>,
    },
    IntegerCorrelatedForbiddenRoots {
        witness: Arc<IntegerCorrelatedForbiddenRootWitness>,
    },
    IntegerPowerOfTwoOrder,
    IeeeFloatOrderChain {
        count: usize,
    },
    FloatMeaningNormalization {
        count: usize,
    },
    FloatIntegerConversion {
        has_computed: bool,
    },
    IntegerFloatExact,
    StructuralCaseExhaustion,
    IntegerMultiplyOrder,
    IntegerMathRemainderZero {
        count: usize,
    },
}

impl OracleRuleHeader {
    #[inline]
    pub fn tag(&self) -> u8 {
        match self {
            Self::ValueEqualityTransport { .. } => 0,
            Self::PredicateDenotation => 1,
            Self::Primitive(_) => 2,
            Self::SemanticAxiom { .. } => 3,
            Self::Assumption { .. } => 4,
            Self::ConjunctionIntroduction { .. } => 5,
            Self::ConjunctionElimination { .. } => 6,
            Self::DisjunctionIntroduction { .. } => 7,
            Self::DisjunctionElimination { .. } => 8,
            Self::ImplicationIntroduction => 9,
            Self::ImplicationElimination => 10,
            Self::EqualityTransitivity { .. } => 11,
            Self::EqualitySymmetry => 12,
            Self::IntegerOrderWeakening => 13,
            Self::IntegerOrderDiscreteness => 14,
            Self::IntegerMathOrderTranslation { .. } => 15,
            Self::IntegerOrderAntisymmetry => 16,
            Self::IntegerSubtractOrder => 17,
            Self::IntegerAddOrder => 18,
            Self::IntegerSubtractAntitone => 19,
            Self::IntegerLessOrEqualTransitivity { .. } => 20,
            Self::IntegerStrictOrderTransitivity { .. } => 21,
            Self::IntegerOrderSubstitution { .. } => 22,
            Self::IntegerAffineBound { .. } => 23,
            Self::IntegerExactAddDefinitionBound { .. } => 24,
            Self::IntegerExactSubtractDefinitionBound { .. } => 25,
            Self::IntegerCastBound { .. } => 26,
            Self::IntegerCorrelatedForbiddenRoots { .. } => 27,
            Self::IntegerPowerOfTwoOrder => 28,
            Self::IeeeFloatOrderChain { .. } => 29,
            Self::FloatMeaningNormalization { .. } => 30,
            Self::FloatIntegerConversion { .. } => 31,
            Self::IntegerFloatExact => 32,
            Self::StructuralCaseExhaustion => 33,
            Self::IntegerMultiplyOrder => 34,
            Self::IntegerMathRemainderZero { .. } => 35,
        }
    }

    #[inline]
    pub fn child_count(&self) -> Result<usize, CodecError> {
        match self {
            Self::Primitive(_)
            | Self::SemanticAxiom { .. }
            | Self::Assumption { .. }
            | Self::IntegerCorrelatedForbiddenRoots { .. }
            | Self::IntegerFloatExact
            | Self::StructuralCaseExhaustion => Ok(0),
            Self::PredicateDenotation
            | Self::ConjunctionElimination { .. }
            | Self::DisjunctionIntroduction { .. }
            | Self::ImplicationIntroduction
            | Self::EqualitySymmetry
            | Self::IntegerOrderWeakening
            | Self::IntegerOrderDiscreteness
            | Self::IntegerMathOrderTranslation { .. }
            | Self::IntegerAffineBound { .. }
            | Self::IntegerCastBound { .. }
            | Self::IntegerPowerOfTwoOrder => Ok(1),
            Self::ImplicationElimination
            | Self::EqualityTransitivity { .. }
            | Self::IntegerOrderAntisymmetry
            | Self::IntegerSubtractOrder
            | Self::IntegerAddOrder
            | Self::IntegerLessOrEqualTransitivity { .. }
            | Self::IntegerStrictOrderTransitivity { .. }
            | Self::IntegerOrderSubstitution { .. }
            | Self::IntegerExactAddDefinitionBound { .. }
            | Self::IntegerExactSubtractDefinitionBound { .. }
            | Self::IntegerMultiplyOrder => Ok(2),
            Self::IntegerSubtractAntitone => Ok(3),
            Self::FloatIntegerConversion { has_computed } => Ok(1 + usize::from(*has_computed)),
            Self::ValueEqualityTransport { equality_count } => equality_count
                .checked_add(1)
                .ok_or(CodecError::NonCanonicalEncoding),
            Self::DisjunctionElimination { branch_count } => branch_count
                .checked_add(1)
                .ok_or(CodecError::NonCanonicalEncoding),
            Self::ConjunctionIntroduction { count }
            | Self::IeeeFloatOrderChain { count }
            | Self::FloatMeaningNormalization { count }
            | Self::IntegerMathRemainderZero { count } => Ok(*count),
        }
    }

    #[inline]
    pub fn param_count(&self) -> usize {
        match self {
            Self::ValueEqualityTransport { equality_count } => *equality_count,
            Self::DisjunctionElimination { branch_count } => *branch_count,
            Self::ConjunctionIntroduction { count }
            | Self::IeeeFloatOrderChain { count }
            | Self::FloatMeaningNormalization { count }
            | Self::IntegerMathRemainderZero { count } => *count,
            Self::PredicateDenotation
            | Self::Primitive(_)
            | Self::SemanticAxiom { .. }
            | Self::Assumption { .. }
            | Self::ConjunctionElimination { .. }
            | Self::DisjunctionIntroduction { .. }
            | Self::ImplicationIntroduction
            | Self::ImplicationElimination
            | Self::EqualityTransitivity { .. }
            | Self::EqualitySymmetry
            | Self::IntegerOrderWeakening
            | Self::IntegerOrderDiscreteness
            | Self::IntegerMathOrderTranslation { .. }
            | Self::IntegerOrderAntisymmetry
            | Self::IntegerSubtractOrder
            | Self::IntegerAddOrder
            | Self::IntegerSubtractAntitone
            | Self::IntegerLessOrEqualTransitivity { .. }
            | Self::IntegerStrictOrderTransitivity { .. }
            | Self::IntegerOrderSubstitution { .. }
            | Self::IntegerAffineBound { .. }
            | Self::IntegerExactAddDefinitionBound { .. }
            | Self::IntegerExactSubtractDefinitionBound { .. }
            | Self::IntegerCastBound { .. }
            | Self::IntegerCorrelatedForbiddenRoots { .. }
            | Self::IntegerPowerOfTwoOrder
            | Self::FloatIntegerConversion { .. }
            | Self::IntegerFloatExact
            | Self::StructuralCaseExhaustion
            | Self::IntegerMultiplyOrder => 0,
        }
    }

    /// Reassembles a `ProofRule` from children decoded in canonical oracle order.
    pub fn into_proof_rule(self, children: Vec<Arc<ProofNode>>) -> Result<ProofRule, CodecError> {
        let mut child_iter = children.into_iter();
        let rule = match self {
            Self::ValueEqualityTransport { equality_count } => {
                let equalities = take_many_children(&mut child_iter, equality_count)?;
                let premise = take_one_child(&mut child_iter)?;
                ProofRule::ValueEqualityTransport {
                    premise,
                    equalities,
                }
            }
            Self::PredicateDenotation => ProofRule::PredicateDenotation {
                premise: take_one_child(&mut child_iter)?,
            },
            Self::Primitive(judgment) => ProofRule::Primitive(judgment),
            Self::SemanticAxiom { index } => ProofRule::SemanticAxiom { index },
            Self::Assumption { index } => ProofRule::Assumption { index },
            Self::ConjunctionIntroduction { count } => {
                ProofRule::ConjunctionIntroduction(take_many_children(&mut child_iter, count)?)
            }
            Self::ConjunctionElimination { conjunct } => ProofRule::ConjunctionElimination {
                conjunction: take_one_child(&mut child_iter)?,
                conjunct,
            },
            Self::DisjunctionIntroduction { index } => ProofRule::DisjunctionIntroduction {
                disjunct: take_one_child(&mut child_iter)?,
                index,
            },
            Self::DisjunctionElimination { branch_count } => {
                let disjunction = take_one_child(&mut child_iter)?;
                let branches = take_many_children(&mut child_iter, branch_count)?;
                ProofRule::DisjunctionElimination {
                    disjunction,
                    branches,
                }
            }
            Self::ImplicationIntroduction => ProofRule::ImplicationIntroduction {
                body: take_one_child(&mut child_iter)?,
            },
            Self::ImplicationElimination => {
                let premise = take_one_child(&mut child_iter)?;
                let implication = take_one_child(&mut child_iter)?;
                ProofRule::ImplicationElimination {
                    implication,
                    premise,
                }
            }
            Self::EqualityTransitivity { right_first } => {
                let first = take_one_child(&mut child_iter)?;
                let second = take_one_child(&mut child_iter)?;
                if right_first {
                    ProofRule::EqualityTransitivity {
                        left_equals_middle: second,
                        middle_equals_right: first,
                    }
                } else {
                    ProofRule::EqualityTransitivity {
                        left_equals_middle: first,
                        middle_equals_right: second,
                    }
                }
            }
            Self::EqualitySymmetry => ProofRule::EqualitySymmetry {
                equality: take_one_child(&mut child_iter)?,
            },
            Self::IntegerOrderWeakening => ProofRule::IntegerOrderWeakening {
                relation: take_one_child(&mut child_iter)?,
            },
            Self::IntegerOrderDiscreteness => ProofRule::IntegerOrderDiscreteness {
                relation: take_one_child(&mut child_iter)?,
            },
            Self::IntegerMathOrderTranslation { addend } => {
                ProofRule::IntegerMathOrderTranslation {
                    relation: take_one_child(&mut child_iter)?,
                    addend,
                }
            }
            Self::IntegerOrderAntisymmetry => ProofRule::IntegerOrderAntisymmetry {
                forward: take_one_child(&mut child_iter)?,
                backward: take_one_child(&mut child_iter)?,
            },
            Self::IntegerSubtractOrder => ProofRule::IntegerSubtractOrder {
                difference: take_one_child(&mut child_iter)?,
                positive: take_one_child(&mut child_iter)?,
            },
            Self::IntegerAddOrder => ProofRule::IntegerAddOrder {
                sum: take_one_child(&mut child_iter)?,
                positive: take_one_child(&mut child_iter)?,
            },
            Self::IntegerSubtractAntitone => ProofRule::IntegerSubtractAntitone {
                smaller: take_one_child(&mut child_iter)?,
                larger: take_one_child(&mut child_iter)?,
                order: take_one_child(&mut child_iter)?,
            },
            Self::IntegerLessOrEqualTransitivity { right_first } => {
                let first = take_one_child(&mut child_iter)?;
                let second = take_one_child(&mut child_iter)?;
                if right_first {
                    ProofRule::IntegerLessOrEqualTransitivity {
                        left_less_or_equal_middle: second,
                        middle_less_or_equal_right: first,
                    }
                } else {
                    ProofRule::IntegerLessOrEqualTransitivity {
                        left_less_or_equal_middle: first,
                        middle_less_or_equal_right: second,
                    }
                }
            }
            Self::IntegerStrictOrderTransitivity { right_first } => {
                let first = take_one_child(&mut child_iter)?;
                let second = take_one_child(&mut child_iter)?;
                if right_first {
                    ProofRule::IntegerStrictOrderTransitivity {
                        left_to_middle: second,
                        middle_to_right: first,
                    }
                } else {
                    ProofRule::IntegerStrictOrderTransitivity {
                        left_to_middle: first,
                        middle_to_right: second,
                    }
                }
            }
            Self::IntegerOrderSubstitution {
                endpoint,
                order_mode,
            } => {
                let first = take_one_child(&mut child_iter)?;
                let second = take_one_child(&mut child_iter)?;
                if order_mode.is_relation_first() {
                    ProofRule::IntegerOrderSubstitution {
                        relation: first,
                        equality: second,
                        endpoint,
                    }
                } else {
                    ProofRule::IntegerOrderSubstitution {
                        relation: second,
                        equality: first,
                        endpoint,
                    }
                }
            }
            Self::IntegerAffineBound { witness } => ProofRule::IntegerAffineBound {
                root_bound: take_one_child(&mut child_iter)?,
                witness,
            },
            Self::IntegerExactAddDefinitionBound { definition_axiom } => {
                ProofRule::IntegerExactAddDefinitionBound {
                    left_bound: take_one_child(&mut child_iter)?,
                    right_bound: take_one_child(&mut child_iter)?,
                    definition_axiom,
                }
            }
            Self::IntegerExactSubtractDefinitionBound { definition_axiom } => {
                ProofRule::IntegerExactSubtractDefinitionBound {
                    left_bound: take_one_child(&mut child_iter)?,
                    right_bound: take_one_child(&mut child_iter)?,
                    definition_axiom,
                }
            }
            Self::IntegerCastBound { witness } => ProofRule::IntegerCastBound {
                root_bound: take_one_child(&mut child_iter)?,
                witness,
            },
            Self::IntegerCorrelatedForbiddenRoots { witness } => {
                ProofRule::IntegerCorrelatedForbiddenRoots { witness }
            }
            Self::IntegerPowerOfTwoOrder => ProofRule::IntegerPowerOfTwoOrder {
                order: take_one_child(&mut child_iter)?,
            },
            Self::IeeeFloatOrderChain { count } => {
                ProofRule::IeeeFloatOrderChain(take_many_children(&mut child_iter, count)?)
            }
            Self::FloatMeaningNormalization { count } => {
                ProofRule::FloatMeaningNormalization(take_many_children(&mut child_iter, count)?)
            }
            Self::FloatIntegerConversion { has_computed } => {
                let premise = take_one_child(&mut child_iter)?;
                let computed = if has_computed {
                    Some(take_one_child(&mut child_iter)?)
                } else {
                    None
                };
                ProofRule::FloatIntegerConversion { premise, computed }
            }
            Self::IntegerFloatExact => ProofRule::IntegerFloatExact,
            Self::StructuralCaseExhaustion => ProofRule::StructuralCaseExhaustion,
            Self::IntegerMultiplyOrder => ProofRule::IntegerMultiplyOrder {
                nonnegative: take_one_child(&mut child_iter)?,
                relation: take_one_child(&mut child_iter)?,
            },
            Self::IntegerMathRemainderZero { count } => {
                ProofRule::IntegerMathRemainderZero(take_many_children(&mut child_iter, count)?)
            }
        };
        if child_iter.next().is_some() {
            return Err(ORACLE_MALFORMED);
        }
        Ok(rule)
    }
}

fn take_one_child(
    iter: &mut std::vec::IntoIter<Arc<ProofNode>>,
) -> Result<Arc<ProofNode>, CodecError> {
    iter.next().ok_or(ORACLE_MALFORMED)
}

fn take_many_children(
    iter: &mut std::vec::IntoIter<Arc<ProofNode>>,
    count: usize,
) -> Result<Vec<Arc<ProofNode>>, CodecError> {
    let mut children = Vec::with_capacity(count);
    for _ in 0..count {
        children.push(iter.next().ok_or(ORACLE_MALFORMED)?);
    }
    Ok(children)
}

/// Collects a rule's children in canonical oracle decode order matching `header`.
fn collect_children_decode_order<'node>(
    rule: &'node ProofRule,
    header: &OracleRuleHeader,
    out: &mut Vec<&'node ProofNode>,
) {
    out.clear();
    match rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::Primitive(_)
        | ProofRule::SemanticAxiom { .. }
        | ProofRule::Assumption { .. }
        | ProofRule::IntegerCorrelatedForbiddenRoots { .. } => {}
        ProofRule::FloatIntegerConversion { premise, computed } => {
            out.push(premise.as_ref());
            if let Some(computed_child) = computed {
                out.push(computed_child.as_ref());
            }
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            out.extend(equalities.iter().map(Arc::as_ref));
            out.push(premise.as_ref());
        }
        ProofRule::IeeeFloatOrderChain(children)
        | ProofRule::FloatMeaningNormalization(children)
        | ProofRule::IntegerMathRemainderZero(children)
        | ProofRule::ConjunctionIntroduction(children) => {
            out.extend(children.iter().map(Arc::as_ref));
        }
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            out.push(disjunction.as_ref());
            out.extend(branches.iter().map(Arc::as_ref));
        }
        ProofRule::PredicateDenotation { premise: child }
        | ProofRule::ConjunctionElimination {
            conjunction: child, ..
        }
        | ProofRule::DisjunctionIntroduction {
            disjunct: child, ..
        }
        | ProofRule::ImplicationIntroduction { body: child }
        | ProofRule::EqualitySymmetry { equality: child }
        | ProofRule::IntegerOrderWeakening { relation: child }
        | ProofRule::IntegerOrderDiscreteness { relation: child }
        | ProofRule::IntegerMathOrderTranslation {
            relation: child, ..
        }
        | ProofRule::IntegerAffineBound {
            root_bound: child, ..
        }
        | ProofRule::IntegerCastBound {
            root_bound: child, ..
        }
        | ProofRule::IntegerPowerOfTwoOrder { order: child } => {
            out.push(child.as_ref());
        }
        ProofRule::ImplicationElimination {
            implication,
            premise,
        } => {
            out.push(premise.as_ref());
            out.push(implication.as_ref());
        }
        ProofRule::IntegerOrderSubstitution {
            relation, equality, ..
        } => {
            let relation_first = matches!(
                header,
                OracleRuleHeader::IntegerOrderSubstitution { order_mode, .. }
                    if order_mode.is_relation_first()
            );
            if relation_first {
                out.push(relation.as_ref());
                out.push(equality.as_ref());
            } else {
                out.push(equality.as_ref());
                out.push(relation.as_ref());
            }
        }
        ProofRule::EqualityTransitivity {
            left_equals_middle: first,
            middle_equals_right: second,
        } => {
            let right_first = matches!(
                header,
                OracleRuleHeader::EqualityTransitivity { right_first: true }
            );
            if right_first {
                out.push(second.as_ref());
                out.push(first.as_ref());
            } else {
                out.push(first.as_ref());
                out.push(second.as_ref());
            }
        }
        ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: first,
            middle_less_or_equal_right: second,
        } => {
            let right_first = matches!(
                header,
                OracleRuleHeader::IntegerLessOrEqualTransitivity { right_first: true }
            );
            if right_first {
                out.push(second.as_ref());
                out.push(first.as_ref());
            } else {
                out.push(first.as_ref());
                out.push(second.as_ref());
            }
        }
        ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: first,
            middle_to_right: second,
        } => {
            let right_first = matches!(
                header,
                OracleRuleHeader::IntegerStrictOrderTransitivity { right_first: true }
            );
            if right_first {
                out.push(second.as_ref());
                out.push(first.as_ref());
            } else {
                out.push(first.as_ref());
                out.push(second.as_ref());
            }
        }
        ProofRule::IntegerMultiplyOrder {
            nonnegative: first,
            relation: second,
        }
        | ProofRule::IntegerOrderAntisymmetry {
            forward: first,
            backward: second,
        }
        | ProofRule::IntegerSubtractOrder {
            difference: first,
            positive: second,
        }
        | ProofRule::IntegerAddOrder {
            sum: first,
            positive: second,
        }
        | ProofRule::IntegerExactAddDefinitionBound {
            left_bound: first,
            right_bound: second,
            ..
        }
        | ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound: first,
            right_bound: second,
            ..
        } => {
            out.push(first.as_ref());
            out.push(second.as_ref());
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            out.push(smaller.as_ref());
            out.push(larger.as_ref());
            out.push(order.as_ref());
        }
    }
}

// ---------------------------------------------------------------------------
// Deterministic Conclusion Synthesis (Top-Down + Bottom-Up) & Addend Inference
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ChildSlot {
    Synthesized,
    Free,
}

/// One known endpoint propagated down from a `RelationFirst`
/// `IntegerOrderSubstitution` to its `relation` child (whose unchanged endpoint
/// equals the parent's corresponding endpoint).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KnownOrderEndpoint {
    Scalar {
        strict: bool,
        endpoint: usize,
        term: ScalarTerm,
    },
    Math {
        strict: bool,
        endpoint: usize,
        term: IntegerMathTerm,
    },
}

impl KnownOrderEndpoint {
    #[inline]
    pub const fn endpoint(&self) -> usize {
        match self {
            Self::Scalar { endpoint, .. } | Self::Math { endpoint, .. } => *endpoint,
        }
    }
}

/// Extracts the endpoint of `parent` that remains unchanged by an
/// `IntegerOrderSubstitution` on `substituted_endpoint`.
pub fn extract_unchanged_endpoint(
    parent: &Proposition,
    substituted_endpoint: usize,
) -> Option<KnownOrderEndpoint> {
    if substituted_endpoint > 1 {
        return None;
    }
    let unchanged_endpoint = 1 - substituted_endpoint;
    if let Some((strict, left, right)) = scalar_order_parts(parent) {
        let term = if unchanged_endpoint == 0 { left } else { right };
        return Some(KnownOrderEndpoint::Scalar {
            strict,
            endpoint: unchanged_endpoint,
            term: term.clone(),
        });
    }
    if let Some((strict, left, right)) = math_order_parts(parent) {
        let term = if unchanged_endpoint == 0 { left } else { right };
        return Some(KnownOrderEndpoint::Math {
            strict,
            endpoint: unchanged_endpoint,
            term: term.clone(),
        });
    }
    None
}

#[inline]
pub fn child_slot(parent_tag: u8, parent_count: usize, position: usize) -> ChildSlot {
    match parent_tag {
        0 if position == parent_count => ChildSlot::Synthesized,
        5 => ChildSlot::Synthesized,
        7 => ChildSlot::Synthesized,
        8 if position >= 1 => ChildSlot::Synthesized,
        9 => ChildSlot::Synthesized,
        10 => ChildSlot::Synthesized,
        11 if position == 1 => ChildSlot::Synthesized,
        12 => ChildSlot::Synthesized,
        13 => ChildSlot::Synthesized,
        14 => ChildSlot::Synthesized,
        15 => ChildSlot::Synthesized,
        16 => ChildSlot::Synthesized,
        20 if position == 1 => ChildSlot::Synthesized,
        21 if position == 1 => ChildSlot::Synthesized,
        22 if position == 1 => ChildSlot::Synthesized,
        28 => ChildSlot::Synthesized,
        _ => ChildSlot::Free,
    }
}

#[inline]
pub fn child_opens_scope(parent_tag: u8, position: usize) -> bool {
    (parent_tag == 9 && position == 0) || (parent_tag == 8 && position >= 1)
}

/// Extracts the shared translation addend from `Add(left, addend) <= Add(right, addend)`
/// (or `<` / left-side addend) so `IntegerMathOrderTranslation` emits 0 literal bytes.
fn infer_translation_addend(parent: &Proposition) -> Option<&IntegerMathTerm> {
    let (left, right) = match parent {
        Proposition::IntegerMathLessOrEqual(left, right)
        | Proposition::IntegerMathLessThan(left, right) => (left, right),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => return None,
    };
    match (left, right) {
        (IntegerMathTerm::Add(_, left_rhs), IntegerMathTerm::Add(_, right_rhs))
            if left_rhs == right_rhs =>
        {
            Some(left_rhs.as_ref())
        }
        (IntegerMathTerm::Add(left_lhs, _), IntegerMathTerm::Add(right_lhs, _))
            if left_lhs == right_lhs =>
        {
            Some(left_lhs.as_ref())
        }
        _ => None,
    }
}

fn lift_fixed_integer_term_local(term: &ScalarTerm) -> Option<IntegerMathTerm> {
    lift_exact_integer_term_inner(term, 0)
}

fn lift_exact_integer_term_inner(term: &ScalarTerm, depth: usize) -> Option<IntegerMathTerm> {
    if depth > 32 {
        return None;
    }
    let integer = term.scalar_type().as_integer()?;
    if !integer.is_computational() {
        return None;
    }
    let next_depth = depth + 1;
    match term {
        ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(source_type),
        } => Some(IntegerMathTerm::MathValue {
            source_type: *source_type,
            value: *id,
        }),
        ScalarTerm::Integer { value, .. } => Some(IntegerMathTerm::literal(*value)),
        ScalarTerm::IntegerWiden { operand, .. } | ScalarTerm::IntegerExactCast { operand, .. } => {
            lift_exact_integer_term_inner(operand, next_depth)
        }
        ScalarTerm::ExactIntegerAdd { left, right, .. } => Some(IntegerMathTerm::Add(
            Box::new(lift_exact_integer_term_inner(left, next_depth)?),
            Box::new(lift_exact_integer_term_inner(right, next_depth)?),
        )),
        ScalarTerm::ExactIntegerSubtract { left, right, .. } => Some(IntegerMathTerm::Subtract(
            Box::new(lift_exact_integer_term_inner(left, next_depth)?),
            Box::new(lift_exact_integer_term_inner(right, next_depth)?),
        )),
        ScalarTerm::ExactIntegerMultiply { left, right, .. } => Some(IntegerMathTerm::Multiply(
            Box::new(lift_exact_integer_term_inner(left, next_depth)?),
            Box::new(lift_exact_integer_term_inner(right, next_depth)?),
        )),
        ScalarTerm::ExactIntegerShiftLeft { value, count, .. } => {
            Some(IntegerMathTerm::ShiftLeft {
                value: Box::new(lift_exact_integer_term_inner(value, next_depth)?),
                count: Box::new(lift_exact_integer_term_inner(count, next_depth)?),
            })
        }
        ScalarTerm::ExactIntegerDivide { left, right, .. } => Some(IntegerMathTerm::Quotient(
            Box::new(lift_exact_integer_term_inner(left, next_depth)?),
            Box::new(lift_exact_integer_term_inner(right, next_depth)?),
        )),
        ScalarTerm::ExactIntegerRemainder { left, right, .. } => Some(IntegerMathTerm::Remainder(
            Box::new(lift_exact_integer_term_inner(left, next_depth)?),
            Box::new(lift_exact_integer_term_inner(right, next_depth)?),
        )),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IeeeFloatBits { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::ExactIntegerShiftRight { .. } => None,
    }
}

fn lift_fixed_integer_relation_local(proposition: &Proposition) -> Option<Proposition> {
    let (kind, left, right) = match proposition {
        Proposition::Equal(left, right) => (0u8, left, right),
        Proposition::LessThan(left, right) => (1u8, left, right),
        Proposition::LessOrEqual(left, right) => (2u8, left, right),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => return None,
    };
    let mut lifted_left = lift_fixed_integer_term_local(left)?;
    let mut lifted_right = lift_fixed_integer_term_local(right)?;
    Some(match kind {
        0 => {
            if lifted_left > lifted_right {
                std::mem::swap(&mut lifted_left, &mut lifted_right);
            }
            Proposition::IntegerMathEqual(lifted_left, lifted_right)
        }
        1 => Proposition::IntegerMathLessThan(lifted_left, lifted_right),
        _ => Proposition::IntegerMathLessOrEqual(lifted_left, lifted_right),
    })
}

fn lower_integer_math_term_local(
    term: &IntegerMathTerm,
    integer_type: IntegerType,
) -> Option<ScalarTerm> {
    match term {
        IntegerMathTerm::MathValue { source_type, value } if *source_type == integer_type => {
            Some(ScalarTerm::Value {
                id: *value,
                scalar_type: ScalarType::Integer(*source_type),
            })
        }
        IntegerMathTerm::IntegerLiteral(literal) => {
            let compact = literal.as_integer_value(integer_type)?;
            ScalarTerm::integer(integer_type, compact).ok()
        }
        IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Embed(_)
        | IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => None,
    }
}

fn lower_integer_math_relation_with_carrier_local(
    proposition: &Proposition,
    carrier: Option<IntegerType>,
) -> Option<Proposition> {
    let (kind, left, right) = match proposition {
        Proposition::IntegerMathEqual(left, right) => (0u8, left, right),
        Proposition::IntegerMathLessThan(left, right) => (1u8, left, right),
        Proposition::IntegerMathLessOrEqual(left, right) => (2u8, left, right),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => return None,
    };
    let integer_type = match (left, right) {
        (IntegerMathTerm::MathValue { source_type, .. }, _)
        | (_, IntegerMathTerm::MathValue { source_type, .. }) => *source_type,
        _ => carrier?,
    };
    let lowered_left = lower_integer_math_term_local(left, integer_type)?;
    let lowered_right = lower_integer_math_term_local(right, integer_type)?;
    Some(match kind {
        0 => Proposition::Equal(lowered_left, lowered_right),
        1 => Proposition::LessThan(lowered_left, lowered_right),
        _ => Proposition::LessOrEqual(lowered_left, lowered_right),
    })
}

#[inline]
fn lower_integer_math_relation_local(proposition: &Proposition) -> Option<Proposition> {
    lower_integer_math_relation_with_carrier_local(proposition, None)
}

fn rewrite_scalar_with_equalities(
    term: &ScalarTerm,
    equalities: &[(&ScalarTerm, &ScalarTerm)],
    depth: usize,
) -> Option<ScalarTerm> {
    if depth > 32 {
        return None;
    }
    for &(equality_left, equality_right) in equalities {
        if term == equality_left {
            return rewrite_scalar_with_equalities(equality_right, equalities, depth + 1);
        }
    }
    let next_depth = depth + 1;
    let rewrite_box = |child: &ScalarTerm| -> Option<Box<ScalarTerm>> {
        Some(Box::new(rewrite_scalar_with_equalities(
            child, equalities, next_depth,
        )?))
    };
    Some(match term {
        ScalarTerm::BooleanNot { operand } => ScalarTerm::BooleanNot {
            operand: rewrite_box(operand)?,
        },
        ScalarTerm::IntegerBitwiseNot {
            scalar_type,
            operand,
        } => ScalarTerm::IntegerBitwiseNot {
            scalar_type: *scalar_type,
            operand: rewrite_box(operand)?,
        },
        ScalarTerm::IntegerWiden {
            source_type,
            target_type,
            operand,
        } => ScalarTerm::IntegerWiden {
            source_type: *source_type,
            target_type: *target_type,
            operand: rewrite_box(operand)?,
        },
        ScalarTerm::IntegerExactCast {
            source_type,
            target_type,
            operand,
        } => ScalarTerm::IntegerExactCast {
            source_type: *source_type,
            target_type: *target_type,
            operand: rewrite_box(operand)?,
        },
        ScalarTerm::IeeeFloatBits { format, operand } => ScalarTerm::IeeeFloatBits {
            format: *format,
            operand: rewrite_box(operand)?,
        },
        ScalarTerm::BooleanEqual { left, right } => ScalarTerm::BooleanEqual {
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::IntegerEqual {
            scalar_type,
            left,
            right,
        } => ScalarTerm::IntegerEqual {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::IntegerLessThan {
            scalar_type,
            left,
            right,
        } => ScalarTerm::IntegerLessThan {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::IntegerLessOrEqual {
            scalar_type,
            left,
            right,
        } => ScalarTerm::IntegerLessOrEqual {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } => ScalarTerm::ExactIntegerAdd {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } => ScalarTerm::ExactIntegerSubtract {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        } => ScalarTerm::ExactIntegerMultiply {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::ExactIntegerDivide {
            scalar_type,
            left,
            right,
        } => ScalarTerm::ExactIntegerDivide {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        } => ScalarTerm::ExactIntegerRemainder {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        } => ScalarTerm::WrappingIntegerAdd {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::WrappingIntegerSubtract {
            scalar_type,
            left,
            right,
        } => ScalarTerm::WrappingIntegerSubtract {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::WrappingIntegerMultiply {
            scalar_type,
            left,
            right,
        } => ScalarTerm::WrappingIntegerMultiply {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::WrappingIntegerDivide {
            scalar_type,
            left,
            right,
        } => ScalarTerm::WrappingIntegerDivide {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::WrappingIntegerRemainder {
            scalar_type,
            left,
            right,
        } => ScalarTerm::WrappingIntegerRemainder {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::SaturatingIntegerAdd {
            scalar_type,
            left,
            right,
        } => ScalarTerm::SaturatingIntegerAdd {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::SaturatingIntegerSubtract {
            scalar_type,
            left,
            right,
        } => ScalarTerm::SaturatingIntegerSubtract {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::SaturatingIntegerMultiply {
            scalar_type,
            left,
            right,
        } => ScalarTerm::SaturatingIntegerMultiply {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::SaturatingIntegerDivide {
            scalar_type,
            left,
            right,
        } => ScalarTerm::SaturatingIntegerDivide {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::SaturatingIntegerRemainder {
            scalar_type,
            left,
            right,
        } => ScalarTerm::SaturatingIntegerRemainder {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        } => ScalarTerm::IntegerBitwiseAnd {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::IntegerBitwiseOr {
            scalar_type,
            left,
            right,
        } => ScalarTerm::IntegerBitwiseOr {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::IntegerBitwiseXor {
            scalar_type,
            left,
            right,
        } => ScalarTerm::IntegerBitwiseXor {
            scalar_type: *scalar_type,
            left: rewrite_box(left)?,
            right: rewrite_box(right)?,
        },
        ScalarTerm::WrappingIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        } => ScalarTerm::WrappingIntegerShiftLeft {
            value_type: *value_type,
            count_type: *count_type,
            value: rewrite_box(value)?,
            count: rewrite_box(count)?,
        },
        ScalarTerm::WrappingIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        } => ScalarTerm::WrappingIntegerShiftRight {
            value_type: *value_type,
            count_type: *count_type,
            value: rewrite_box(value)?,
            count: rewrite_box(count)?,
        },
        ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        } => ScalarTerm::ExactIntegerShiftLeft {
            value_type: *value_type,
            count_type: *count_type,
            value: rewrite_box(value)?,
            count: rewrite_box(count)?,
        },
        ScalarTerm::ExactIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        } => ScalarTerm::ExactIntegerShiftRight {
            value_type: *value_type,
            count_type: *count_type,
            value: rewrite_box(value)?,
            count: rewrite_box(count)?,
        },
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::StructuralRead { .. }
        | semantic_vocabulary::scalar_term_leaf_pattern!() => term.clone(),
    })
}

fn rewrite_math_with_equalities(
    term: &IntegerMathTerm,
    equalities: &[(&ScalarTerm, &ScalarTerm)],
    depth: usize,
) -> Option<IntegerMathTerm> {
    if depth > 32 {
        return None;
    }
    let next_depth = depth + 1;
    match term {
        IntegerMathTerm::MathValue { source_type, value } => {
            let scalar = ScalarTerm::Value {
                id: *value,
                scalar_type: ScalarType::Integer(*source_type),
            };
            let rewritten = rewrite_scalar_with_equalities(&scalar, equalities, next_depth)?;
            if rewritten == scalar {
                Some(term.clone())
            } else {
                lift_fixed_integer_term_local(&rewritten).or_else(|| Some(term.clone()))
            }
        }
        IntegerMathTerm::Add(left, right) => Some(IntegerMathTerm::Add(
            Box::new(rewrite_math_with_equalities(left, equalities, next_depth)?),
            Box::new(rewrite_math_with_equalities(right, equalities, next_depth)?),
        )),
        IntegerMathTerm::Subtract(left, right) => Some(IntegerMathTerm::Subtract(
            Box::new(rewrite_math_with_equalities(left, equalities, next_depth)?),
            Box::new(rewrite_math_with_equalities(right, equalities, next_depth)?),
        )),
        IntegerMathTerm::Multiply(left, right) => Some(IntegerMathTerm::Multiply(
            Box::new(rewrite_math_with_equalities(left, equalities, next_depth)?),
            Box::new(rewrite_math_with_equalities(right, equalities, next_depth)?),
        )),
        IntegerMathTerm::ShiftLeft { value, count } => Some(IntegerMathTerm::ShiftLeft {
            value: Box::new(rewrite_math_with_equalities(value, equalities, next_depth)?),
            count: Box::new(rewrite_math_with_equalities(count, equalities, next_depth)?),
        }),
        IntegerMathTerm::Quotient(left, right) => Some(IntegerMathTerm::Quotient(
            Box::new(rewrite_math_with_equalities(left, equalities, next_depth)?),
            Box::new(rewrite_math_with_equalities(right, equalities, next_depth)?),
        )),
        IntegerMathTerm::Remainder(left, right) => Some(IntegerMathTerm::Remainder(
            Box::new(rewrite_math_with_equalities(left, equalities, next_depth)?),
            Box::new(rewrite_math_with_equalities(right, equalities, next_depth)?),
        )),
        IntegerMathTerm::IntegerLiteral(_) | IntegerMathTerm::Embed(_) => Some(term.clone()),
    }
}

fn apply_equalities_to_proposition(
    parent: &Proposition,
    equalities: &[(&ScalarTerm, &ScalarTerm)],
) -> Option<Proposition> {
    match parent {
        Proposition::Equal(left, right) => Some(Proposition::Equal(
            rewrite_scalar_with_equalities(left, equalities, 0)?,
            rewrite_scalar_with_equalities(right, equalities, 0)?,
        )),
        Proposition::LessThan(left, right) => Some(Proposition::LessThan(
            rewrite_scalar_with_equalities(left, equalities, 0)?,
            rewrite_scalar_with_equalities(right, equalities, 0)?,
        )),
        Proposition::LessOrEqual(left, right) => Some(Proposition::LessOrEqual(
            rewrite_scalar_with_equalities(left, equalities, 0)?,
            rewrite_scalar_with_equalities(right, equalities, 0)?,
        )),
        Proposition::IntegerMathEqual(left, right) => Some(Proposition::IntegerMathEqual(
            rewrite_math_with_equalities(left, equalities, 0)?,
            rewrite_math_with_equalities(right, equalities, 0)?,
        )),
        Proposition::IntegerMathLessThan(left, right) => Some(Proposition::IntegerMathLessThan(
            rewrite_math_with_equalities(left, equalities, 0)?,
            rewrite_math_with_equalities(right, equalities, 0)?,
        )),
        Proposition::IntegerMathLessOrEqual(left, right) => {
            Some(Proposition::IntegerMathLessOrEqual(
                rewrite_math_with_equalities(left, equalities, 0)?,
                rewrite_math_with_equalities(right, equalities, 0)?,
            ))
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

fn synthesize_value_transport_premise(
    parent: &Proposition,
    equality_conclusions: &[&Proposition],
) -> Option<Proposition> {
    let mut forward_equalities = Vec::with_capacity(equality_conclusions.len());
    for proposition in equality_conclusions {
        if let Proposition::Equal(equality_left, equality_right) = proposition {
            forward_equalities.push((equality_left, equality_right));
        } else {
            return None;
        }
    }
    let forward = apply_equalities_to_proposition(parent, &forward_equalities)?;
    if forward != *parent {
        return Some(forward);
    }
    let reverse_equalities: Vec<(&ScalarTerm, &ScalarTerm)> = forward_equalities
        .iter()
        .map(|&(equality_left, equality_right)| (equality_right, equality_left))
        .collect();
    apply_equalities_to_proposition(parent, &reverse_equalities)
}

fn synthesize_predicate_denotation(premise: &Proposition) -> Option<Proposition> {
    let Proposition::Equal(lhs, rhs) = premise else {
        return None;
    };
    let (mut predicate, mut expected_truth) = match (lhs, rhs) {
        (ScalarTerm::Boolean(truth), term) | (term, ScalarTerm::Boolean(truth)) => (term, *truth),
        _ => return None,
    };
    while let ScalarTerm::BooleanNot { operand } = predicate {
        predicate = operand.as_ref();
        expected_truth = !expected_truth;
    }
    match (predicate, expected_truth) {
        (ScalarTerm::IntegerEqual { left, right, .. }, true)
        | (ScalarTerm::BooleanEqual { left, right }, true) => Some(Proposition::Equal(
            left.as_ref().clone(),
            right.as_ref().clone(),
        )),
        (ScalarTerm::IntegerLessThan { left, right, .. }, true) => Some(Proposition::LessThan(
            left.as_ref().clone(),
            right.as_ref().clone(),
        )),
        (ScalarTerm::IntegerLessThan { left, right, .. }, false) => Some(Proposition::LessOrEqual(
            right.as_ref().clone(),
            left.as_ref().clone(),
        )),
        (ScalarTerm::IntegerLessOrEqual { left, right, .. }, true) => Some(
            Proposition::LessOrEqual(left.as_ref().clone(), right.as_ref().clone()),
        ),
        (ScalarTerm::IntegerLessOrEqual { left, right, .. }, false) => Some(Proposition::LessThan(
            right.as_ref().clone(),
            left.as_ref().clone(),
        )),
        _ => None,
    }
}

fn synthesize_substituted_relation(
    parent: &Proposition,
    equality: &Proposition,
    endpoint: usize,
) -> Option<Proposition> {
    fn swap_term<T: PartialEq + Clone>(current: &T, left: &T, right: &T) -> Option<T> {
        if current == right {
            Some(left.clone())
        } else if current == left {
            Some(right.clone())
        } else {
            None
        }
    }
    fn rebuild_pair<T: PartialEq + Clone>(
        (left, right): (&T, &T),
        (equality_left, equality_right): (&T, &T),
        endpoint: usize,
    ) -> Option<(T, T)> {
        match endpoint {
            0 => Some((
                swap_term(left, equality_left, equality_right)?,
                right.clone(),
            )),
            1 => Some((
                left.clone(),
                swap_term(right, equality_left, equality_right)?,
            )),
            _ => None,
        }
    }
    match (parent, equality) {
        (
            Proposition::LessOrEqual(left, right),
            Proposition::Equal(equality_left, equality_right),
        ) => {
            let (new_left, new_right) =
                rebuild_pair((left, right), (equality_left, equality_right), endpoint)?;
            Some(Proposition::LessOrEqual(new_left, new_right))
        }
        (Proposition::LessThan(left, right), Proposition::Equal(equality_left, equality_right)) => {
            let (new_left, new_right) =
                rebuild_pair((left, right), (equality_left, equality_right), endpoint)?;
            Some(Proposition::LessThan(new_left, new_right))
        }
        (
            Proposition::IntegerMathLessOrEqual(left, right),
            Proposition::IntegerMathEqual(equality_left, equality_right),
        ) => {
            let (new_left, new_right) =
                rebuild_pair((left, right), (equality_left, equality_right), endpoint)?;
            Some(Proposition::IntegerMathLessOrEqual(new_left, new_right))
        }
        (
            Proposition::IntegerMathLessThan(left, right),
            Proposition::IntegerMathEqual(equality_left, equality_right),
        ) => {
            let (new_left, new_right) =
                rebuild_pair((left, right), (equality_left, equality_right), endpoint)?;
            Some(Proposition::IntegerMathLessThan(new_left, new_right))
        }
        _ => None,
    }
}

fn scalar_order_parts(proposition: &Proposition) -> Option<(bool, &ScalarTerm, &ScalarTerm)> {
    if let Proposition::LessThan(left, right) = proposition {
        Some((true, left, right))
    } else if let Proposition::LessOrEqual(left, right) = proposition {
        Some((false, left, right))
    } else {
        None
    }
}

fn math_order_parts(
    proposition: &Proposition,
) -> Option<(bool, &IntegerMathTerm, &IntegerMathTerm)> {
    if let Proposition::IntegerMathLessThan(left, right) = proposition {
        Some((true, left, right))
    } else if let Proposition::IntegerMathLessOrEqual(left, right) = proposition {
        Some((false, left, right))
    } else {
        None
    }
}

/// Synthesizes the `equality` child of `IntegerOrderSubstitution` directly from
/// `(parent, relation, endpoint)` when `order_mode` decodes `relation` first.
fn synthesize_substituted_equality(
    parent: &Proposition,
    relation: &Proposition,
    endpoint: usize,
    reverse: bool,
) -> Option<Proposition> {
    fn select_pair<'term, T: PartialEq + Clone>(
        (parent_strict, parent_left, parent_right): (bool, &'term T, &'term T),
        (relation_strict, relation_left, relation_right): (bool, &'term T, &'term T),
        endpoint: usize,
        reverse: bool,
    ) -> Option<(T, T)> {
        if parent_strict != relation_strict {
            return None;
        }
        let (old_endpoint, new_endpoint) = match endpoint {
            0 => {
                if relation_right != parent_right {
                    return None;
                }
                (relation_left, parent_left)
            }
            1 => {
                if relation_left != parent_left {
                    return None;
                }
                (relation_right, parent_right)
            }
            _ => return None,
        };
        if reverse && old_endpoint == new_endpoint {
            // Canonicality: reflexive equality uses RelationFirstForward.
            return None;
        }
        Some(if reverse {
            (new_endpoint.clone(), old_endpoint.clone())
        } else {
            (old_endpoint.clone(), new_endpoint.clone())
        })
    }

    if let Some(rel_math) = math_order_parts(relation) {
        let lifted;
        let parent_math = match math_order_parts(parent) {
            Some(parts) => parts,
            None => {
                lifted = lift_fixed_integer_relation_local(parent)?;
                math_order_parts(&lifted)?
            }
        };
        let (eq_left, eq_right) = select_pair(parent_math, rel_math, endpoint, reverse)?;
        return Some(Proposition::IntegerMathEqual(eq_left, eq_right));
    }
    if let Some(rel_scalar) = scalar_order_parts(relation) {
        let lowered;
        let parent_scalar = match scalar_order_parts(parent) {
            Some(parts) => parts,
            None => {
                lowered = lower_integer_math_relation_with_carrier_local(
                    parent,
                    rel_scalar.1.scalar_type().as_integer(),
                )?;
                scalar_order_parts(&lowered)?
            }
        };
        let (eq_left, eq_right) = select_pair(parent_scalar, rel_scalar, endpoint, reverse)?;
        return Some(Proposition::Equal(eq_left, eq_right));
    }
    None
}

/// Synthesizes the `equality` child of an inner `RelationFirst`
/// `IntegerOrderSubstitution` from an ancestor's unchanged-endpoint hint and
/// the inner `relation` child (enabling 0-literal chained substitutions).
pub fn synthesize_substituted_equality_from_hint(
    hint: &KnownOrderEndpoint,
    relation: &Proposition,
    endpoint: usize,
    reverse: bool,
) -> Option<Proposition> {
    if hint.endpoint() != endpoint {
        return None;
    }
    if let Some((rel_strict, rel_left, rel_right)) = math_order_parts(relation) {
        let (hint_strict, new_endpoint) = match hint {
            KnownOrderEndpoint::Math { strict, term, .. } => (*strict, term.clone()),
            KnownOrderEndpoint::Scalar { strict, term, .. } => {
                (*strict, lift_fixed_integer_term_local(term)?)
            }
        };
        if rel_strict != hint_strict {
            return None;
        }
        let old_endpoint = if endpoint == 0 { rel_left } else { rel_right };
        if reverse && *old_endpoint == new_endpoint {
            return None;
        }
        return Some(if reverse {
            Proposition::IntegerMathEqual(new_endpoint, old_endpoint.clone())
        } else {
            Proposition::IntegerMathEqual(old_endpoint.clone(), new_endpoint)
        });
    }
    if let Some((rel_strict, rel_left, rel_right)) = scalar_order_parts(relation) {
        let (hint_strict, new_endpoint) = match hint {
            KnownOrderEndpoint::Scalar { strict, term, .. } => (*strict, term.clone()),
            KnownOrderEndpoint::Math { strict, term, .. } => {
                let carrier = rel_left.scalar_type().as_integer()?;
                (*strict, lower_integer_math_term_local(term, carrier)?)
            }
        };
        if rel_strict != hint_strict {
            return None;
        }
        let old_endpoint = if endpoint == 0 { rel_left } else { rel_right };
        if reverse && *old_endpoint == new_endpoint {
            return None;
        }
        return Some(if reverse {
            Proposition::Equal(new_endpoint, old_endpoint.clone())
        } else {
            Proposition::Equal(old_endpoint.clone(), new_endpoint)
        });
    }
    None
}

/// Synthesizes child 1 (`implication`) of a bottom-up `ImplicationElimination`
/// when `premise` lifts or lowers between fixed-width and mathematical integers.
pub fn synthesize_bottom_up_implication(premise: &Proposition) -> Option<Proposition> {
    let converted = lift_fixed_integer_relation_local(premise)
        .or_else(|| lower_integer_math_relation_local(premise))?;
    Some(Proposition::Implication {
        premise: Box::new(premise.clone()),
        conclusion: Box::new(converted),
    })
}

/// Computes `(slot, synthesized_conclusion, child_endpoint_hint)` for child
/// `position` of `parent_header`, handling both top-down (`parent_conclusion = Some`)
/// and bottom-up (`parent_conclusion = None`) parent frames uniformly across
/// encoder, validator, decoder, and online proof-kernel stream adapter.
pub fn child_decode_context(
    parent_header: &OracleRuleHeader,
    parent_conclusion: Option<&Proposition>,
    parent_endpoint_hint: Option<&KnownOrderEndpoint>,
    prior_children: &[&Proposition],
    position: usize,
) -> (ChildSlot, Option<Proposition>, Option<KnownOrderEndpoint>) {
    match parent_conclusion {
        Some(parent_prop) => {
            let slot = child_slot(parent_header.tag(), parent_header.param_count(), position);
            let synthesized = match slot {
                ChildSlot::Free => None,
                ChildSlot::Synthesized => synthesize_child_conclusion(
                    parent_header,
                    parent_prop,
                    prior_children,
                    position,
                ),
            };
            let child_hint = if let OracleRuleHeader::IntegerOrderSubstitution {
                endpoint,
                order_mode,
            } = parent_header
                && position == 0
                && order_mode.is_relation_first()
            {
                extract_unchanged_endpoint(parent_prop, *endpoint)
            } else {
                None
            };
            (slot, synthesized, child_hint)
        }
        None => {
            if let OracleRuleHeader::ImplicationElimination = parent_header
                && position == 1
            {
                let synthesized = prior_children
                    .first()
                    .and_then(|premise| synthesize_bottom_up_implication(premise));
                (ChildSlot::Synthesized, synthesized, None)
            } else if let OracleRuleHeader::IntegerOrderSubstitution {
                endpoint,
                order_mode,
            } = parent_header
                && position == 1
                && order_mode.is_relation_first()
            {
                let synthesized = parent_endpoint_hint.and_then(|hint| {
                    let relation = *prior_children.first()?;
                    synthesize_substituted_equality_from_hint(
                        hint,
                        relation,
                        *endpoint,
                        *order_mode == SubstitutionOrderMode::RelationFirstReverse,
                    )
                });
                (ChildSlot::Synthesized, synthesized, None)
            } else {
                (ChildSlot::Free, None, None)
            }
        }
    }
}

fn shift_integer_literal(term: &ScalarTerm, delta: i128) -> Option<ScalarTerm> {
    let ScalarTerm::Integer { scalar_type, value } = term else {
        return None;
    };
    let shifted = match value {
        IntegerValue::Unsigned(raw) => {
            if delta >= 0 {
                IntegerValue::Unsigned(raw.checked_add(delta as u128)?)
            } else {
                IntegerValue::Unsigned(raw.checked_sub(delta.unsigned_abs())?)
            }
        }
        IntegerValue::Signed(raw) => IntegerValue::Signed(raw.checked_add(delta)?),
    };
    ScalarTerm::integer(*scalar_type, shifted).ok()
}

/// Deterministic top-down conclusion synthesis for child `position` of `parent_header`.
pub fn synthesize_child_conclusion(
    parent_header: &OracleRuleHeader,
    parent: &Proposition,
    prior_children: &[&Proposition],
    position: usize,
) -> Option<Proposition> {
    match parent_header {
        OracleRuleHeader::ValueEqualityTransport { equality_count }
            if position == *equality_count =>
        {
            synthesize_value_transport_premise(parent, prior_children)
        }
        OracleRuleHeader::ConjunctionIntroduction { count } => {
            if let Proposition::Conjunction(conjuncts) = parent
                && conjuncts.len() == *count
            {
                conjuncts.get(position).cloned()
            } else {
                None
            }
        }
        OracleRuleHeader::DisjunctionIntroduction { index } => {
            if let Proposition::Disjunction(disjuncts) = parent {
                disjuncts.get(*index).cloned()
            } else {
                None
            }
        }
        OracleRuleHeader::DisjunctionElimination { .. } if position >= 1 => Some(parent.clone()),
        OracleRuleHeader::ImplicationIntroduction => {
            if let Proposition::Implication { conclusion, .. } = parent {
                Some(conclusion.as_ref().clone())
            } else {
                None
            }
        }
        OracleRuleHeader::ImplicationElimination if position == 0 => {
            lift_fixed_integer_relation_local(parent)
                .or_else(|| lower_integer_math_relation_local(parent))
        }
        OracleRuleHeader::ImplicationElimination if position == 1 => {
            Some(Proposition::Implication {
                premise: Box::new((*prior_children.first()?).clone()),
                conclusion: Box::new(parent.clone()),
            })
        }
        OracleRuleHeader::EqualityTransitivity { right_first } if position == 1 => {
            if *right_first {
                match (*prior_children.first()?, parent) {
                    (Proposition::Equal(middle, _), Proposition::Equal(left, _)) => {
                        Some(Proposition::Equal(left.clone(), middle.clone()))
                    }
                    (
                        Proposition::IntegerMathEqual(middle, _),
                        Proposition::IntegerMathEqual(left, _),
                    ) => Some(Proposition::IntegerMathEqual(left.clone(), middle.clone())),
                    _ => None,
                }
            } else {
                match (*prior_children.first()?, parent) {
                    (Proposition::Equal(_, middle), Proposition::Equal(_, right)) => {
                        Some(Proposition::Equal(middle.clone(), right.clone()))
                    }
                    (
                        Proposition::IntegerMathEqual(_, middle),
                        Proposition::IntegerMathEqual(_, right),
                    ) => Some(Proposition::IntegerMathEqual(middle.clone(), right.clone())),
                    _ => None,
                }
            }
        }
        OracleRuleHeader::EqualitySymmetry => {
            if let Proposition::Equal(left, right) = parent {
                Some(Proposition::Equal(right.clone(), left.clone()))
            } else if let Proposition::IntegerMathEqual(left, right) = parent {
                Some(Proposition::IntegerMathEqual(right.clone(), left.clone()))
            } else {
                None
            }
        }
        OracleRuleHeader::IntegerOrderWeakening => {
            if let Proposition::LessOrEqual(left, right) = parent {
                if left == right {
                    Some(Proposition::Equal(left.clone(), right.clone()))
                } else {
                    Some(Proposition::LessThan(left.clone(), right.clone()))
                }
            } else if let Proposition::IntegerMathLessOrEqual(left, right) = parent {
                if left == right {
                    Some(Proposition::IntegerMathEqual(left.clone(), right.clone()))
                } else {
                    Some(Proposition::IntegerMathLessThan(
                        left.clone(),
                        right.clone(),
                    ))
                }
            } else {
                None
            }
        }
        OracleRuleHeader::IntegerOrderDiscreteness => {
            if let Proposition::IntegerMathLessOrEqual(IntegerMathTerm::Add(left, one), right) =
                parent
                && **one == IntegerMathTerm::literal(IntegerValue::Unsigned(1))
            {
                Some(Proposition::IntegerMathLessThan(
                    left.as_ref().clone(),
                    right.clone(),
                ))
            } else if let Proposition::LessOrEqual(left, right) = parent {
                if let Some(prev_left) = shift_integer_literal(left, -1) {
                    Some(Proposition::LessThan(prev_left, right.clone()))
                } else {
                    shift_integer_literal(right, 1)
                        .map(|next_right| Proposition::LessThan(left.clone(), next_right))
                }
            } else if let Proposition::LessThan(left, right) = parent {
                if let Some(prev_right) = shift_integer_literal(right, -1) {
                    Some(Proposition::LessOrEqual(left.clone(), prev_right))
                } else {
                    shift_integer_literal(left, 1)
                        .map(|next_left| Proposition::LessOrEqual(next_left, right.clone()))
                }
            } else {
                None
            }
        }
        OracleRuleHeader::IntegerMathOrderTranslation { addend } => {
            if let Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::Add(left_a, left_b),
                IntegerMathTerm::Add(right_a, right_b),
            ) = parent
            {
                if left_b.as_ref() == addend.as_ref() && right_b.as_ref() == addend.as_ref() {
                    Some(Proposition::IntegerMathLessOrEqual(
                        left_a.as_ref().clone(),
                        right_a.as_ref().clone(),
                    ))
                } else if left_a.as_ref() == addend.as_ref() && right_a.as_ref() == addend.as_ref()
                {
                    Some(Proposition::IntegerMathLessOrEqual(
                        left_b.as_ref().clone(),
                        right_b.as_ref().clone(),
                    ))
                } else {
                    None
                }
            } else if let Proposition::IntegerMathLessThan(
                IntegerMathTerm::Add(left_a, left_b),
                IntegerMathTerm::Add(right_a, right_b),
            ) = parent
            {
                if left_b.as_ref() == addend.as_ref() && right_b.as_ref() == addend.as_ref() {
                    Some(Proposition::IntegerMathLessThan(
                        left_a.as_ref().clone(),
                        right_a.as_ref().clone(),
                    ))
                } else if left_a.as_ref() == addend.as_ref() && right_a.as_ref() == addend.as_ref()
                {
                    Some(Proposition::IntegerMathLessThan(
                        left_b.as_ref().clone(),
                        right_b.as_ref().clone(),
                    ))
                } else {
                    None
                }
            } else {
                None
            }
        }
        OracleRuleHeader::IntegerOrderAntisymmetry => {
            if let Proposition::Equal(left, right) = parent {
                Some(if position == 0 {
                    Proposition::LessOrEqual(left.clone(), right.clone())
                } else {
                    Proposition::LessOrEqual(right.clone(), left.clone())
                })
            } else if let Proposition::IntegerMathEqual(left, right) = parent {
                Some(if position == 0 {
                    Proposition::IntegerMathLessOrEqual(left.clone(), right.clone())
                } else {
                    Proposition::IntegerMathLessOrEqual(right.clone(), left.clone())
                })
            } else {
                None
            }
        }
        OracleRuleHeader::IntegerLessOrEqualTransitivity { right_first } if position == 1 => {
            if *right_first {
                match (*prior_children.first()?, parent) {
                    (Proposition::LessOrEqual(middle, _), Proposition::LessOrEqual(left, _)) => {
                        Some(Proposition::LessOrEqual(left.clone(), middle.clone()))
                    }
                    (
                        Proposition::IntegerMathLessOrEqual(middle, _),
                        Proposition::IntegerMathLessOrEqual(left, _),
                    ) => Some(Proposition::IntegerMathLessOrEqual(
                        left.clone(),
                        middle.clone(),
                    )),
                    _ => None,
                }
            } else {
                match (*prior_children.first()?, parent) {
                    (Proposition::LessOrEqual(_, middle), Proposition::LessOrEqual(_, right)) => {
                        Some(Proposition::LessOrEqual(middle.clone(), right.clone()))
                    }
                    (
                        Proposition::IntegerMathLessOrEqual(_, middle),
                        Proposition::IntegerMathLessOrEqual(_, right),
                    ) => Some(Proposition::IntegerMathLessOrEqual(
                        middle.clone(),
                        right.clone(),
                    )),
                    _ => None,
                }
            }
        }
        OracleRuleHeader::IntegerStrictOrderTransitivity { right_first } if position == 1 => {
            if *right_first {
                match (*prior_children.first()?, parent) {
                    (Proposition::LessOrEqual(middle, _), Proposition::LessThan(left, _)) => {
                        Some(Proposition::LessThan(left.clone(), middle.clone()))
                    }
                    (Proposition::LessThan(middle, _), Proposition::LessThan(left, _)) => {
                        Some(Proposition::LessOrEqual(left.clone(), middle.clone()))
                    }
                    (
                        Proposition::IntegerMathLessOrEqual(middle, _),
                        Proposition::IntegerMathLessThan(left, _),
                    ) => Some(Proposition::IntegerMathLessThan(
                        left.clone(),
                        middle.clone(),
                    )),
                    (
                        Proposition::IntegerMathLessThan(middle, _),
                        Proposition::IntegerMathLessThan(left, _),
                    ) => Some(Proposition::IntegerMathLessOrEqual(
                        left.clone(),
                        middle.clone(),
                    )),
                    _ => None,
                }
            } else {
                match (*prior_children.first()?, parent) {
                    (Proposition::LessThan(_, middle), Proposition::LessThan(_, right)) => {
                        Some(Proposition::LessOrEqual(middle.clone(), right.clone()))
                    }
                    (Proposition::LessOrEqual(_, middle), Proposition::LessThan(_, right)) => {
                        Some(Proposition::LessThan(middle.clone(), right.clone()))
                    }
                    (
                        Proposition::IntegerMathLessThan(_, middle),
                        Proposition::IntegerMathLessThan(_, right),
                    ) => Some(Proposition::IntegerMathLessOrEqual(
                        middle.clone(),
                        right.clone(),
                    )),
                    (
                        Proposition::IntegerMathLessOrEqual(_, middle),
                        Proposition::IntegerMathLessThan(_, right),
                    ) => Some(Proposition::IntegerMathLessThan(
                        middle.clone(),
                        right.clone(),
                    )),
                    _ => None,
                }
            }
        }
        OracleRuleHeader::IntegerOrderSubstitution {
            endpoint,
            order_mode,
        } if position == 1 => match order_mode {
            SubstitutionOrderMode::EqualityFirst => {
                synthesize_substituted_relation(parent, prior_children.first()?, *endpoint)
            }
            SubstitutionOrderMode::RelationFirstForward => {
                synthesize_substituted_equality(parent, prior_children.first()?, *endpoint, false)
            }
            SubstitutionOrderMode::RelationFirstReverse => {
                synthesize_substituted_equality(parent, prior_children.first()?, *endpoint, true)
            }
        },
        OracleRuleHeader::IntegerPowerOfTwoOrder => {
            if let Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::ShiftLeft { count: low, .. },
                IntegerMathTerm::ShiftLeft { count: high, .. },
            ) = parent
            {
                Some(Proposition::IntegerMathLessOrEqual(
                    low.as_ref().clone(),
                    high.as_ref().clone(),
                ))
            } else {
                None
            }
        }
        OracleRuleHeader::ValueEqualityTransport { .. }
        | OracleRuleHeader::PredicateDenotation
        | OracleRuleHeader::Primitive(_)
        | OracleRuleHeader::SemanticAxiom { .. }
        | OracleRuleHeader::Assumption { .. }
        | OracleRuleHeader::ConjunctionElimination { .. }
        | OracleRuleHeader::DisjunctionElimination { .. }
        | OracleRuleHeader::ImplicationElimination
        | OracleRuleHeader::EqualityTransitivity { .. }
        | OracleRuleHeader::IntegerSubtractOrder
        | OracleRuleHeader::IntegerAddOrder
        | OracleRuleHeader::IntegerSubtractAntitone
        | OracleRuleHeader::IntegerLessOrEqualTransitivity { .. }
        | OracleRuleHeader::IntegerStrictOrderTransitivity { .. }
        | OracleRuleHeader::IntegerOrderSubstitution { .. }
        | OracleRuleHeader::IntegerAffineBound { .. }
        | OracleRuleHeader::IntegerExactAddDefinitionBound { .. }
        | OracleRuleHeader::IntegerExactSubtractDefinitionBound { .. }
        | OracleRuleHeader::IntegerCastBound { .. }
        | OracleRuleHeader::IntegerCorrelatedForbiddenRoots { .. }
        | OracleRuleHeader::IeeeFloatOrderChain { .. }
        | OracleRuleHeader::FloatMeaningNormalization { .. }
        | OracleRuleHeader::FloatIntegerConversion { .. }
        | OracleRuleHeader::IntegerFloatExact
        | OracleRuleHeader::StructuralCaseExhaustion
        | OracleRuleHeader::IntegerMultiplyOrder
        | OracleRuleHeader::IntegerMathRemainderZero { .. } => None,
    }
}

/// Deterministic bottom-up conclusion synthesis from a node's decoded children
/// (in canonical oracle decode order). Used for `NonSynthesizedConclusionMode::BottomUp`
/// so internal nodes in `Free` slots emit 0 literal bytes.
pub fn synthesize_bottom_up_conclusion(
    header: &OracleRuleHeader,
    child_conclusions: &[&Proposition],
) -> Option<Proposition> {
    match header {
        OracleRuleHeader::ValueEqualityTransport { equality_count } => {
            if child_conclusions.len() != equality_count + 1 {
                return None;
            }
            let equalities = &child_conclusions[..*equality_count];
            let premise = child_conclusions[*equality_count];
            synthesize_value_transport_premise(premise, equalities)
        }
        OracleRuleHeader::PredicateDenotation => {
            synthesize_predicate_denotation(child_conclusions.first()?)
        }
        OracleRuleHeader::ConjunctionIntroduction { count } => {
            if *count == 0 || child_conclusions.len() != *count {
                return None;
            }
            Some(Proposition::Conjunction(
                child_conclusions
                    .iter()
                    .map(|prop| (*prop).clone())
                    .collect(),
            ))
        }
        OracleRuleHeader::ConjunctionElimination { conjunct } => {
            let Proposition::Conjunction(conjuncts) = *child_conclusions.first()? else {
                return None;
            };
            conjuncts.get(*conjunct).cloned()
        }
        OracleRuleHeader::ImplicationElimination => {
            let Proposition::Implication { conclusion, .. } = *child_conclusions.get(1)? else {
                return None;
            };
            Some(conclusion.as_ref().clone())
        }
        OracleRuleHeader::EqualityTransitivity { right_first } => {
            let (left_child, right_child) = if *right_first {
                (*child_conclusions.get(1)?, *child_conclusions.first()?)
            } else {
                (*child_conclusions.first()?, *child_conclusions.get(1)?)
            };
            match (left_child, right_child) {
                (Proposition::Equal(a, b1), Proposition::Equal(b2, c)) if b1 == b2 => {
                    Some(Proposition::Equal(a.clone(), c.clone()))
                }
                (Proposition::IntegerMathEqual(a, b1), Proposition::IntegerMathEqual(b2, c))
                    if b1 == b2 =>
                {
                    Some(Proposition::IntegerMathEqual(a.clone(), c.clone()))
                }
                _ => None,
            }
        }
        OracleRuleHeader::EqualitySymmetry => {
            let child = *child_conclusions.first()?;
            if let Proposition::Equal(left, right) = child {
                Some(Proposition::Equal(right.clone(), left.clone()))
            } else if let Proposition::IntegerMathEqual(left, right) = child {
                Some(Proposition::IntegerMathEqual(right.clone(), left.clone()))
            } else {
                None
            }
        }
        OracleRuleHeader::IntegerOrderWeakening => {
            let child = *child_conclusions.first()?;
            if let Proposition::LessThan(left, right) | Proposition::Equal(left, right) = child {
                Some(Proposition::LessOrEqual(left.clone(), right.clone()))
            } else if let Proposition::IntegerMathLessThan(left, right) = child {
                Some(Proposition::IntegerMathLessOrEqual(
                    left.clone(),
                    right.clone(),
                ))
            } else {
                None
            }
        }
        OracleRuleHeader::IntegerOrderDiscreteness => {
            let child = *child_conclusions.first()?;
            if let Proposition::IntegerMathLessThan(left, right) = child {
                Some(Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::Add(
                        Box::new(left.clone()),
                        Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
                    ),
                    right.clone(),
                ))
            } else if let Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::Add(left, one),
                right,
            ) = child
                && **one == IntegerMathTerm::literal(IntegerValue::Unsigned(1))
            {
                Some(Proposition::IntegerMathLessThan(
                    left.as_ref().clone(),
                    right.clone(),
                ))
            } else if let Proposition::LessThan(left, right) = child {
                if let Some(next_left) = shift_integer_literal(left, 1) {
                    Some(Proposition::LessOrEqual(next_left, right.clone()))
                } else {
                    shift_integer_literal(right, -1)
                        .map(|prev_right| Proposition::LessOrEqual(left.clone(), prev_right))
                }
            } else if let Proposition::LessOrEqual(left, right) = child {
                if let Some(next_right) = shift_integer_literal(right, 1) {
                    Some(Proposition::LessThan(left.clone(), next_right))
                } else {
                    shift_integer_literal(left, -1)
                        .map(|prev_left| Proposition::LessThan(prev_left, right.clone()))
                }
            } else {
                None
            }
        }
        OracleRuleHeader::IntegerMathOrderTranslation { addend } => {
            let child = *child_conclusions.first()?;
            if let Proposition::IntegerMathLessOrEqual(left, right) = child {
                Some(Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::Add(Box::new(left.clone()), Box::new(addend.as_ref().clone())),
                    IntegerMathTerm::Add(
                        Box::new(right.clone()),
                        Box::new(addend.as_ref().clone()),
                    ),
                ))
            } else if let Proposition::IntegerMathLessThan(left, right) = child {
                Some(Proposition::IntegerMathLessThan(
                    IntegerMathTerm::Add(Box::new(left.clone()), Box::new(addend.as_ref().clone())),
                    IntegerMathTerm::Add(
                        Box::new(right.clone()),
                        Box::new(addend.as_ref().clone()),
                    ),
                ))
            } else {
                None
            }
        }
        OracleRuleHeader::IntegerOrderAntisymmetry => {
            match (*child_conclusions.first()?, *child_conclusions.get(1)?) {
                (
                    Proposition::LessOrEqual(left_term, right_term),
                    Proposition::LessOrEqual(right_mirror, left_mirror),
                ) if left_term == left_mirror && right_term == right_mirror => {
                    Some(Proposition::Equal(left_term.clone(), right_term.clone()))
                }
                (
                    Proposition::IntegerMathLessOrEqual(left_term, right_term),
                    Proposition::IntegerMathLessOrEqual(right_mirror, left_mirror),
                ) if left_term == left_mirror && right_term == right_mirror => Some(
                    Proposition::IntegerMathEqual(left_term.clone(), right_term.clone()),
                ),
                _ => None,
            }
        }
        OracleRuleHeader::IntegerLessOrEqualTransitivity { right_first } => {
            let (left_child, right_child) = if *right_first {
                (*child_conclusions.get(1)?, *child_conclusions.first()?)
            } else {
                (*child_conclusions.first()?, *child_conclusions.get(1)?)
            };
            match (left_child, right_child) {
                (
                    Proposition::LessOrEqual(left_term, left_mid),
                    Proposition::LessOrEqual(right_mid, right_term),
                ) if left_mid == right_mid => Some(Proposition::LessOrEqual(
                    left_term.clone(),
                    right_term.clone(),
                )),
                (
                    Proposition::IntegerMathLessOrEqual(left_term, left_mid),
                    Proposition::IntegerMathLessOrEqual(right_mid, right_term),
                ) if left_mid == right_mid => Some(Proposition::IntegerMathLessOrEqual(
                    left_term.clone(),
                    right_term.clone(),
                )),
                _ => None,
            }
        }
        OracleRuleHeader::IntegerStrictOrderTransitivity { right_first } => {
            let (left_child, right_child) = if *right_first {
                (*child_conclusions.get(1)?, *child_conclusions.first()?)
            } else {
                (*child_conclusions.first()?, *child_conclusions.get(1)?)
            };
            if let (
                Some((left_strict, left_term, left_mid)),
                Some((right_strict, right_mid, right_term)),
            ) = (
                scalar_order_parts(left_child),
                scalar_order_parts(right_child),
            ) {
                if (left_strict || right_strict) && left_mid == right_mid {
                    return Some(Proposition::LessThan(left_term.clone(), right_term.clone()));
                }
                return None;
            }
            if let (
                Some((left_strict, left_term, left_mid)),
                Some((right_strict, right_mid, right_term)),
            ) = (math_order_parts(left_child), math_order_parts(right_child))
                && (left_strict || right_strict)
                && left_mid == right_mid
            {
                return Some(Proposition::IntegerMathLessThan(
                    left_term.clone(),
                    right_term.clone(),
                ));
            }
            None
        }
        OracleRuleHeader::IntegerOrderSubstitution {
            endpoint,
            order_mode,
        } => {
            let (equality, relation) = if order_mode.is_relation_first() {
                (*child_conclusions.get(1)?, *child_conclusions.first()?)
            } else {
                (*child_conclusions.first()?, *child_conclusions.get(1)?)
            };
            synthesize_substituted_relation(relation, equality, *endpoint)
        }
        OracleRuleHeader::Primitive(_)
        | OracleRuleHeader::SemanticAxiom { .. }
        | OracleRuleHeader::Assumption { .. }
        | OracleRuleHeader::DisjunctionIntroduction { .. }
        | OracleRuleHeader::DisjunctionElimination { .. }
        | OracleRuleHeader::ImplicationIntroduction
        | OracleRuleHeader::IntegerSubtractOrder
        | OracleRuleHeader::IntegerAddOrder
        | OracleRuleHeader::IntegerSubtractAntitone
        | OracleRuleHeader::IntegerAffineBound { .. }
        | OracleRuleHeader::IntegerExactAddDefinitionBound { .. }
        | OracleRuleHeader::IntegerExactSubtractDefinitionBound { .. }
        | OracleRuleHeader::IntegerCastBound { .. }
        | OracleRuleHeader::IntegerCorrelatedForbiddenRoots { .. }
        | OracleRuleHeader::IntegerPowerOfTwoOrder
        | OracleRuleHeader::IeeeFloatOrderChain { .. }
        | OracleRuleHeader::FloatMeaningNormalization { .. }
        | OracleRuleHeader::FloatIntegerConversion { .. }
        | OracleRuleHeader::IntegerFloatExact
        | OracleRuleHeader::StructuralCaseExhaustion
        | OracleRuleHeader::IntegerMultiplyOrder
        | OracleRuleHeader::IntegerMathRemainderZero { .. } => None,
    }
}

/// Local assumption pushed onto scope when entering child `position` of `parent_tag`.
pub fn scope_assumption_for_child(
    parent_tag: u8,
    parent: &Proposition,
    first_child: Option<&Proposition>,
    position: usize,
) -> Option<Proposition> {
    match parent_tag {
        9 if position == 0 => {
            if let Proposition::Implication { premise, .. } = parent {
                Some(premise.as_ref().clone())
            } else {
                None
            }
        }
        8 if position >= 1 => {
            if let Proposition::Disjunction(disjuncts) = first_child? {
                disjuncts.get(position - 1).cloned()
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Dynamic conclusion modes when a node's conclusion is not already supplied by
/// `uses_synthesized`. Only modes that can actually yield a proposition for the
/// current rule and cited premise are offered (0 bits when only `Explicit` applies!).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum NonSynthesizedConclusionMode {
    ForcedTruth,
    Premise,
    LiftedPremise,
    LoweredPremise,
    BottomUp,
    Explicit,
}

fn non_synthesized_conclusion_modes(
    rule_tag: u8,
    primitive_judgment_tag_value: Option<u8>,
    cited_premise: Option<&Proposition>,
    child_count: usize,
) -> ([NonSynthesizedConclusionMode; 4], usize) {
    let mut modes = [NonSynthesizedConclusionMode::Explicit; 4];
    let mut count = 0usize;
    if rule_tag == 2 && primitive_judgment_tag_value == Some(0) {
        modes[count] = NonSynthesizedConclusionMode::ForcedTruth;
        count += 1;
    } else if (rule_tag == 3 || rule_tag == 4)
        && let Some(cited) = cited_premise
    {
        modes[count] = NonSynthesizedConclusionMode::Premise;
        count += 1;
        if lift_fixed_integer_relation_local(cited).is_some() {
            modes[count] = NonSynthesizedConclusionMode::LiftedPremise;
            count += 1;
        }
        if lower_integer_math_relation_local(cited).is_some() {
            modes[count] = NonSynthesizedConclusionMode::LoweredPremise;
            count += 1;
        }
    } else if supports_bottom_up(rule_tag) && child_count > 0 {
        modes[count] = NonSynthesizedConclusionMode::BottomUp;
        count += 1;
    }
    modes[count] = NonSynthesizedConclusionMode::Explicit;
    count += 1;
    (modes, count)
}

// ---------------------------------------------------------------------------
// Premise lookup view (ambient + scoped locals)
// ---------------------------------------------------------------------------

struct PremiseView<'premises> {
    assumptions: &'premises [Proposition],
    axioms: &'premises [Proposition],
    locals: Vec<Option<Proposition>>,
}

impl PremiseView<'_> {
    #[inline]
    fn assumption_count(&self) -> usize {
        self.assumptions.len() + self.locals.len()
    }

    #[inline]
    fn get_assumption(&self, index: usize) -> Option<&Proposition> {
        match index.checked_sub(self.assumptions.len()) {
            None => self.assumptions.get(index),
            Some(local_index) => self.locals.get(local_index)?.as_ref(),
        }
    }

    #[inline]
    fn get_cited(&self, rule_tag: u8, index: usize) -> Option<&Proposition> {
        match rule_tag {
            3 => self.axioms.get(index),
            4 => self.get_assumption(index),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------
// Witness literal codecs
// ---------------------------------------------------------------------------

fn write_correlated_branch(
    literals: &mut Writer,
    branch: &CorrelatedAffineBranchWitness,
) -> Result<(), CodecError> {
    write_compact_scalar_term(literals, &branch.root)?;
    write_compact_scalar_term(literals, &branch.target)?;
    write_usize(literals, branch.steps.len())?;
    for step in &branch.steps {
        write_usize(literals, step.definition_axiom)?;
        write_optional_usize(literals, step.literal_axiom)?;
    }
    Ok(())
}

fn read_correlated_branch(
    literals: &mut Reader<'_>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
) -> Result<CorrelatedAffineBranchWitness, CodecError> {
    let root = read_compact_scalar_term(literals, scalar_scratch)?;
    let target = read_compact_scalar_term(literals, scalar_scratch)?;
    let step_count = read_bounded_count(literals, 2)?;
    let mut steps = Vec::with_capacity(step_count);
    for _ in 0..step_count {
        steps.push(CorrelatedAffineStepWitness {
            definition_axiom: read_usize(literals)?,
            literal_axiom: read_optional_usize(literals)?,
        });
    }
    Ok(CorrelatedAffineBranchWitness {
        root,
        target,
        steps,
    })
}

// ---------------------------------------------------------------------------
// Oracle Proof Encoder
// ---------------------------------------------------------------------------

fn compute_required_extra_axioms(
    proof: &ProofNode,
    base_axiom_count: usize,
) -> Result<usize, CodecError> {
    let mut stack = vec![proof];
    let mut children_buf = Vec::new();
    let mut visited = 0usize;
    let mut max_cited: Option<usize> = None;
    let dummy_header = OracleRuleHeader::PredicateDenotation;
    while let Some(node) = stack.pop() {
        visited += 1;
        if visited > MAX_ORACLE_PROOF_NODES {
            return Err(CodecError::CollectionTooLong("oracle proof nodes"));
        }
        match &node.rule {
            ProofRule::SemanticAxiom { index } => {
                max_cited = Some(max_cited.map_or(*index, |prev| prev.max(*index)));
            }
            ProofRule::IntegerExactAddDefinitionBound {
                definition_axiom, ..
            }
            | ProofRule::IntegerExactSubtractDefinitionBound {
                definition_axiom, ..
            } => {
                max_cited =
                    Some(max_cited.map_or(*definition_axiom, |prev| prev.max(*definition_axiom)));
            }
            ProofRule::ValueEqualityTransport { .. }
            | ProofRule::PredicateDenotation { .. }
            | ProofRule::Primitive(_)
            | ProofRule::Assumption { .. }
            | ProofRule::ConjunctionIntroduction(_)
            | ProofRule::ConjunctionElimination { .. }
            | ProofRule::DisjunctionIntroduction { .. }
            | ProofRule::DisjunctionElimination { .. }
            | ProofRule::ImplicationIntroduction { .. }
            | ProofRule::ImplicationElimination { .. }
            | ProofRule::EqualityTransitivity { .. }
            | ProofRule::EqualitySymmetry { .. }
            | ProofRule::IntegerOrderWeakening { .. }
            | ProofRule::IntegerOrderDiscreteness { .. }
            | ProofRule::IntegerMathOrderTranslation { .. }
            | ProofRule::IntegerOrderAntisymmetry { .. }
            | ProofRule::IntegerSubtractOrder { .. }
            | ProofRule::IntegerAddOrder { .. }
            | ProofRule::IntegerSubtractAntitone { .. }
            | ProofRule::IntegerLessOrEqualTransitivity { .. }
            | ProofRule::IntegerStrictOrderTransitivity { .. }
            | ProofRule::IntegerOrderSubstitution { .. }
            | ProofRule::IntegerAffineBound { .. }
            | ProofRule::IntegerCastBound { .. }
            | ProofRule::IntegerCorrelatedForbiddenRoots { .. }
            | ProofRule::IntegerPowerOfTwoOrder { .. }
            | ProofRule::IeeeFloatOrderChain(_)
            | ProofRule::FloatMeaningNormalization(_)
            | ProofRule::FloatIntegerConversion { .. }
            | ProofRule::IntegerFloatExact
            | ProofRule::StructuralCaseExhaustion
            | ProofRule::IntegerMultiplyOrder { .. }
            | ProofRule::IntegerMathRemainderZero(_) => {}
        }
        collect_children_decode_order(&node.rule, &dummy_header, &mut children_buf);
        stack.extend(children_buf.iter().copied());
    }
    let extra = max_cited
        .and_then(|highest| highest.checked_add(1))
        .and_then(|needed| needed.checked_sub(base_axiom_count))
        .unwrap_or(0);
    Ok(extra)
}

/// Encodes one `ProofEvidenceEnvelope` into canonical oracle-PCC wire bytes:
///   `identity (uleb128) || proof_system_marker (u16) || bit_len (uleb128) || bit_bytes || lit_len (uleb128) || lit_bytes`
pub fn write_oracle_proof_evidence(
    writer: &mut Writer,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof_evidence: &ProofEvidenceEnvelope,
) -> Result<(), CodecError> {
    let mut bit_writer = OracleBitWriter::with_capacity(32);
    let mut literal_writer = Writer::with_capacity(64);
    encode_oracle_proof_streams(
        goal,
        assumptions,
        axioms,
        &proof_evidence.proof,
        &mut bit_writer,
        &mut literal_writer,
    )?;
    let bit_bytes = bit_writer.finish();
    let literal_bytes = literal_writer.finish();

    write_uleb128(writer, proof_evidence.identity.get());
    writer.u16(proof_evidence.proof_system_marker.get());
    write_usize(writer, bit_bytes.len())?;
    writer.bytes(&bit_bytes);
    write_usize(writer, literal_bytes.len())?;
    writer.bytes(&literal_bytes);
    Ok(())
}

fn choose_transitivity_right_first(
    known_parent: &Proposition,
    left: &ProofNode,
    right: &ProofNode,
    default_header: &OracleRuleHeader,
    flipped_header: &OracleRuleHeader,
) -> bool {
    let can_synth_left =
        synthesize_child_conclusion(flipped_header, known_parent, &[&right.conclusion], 1).as_ref()
            == Some(&left.conclusion);
    if !can_synth_left {
        return false;
    }
    let can_synth_right =
        synthesize_child_conclusion(default_header, known_parent, &[&left.conclusion], 1).as_ref()
            == Some(&right.conclusion);
    !is_zero_literal_free_rule(&left.rule)
        && (is_zero_literal_free_rule(&right.rule) || !can_synth_right)
}

fn choose_substitution_order_mode(
    known_parent: &Proposition,
    relation: &ProofNode,
    equality: &ProofNode,
    endpoint: usize,
) -> SubstitutionOrderMode {
    let can_synth_eq_fwd =
        synthesize_substituted_equality(known_parent, &relation.conclusion, endpoint, false)
            .as_ref()
            == Some(&equality.conclusion);
    let can_synth_eq_rev =
        synthesize_substituted_equality(known_parent, &relation.conclusion, endpoint, true)
            .as_ref()
            == Some(&equality.conclusion);
    if !(can_synth_eq_fwd || can_synth_eq_rev) {
        return SubstitutionOrderMode::EqualityFirst;
    }
    let can_synth_rel =
        synthesize_substituted_relation(known_parent, &equality.conclusion, endpoint).as_ref()
            == Some(&relation.conclusion);
    if !is_zero_literal_free_rule(&equality.rule)
        && (is_zero_literal_free_rule(&relation.rule) || !can_synth_rel)
    {
        if can_synth_eq_fwd {
            SubstitutionOrderMode::RelationFirstForward
        } else {
            SubstitutionOrderMode::RelationFirstReverse
        }
    } else {
        SubstitutionOrderMode::EqualityFirst
    }
}

fn choose_substitution_order_mode_from_hint(
    hint: &KnownOrderEndpoint,
    relation: &ProofNode,
    equality: &ProofNode,
    endpoint: usize,
) -> SubstitutionOrderMode {
    let can_synth_eq_fwd =
        synthesize_substituted_equality_from_hint(hint, &relation.conclusion, endpoint, false)
            .as_ref()
            == Some(&equality.conclusion);
    let can_synth_eq_rev =
        synthesize_substituted_equality_from_hint(hint, &relation.conclusion, endpoint, true)
            .as_ref()
            == Some(&equality.conclusion);
    if !(can_synth_eq_fwd || can_synth_eq_rev) {
        return SubstitutionOrderMode::EqualityFirst;
    }
    if !is_zero_literal_free_rule(&equality.rule) {
        if can_synth_eq_fwd {
            SubstitutionOrderMode::RelationFirstForward
        } else {
            SubstitutionOrderMode::RelationFirstReverse
        }
    } else {
        SubstitutionOrderMode::EqualityFirst
    }
}

/// Encodes `proof` into separate `(bit_writer, literal_writer)` streams for `(goal, assumptions, axioms)`.
pub fn encode_oracle_proof_streams(
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof: &ProofNode,
    bit_writer: &mut OracleBitWriter,
    literal_writer: &mut Writer,
) -> Result<(), CodecError> {
    // Stage 06 Section 6 records graph axioms before `formed_observation_axioms`
    // appends deterministic observation bounds; compute any extra axiom slots
    // strictly needed so canonical encoding uses 1 bit per certificate (`0` in
    // the common case) and the decoder enforces exact tightness.
    let extra_axioms = compute_required_extra_axioms(proof, axioms.len())?;
    if extra_axioms == 0 {
        bit_writer.write_choice(0, 2)?;
    } else {
        bit_writer.write_choice(1, 2)?;
        write_usize(literal_writer, extra_axioms - 1)?;
    }
    let available_axioms = axioms
        .len()
        .checked_add(extra_axioms)
        .ok_or(CodecError::NonCanonicalEncoding)?;

    let mut premises = PremiseView {
        assumptions,
        axioms,
        locals: Vec::new(),
    };
    let mut emitted_nodes = 0usize;

    let mut emit_node = |node: &ProofNode,
                         slot: ChildSlot,
                         synthesized: Option<&Proposition>,
                         endpoint_hint: Option<&KnownOrderEndpoint>,
                         premises: &PremiseView<'_>,
                         bit_writer: &mut OracleBitWriter,
                         literal_writer: &mut Writer|
     -> Result<(OracleRuleHeader, bool), CodecError> {
        emitted_nodes += 1;
        if emitted_nodes > MAX_ORACLE_PROOF_NODES {
            return Err(CodecError::CollectionTooLong("oracle proof nodes"));
        }
        let rule_tag = proof_rule_tag(&node.rule);
        let available_assumptions = premises.assumption_count();

        let (narrowed_menu, narrowed_len) =
            applicable_rules(synthesized, available_assumptions, available_axioms);
        let can_use_synthesized = match synthesized {
            Some(expected) if expected == &node.conclusion => {
                let rule_in_menu = narrowed_menu[..narrowed_len].contains(&rule_tag);
                let judgment_in_menu = match &node.rule {
                    ProofRule::Primitive(judgment) => {
                        applicable_primitive_judgments(Some(expected))
                            .contains(&primitive_judgment_tag(*judgment))
                    }
                    ProofRule::ValueEqualityTransport { .. }
                    | ProofRule::PredicateDenotation { .. }
                    | ProofRule::SemanticAxiom { .. }
                    | ProofRule::Assumption { .. }
                    | ProofRule::ConjunctionIntroduction(_)
                    | ProofRule::ConjunctionElimination { .. }
                    | ProofRule::DisjunctionIntroduction { .. }
                    | ProofRule::DisjunctionElimination { .. }
                    | ProofRule::ImplicationIntroduction { .. }
                    | ProofRule::ImplicationElimination { .. }
                    | ProofRule::EqualityTransitivity { .. }
                    | ProofRule::EqualitySymmetry { .. }
                    | ProofRule::IntegerOrderWeakening { .. }
                    | ProofRule::IntegerOrderDiscreteness { .. }
                    | ProofRule::IntegerMathOrderTranslation { .. }
                    | ProofRule::IntegerOrderAntisymmetry { .. }
                    | ProofRule::IntegerSubtractOrder { .. }
                    | ProofRule::IntegerAddOrder { .. }
                    | ProofRule::IntegerSubtractAntitone { .. }
                    | ProofRule::IntegerLessOrEqualTransitivity { .. }
                    | ProofRule::IntegerStrictOrderTransitivity { .. }
                    | ProofRule::IntegerOrderSubstitution { .. }
                    | ProofRule::IntegerAffineBound { .. }
                    | ProofRule::IntegerExactAddDefinitionBound { .. }
                    | ProofRule::IntegerExactSubtractDefinitionBound { .. }
                    | ProofRule::IntegerCastBound { .. }
                    | ProofRule::IntegerCorrelatedForbiddenRoots { .. }
                    | ProofRule::IntegerPowerOfTwoOrder { .. }
                    | ProofRule::IeeeFloatOrderChain(_)
                    | ProofRule::FloatMeaningNormalization(_)
                    | ProofRule::FloatIntegerConversion { .. }
                    | ProofRule::IntegerFloatExact
                    | ProofRule::StructuralCaseExhaustion
                    | ProofRule::IntegerMultiplyOrder { .. }
                    | ProofRule::IntegerMathRemainderZero(_) => true,
                };
                rule_in_menu && judgment_in_menu
            }
            _ => false,
        };

        let uses_synthesized = if slot == ChildSlot::Synthesized && synthesized.is_some() {
            bit_writer.write_choice(usize::from(can_use_synthesized), 2)?;
            can_use_synthesized
        } else {
            false
        };

        let known_conclusion = if uses_synthesized { synthesized } else { None };
        let (rule_menu, rule_menu_len) = if uses_synthesized {
            (narrowed_menu, narrowed_len)
        } else {
            applicable_rules(None, available_assumptions, available_axioms)
        };
        let rule_choice = rule_menu[..rule_menu_len]
            .iter()
            .position(|&candidate| candidate == rule_tag)
            .ok_or(ORACLE_MALFORMED)?;
        bit_writer.write_choice(rule_choice, rule_menu_len)?;

        let mut primitive_tag_opt = None;
        let mut cited_index_opt = None;

        let header = match &node.rule {
            ProofRule::ValueEqualityTransport { equalities, .. } => {
                write_usize(literal_writer, equalities.len())?;
                OracleRuleHeader::ValueEqualityTransport {
                    equality_count: equalities.len(),
                }
            }
            ProofRule::PredicateDenotation { .. } => OracleRuleHeader::PredicateDenotation,
            ProofRule::Primitive(judgment) => {
                let judgment_tag = primitive_judgment_tag(*judgment);
                let judgments = applicable_primitive_judgments(known_conclusion);
                let judgment_choice = judgments
                    .iter()
                    .position(|&candidate| candidate == judgment_tag)
                    .ok_or(ORACLE_MALFORMED)?;
                bit_writer.write_choice(judgment_choice, judgments.len())?;
                primitive_tag_opt = Some(judgment_tag);
                OracleRuleHeader::Primitive(*judgment)
            }
            ProofRule::SemanticAxiom { index } => {
                bit_writer.write_choice(*index, available_axioms)?;
                cited_index_opt = Some(*index);
                OracleRuleHeader::SemanticAxiom { index: *index }
            }
            ProofRule::Assumption { index } => {
                bit_writer.write_choice(*index, available_assumptions)?;
                cited_index_opt = Some(*index);
                OracleRuleHeader::Assumption { index: *index }
            }
            ProofRule::ConjunctionIntroduction(children) => {
                write_usize(literal_writer, children.len())?;
                OracleRuleHeader::ConjunctionIntroduction {
                    count: children.len(),
                }
            }
            ProofRule::ConjunctionElimination { conjunct, .. } => {
                write_usize(literal_writer, *conjunct)?;
                OracleRuleHeader::ConjunctionElimination {
                    conjunct: *conjunct,
                }
            }
            ProofRule::DisjunctionIntroduction { index, .. } => {
                write_usize(literal_writer, *index)?;
                OracleRuleHeader::DisjunctionIntroduction { index: *index }
            }
            ProofRule::DisjunctionElimination { branches, .. } => {
                write_usize(literal_writer, branches.len())?;
                OracleRuleHeader::DisjunctionElimination {
                    branch_count: branches.len(),
                }
            }
            ProofRule::ImplicationIntroduction { .. } => OracleRuleHeader::ImplicationIntroduction,
            ProofRule::ImplicationElimination { .. } => OracleRuleHeader::ImplicationElimination,
            ProofRule::EqualityTransitivity {
                left_equals_middle,
                middle_equals_right,
            } => {
                let right_first = match known_conclusion {
                    Some(parent) => {
                        let chosen = choose_transitivity_right_first(
                            parent,
                            left_equals_middle.as_ref(),
                            middle_equals_right.as_ref(),
                            &OracleRuleHeader::EqualityTransitivity { right_first: false },
                            &OracleRuleHeader::EqualityTransitivity { right_first: true },
                        );
                        bit_writer.write_choice(usize::from(chosen), 2)?;
                        chosen
                    }
                    None => false,
                };
                OracleRuleHeader::EqualityTransitivity { right_first }
            }
            ProofRule::EqualitySymmetry { .. } => OracleRuleHeader::EqualitySymmetry,
            ProofRule::IntegerOrderWeakening { .. } => OracleRuleHeader::IntegerOrderWeakening,
            ProofRule::IntegerOrderDiscreteness { .. } => {
                OracleRuleHeader::IntegerOrderDiscreteness
            }
            ProofRule::IntegerMathOrderTranslation { addend, .. } => {
                let inferred = known_conclusion.and_then(infer_translation_addend);
                let matched_inferred = match inferred {
                    Some(inferred_addend) => {
                        let matched = inferred_addend == addend.as_ref();
                        bit_writer.write_choice(usize::from(matched), 2)?;
                        matched
                    }
                    None => false,
                };
                if !matched_inferred {
                    write_compact_integer_math_term(literal_writer, addend)?;
                }
                OracleRuleHeader::IntegerMathOrderTranslation {
                    addend: Arc::clone(addend),
                }
            }
            ProofRule::IntegerOrderAntisymmetry { .. } => {
                OracleRuleHeader::IntegerOrderAntisymmetry
            }
            ProofRule::IntegerSubtractOrder { .. } => OracleRuleHeader::IntegerSubtractOrder,
            ProofRule::IntegerAddOrder { .. } => OracleRuleHeader::IntegerAddOrder,
            ProofRule::IntegerSubtractAntitone { .. } => OracleRuleHeader::IntegerSubtractAntitone,
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle,
                middle_less_or_equal_right,
            } => {
                let right_first = match known_conclusion {
                    Some(parent) => {
                        let chosen = choose_transitivity_right_first(
                            parent,
                            left_less_or_equal_middle.as_ref(),
                            middle_less_or_equal_right.as_ref(),
                            &OracleRuleHeader::IntegerLessOrEqualTransitivity {
                                right_first: false,
                            },
                            &OracleRuleHeader::IntegerLessOrEqualTransitivity { right_first: true },
                        );
                        bit_writer.write_choice(usize::from(chosen), 2)?;
                        chosen
                    }
                    None => false,
                };
                OracleRuleHeader::IntegerLessOrEqualTransitivity { right_first }
            }
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle,
                middle_to_right,
            } => {
                let right_first = match known_conclusion {
                    Some(parent) => {
                        let chosen = choose_transitivity_right_first(
                            parent,
                            left_to_middle.as_ref(),
                            middle_to_right.as_ref(),
                            &OracleRuleHeader::IntegerStrictOrderTransitivity {
                                right_first: false,
                            },
                            &OracleRuleHeader::IntegerStrictOrderTransitivity { right_first: true },
                        );
                        bit_writer.write_choice(usize::from(chosen), 2)?;
                        chosen
                    }
                    None => false,
                };
                OracleRuleHeader::IntegerStrictOrderTransitivity { right_first }
            }
            ProofRule::IntegerOrderSubstitution {
                relation,
                equality,
                endpoint,
            } => {
                bit_writer.write_choice(*endpoint, 2)?;
                let order_mode = match known_conclusion {
                    Some(parent) => {
                        let chosen = choose_substitution_order_mode(
                            parent,
                            relation.as_ref(),
                            equality.as_ref(),
                            *endpoint,
                        );
                        bit_writer.write_choice(chosen as usize, 3)?;
                        chosen
                    }
                    None => match endpoint_hint.filter(|hint| hint.endpoint() == *endpoint) {
                        Some(hint) => {
                            let chosen = choose_substitution_order_mode_from_hint(
                                hint,
                                relation.as_ref(),
                                equality.as_ref(),
                                *endpoint,
                            );
                            bit_writer.write_choice(chosen as usize, 3)?;
                            chosen
                        }
                        None => SubstitutionOrderMode::EqualityFirst,
                    },
                };
                OracleRuleHeader::IntegerOrderSubstitution {
                    endpoint: *endpoint,
                    order_mode,
                }
            }
            ProofRule::IntegerAffineBound { witness, .. } => {
                write_compact_scalar_term(literal_writer, &witness.root)?;
                write_compact_scalar_term(literal_writer, &witness.target)?;
                write_usize(literal_writer, witness.definition_axioms.len())?;
                for &axiom_index in &witness.definition_axioms {
                    write_usize(literal_writer, axiom_index)?;
                }
                write_usize(literal_writer, witness.literal_axioms.len())?;
                for &literal_axiom in &witness.literal_axioms {
                    write_optional_usize(literal_writer, literal_axiom)?;
                }
                OracleRuleHeader::IntegerAffineBound {
                    witness: Arc::clone(witness),
                }
            }
            ProofRule::IntegerExactAddDefinitionBound {
                definition_axiom, ..
            } => {
                bit_writer.write_choice(*definition_axiom, available_axioms)?;
                OracleRuleHeader::IntegerExactAddDefinitionBound {
                    definition_axiom: *definition_axiom,
                }
            }
            ProofRule::IntegerExactSubtractDefinitionBound {
                definition_axiom, ..
            } => {
                bit_writer.write_choice(*definition_axiom, available_axioms)?;
                OracleRuleHeader::IntegerExactSubtractDefinitionBound {
                    definition_axiom: *definition_axiom,
                }
            }
            ProofRule::IntegerCastBound { witness, .. } => {
                write_compact_scalar_term(literal_writer, &witness.root)?;
                write_compact_scalar_term(literal_writer, &witness.target)?;
                write_usize(literal_writer, witness.definition_axioms.len())?;
                for &axiom_index in &witness.definition_axioms {
                    write_usize(literal_writer, axiom_index)?;
                }
                OracleRuleHeader::IntegerCastBound {
                    witness: Arc::clone(witness),
                }
            }
            ProofRule::IntegerCorrelatedForbiddenRoots { witness } => {
                write_correlated_branch(literal_writer, &witness.dividend)?;
                write_correlated_branch(literal_writer, &witness.divisor)?;
                write_usize(literal_writer, witness.definition_axiom_count)?;
                write_usize(literal_writer, witness.lower_bound_axiom)?;
                write_usize(literal_writer, witness.upper_bound_axiom)?;
                write_compact_proposition(literal_writer, &witness.conclusion)?;
                OracleRuleHeader::IntegerCorrelatedForbiddenRoots {
                    witness: Arc::clone(witness),
                }
            }
            ProofRule::IntegerPowerOfTwoOrder { .. } => OracleRuleHeader::IntegerPowerOfTwoOrder,
            ProofRule::IeeeFloatOrderChain(children) => {
                write_usize(literal_writer, children.len())?;
                OracleRuleHeader::IeeeFloatOrderChain {
                    count: children.len(),
                }
            }
            ProofRule::FloatMeaningNormalization(children) => {
                write_usize(literal_writer, children.len())?;
                OracleRuleHeader::FloatMeaningNormalization {
                    count: children.len(),
                }
            }
            ProofRule::FloatIntegerConversion { computed, .. } => {
                let has_computed = computed.is_some();
                bit_writer.write_choice(usize::from(has_computed), 2)?;
                OracleRuleHeader::FloatIntegerConversion { has_computed }
            }
            ProofRule::IntegerFloatExact => OracleRuleHeader::IntegerFloatExact,
            ProofRule::StructuralCaseExhaustion => OracleRuleHeader::StructuralCaseExhaustion,
            ProofRule::IntegerMultiplyOrder { .. } => OracleRuleHeader::IntegerMultiplyOrder,
            ProofRule::IntegerMathRemainderZero(children) => {
                write_usize(literal_writer, children.len())?;
                OracleRuleHeader::IntegerMathRemainderZero {
                    count: children.len(),
                }
            }
        };

        let mut conclusion_known_for_children = true;
        if !uses_synthesized {
            let cited = cited_index_opt.and_then(|index| premises.get_cited(rule_tag, index));
            let child_count = header.child_count()?;
            let (offered_modes, mode_count) =
                non_synthesized_conclusion_modes(rule_tag, primitive_tag_opt, cited, child_count);
            let mut bottom_up_matches = false;
            if offered_modes[..mode_count].contains(&NonSynthesizedConclusionMode::BottomUp) {
                let mut child_nodes = Vec::with_capacity(child_count);
                collect_children_decode_order(&node.rule, &header, &mut child_nodes);
                let child_conclusions: Vec<&Proposition> = child_nodes
                    .iter()
                    .map(|child_node| &child_node.conclusion)
                    .collect();
                bottom_up_matches = synthesize_bottom_up_conclusion(&header, &child_conclusions)
                    .as_ref()
                    == Some(&node.conclusion);
            }
            let chosen_index = offered_modes[..mode_count]
                .iter()
                .position(|mode| match mode {
                    NonSynthesizedConclusionMode::ForcedTruth => {
                        node.conclusion == Proposition::Truth
                    }
                    NonSynthesizedConclusionMode::Premise => cited == Some(&node.conclusion),
                    NonSynthesizedConclusionMode::LiftedPremise => {
                        cited.and_then(lift_fixed_integer_relation_local).as_ref()
                            == Some(&node.conclusion)
                    }
                    NonSynthesizedConclusionMode::LoweredPremise => {
                        cited.and_then(lower_integer_math_relation_local).as_ref()
                            == Some(&node.conclusion)
                    }
                    NonSynthesizedConclusionMode::BottomUp => bottom_up_matches,
                    NonSynthesizedConclusionMode::Explicit => true,
                })
                .unwrap_or(mode_count - 1);
            bit_writer.write_choice(chosen_index, mode_count)?;
            match offered_modes[chosen_index] {
                NonSynthesizedConclusionMode::BottomUp => {
                    conclusion_known_for_children = false;
                }
                NonSynthesizedConclusionMode::Explicit => {
                    write_compact_proposition(literal_writer, &node.conclusion)?;
                }
                NonSynthesizedConclusionMode::ForcedTruth
                | NonSynthesizedConclusionMode::Premise
                | NonSynthesizedConclusionMode::LiftedPremise
                | NonSynthesizedConclusionMode::LoweredPremise => {}
            }
        }
        Ok((header, conclusion_known_for_children))
    };

    struct EncodeFrame<'proof> {
        node: &'proof ProofNode,
        header: OracleRuleHeader,
        conclusion_known: bool,
        endpoint_hint: Option<KnownOrderEndpoint>,
        children: Vec<&'proof ProofNode>,
        next_child: usize,
        pushed_scope: bool,
    }

    let (root_header, root_known) = emit_node(
        proof,
        ChildSlot::Synthesized,
        Some(goal),
        None,
        &premises,
        bit_writer,
        literal_writer,
    )?;
    let mut root_children = Vec::new();
    collect_children_decode_order(&proof.rule, &root_header, &mut root_children);
    let mut stack = Vec::new();
    if !root_children.is_empty() {
        stack.push(EncodeFrame {
            node: proof,
            header: root_header,
            conclusion_known: root_known,
            endpoint_hint: None,
            children: root_children,
            next_child: 0,
            pushed_scope: false,
        });
    }
    while let Some(frame) = stack.last_mut() {
        if frame.pushed_scope {
            premises.locals.pop();
            frame.pushed_scope = false;
        }
        if frame.next_child == frame.children.len() {
            stack.pop();
            continue;
        }
        let position = frame.next_child;
        frame.next_child += 1;
        let child = frame.children[position];
        let parent_tag = frame.header.tag();
        let prior_conclusions: Vec<&Proposition> = frame.children[..position]
            .iter()
            .map(|prior_child| &prior_child.conclusion)
            .collect();
        let parent_conclusion = if frame.conclusion_known {
            Some(&frame.node.conclusion)
        } else {
            None
        };
        let (slot, synthesized, child_hint) = child_decode_context(
            &frame.header,
            parent_conclusion,
            frame.endpoint_hint.as_ref(),
            &prior_conclusions,
            position,
        );
        if child_opens_scope(parent_tag, position) {
            let first_child = frame.children.first().map(|first| &first.conclusion);
            premises.locals.push(scope_assumption_for_child(
                parent_tag,
                &frame.node.conclusion,
                first_child,
                position,
            ));
            frame.pushed_scope = true;
        }
        let (child_header, child_known) = emit_node(
            child,
            slot,
            synthesized.as_ref(),
            child_hint.as_ref(),
            &premises,
            bit_writer,
            literal_writer,
        )?;
        let mut grand_children = Vec::new();
        collect_children_decode_order(&child.rule, &child_header, &mut grand_children);
        if !grand_children.is_empty() {
            stack.push(EncodeFrame {
                node: child,
                header: child_header,
                conclusion_known: child_known,
                endpoint_hint: child_hint,
                children: grand_children,
                next_child: 0,
                pushed_scope: false,
            });
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Unified Online Oracle Stream Decoder (constant RAM per node!)
// ---------------------------------------------------------------------------

/// Decoded header of an oracle proof envelope (`identity`, `proof_system_marker`,
/// and exact byte slices for `bit_bytes` and `literal_bytes`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OracleEnvelopeSlices<'wire> {
    pub identity: EvidenceIdentity,
    pub proof_system_marker: ProofSystemMarker,
    pub bit_bytes: &'wire [u8],
    pub literal_bytes: &'wire [u8],
}

/// Parses the framing header of an oracle proof envelope from `reader`.
pub fn parse_oracle_envelope_slices<'wire>(
    reader: &mut Reader<'wire>,
) -> Result<OracleEnvelopeSlices<'wire>, CodecError> {
    let identity = EvidenceIdentity::new(read_uleb128(reader)?)
        .ok_or(CodecError::ZeroIdentity("proof evidence identity"))?;
    let raw_marker = reader.u16()?;
    let proof_system_marker = ProofSystemMarker::new(raw_marker).ok_or(
        CodecError::MalformedStructuralFoundation("unsupported proof-system marker"),
    )?;
    let bit_bytes_len = read_bounded_count(reader, 1)?;
    let bit_bytes = reader.take(bit_bytes_len)?;
    let literal_bytes_len = read_bounded_count(reader, 1)?;
    let literal_bytes = reader.take(literal_bytes_len)?;
    Ok(OracleEnvelopeSlices {
        identity,
        proof_system_marker,
        bit_bytes,
        literal_bytes,
    })
}

enum NodeFinishCheck {
    None,
    /// `Explicit` was selected on a rule supporting `BottomUp`; verify on finish
    /// that `BottomUp` would not have synthesized the same conclusion.
    RejectCanonicalBottomUp,
    /// `BottomUp` was selected; synthesize conclusion from children and verify
    /// against `rejected_synthesized` (if a `Synthesized` slot rejected `uses_synthesized`).
    FinishBottomUp {
        rejected_synthesized: Option<Proposition>,
        endpoint_hint: Option<KnownOrderEndpoint>,
    },
}

/// Online pre-order oracle decoder shared by constant-RAM wire validation,
/// constant-RAM online proof-kernel verification, and on-demand `ProofNode`
/// reconstruction.
pub struct OracleStreamDecoder<'wire, 'premises> {
    bit_reader: OracleBitReader<'wire>,
    literal_reader: Reader<'wire>,
    premises: PremiseView<'premises>,
    available_axioms: usize,
    extra_axioms: usize,
    max_cited_axiom: Option<usize>,
    node_count: usize,
    finish_checks: Vec<NodeFinishCheck>,
}

impl<'wire, 'premises> OracleStreamDecoder<'wire, 'premises> {
    pub fn new(
        assumptions: &'premises [Proposition],
        axioms: &'premises [Proposition],
        bit_bytes: &'wire [u8],
        literal_bytes: &'wire [u8],
    ) -> Result<Self, CodecError> {
        let mut bit_reader = OracleBitReader::new(bit_bytes)?;
        let mut literal_reader = Reader::new_untracked(literal_bytes);
        let has_extra_axioms = bit_reader.read_choice(2)? == 1;
        let extra_axioms = if has_extra_axioms {
            let count = read_usize(&mut literal_reader)?
                .checked_add(1)
                .ok_or(CodecError::NonCanonicalEncoding)?;
            if count > MAX_ORACLE_PROOF_NODES {
                return Err(CodecError::CollectionTooLong("oracle extra axioms"));
            }
            count
        } else {
            0
        };
        let available_axioms = axioms
            .len()
            .checked_add(extra_axioms)
            .ok_or(CodecError::NonCanonicalEncoding)?;
        Ok(Self {
            bit_reader,
            literal_reader,
            premises: PremiseView {
                assumptions,
                axioms,
                locals: Vec::new(),
            },
            available_axioms,
            extra_axioms,
            max_cited_axiom: None,
            node_count: 0,
            finish_checks: Vec::new(),
        })
    }

    #[inline]
    pub fn node_count(&self) -> usize {
        self.node_count
    }

    #[inline]
    pub fn push_local_scope(&mut self, assumption: Option<Proposition>) {
        self.premises.locals.push(assumption);
    }

    #[inline]
    pub fn pop_local_scope(&mut self) {
        self.premises.locals.pop();
    }

    /// Returns the unchanged-endpoint hint carried by the currently open
    /// bottom-up parent frame (if any).
    #[inline]
    pub fn current_parent_endpoint_hint(&self) -> Option<&KnownOrderEndpoint> {
        match self.finish_checks.last() {
            Some(NodeFinishCheck::FinishBottomUp { endpoint_hint, .. }) => endpoint_hint.as_ref(),
            _ => None,
        }
    }

    /// Reads the next node `(Option<Proposition>, OracleRuleHeader)` online from
    /// the oracle bitstream and literal stream, enforcing `MAX_ORACLE_PROOF_NODES`.
    /// Returns `None` for the conclusion iff `NonSynthesizedConclusionMode::BottomUp`
    /// was selected; the caller must call [`Self::finish_regular_node`] once all
    /// children of any unscoped non-leaf node (`child_count > 0`, `tag != 8 && tag != 9`)
    /// have completed.
    pub fn next_node(
        &mut self,
        slot: ChildSlot,
        synthesized: Option<Proposition>,
        endpoint_hint: Option<KnownOrderEndpoint>,
        prop_scratch: &mut TermTableScratch<Proposition>,
        scalar_scratch: &mut TermTableScratch<ScalarTerm>,
        integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
    ) -> Result<(Option<Proposition>, OracleRuleHeader), CodecError> {
        self.node_count += 1;
        if self.node_count > MAX_ORACLE_PROOF_NODES {
            return Err(CodecError::CollectionTooLong("oracle proof nodes"));
        }
        let uses_synthesized = if slot == ChildSlot::Synthesized && synthesized.is_some() {
            self.bit_reader.read_choice(2)? == 1
        } else {
            false
        };
        let known_conclusion = if uses_synthesized {
            synthesized.as_ref()
        } else {
            None
        };
        let available_assumptions = self.premises.assumption_count();
        let available_axioms = self.available_axioms;
        let (rule_menu, rule_menu_len) =
            applicable_rules(known_conclusion, available_assumptions, available_axioms);
        let rule_choice = self.bit_reader.read_choice(rule_menu_len)?;
        let rule_tag = rule_menu[rule_choice];

        let mut primitive_tag_opt = None;
        let mut cited_index_opt = None;

        let header = match rule_tag {
            0 => OracleRuleHeader::ValueEqualityTransport {
                equality_count: read_usize(&mut self.literal_reader)?,
            },
            1 => OracleRuleHeader::PredicateDenotation,
            2 => {
                let judgments = applicable_primitive_judgments(known_conclusion);
                let judgment_choice = self.bit_reader.read_choice(judgments.len())?;
                let judgment_tag = judgments[judgment_choice];
                primitive_tag_opt = Some(judgment_tag);
                OracleRuleHeader::Primitive(primitive_judgment_from_tag(judgment_tag)?)
            }
            3 => {
                let index = self.bit_reader.read_choice(available_axioms)?;
                self.record_cited_axiom(index);
                cited_index_opt = Some(index);
                OracleRuleHeader::SemanticAxiom { index }
            }
            4 => {
                let index = self.bit_reader.read_choice(available_assumptions)?;
                cited_index_opt = Some(index);
                OracleRuleHeader::Assumption { index }
            }
            5 => OracleRuleHeader::ConjunctionIntroduction {
                count: read_usize(&mut self.literal_reader)?,
            },
            6 => OracleRuleHeader::ConjunctionElimination {
                conjunct: read_usize(&mut self.literal_reader)?,
            },
            7 => OracleRuleHeader::DisjunctionIntroduction {
                index: read_usize(&mut self.literal_reader)?,
            },
            8 => OracleRuleHeader::DisjunctionElimination {
                branch_count: read_usize(&mut self.literal_reader)?,
            },
            9 => OracleRuleHeader::ImplicationIntroduction,
            10 => OracleRuleHeader::ImplicationElimination,
            11 => OracleRuleHeader::EqualityTransitivity {
                right_first: if known_conclusion.is_some() {
                    self.bit_reader.read_choice(2)? == 1
                } else {
                    false
                },
            },
            12 => OracleRuleHeader::EqualitySymmetry,
            13 => OracleRuleHeader::IntegerOrderWeakening,
            14 => OracleRuleHeader::IntegerOrderDiscreteness,
            15 => {
                let inferred = known_conclusion.and_then(infer_translation_addend);
                let addend = match inferred {
                    Some(inferred_addend) => {
                        if self.bit_reader.read_choice(2)? == 1 {
                            Arc::new(inferred_addend.clone())
                        } else {
                            let literal_addend = read_compact_integer_math_term(
                                &mut self.literal_reader,
                                integer_scratch,
                                scalar_scratch,
                            )?;
                            if literal_addend == *inferred_addend {
                                return Err(CodecError::NonCanonicalEncoding);
                            }
                            Arc::new(literal_addend)
                        }
                    }
                    None => Arc::new(read_compact_integer_math_term(
                        &mut self.literal_reader,
                        integer_scratch,
                        scalar_scratch,
                    )?),
                };
                OracleRuleHeader::IntegerMathOrderTranslation { addend }
            }
            16 => OracleRuleHeader::IntegerOrderAntisymmetry,
            17 => OracleRuleHeader::IntegerSubtractOrder,
            18 => OracleRuleHeader::IntegerAddOrder,
            19 => OracleRuleHeader::IntegerSubtractAntitone,
            20 => OracleRuleHeader::IntegerLessOrEqualTransitivity {
                right_first: if known_conclusion.is_some() {
                    self.bit_reader.read_choice(2)? == 1
                } else {
                    false
                },
            },
            21 => OracleRuleHeader::IntegerStrictOrderTransitivity {
                right_first: if known_conclusion.is_some() {
                    self.bit_reader.read_choice(2)? == 1
                } else {
                    false
                },
            },
            22 => {
                let endpoint = self.bit_reader.read_choice(2)?;
                let has_subst_target = known_conclusion.is_some()
                    || endpoint_hint
                        .as_ref()
                        .is_some_and(|hint| hint.endpoint() == endpoint);
                let order_mode = if has_subst_target {
                    SubstitutionOrderMode::from_choice(self.bit_reader.read_choice(3)?)?
                } else {
                    SubstitutionOrderMode::EqualityFirst
                };
                OracleRuleHeader::IntegerOrderSubstitution {
                    endpoint,
                    order_mode,
                }
            }
            23 => {
                let root = read_compact_scalar_term(&mut self.literal_reader, scalar_scratch)?;
                let target = read_compact_scalar_term(&mut self.literal_reader, scalar_scratch)?;
                let definition_count = read_bounded_count(&mut self.literal_reader, 1)?;
                let mut definition_axioms = Vec::with_capacity(definition_count);
                for _ in 0..definition_count {
                    definition_axioms.push(read_usize(&mut self.literal_reader)?);
                }
                let literal_count = read_bounded_count(&mut self.literal_reader, 1)?;
                let mut literal_axioms = Vec::with_capacity(literal_count);
                for _ in 0..literal_count {
                    literal_axioms.push(read_optional_usize(&mut self.literal_reader)?);
                }
                OracleRuleHeader::IntegerAffineBound {
                    witness: Arc::new(IntegerAffineWitness {
                        root,
                        target,
                        definition_axioms,
                        literal_axioms,
                    }),
                }
            }
            24 => {
                let definition_axiom = self.bit_reader.read_choice(available_axioms)?;
                self.record_cited_axiom(definition_axiom);
                OracleRuleHeader::IntegerExactAddDefinitionBound { definition_axiom }
            }
            25 => {
                let definition_axiom = self.bit_reader.read_choice(available_axioms)?;
                self.record_cited_axiom(definition_axiom);
                OracleRuleHeader::IntegerExactSubtractDefinitionBound { definition_axiom }
            }
            26 => {
                let root = read_compact_scalar_term(&mut self.literal_reader, scalar_scratch)?;
                let target = read_compact_scalar_term(&mut self.literal_reader, scalar_scratch)?;
                let definition_count = read_bounded_count(&mut self.literal_reader, 1)?;
                let mut definition_axioms = Vec::with_capacity(definition_count);
                for _ in 0..definition_count {
                    definition_axioms.push(read_usize(&mut self.literal_reader)?);
                }
                OracleRuleHeader::IntegerCastBound {
                    witness: Arc::new(IntegerCastChainWitness {
                        root,
                        target,
                        definition_axioms,
                    }),
                }
            }
            27 => {
                let dividend = read_correlated_branch(&mut self.literal_reader, scalar_scratch)?;
                let divisor = read_correlated_branch(&mut self.literal_reader, scalar_scratch)?;
                let definition_axiom_count = read_usize(&mut self.literal_reader)?;
                let lower_bound_axiom = read_usize(&mut self.literal_reader)?;
                let upper_bound_axiom = read_usize(&mut self.literal_reader)?;
                let conclusion = read_compact_proposition(
                    &mut self.literal_reader,
                    prop_scratch,
                    scalar_scratch,
                    integer_scratch,
                )?;
                OracleRuleHeader::IntegerCorrelatedForbiddenRoots {
                    witness: Arc::new(IntegerCorrelatedForbiddenRootWitness {
                        dividend,
                        divisor,
                        definition_axiom_count,
                        lower_bound_axiom,
                        upper_bound_axiom,
                        conclusion,
                    }),
                }
            }
            28 => OracleRuleHeader::IntegerPowerOfTwoOrder,
            29 => OracleRuleHeader::IeeeFloatOrderChain {
                count: read_usize(&mut self.literal_reader)?,
            },
            30 => OracleRuleHeader::FloatMeaningNormalization {
                count: read_usize(&mut self.literal_reader)?,
            },
            31 => OracleRuleHeader::FloatIntegerConversion {
                has_computed: self.bit_reader.read_choice(2)? == 1,
            },
            32 => OracleRuleHeader::IntegerFloatExact,
            33 => OracleRuleHeader::StructuralCaseExhaustion,
            34 => OracleRuleHeader::IntegerMultiplyOrder,
            35 => OracleRuleHeader::IntegerMathRemainderZero {
                count: read_usize(&mut self.literal_reader)?,
            },
            _ => return Err(CodecError::NonCanonicalEncoding),
        };

        let child_count = header.child_count()?;
        if child_count > MAX_ORACLE_PROOF_NODES - self.node_count {
            return Err(CodecError::CollectionTooLong("oracle proof nodes"));
        }
        let is_regular_non_leaf = child_count > 0 && rule_tag != 8 && rule_tag != 9;

        let (conclusion, finish_check) = if uses_synthesized {
            (
                Some(synthesized.ok_or(ORACLE_MALFORMED)?),
                NodeFinishCheck::None,
            )
        } else {
            let cited = cited_index_opt.and_then(|index| self.premises.get_cited(rule_tag, index));
            let (offered_modes, mode_count) =
                non_synthesized_conclusion_modes(rule_tag, primitive_tag_opt, cited, child_count);
            let chosen_index = self.bit_reader.read_choice(mode_count)?;
            match offered_modes[chosen_index] {
                NonSynthesizedConclusionMode::BottomUp => {
                    if !is_regular_non_leaf {
                        return Err(ORACLE_MALFORMED);
                    }
                    let rejected_synthesized = if slot == ChildSlot::Synthesized {
                        synthesized
                    } else {
                        None
                    };
                    let retained_hint = if let OracleRuleHeader::IntegerOrderSubstitution {
                        endpoint,
                        order_mode,
                    } = &header
                        && order_mode.is_relation_first()
                    {
                        endpoint_hint.filter(|hint| hint.endpoint() == *endpoint)
                    } else {
                        None
                    };
                    (
                        None,
                        NodeFinishCheck::FinishBottomUp {
                            rejected_synthesized,
                            endpoint_hint: retained_hint,
                        },
                    )
                }
                chosen_mode @ (NonSynthesizedConclusionMode::ForcedTruth
                | NonSynthesizedConclusionMode::Premise
                | NonSynthesizedConclusionMode::LiftedPremise
                | NonSynthesizedConclusionMode::LoweredPremise
                | NonSynthesizedConclusionMode::Explicit) => {
                    let decoded_conclusion = match chosen_mode {
                        NonSynthesizedConclusionMode::ForcedTruth => Proposition::Truth,
                        NonSynthesizedConclusionMode::Premise => {
                            cited.ok_or(ORACLE_MALFORMED)?.clone()
                        }
                        NonSynthesizedConclusionMode::LiftedPremise => cited
                            .and_then(lift_fixed_integer_relation_local)
                            .ok_or(ORACLE_MALFORMED)?,
                        NonSynthesizedConclusionMode::LoweredPremise => cited
                            .and_then(lower_integer_math_relation_local)
                            .ok_or(ORACLE_MALFORMED)?,
                        NonSynthesizedConclusionMode::Explicit => read_compact_proposition(
                            &mut self.literal_reader,
                            prop_scratch,
                            scalar_scratch,
                            integer_scratch,
                        )?,
                        NonSynthesizedConclusionMode::BottomUp => unreachable!(),
                    };
                    // Reject non-canonical conclusion mode selection among immediate modes.
                    let canonical_mode_index = offered_modes[..mode_count]
                        .iter()
                        .position(|mode| match mode {
                            NonSynthesizedConclusionMode::ForcedTruth => {
                                decoded_conclusion == Proposition::Truth
                            }
                            NonSynthesizedConclusionMode::Premise => {
                                cited == Some(&decoded_conclusion)
                            }
                            NonSynthesizedConclusionMode::LiftedPremise => {
                                cited.and_then(lift_fixed_integer_relation_local).as_ref()
                                    == Some(&decoded_conclusion)
                            }
                            NonSynthesizedConclusionMode::LoweredPremise => {
                                cited.and_then(lower_integer_math_relation_local).as_ref()
                                    == Some(&decoded_conclusion)
                            }
                            NonSynthesizedConclusionMode::BottomUp => false,
                            NonSynthesizedConclusionMode::Explicit => true,
                        })
                        .unwrap_or(mode_count - 1);
                    if chosen_index != canonical_mode_index {
                        return Err(CodecError::NonCanonicalEncoding);
                    }
                    // Reject non-canonical `!uses_synthesized` when `uses_synthesized` was applicable.
                    if slot == ChildSlot::Synthesized
                        && let Some(expected) = synthesized.as_ref()
                        && expected == &decoded_conclusion
                    {
                        let (narrowed_menu, narrowed_len) = applicable_rules(
                            Some(expected),
                            available_assumptions,
                            available_axioms,
                        );
                        let rule_in_menu = narrowed_menu[..narrowed_len].contains(&rule_tag);
                        let should_reject = match primitive_tag_opt {
                            Some(judgment_tag) => {
                                rule_in_menu
                                    && applicable_primitive_judgments(Some(expected))
                                        .contains(&judgment_tag)
                            }
                            None => rule_in_menu,
                        };
                        if should_reject {
                            return Err(CodecError::NonCanonicalEncoding);
                        }
                    }
                    let check = if chosen_mode == NonSynthesizedConclusionMode::Explicit
                        && offered_modes[..mode_count]
                            .contains(&NonSynthesizedConclusionMode::BottomUp)
                    {
                        NodeFinishCheck::RejectCanonicalBottomUp
                    } else {
                        NodeFinishCheck::None
                    };
                    (Some(decoded_conclusion), check)
                }
            }
        };

        if is_regular_non_leaf {
            self.finish_checks.push(finish_check);
        }

        Ok((conclusion, header))
    }

    /// Finalizes an unscoped non-leaf node (`child_count > 0 && tag != 8 && tag != 9`)
    /// after all of its children have been decoded, synthesizing `BottomUp`
    /// conclusions and enforcing strict non-alias canonicality.
    pub fn finish_regular_node(
        &mut self,
        header: &OracleRuleHeader,
        conclusion: Option<Proposition>,
        child_conclusions: &[&Proposition],
    ) -> Result<Proposition, CodecError> {
        let check = self.finish_checks.pop().ok_or(ORACLE_MALFORMED)?;
        match (conclusion, check) {
            (
                None,
                NodeFinishCheck::FinishBottomUp {
                    rejected_synthesized,
                    ..
                },
            ) => {
                let synthesized = synthesize_bottom_up_conclusion(header, child_conclusions)
                    .ok_or(ORACLE_MALFORMED)?;
                if let Some(expected) = rejected_synthesized
                    && expected == synthesized
                {
                    let (narrowed_menu, narrowed_len) = applicable_rules(
                        Some(&expected),
                        self.premises.assumption_count(),
                        self.available_axioms,
                    );
                    if narrowed_menu[..narrowed_len].contains(&header.tag()) {
                        return Err(CodecError::NonCanonicalEncoding);
                    }
                }
                Ok(synthesized)
            }
            (Some(known), NodeFinishCheck::RejectCanonicalBottomUp) => {
                if synthesize_bottom_up_conclusion(header, child_conclusions).as_ref()
                    == Some(&known)
                {
                    return Err(CodecError::NonCanonicalEncoding);
                }
                Ok(known)
            }
            (Some(known), NodeFinishCheck::None) => Ok(known),
            _ => Err(ORACLE_MALFORMED),
        }
    }

    #[inline]
    fn record_cited_axiom(&mut self, index: usize) {
        self.max_cited_axiom = Some(match self.max_cited_axiom {
            Some(previous) => previous.max(index),
            None => index,
        });
    }

    /// Fails closed if any trailing bit is non-zero, any trailing byte remains
    /// in either the oracle bitstream or the literal stream, any deferred check
    /// remains unclosed, or declared `extra_axioms` was not tightly used.
    pub fn finish_exact(&mut self) -> Result<(), CodecError> {
        if !self.finish_checks.is_empty() {
            return Err(ORACLE_MALFORMED);
        }
        if self.extra_axioms > 0 {
            let required = self
                .max_cited_axiom
                .and_then(|highest| highest.checked_add(1))
                .and_then(|needed| needed.checked_sub(self.premises.axioms.len()))
                .unwrap_or(0);
            if required != self.extra_axioms {
                return Err(CodecError::NonCanonicalEncoding);
            }
        }
        self.bit_reader.finish_exact()?;
        if self.literal_reader.remaining() != 0 {
            return Err(CodecError::TrailingBytes(self.literal_reader.remaining()));
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Constant-RAM Online Validator & Iterative ProofNode Reconstructor
// ---------------------------------------------------------------------------

/// Summary counts returned by `validate_oracle_proof_evidence`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OracleProofSummary {
    pub identity: EvidenceIdentity,
    pub proof_system_marker: ProofSystemMarker,
    pub node_count: usize,
    pub bit_bytes: usize,
    pub literal_bytes: usize,
}

/// Validates an oracle-coded proof directly from `(bit_bytes, literal_bytes)`
/// in **O(nodes) time and O(depth) stack RAM** with **zero `ProofNode` AST
/// allocation**. Fails closed on any out-of-range choice, invalid tag,
/// non-canonical encoding, truncated stream, non-zero tail pad bit, trailing
/// byte, or step-budget exhaustion.
#[allow(clippy::too_many_arguments)]
pub fn validate_oracle_proof_streams(
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    bit_bytes: &[u8],
    literal_bytes: &[u8],
    prop_scratch: &mut TermTableScratch<Proposition>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
    integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
) -> Result<usize, CodecError> {
    let mut decoder = OracleStreamDecoder::new(assumptions, axioms, bit_bytes, literal_bytes)?;

    struct ValidateFrame {
        header: OracleRuleHeader,
        conclusion: Option<Proposition>,
        total_children: usize,
        child_conclusions: Vec<Proposition>,
        pushed_scope: bool,
    }

    let (root_conclusion, root_header) = decoder.next_node(
        ChildSlot::Synthesized,
        Some(goal.clone()),
        None,
        prop_scratch,
        scalar_scratch,
        integer_scratch,
    )?;
    let root_children = root_header.child_count()?;
    let mut stack = Vec::new();
    if root_children > 0 {
        stack.push(ValidateFrame {
            header: root_header,
            conclusion: root_conclusion,
            total_children: root_children,
            child_conclusions: Vec::with_capacity(root_children),
            pushed_scope: false,
        });
    } else if root_conclusion.is_none() {
        return Err(ORACLE_MALFORMED);
    }
    while !stack.is_empty() {
        let should_pop = {
            let frame = stack.last_mut().expect("frame stack non-empty");
            if frame.pushed_scope {
                decoder.pop_local_scope();
                frame.pushed_scope = false;
            }
            frame.child_conclusions.len() == frame.total_children
        };
        if should_pop {
            let finished = stack.pop().expect("frame stack non-empty");
            let tag = finished.header.tag();
            let final_conclusion = if tag == 8 || tag == 9 {
                finished.conclusion.ok_or(ORACLE_MALFORMED)?
            } else {
                let child_refs: Vec<&Proposition> = finished.child_conclusions.iter().collect();
                decoder.finish_regular_node(&finished.header, finished.conclusion, &child_refs)?
            };
            if let Some(parent) = stack.last_mut() {
                parent.child_conclusions.push(final_conclusion);
            }
            continue;
        }
        let (slot, synthesized, child_hint) = {
            let frame = stack.last_mut().expect("frame stack non-empty");
            let position = frame.child_conclusions.len();
            let parent_tag = frame.header.tag();
            let prior_refs: Vec<&Proposition> = frame.child_conclusions.iter().collect();
            let (slot, synthesized, child_hint) = child_decode_context(
                &frame.header,
                frame.conclusion.as_ref(),
                decoder.current_parent_endpoint_hint(),
                &prior_refs,
                position,
            );
            if child_opens_scope(parent_tag, position) {
                let parent_conclusion = frame.conclusion.as_ref().ok_or(ORACLE_MALFORMED)?;
                let first_child = frame.child_conclusions.first();
                decoder.push_local_scope(scope_assumption_for_child(
                    parent_tag,
                    parent_conclusion,
                    first_child,
                    position,
                ));
                frame.pushed_scope = true;
            }
            (slot, synthesized, child_hint)
        };
        let (child_conclusion, child_header) = decoder.next_node(
            slot,
            synthesized,
            child_hint,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
        )?;
        let child_total = child_header.child_count()?;
        if child_total == 0 {
            let leaf_conclusion = child_conclusion.ok_or(ORACLE_MALFORMED)?;
            stack
                .last_mut()
                .expect("frame stack non-empty")
                .child_conclusions
                .push(leaf_conclusion);
        } else {
            stack.push(ValidateFrame {
                header: child_header,
                conclusion: child_conclusion,
                total_children: child_total,
                child_conclusions: Vec::with_capacity(child_total),
                pushed_scope: false,
            });
        }
    }
    decoder.finish_exact()?;
    Ok(decoder.node_count())
}

/// Validates an oracle-coded `ProofEvidenceEnvelope` directly from `reader`
/// without allocating a `ProofNode` AST.
#[allow(clippy::too_many_arguments)]
pub fn validate_oracle_proof_evidence(
    reader: &mut Reader<'_>,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    prop_scratch: &mut TermTableScratch<Proposition>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
    integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
) -> Result<OracleProofSummary, CodecError> {
    let slices = parse_oracle_envelope_slices(reader)?;
    let node_count = validate_oracle_proof_streams(
        goal,
        assumptions,
        axioms,
        slices.bit_bytes,
        slices.literal_bytes,
        prop_scratch,
        scalar_scratch,
        integer_scratch,
    )?;
    Ok(OracleProofSummary {
        identity: slices.identity,
        proof_system_marker: slices.proof_system_marker,
        node_count,
        bit_bytes: slices.bit_bytes.len(),
        literal_bytes: slices.literal_bytes.len(),
    })
}

/// Decodes an oracle-coded `ProofEvidenceEnvelope` from `reader`, reconstructing
/// `ProofNode` iteratively with zero host recursion.
#[allow(clippy::too_many_arguments)]
pub fn read_oracle_proof_evidence(
    reader: &mut Reader<'_>,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    prop_scratch: &mut TermTableScratch<Proposition>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
    integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
) -> Result<ProofEvidenceEnvelope, CodecError> {
    let slices = parse_oracle_envelope_slices(reader)?;
    let proof = decode_oracle_proof_streams(
        goal,
        assumptions,
        axioms,
        slices.bit_bytes,
        slices.literal_bytes,
        prop_scratch,
        scalar_scratch,
        integer_scratch,
    )?;
    Ok(ProofEvidenceEnvelope {
        identity: slices.identity,
        proof_system_marker: slices.proof_system_marker,
        proof,
    })
}

/// Iteratively reconstructs a `ProofNode` from `(goal, assumptions, axioms, bit_bytes, literal_bytes)`.
#[allow(clippy::too_many_arguments)]
pub fn decode_oracle_proof_streams(
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    bit_bytes: &[u8],
    literal_bytes: &[u8],
    prop_scratch: &mut TermTableScratch<Proposition>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
    integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
) -> Result<ProofNode, CodecError> {
    let mut decoder = OracleStreamDecoder::new(assumptions, axioms, bit_bytes, literal_bytes)?;

    struct DecodeFrame {
        header: OracleRuleHeader,
        conclusion: Option<Proposition>,
        total_children: usize,
        children: Vec<Arc<ProofNode>>,
        pushed_scope: bool,
    }

    let (root_conclusion, root_header) = decoder.next_node(
        ChildSlot::Synthesized,
        Some(goal.clone()),
        None,
        prop_scratch,
        scalar_scratch,
        integer_scratch,
    )?;
    let root_total = root_header.child_count()?;
    let mut stack = vec![DecodeFrame {
        header: root_header,
        conclusion: root_conclusion,
        total_children: root_total,
        children: Vec::with_capacity(root_total),
        pushed_scope: false,
    }];
    let root_node = loop {
        let should_pop = {
            let frame = stack.last_mut().expect("decode stack non-empty");
            if frame.pushed_scope {
                decoder.pop_local_scope();
                frame.pushed_scope = false;
            }
            frame.children.len() == frame.total_children
        };
        if should_pop {
            let finished = stack.pop().expect("decode stack non-empty");
            let tag = finished.header.tag();
            let final_conclusion = if finished.total_children == 0 || tag == 8 || tag == 9 {
                finished.conclusion.ok_or(ORACLE_MALFORMED)?
            } else {
                let child_refs: Vec<&Proposition> = finished
                    .children
                    .iter()
                    .map(|child_node| &child_node.conclusion)
                    .collect();
                decoder.finish_regular_node(&finished.header, finished.conclusion, &child_refs)?
            };
            let rule = finished.header.into_proof_rule(finished.children)?;
            let node = ProofNode {
                conclusion: final_conclusion,
                rule,
            };
            match stack.last_mut() {
                None => break node,
                Some(parent) => parent.children.push(Arc::new(node)),
            }
            continue;
        }
        let (slot, synthesized, child_hint) = {
            let frame = stack.last_mut().expect("decode stack non-empty");
            let position = frame.children.len();
            let parent_tag = frame.header.tag();
            let prior_refs: Vec<&Proposition> = frame
                .children
                .iter()
                .map(|prior| &prior.conclusion)
                .collect();
            let (slot, synthesized, child_hint) = child_decode_context(
                &frame.header,
                frame.conclusion.as_ref(),
                decoder.current_parent_endpoint_hint(),
                &prior_refs,
                position,
            );
            if child_opens_scope(parent_tag, position) {
                let parent_conclusion = frame.conclusion.as_ref().ok_or(ORACLE_MALFORMED)?;
                let first_child = frame.children.first().map(|first| &first.conclusion);
                decoder.push_local_scope(scope_assumption_for_child(
                    parent_tag,
                    parent_conclusion,
                    first_child,
                    position,
                ));
                frame.pushed_scope = true;
            }
            (slot, synthesized, child_hint)
        };
        let (child_conclusion, child_header) = decoder.next_node(
            slot,
            synthesized,
            child_hint,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
        )?;
        let child_total = child_header.child_count()?;
        stack.push(DecodeFrame {
            header: child_header,
            conclusion: child_conclusion,
            total_children: child_total,
            children: Vec::with_capacity(child_total),
            pushed_scope: false,
        });
    };

    decoder.finish_exact()?;
    Ok(root_node)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, ValueId};

    fn value_term(raw: u64) -> ScalarTerm {
        ScalarTerm::value(
            ValueId::new(raw).unwrap(),
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        )
    }

    fn int_literal(value: u64) -> ScalarTerm {
        ScalarTerm::integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            IntegerValue::Unsigned(u128::from(value)),
        )
        .unwrap()
    }

    #[test]
    fn choice_bit_width_emits_zero_bits_for_singleton_and_exact_ceil_log2() {
        assert_eq!(choice_bit_width(0), 0);
        assert_eq!(choice_bit_width(1), 0);
        assert_eq!(choice_bit_width(2), 1);
        assert_eq!(choice_bit_width(3), 2);
        assert_eq!(choice_bit_width(4), 2);
        assert_eq!(choice_bit_width(5), 3);
        assert_eq!(choice_bit_width(8), 3);
        assert_eq!(choice_bit_width(9), 4);
        assert_eq!(choice_bit_width(36), 6);

        let mut writer = OracleBitWriter::default();
        writer.write_choice(0, 1).unwrap();
        assert!(
            writer.as_bytes().is_empty(),
            "1-way choice must emit 0 bits"
        );
        assert!(writer.write_choice(1, 1).is_err());
        assert!(writer.write_choice(0, 0).is_err());
        assert!(writer.write_choice(3, 3).is_err());

        writer.write_choice(2, 3).unwrap();
        writer.write_choice(5, 6).unwrap();
        writer.write_choice(0, 1).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes.len(), 1);
        let mut reader = OracleBitReader::new(&bytes).unwrap();
        assert_eq!(reader.read_choice(1).unwrap(), 0);
        assert_eq!(reader.read_choice(3).unwrap(), 2);
        assert_eq!(reader.read_choice(6).unwrap(), 5);
        assert_eq!(reader.read_choice(1).unwrap(), 0);
        reader.finish_exact().unwrap();
    }

    #[test]
    fn oracle_bit_reader_fails_closed_on_oob_nonzero_pad_and_trailing_bytes() {
        let mut reader = OracleBitReader::new(&[0b0000_0011]).unwrap();
        assert!(reader.read_choice(3).is_err());

        let mut reader = OracleBitReader::new(&[0b1000_0001]).unwrap();
        assert_eq!(reader.read_choice(2).unwrap(), 1);
        assert!(reader.finish_exact().is_err());

        let mut reader = OracleBitReader::new(&[0b0000_0001, 0x00]).unwrap();
        assert_eq!(reader.read_choice(2).unwrap(), 1);
        assert!(reader.finish_exact().is_err());
    }

    #[test]
    fn bottom_up_and_reverse_substitution_emit_zero_literal_bytes() {
        let var_a = value_term(1);
        let var_b = value_term(2);
        let var_c = value_term(3);
        let ten = int_literal(10);
        let lt_ab = Proposition::LessThan(var_a.clone(), var_b.clone());
        let le_ab = Proposition::LessOrEqual(var_a.clone(), var_b.clone());
        let le_bc = Proposition::LessOrEqual(var_b.clone(), var_c.clone());
        let le_ac = Proposition::LessOrEqual(var_a.clone(), var_c.clone());
        let eq_c_ten = Proposition::Equal(var_c.clone(), ten.clone());
        let goal = Proposition::LessOrEqual(var_a, ten);

        // Substitution(relation = LeTrans(Weakening(Assumption(0)), Assumption(1)),
        //              equality = Primitive(ClosedIntegerRelation))
        // must decode `relation` first via bottom-up synthesis and synthesize `equality`,
        // emitting ZERO literal bytes across the entire 6-node tree!
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(ProofNode {
                    conclusion: le_ac,
                    rule: ProofRule::IntegerLessOrEqualTransitivity {
                        left_less_or_equal_middle: Arc::new(ProofNode {
                            conclusion: le_ab,
                            rule: ProofRule::IntegerOrderWeakening {
                                relation: Arc::new(ProofNode {
                                    conclusion: lt_ab.clone(),
                                    rule: ProofRule::Assumption { index: 0 },
                                }),
                            },
                        }),
                        middle_less_or_equal_right: Arc::new(ProofNode {
                            conclusion: le_bc.clone(),
                            rule: ProofRule::Assumption { index: 1 },
                        }),
                    },
                }),
                equality: Arc::new(ProofNode {
                    conclusion: eq_c_ten,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                endpoint: 1,
            },
        };
        let envelope = ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(1).unwrap(),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof,
        };
        let assumptions = vec![lt_ab, le_bc];
        let mut writer = Writer::default();
        write_oracle_proof_evidence(&mut writer, &goal, &assumptions, &[], &envelope).unwrap();
        let encoded = writer.finish();

        let mut prop_scratch = TermTableScratch::new();
        let mut scalar_scratch = TermTableScratch::new();
        let mut integer_scratch = TermTableScratch::new();
        let mut val_reader = Reader::new_untracked(&encoded);
        let summary = validate_oracle_proof_evidence(
            &mut val_reader,
            &goal,
            &assumptions,
            &[],
            &mut prop_scratch,
            &mut scalar_scratch,
            &mut integer_scratch,
        )
        .unwrap();
        assert_eq!(summary.node_count, 6);
        assert_eq!(
            summary.literal_bytes, 0,
            "bottom-up weakening + le-trans + relation-first substitution must emit 0 literal bytes"
        );
        let mut dec_reader = Reader::new_untracked(&encoded);
        let decoded = read_oracle_proof_evidence(
            &mut dec_reader,
            &goal,
            &assumptions,
            &[],
            &mut prop_scratch,
            &mut scalar_scratch,
            &mut integer_scratch,
        )
        .unwrap();
        assert_eq!(decoded, envelope);
    }

    #[test]
    fn deep_symmetry_chain_decodes_and_validates_iteratively_on_small_stack() {
        let depth = 32_768usize;
        let left = value_term(1);
        let right = int_literal(10);
        let even_goal = Proposition::Equal(left.clone(), right.clone());
        let odd_goal = Proposition::Equal(right, left);
        let mut current = ProofNode {
            conclusion: even_goal.clone(),
            rule: ProofRule::Assumption { index: 0 },
        };
        for step in 1..=depth {
            let conclusion = if step % 2 == 1 {
                odd_goal.clone()
            } else {
                even_goal.clone()
            };
            current = ProofNode {
                conclusion,
                rule: ProofRule::EqualitySymmetry {
                    equality: Arc::new(current),
                },
            };
        }
        let chain_goal = even_goal.clone();
        let envelope = ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(1).unwrap(),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof: current,
        };
        let assumptions = vec![even_goal];
        let handle = std::thread::Builder::new()
            .stack_size(1024 * 1024)
            .spawn(move || {
                let mut writer = Writer::default();
                write_oracle_proof_evidence(&mut writer, &chain_goal, &assumptions, &[], &envelope)
                    .unwrap();
                let encoded = writer.finish();
                let mut prop_scratch = TermTableScratch::new();
                let mut scalar_scratch = TermTableScratch::new();
                let mut integer_scratch = TermTableScratch::new();
                let mut val_reader = Reader::new_untracked(&encoded);
                let summary = validate_oracle_proof_evidence(
                    &mut val_reader,
                    &chain_goal,
                    &assumptions,
                    &[],
                    &mut prop_scratch,
                    &mut scalar_scratch,
                    &mut integer_scratch,
                )
                .unwrap();
                assert_eq!(summary.node_count, depth + 1);
                assert_eq!(
                    summary.literal_bytes, 0,
                    "entire 32k synthesized chain uses 0 literal bytes"
                );
                assert!(
                    summary.bit_bytes < 25_000,
                    "32k chain should pack to ~5 bits/node (~20 KB), got {} bytes",
                    summary.bit_bytes
                );
                assert_eq!(val_reader.remaining(), 0);
                let mut dec_reader = Reader::new_untracked(&encoded);
                let decoded = read_oracle_proof_evidence(
                    &mut dec_reader,
                    &chain_goal,
                    &assumptions,
                    &[],
                    &mut prop_scratch,
                    &mut scalar_scratch,
                    &mut integer_scratch,
                )
                .unwrap();
                assert_eq!(decoded, envelope);
                assert_eq!(dec_reader.remaining(), 0);
            })
            .unwrap();
        handle.join().unwrap();
    }

    #[test]
    fn adversarial_truncation_bit_flips_and_trailing_garbage_fail_closed() {
        let left = value_term(1);
        let right = int_literal(10);
        let inner = Proposition::Equal(right.clone(), left.clone());
        let goal = Proposition::Equal(left, right);
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::EqualitySymmetry {
                equality: Arc::new(ProofNode {
                    conclusion: inner.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
            },
        };
        let envelope = ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(3).unwrap(),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof,
        };
        let assumptions = vec![inner];
        let mut writer = Writer::default();
        write_oracle_proof_evidence(&mut writer, &goal, &assumptions, &[], &envelope).unwrap();
        let encoded = writer.finish();

        let mut prop_scratch = TermTableScratch::new();
        let mut scalar_scratch = TermTableScratch::new();
        let mut integer_scratch = TermTableScratch::new();

        for cut in 0..encoded.len() {
            let mut reader = Reader::new_untracked(&encoded[..cut]);
            assert!(
                validate_oracle_proof_evidence(
                    &mut reader,
                    &goal,
                    &assumptions,
                    &[],
                    &mut prop_scratch,
                    &mut scalar_scratch,
                    &mut integer_scratch,
                )
                .is_err(),
                "truncation at {cut} must fail closed"
            );
        }

        let mut parsed = Reader::new_untracked(&encoded);
        let slices = parse_oracle_envelope_slices(&mut parsed).unwrap();
        let mut padded_bits = slices.bit_bytes.to_vec();
        padded_bits.push(0);
        assert!(
            validate_oracle_proof_streams(
                &goal,
                &assumptions,
                &[],
                &padded_bits,
                slices.literal_bytes,
                &mut prop_scratch,
                &mut scalar_scratch,
                &mut integer_scratch,
            )
            .is_err()
        );

        let mut padded_literals = slices.literal_bytes.to_vec();
        padded_literals.push(0);
        assert!(
            validate_oracle_proof_streams(
                &goal,
                &assumptions,
                &[],
                slices.bit_bytes,
                &padded_literals,
                &mut prop_scratch,
                &mut scalar_scratch,
                &mut integer_scratch,
            )
            .is_err()
        );

        let mut accepted_distinct = 0usize;
        for byte_index in 0..slices.bit_bytes.len() {
            for bit in 0..8u8 {
                let mut flipped = slices.bit_bytes.to_vec();
                flipped[byte_index] ^= 1 << bit;
                if let Ok(decoded) = decode_oracle_proof_streams(
                    &goal,
                    &assumptions,
                    &[],
                    &flipped,
                    slices.literal_bytes,
                    &mut prop_scratch,
                    &mut scalar_scratch,
                    &mut integer_scratch,
                ) {
                    assert_ne!(decoded, envelope.proof);
                    accepted_distinct += 1;
                }
            }
        }
        assert!(
            accepted_distinct < slices.bit_bytes.len() * 8,
            "at least some bit flips must fail closed at the oracle reader"
        );
    }

    #[test]
    fn compact_proposition_and_term_codec_round_trips_and_enforces_strict_canonicality() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let u24_ty = IntegerType::new(IntegerSign::Unsigned, 24).unwrap();
        let addr64_ty = IntegerType::address(64).unwrap();
        let v1 = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u64_ty));
        let v2 = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(i32_ty));
        let v3 = ScalarTerm::value(
            ValueId::new(3).unwrap(),
            ScalarType::BooleanBits(BooleanWidth::BYTE),
        );
        let neg_seven = ScalarTerm::integer(i32_ty, IntegerValue::Signed(-7)).unwrap();
        let large_math = IntegerMathTerm::IntegerLiteral(
            IntegerMathLiteral::new(true, (1u128 << 80) + 5).unwrap(),
        );
        let samples = vec![
            Proposition::Truth,
            Proposition::Falsehood,
            Proposition::Equal(v1.clone(), int_literal(42)),
            Proposition::LessThan(v2.clone(), neg_seven.clone()),
            Proposition::LessOrEqual(
                ScalarTerm::ExactIntegerAdd {
                    scalar_type: u64_ty,
                    left: Box::new(v1.clone()),
                    right: Box::new(int_literal(1)),
                },
                ScalarTerm::IntegerWiden {
                    source_type: u24_ty,
                    target_type: u64_ty,
                    operand: Box::new(ScalarTerm::value(
                        ValueId::new(4).unwrap(),
                        ScalarType::Integer(u24_ty),
                    )),
                },
            ),
            Proposition::Equal(
                ScalarTerm::BooleanNot {
                    operand: Box::new(v3),
                },
                ScalarTerm::Boolean(false),
            ),
            Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::Add(
                    Box::new(IntegerMathTerm::MathValue {
                        source_type: addr64_ty,
                        value: ValueId::new(9).unwrap(),
                    }),
                    Box::new(large_math),
                ),
                IntegerMathTerm::Subtract(
                    Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(100))),
                    Box::new(IntegerMathTerm::literal(IntegerValue::Signed(-3))),
                ),
            ),
            Proposition::Implication {
                premise: Box::new(Proposition::Conjunction(vec![
                    Proposition::Truth,
                    Proposition::Equal(v1.clone(), v1.clone()),
                ])),
                conclusion: Box::new(Proposition::Disjunction(vec![
                    Proposition::Falsehood,
                    Proposition::LessThan(v2, neg_seven),
                ])),
            },
        ];

        let mut prop_scratch = TermTableScratch::new();
        let mut scalar_scratch = TermTableScratch::new();
        let mut integer_scratch = TermTableScratch::new();
        for prop in &samples {
            let mut writer = Writer::default();
            write_compact_proposition(&mut writer, prop).unwrap();
            let encoded = writer.finish();
            let mut reader = Reader::new_untracked(&encoded);
            let decoded = read_compact_proposition(
                &mut reader,
                &mut prop_scratch,
                &mut scalar_scratch,
                &mut integer_scratch,
            )
            .unwrap();
            assert_eq!(&decoded, prop);
            assert_eq!(reader.remaining(), 0);

            // Non-canonical 0xFF fallback for a compact-eligible proposition must fail closed.
            let mut non_canonical = Writer::default();
            non_canonical.u8(COMPACT_FALLBACK_TAG);
            psi_declaration_encoding::terms::proposition::encode_proposition(
                &mut non_canonical,
                prop,
            )
            .unwrap();
            let bad_bytes = non_canonical.finish();
            let mut bad_reader = Reader::new_untracked(&bad_bytes);
            assert!(
                read_compact_proposition(
                    &mut bad_reader,
                    &mut prop_scratch,
                    &mut scalar_scratch,
                    &mut integer_scratch,
                )
                .is_err(),
                "non-canonical 0xFF fallback must be rejected"
            );
        }

        // Verify compact size win: `v1 <= 10` encodes in 7 bytes (vs 64+ bytes in DAG table).
        let small = Proposition::LessOrEqual(v1, int_literal(10));
        let mut writer = Writer::default();
        write_compact_proposition(&mut writer, &small).unwrap();
        assert_eq!(writer.finish().len(), 7);
    }
}
