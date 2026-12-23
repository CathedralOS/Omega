// Flat-arena acyclic e-graph (`AeGraph`) with open-addressed hash-consing,
// acyclicity-preserving union-find, and sound interval propagation for `aegraph`.

use operation_evidence::value_ranges::ValueRange;
use selected_instructions::{SelectI64Condition, ShiftDirection, ShiftedAluOp, VirtualRegisterId};

/// Integer lane width associated with a proved `ValueRange` on a 128-bit vector
/// register or e-class. Ranges proved at one lane width (such as `i16x8`) are
/// invalid when the same 128-bit register is reinterpreted at a different lane
/// width (such as `i32x4`). `Any` marks scalar words, all-zero vectors
/// (`[0, 0]` at every lane width), or untagged external bounds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum VectorLaneWidth {
    #[default]
    Any,
    Lane16,
    Lane32,
}

impl VectorLaneWidth {
    #[inline]
    pub(crate) const fn max_span(self) -> Option<i128> {
        match self {
            Self::Any => None,
            Self::Lane16 => Some(u16::MAX as i128),
            Self::Lane32 => Some(u32::MAX as i128),
        }
    }

    #[inline]
    pub(crate) const fn compatible_with(self, expected: Self) -> bool {
        matches!(self, Self::Any) || matches!(expected, Self::Any) || self as u8 == expected as u8
    }
}

/// Refines an existing `(Option<ValueRange>, VectorLaneWidth)` fact with an
/// incoming `(ValueRange, VectorLaneWidth)` fact without intersecting bounds
/// proved at incompatible vector lane widths.
pub(crate) fn merge_lane_tagged_range(
    current: Option<ValueRange>,
    current_lane: VectorLaneWidth,
    incoming: ValueRange,
    incoming_lane: VectorLaneWidth,
    fallback_span: Option<i128>,
) -> (Option<ValueRange>, VectorLaneWidth) {
    let is_zero = |r: ValueRange| r.min == 0 && r.max == 0;
    let Some(existing) = current else {
        return (Some(incoming), incoming_lane);
    };
    if current_lane == VectorLaneWidth::Any && is_zero(existing) {
        return (Some(existing), VectorLaneWidth::Any);
    }
    if incoming_lane == VectorLaneWidth::Any && is_zero(incoming) {
        return (Some(incoming), VectorLaneWidth::Any);
    }
    if !current_lane.compatible_with(incoming_lane) {
        return (Some(existing), current_lane);
    }
    let merged_lane = if current_lane == VectorLaneWidth::Any {
        incoming_lane
    } else {
        current_lane
    };
    let span = merged_lane.max_span().or(fallback_span);
    let refined = match span {
        Some(max_span) => refine_lane_range(existing, incoming, max_span),
        None => refine_unknown_vector_lane_range(existing, incoming),
    };
    (Some(refined), merged_lane)
}

/// Two bounds on an `N`-bit lane or word can use different integer
/// representatives (for example, `-1` and `2^N - 1` name the same bit pattern).
/// Within a span strictly shorter than `2^N` (`max - min <= max_span`), each
/// bit pattern has a unique representative, so intersection is sound.
pub(super) fn refine_lane_range(
    current: ValueRange,
    bound: ValueRange,
    max_span: i128,
) -> ValueRange {
    let span = current.union(bound);
    if span.max.saturating_sub(span.min) > max_span {
        return current;
    }
    current.intersect(bound).unwrap_or(current)
}

/// Two bounds on a 64-bit machine word can use different integer representatives.
/// For example, -1 and u64::MAX name the same word. Intersecting [-1, 0]
/// with the unsigned carrier would incorrectly prove that word is zero.
/// Within a span shorter than 2^64 each word has a unique representative.
pub(super) fn refine_word_range(current: ValueRange, bound: ValueRange) -> ValueRange {
    refine_lane_range(current, bound, i128::from(u64::MAX))
}

/// Refines two bounds on a 128-bit vector register whose integer lane width is
/// not fixed by a single op, guarding against signed/unsigned wrap at the
/// narrowest power-of-two lane width capable of holding both bounds.
pub(super) fn refine_unknown_vector_lane_range(
    current: ValueRange,
    bound: ValueRange,
) -> ValueRange {
    let fits = |range: ValueRange, min: i128, max: i128| range.min >= min && range.max <= max;
    let max_span = if fits(current, i128::from(i8::MIN), i128::from(u8::MAX))
        && fits(bound, i128::from(i8::MIN), i128::from(u8::MAX))
    {
        i128::from(u8::MAX)
    } else if fits(current, i128::from(i16::MIN), i128::from(u16::MAX))
        && fits(bound, i128::from(i16::MIN), i128::from(u16::MAX))
    {
        i128::from(u16::MAX)
    } else if fits(current, i128::from(i32::MIN), i128::from(u32::MAX))
        && fits(bound, i128::from(i32::MIN), i128::from(u32::MAX))
    {
        i128::from(u32::MAX)
    } else {
        i128::from(u64::MAX)
    };
    refine_lane_range(current, bound, max_span)
}

/// Scalar sign and zero extensions have dedicated selected instructions.
pub(super) const fn valid_extension_width(width: u8) -> bool {
    matches!(width, 8 | 16 | 32)
}

/// UBFX selects an unwrapped field. A zero shift uses the low mask form.
pub(super) fn valid_extract(shift: u8, width: u8) -> bool {
    shift != 0 && width != 0 && u16::from(shift) + u16::from(width) <= 64
}

/// Extraction is monotone within a single period of the selected field.
pub(super) fn extracted_range(
    input: Option<ValueRange>,
    shift: u8,
    width: u8,
) -> Option<ValueRange> {
    if !valid_extract(shift, width) {
        return None;
    }
    unsigned_field_range(input, shift, width)
}

pub(super) fn low_bits_range(input: Option<ValueRange>, width: u8) -> Option<ValueRange> {
    if !(1..=63).contains(&width) {
        return None;
    }
    unsigned_field_range(input, 0, width)
}

// A field repeats every 2^(shift + width) words. Within a single period
// its extrema occur at the endpoints. Across a boundary the last word
// before it sets every field bit and the next word clears every bit.
// Arithmetic shifts compare periods even for negative input bounds.
fn unsigned_field_range(input: Option<ValueRange>, shift: u8, width: u8) -> Option<ValueRange> {
    let mask = (1i128 << width) - 1;
    if let Some(input) = input
        && input.min >> (shift + width) == input.max >> (shift + width)
    {
        ValueRange::new((input.min >> shift) & mask, (input.max >> shift) & mask)
    } else {
        ValueRange::new(0, mask)
    }
}

/// Physical register file class tracked independently by the Sethi-Ullman DP.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum RegFileClass {
    Gpr,
    Vec128,
}

/// Identifier for an equivalence class in [`AeGraph`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct EClassId(pub(crate) u32);

/// Identifier for an e-node in [`AeGraph`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct ENodeId(pub(crate) u32);

/// Pure, side-effect-free, non-trapping 64-bit scalar expression node.
///
/// Every variant maps 1:1 to an already-encodable `SelectedInstructionKind` on
/// AArch64 and/or x86-64 (target legality is gated during rewrites and cost
/// evaluation).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum ENode {
    /// Leaf value defined outside the current pure DAG (entry parameter, load,
    /// call result, block parameter, or multi-def virtual register).
    External(VirtualRegisterId),
    /// Materialized 64-bit integer constant.
    Const(u64),
    /// 64-bit wrapping/exact addition (commutative).
    Add(EClassId, EClassId),
    /// 64-bit wrapping/exact subtraction (`lhs - rhs`).
    Sub(EClassId, EClassId),
    /// 64-bit wrapping/exact multiplication (commutative).
    Mul(EClassId, EClassId),
    /// A product with the sign-extended factor carried by x86-64 IMUL.
    MulImm(EClassId, i32),
    /// Signed offset, encoded by x86-64 LEA or Arm64 ADD/SUB.
    AddImm(EClassId, i32),
    /// Semantic magnitude, including the full Arm64 shifted immediate.
    SubImm(EClassId, u32),
    /// `AddShiftedLeftI64 { shift }`: `base + (index << shift)`.
    /// AArch64: `shift in 1..=63`; x86-64: `shift in 1..=3`.
    AddShiftedLeft {
        base: EClassId,
        index: EClassId,
        shift: u8,
    },
    /// AArch64 `ShiftedAluI64`: `op(lhs, shift(rhs, shift))` for `1 <= shift <= 63`.
    ShiftedAlu {
        op: ShiftedAluOp,
        dir: ShiftDirection,
        lhs: EClassId,
        rhs: EClassId,
        shift: u8,
    },
    /// AArch64 `MultiplyAddI64`: `addend + (lhs * rhs)` (commutative in `lhs`, `rhs`).
    Madd {
        lhs: EClassId,
        rhs: EClassId,
        addend: EClassId,
    },
    /// Logical shift left by immediate `1..=63`.
    ShlImm(EClassId, u8),
    /// Logical shift right by immediate `1..=63`.
    ShrUImm(EClassId, u8),
    /// Arithmetic shift right by immediate `1..=63`.
    ShrSImm(EClassId, u8),
    /// Bitwise AND (commutative).
    And(EClassId, EClassId),
    /// Bitwise OR (commutative).
    Or(EClassId, EClassId),
    /// Bitwise XOR (commutative).
    Xor(EClassId, EClassId),
    /// Bitwise NOT (`!x`).
    Not(EClassId),
    /// `BitwiseAndI64Mask { width }`: `x & ((1 << width) - 1)` for `1..=63`.
    AndMask(EClassId, u8),
    /// AArch64 UBFX of the original input, starting bit and unsigned width.
    ExtractBits(EClassId, u8, u8),
    /// Zero-extend low `bits` (`8`, `16`, or `32`) to 64 bits.
    Zext(EClassId, u8),
    /// Sign-extend low `bits` (`8`, `16`, or `32`) to 64 bits.
    Sext(EClassId, u8),
    /// Conditional select (`csel` on AArch64, `cmovcc` on x86-64) reading the
    /// region's architectural condition flags: `if cond { true_val } else { false_val }`.
    Select {
        transform: Option<selected_instructions::SelectArmTransform>,
        cond: SelectI64Condition,
        true_val: EClassId,
        false_val: EClassId,
    },
    /// Boolean materialization (`cset` on AArch64, `setcc + movzx` on x86-64) reading
    /// the region's architectural condition flags: `if cond { 1 } else { 0 }`.
    MaterializeBool(SelectI64Condition),
    /// Leaf 128-bit vector register defined outside the current pure DAG.
    ExternalVec(VirtualRegisterId),
    /// 128-bit all-zero vector (`PackedMaterializeZero`: `movi v, #0` / `pxor xmm, xmm`).
    VecZero,
    /// 128-bit `i16x8` lane addition (commutative).
    VecAddI16x8(EClassId, EClassId),
    /// 128-bit `i16x8` lane subtraction (`lhs - rhs`).
    VecSubI16x8(EClassId, EClassId),
    /// 128-bit `i16x8` lane multiplication (commutative).
    VecMulI16x8(EClassId, EClassId),
    /// 128-bit `i16x8` fused multiply-add: `addend + (lhs * rhs)` (`mla.8h`).
    VecMulAddI16x8 {
        lhs: EClassId,
        rhs: EClassId,
        addend: EClassId,
    },
    /// 128-bit `i16x8` fused multiply-subtract: `minuend - (lhs * rhs)` (`mls.8h`).
    VecMulSubI16x8 {
        lhs: EClassId,
        rhs: EClassId,
        minuend: EClassId,
    },
    /// 128-bit `i16x8` arithmetic shift right by immediate (`1..=16`).
    VecSraI16x8(EClassId, u8),
    /// Narrow `i16x8` to `u8x8` unsigned saturating (`sqxtun.8b`).
    VecNarrowI16x8ToU8x8Sat(EClassId),
    /// Fused shift-right + narrow `i16x8` to `u8x8` unsigned saturating (`sqshrun.8b`, `1..=8`).
    VecSraNarrowI16x8ToU8x8Sat(EClassId, u8),
    /// 128-bit `u32x4` lane addition (commutative).
    VecAddU32x4(EClassId, EClassId),
    /// 128-bit `i32x4` lane subtraction (`lhs - rhs`).
    VecSubI32x4(EClassId, EClassId),
    /// 128-bit `i32x4` lane multiplication (commutative).
    VecMulI32x4(EClassId, EClassId),
    /// 128-bit `i32x4` fused multiply-add: `addend + (lhs * rhs)` (`mla.4s`).
    VecMulAddI32x4 {
        lhs: EClassId,
        rhs: EClassId,
        addend: EClassId,
    },
    /// 128-bit `f32x4` lane addition with ordered NaN operands.
    VecAddF32x4(EClassId, EClassId),
    /// 128-bit `f32x4` lane subtraction (`lhs - rhs`).
    VecSubF32x4(EClassId, EClassId),
    /// 128-bit `f32x4` lane multiplication with ordered NaN operands.
    VecMulF32x4(EClassId, EClassId),
    /// 128-bit `f32x4` fused multiply-add with ordered NaN operands: `acc + (lhs * rhs)` (`fmla.4s` / `vfmadd231ps`).
    VecFmaF32x4 {
        lhs: EClassId,
        rhs: EClassId,
        acc: EClassId,
    },
    /// 128-bit `f64x2` lane addition with ordered NaN operands.
    VecAddF64x2(EClassId, EClassId),
    /// 128-bit `f64x2` lane subtraction (`lhs - rhs`).
    VecSubF64x2(EClassId, EClassId),
    /// 128-bit `f64x2` lane multiplication with ordered NaN operands.
    VecMulF64x2(EClassId, EClassId),
    /// 128-bit `f64x2` fused multiply-add with ordered NaN operands: `acc + (lhs * rhs)` (`fmla.2d` / `vfmadd231pd`).
    VecFmaF64x2 {
        lhs: EClassId,
        rhs: EClassId,
        acc: EClassId,
    },
    /// 128-bit `u64x2` bitwise XOR (commutative).
    VecXorU64x2(EClassId, EClassId),
    /// 128-bit `u32x4` bitwise XOR (commutative).
    VecXorU32x4(EClassId, EClassId),
    /// 128-bit `u32x4` bitwise AND (commutative).
    VecAndU32x4(EClassId, EClassId),
    /// 128-bit `u32x4` bitwise OR (commutative).
    VecOrU32x4(EClassId, EClassId),
    /// 128-bit `i16x8` bitwise AND (commutative).
    VecAndI16x8(EClassId, EClassId),
    /// Widen `u8x8` to `i16x8` zero-extending (`uxtl.8h` / `vpmovzxbw`); proves lane range `[0, 255]`.
    VecWidenU8x8ToI16x8(EClassId),
    /// Sign-extend low 4 `i16` lanes of `i16x8` to `i32x4` (`sxtl.4s` / `vpmovsxwd`).
    VecWidenLowI16x8ToI32x4(EClassId),
    /// Sign-extend high 4 `i16` lanes of `i16x8` to `i32x4` (`sxtl2.4s`).
    VecWidenHighI16x8ToI32x4(EClassId),
    /// Pack `(low_i32x4, high_i32x4)` to `i16x8` with signed saturation (`sqxtn`+`sqxtn2` / `vpackssdw`).
    VecPackI32x4PairToI16x8Sat(EClassId, EClassId),
    /// 128-bit `i32x4` arithmetic shift right by immediate (`1..=31`).
    VecSraI32x4(EClassId, u8),
    /// 128-bit `i16x8` signed saturating addition (`sqadd.8h` / `vpaddsw`, commutative).
    VecSatAddI16x8(EClassId, EClassId),
    /// 128-bit `i16x8` signed saturating subtraction (`sqsub.8h` / `vpsubsw`).
    VecSatSubI16x8(EClassId, EClassId),
}

impl ENode {
    /// A full-word low mask is an identity even when it has no instruction encoding.
    pub(super) const fn valid_projection_width(self) -> bool {
        if let Self::AndMask(_, width) = self {
            matches!(width, 1..=64)
        } else if let Self::Zext(_, width) | Self::Sext(_, width) = self {
            valid_extension_width(width)
        } else {
            false
        }
    }

    /// Returns the physical register file class of this node's output value.
    #[inline]
    pub(crate) const fn reg_class(&self) -> RegFileClass {
        match *self {
            Self::External(_)
            | Self::Const(_)
            | Self::Add(..)
            | Self::Sub(..)
            | Self::Mul(..)
            | Self::MulImm(..)
            | Self::AddImm(..)
            | Self::SubImm(..)
            | Self::AddShiftedLeft { .. }
            | Self::ShiftedAlu { .. }
            | Self::Madd { .. }
            | Self::ShlImm(..)
            | Self::ShrUImm(..)
            | Self::ShrSImm(..)
            | Self::And(..)
            | Self::Or(..)
            | Self::Xor(..)
            | Self::Not(_)
            | Self::AndMask(..)
            | Self::ExtractBits(..)
            | Self::Zext(..)
            | Self::Sext(..)
            | Self::Select { .. }
            | Self::MaterializeBool(_) => RegFileClass::Gpr,
            Self::ExternalVec(_)
            | Self::VecZero
            | Self::VecAddI16x8(..)
            | Self::VecSubI16x8(..)
            | Self::VecMulI16x8(..)
            | Self::VecMulAddI16x8 { .. }
            | Self::VecMulSubI16x8 { .. }
            | Self::VecSraI16x8(..)
            | Self::VecNarrowI16x8ToU8x8Sat(_)
            | Self::VecSraNarrowI16x8ToU8x8Sat(..)
            | Self::VecAddU32x4(..)
            | Self::VecSubI32x4(..)
            | Self::VecMulI32x4(..)
            | Self::VecMulAddI32x4 { .. }
            | Self::VecAddF32x4(..)
            | Self::VecSubF32x4(..)
            | Self::VecMulF32x4(..)
            | Self::VecFmaF32x4 { .. }
            | Self::VecAddF64x2(..)
            | Self::VecSubF64x2(..)
            | Self::VecMulF64x2(..)
            | Self::VecFmaF64x2 { .. }
            | Self::VecXorU64x2(..)
            | Self::VecXorU32x4(..)
            | Self::VecAndU32x4(..)
            | Self::VecOrU32x4(..)
            | Self::VecAndI16x8(..)
            | Self::VecWidenU8x8ToI16x8(_)
            | Self::VecWidenLowI16x8ToI32x4(_)
            | Self::VecWidenHighI16x8ToI32x4(_)
            | Self::VecPackI32x4PairToI16x8Sat(..)
            | Self::VecSraI32x4(..)
            | Self::VecSatAddI16x8(..)
            | Self::VecSatSubI16x8(..) => RegFileClass::Vec128,
        }
    }

    /// Maximum safe span (`2^lane_bits - 1`) for signed/unsigned interval
    /// intersection on this node's output, or `None` when the vector lane width
    /// is polymorphic (`ExternalVec`, `VecZero`, or floating-point lanes).
    #[inline]
    pub(crate) const fn lane_max_span(&self) -> Option<i128> {
        match *self {
            Self::External(_)
            | Self::Const(_)
            | Self::Add(..)
            | Self::Sub(..)
            | Self::Mul(..)
            | Self::MulImm(..)
            | Self::AddImm(..)
            | Self::SubImm(..)
            | Self::AddShiftedLeft { .. }
            | Self::ShiftedAlu { .. }
            | Self::Madd { .. }
            | Self::ShlImm(..)
            | Self::ShrUImm(..)
            | Self::ShrSImm(..)
            | Self::And(..)
            | Self::Or(..)
            | Self::Xor(..)
            | Self::Not(_)
            | Self::AndMask(..)
            | Self::ExtractBits(..)
            | Self::Zext(..)
            | Self::Sext(..)
            | Self::Select { .. }
            | Self::MaterializeBool(_)
            | Self::VecXorU64x2(..) => Some(u64::MAX as i128),
            Self::VecNarrowI16x8ToU8x8Sat(_) | Self::VecSraNarrowI16x8ToU8x8Sat(..) => {
                Some(u8::MAX as i128)
            }
            Self::VecAddI16x8(..)
            | Self::VecSubI16x8(..)
            | Self::VecMulI16x8(..)
            | Self::VecMulAddI16x8 { .. }
            | Self::VecMulSubI16x8 { .. }
            | Self::VecSraI16x8(..)
            | Self::VecAndI16x8(..)
            | Self::VecWidenU8x8ToI16x8(_)
            | Self::VecPackI32x4PairToI16x8Sat(..)
            | Self::VecSatAddI16x8(..)
            | Self::VecSatSubI16x8(..) => Some(u16::MAX as i128),
            Self::VecAddU32x4(..)
            | Self::VecSubI32x4(..)
            | Self::VecMulI32x4(..)
            | Self::VecMulAddI32x4 { .. }
            | Self::VecXorU32x4(..)
            | Self::VecAndU32x4(..)
            | Self::VecOrU32x4(..)
            | Self::VecWidenLowI16x8ToI32x4(_)
            | Self::VecWidenHighI16x8ToI32x4(_)
            | Self::VecSraI32x4(..) => Some(u32::MAX as i128),
            Self::ExternalVec(_)
            | Self::VecZero
            | Self::VecAddF32x4(..)
            | Self::VecSubF32x4(..)
            | Self::VecMulF32x4(..)
            | Self::VecFmaF32x4 { .. }
            | Self::VecAddF64x2(..)
            | Self::VecSubF64x2(..)
            | Self::VecMulF64x2(..)
            | Self::VecFmaF64x2 { .. } => None,
        }
    }

    /// Returns up to 3 child e-classes of this node in operand order.
    #[inline]
    pub(crate) const fn children(&self) -> ([EClassId; 3], usize) {
        let z = EClassId(0);
        match *self {
            Self::External(_)
            | Self::Const(_)
            | Self::MaterializeBool(_)
            | Self::ExternalVec(_)
            | Self::VecZero => ([z, z, z], 0),
            Self::MulImm(a, _)
            | Self::AddImm(a, _)
            | Self::SubImm(a, _)
            | Self::ShlImm(a, _)
            | Self::ShrUImm(a, _)
            | Self::ShrSImm(a, _)
            | Self::Not(a)
            | Self::AndMask(a, _)
            | Self::ExtractBits(a, _, _)
            | Self::Zext(a, _)
            | Self::Sext(a, _)
            | Self::VecSraI16x8(a, _)
            | Self::VecNarrowI16x8ToU8x8Sat(a)
            | Self::VecSraNarrowI16x8ToU8x8Sat(a, _)
            | Self::VecWidenU8x8ToI16x8(a)
            | Self::VecWidenLowI16x8ToI32x4(a)
            | Self::VecWidenHighI16x8ToI32x4(a)
            | Self::VecSraI32x4(a, _) => ([a, z, z], 1),
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::And(a, b)
            | Self::Or(a, b)
            | Self::Xor(a, b)
            | Self::VecAddI16x8(a, b)
            | Self::VecSubI16x8(a, b)
            | Self::VecMulI16x8(a, b)
            | Self::VecAddU32x4(a, b)
            | Self::VecSubI32x4(a, b)
            | Self::VecMulI32x4(a, b)
            | Self::VecAddF32x4(a, b)
            | Self::VecSubF32x4(a, b)
            | Self::VecMulF32x4(a, b)
            | Self::VecAddF64x2(a, b)
            | Self::VecSubF64x2(a, b)
            | Self::VecMulF64x2(a, b)
            | Self::VecXorU64x2(a, b)
            | Self::VecXorU32x4(a, b)
            | Self::VecAndU32x4(a, b)
            | Self::VecOrU32x4(a, b)
            | Self::VecAndI16x8(a, b)
            | Self::VecPackI32x4PairToI16x8Sat(a, b)
            | Self::VecSatAddI16x8(a, b)
            | Self::VecSatSubI16x8(a, b) => ([a, b, z], 2),
            Self::Select {
                true_val,
                false_val,
                ..
            } => ([true_val, false_val, z], 2),
            Self::AddShiftedLeft { base, index, .. } => ([base, index, z], 2),
            Self::ShiftedAlu { lhs, rhs, .. } => ([lhs, rhs, z], 2),
            Self::Madd { lhs, rhs, addend }
            | Self::VecMulAddI16x8 { lhs, rhs, addend }
            | Self::VecMulAddI32x4 { lhs, rhs, addend } => ([lhs, rhs, addend], 3),
            Self::VecMulSubI16x8 { lhs, rhs, minuend } => ([lhs, rhs, minuend], 3),
            Self::VecFmaF32x4 { lhs, rhs, acc } | Self::VecFmaF64x2 { lhs, rhs, acc } => {
                ([lhs, rhs, acc], 3)
            }
        }
    }

    /// Canonicalizes child IDs through `find` and orders commutative operand pairs.
    #[inline]
    pub(crate) fn canonicalize(self, mut find: impl FnMut(EClassId) -> EClassId) -> Self {
        let mut ord_pair = |a: EClassId, b: EClassId| {
            let ca = find(a);
            let cb = find(b);
            if ca <= cb { (ca, cb) } else { (cb, ca) }
        };
        match self {
            Self::External(v) => Self::External(v),
            Self::Const(c) => Self::Const(c),
            Self::Add(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::Add(x, y)
            }
            Self::Sub(a, b) => Self::Sub(find(a), find(b)),
            Self::Mul(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::Mul(x, y)
            }
            Self::MulImm(source, factor) => Self::MulImm(find(source), factor),
            Self::AddImm(a, off) => Self::AddImm(find(a), off),
            Self::SubImm(a, imm) => Self::SubImm(find(a), imm),
            Self::AddShiftedLeft { base, index, shift } => Self::AddShiftedLeft {
                base: find(base),
                index: find(index),
                shift,
            },
            Self::ShiftedAlu {
                op,
                dir,
                lhs,
                rhs,
                shift,
            } => Self::ShiftedAlu {
                op,
                dir,
                lhs: find(lhs),
                rhs: find(rhs),
                shift,
            },
            Self::Madd { lhs, rhs, addend } => {
                let (x, y) = ord_pair(lhs, rhs);
                Self::Madd {
                    lhs: x,
                    rhs: y,
                    addend: find(addend),
                }
            }
            Self::ShlImm(a, s) => Self::ShlImm(find(a), s),
            Self::ShrUImm(a, s) => Self::ShrUImm(find(a), s),
            Self::ShrSImm(a, s) => Self::ShrSImm(find(a), s),
            Self::And(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::And(x, y)
            }
            Self::Or(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::Or(x, y)
            }
            Self::Xor(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::Xor(x, y)
            }
            Self::Not(a) => Self::Not(find(a)),
            Self::AndMask(a, w) => Self::AndMask(find(a), w),
            Self::ExtractBits(input, shift, width) => Self::ExtractBits(find(input), shift, width),
            Self::Zext(a, b) => Self::Zext(find(a), b),
            Self::Sext(a, b) => Self::Sext(find(a), b),
            Self::Select {
                transform,
                cond,
                true_val,
                false_val,
            } => Self::Select {
                transform,
                cond,
                true_val: find(true_val),
                false_val: find(false_val),
            },
            Self::MaterializeBool(cond) => Self::MaterializeBool(cond),
            Self::ExternalVec(v) => Self::ExternalVec(v),
            Self::VecZero => Self::VecZero,
            Self::VecAddI16x8(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::VecAddI16x8(x, y)
            }
            Self::VecSubI16x8(a, b) => Self::VecSubI16x8(find(a), find(b)),
            Self::VecMulI16x8(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::VecMulI16x8(x, y)
            }
            Self::VecMulAddI16x8 { lhs, rhs, addend } => {
                let (x, y) = ord_pair(lhs, rhs);
                Self::VecMulAddI16x8 {
                    lhs: x,
                    rhs: y,
                    addend: find(addend),
                }
            }
            Self::VecMulSubI16x8 { lhs, rhs, minuend } => {
                let (x, y) = ord_pair(lhs, rhs);
                Self::VecMulSubI16x8 {
                    lhs: x,
                    rhs: y,
                    minuend: find(minuend),
                }
            }
            Self::VecSraI16x8(a, c) => Self::VecSraI16x8(find(a), c),
            Self::VecNarrowI16x8ToU8x8Sat(a) => Self::VecNarrowI16x8ToU8x8Sat(find(a)),
            Self::VecSraNarrowI16x8ToU8x8Sat(a, c) => Self::VecSraNarrowI16x8ToU8x8Sat(find(a), c),
            Self::VecAddU32x4(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::VecAddU32x4(x, y)
            }
            Self::VecSubI32x4(a, b) => Self::VecSubI32x4(find(a), find(b)),
            Self::VecMulI32x4(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::VecMulI32x4(x, y)
            }
            Self::VecMulAddI32x4 { lhs, rhs, addend } => {
                let (x, y) = ord_pair(lhs, rhs);
                Self::VecMulAddI32x4 {
                    lhs: x,
                    rhs: y,
                    addend: find(addend),
                }
            }
            // Two NaNs can have different payloads. Keep the same operand
            // priority in each packed lane as in the scalar cleanup.
            Self::VecAddF32x4(left, right) => Self::VecAddF32x4(find(left), find(right)),
            Self::VecSubF32x4(left, right) => Self::VecSubF32x4(find(left), find(right)),
            Self::VecMulF32x4(left, right) => Self::VecMulF32x4(find(left), find(right)),
            Self::VecFmaF32x4 { lhs, rhs, acc } => Self::VecFmaF32x4 {
                lhs: find(lhs),
                rhs: find(rhs),
                acc: find(acc),
            },
            Self::VecAddF64x2(left, right) => Self::VecAddF64x2(find(left), find(right)),
            Self::VecSubF64x2(left, right) => Self::VecSubF64x2(find(left), find(right)),
            Self::VecMulF64x2(left, right) => Self::VecMulF64x2(find(left), find(right)),
            Self::VecFmaF64x2 { lhs, rhs, acc } => Self::VecFmaF64x2 {
                lhs: find(lhs),
                rhs: find(rhs),
                acc: find(acc),
            },
            Self::VecXorU64x2(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::VecXorU64x2(x, y)
            }
            Self::VecXorU32x4(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::VecXorU32x4(x, y)
            }
            Self::VecAndU32x4(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::VecAndU32x4(x, y)
            }
            Self::VecOrU32x4(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::VecOrU32x4(x, y)
            }
            Self::VecAndI16x8(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::VecAndI16x8(x, y)
            }
            Self::VecWidenU8x8ToI16x8(a) => Self::VecWidenU8x8ToI16x8(find(a)),
            Self::VecWidenLowI16x8ToI32x4(a) => Self::VecWidenLowI16x8ToI32x4(find(a)),
            Self::VecWidenHighI16x8ToI32x4(a) => Self::VecWidenHighI16x8ToI32x4(find(a)),
            Self::VecPackI32x4PairToI16x8Sat(lo, hi) => {
                Self::VecPackI32x4PairToI16x8Sat(find(lo), find(hi))
            }
            Self::VecSraI32x4(a, c) => Self::VecSraI32x4(find(a), c),
            Self::VecSatAddI16x8(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::VecSatAddI16x8(x, y)
            }
            Self::VecSatSubI16x8(a, b) => Self::VecSatSubI16x8(find(a), find(b)),
        }
    }

    /// Fast deterministic 64-bit hash for open-addressed hash-consing.
    #[inline]
    fn fast_hash(&self) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        let mut mix = |v: u64| {
            h ^= v;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        };
        match *self {
            Self::External(v) => {
                mix(1);
                mix(u64::from(v.0));
            }
            Self::Const(c) => {
                mix(2);
                mix(c);
            }
            Self::Add(a, b) => {
                mix(3);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::Sub(a, b) => {
                mix(4);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::Mul(a, b) => {
                mix(5);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::MulImm(source, factor) => {
                mix(56);
                mix(u64::from(source.0));
                mix(factor as u32 as u64);
            }
            Self::AddImm(a, off) => {
                mix(6);
                mix(u64::from(a.0));
                mix(off as u32 as u64);
            }
            Self::SubImm(a, imm) => {
                mix(7);
                mix(u64::from(a.0));
                mix(u64::from(imm));
            }
            Self::AddShiftedLeft { base, index, shift } => {
                mix(8);
                mix(u64::from(base.0));
                mix(u64::from(index.0));
                mix(u64::from(shift));
            }
            Self::ShiftedAlu {
                op,
                dir,
                lhs,
                rhs,
                shift,
            } => {
                mix(9);
                mix(op as u64);
                mix(dir as u64);
                mix(u64::from(lhs.0));
                mix(u64::from(rhs.0));
                mix(u64::from(shift));
            }
            Self::Madd { lhs, rhs, addend } => {
                mix(10);
                mix(u64::from(lhs.0));
                mix(u64::from(rhs.0));
                mix(u64::from(addend.0));
            }
            Self::ShlImm(a, s) => {
                mix(11);
                mix(u64::from(a.0));
                mix(u64::from(s));
            }
            Self::ShrUImm(a, s) => {
                mix(12);
                mix(u64::from(a.0));
                mix(u64::from(s));
            }
            Self::ShrSImm(a, s) => {
                mix(13);
                mix(u64::from(a.0));
                mix(u64::from(s));
            }
            Self::And(a, b) => {
                mix(14);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::Or(a, b) => {
                mix(15);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::Xor(a, b) => {
                mix(16);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::Not(a) => {
                mix(17);
                mix(u64::from(a.0));
            }
            Self::ExtractBits(input, shift, width) => {
                mix(57);
                mix(u64::from(input.0));
                mix(u64::from(shift));
                mix(u64::from(width));
            }
            Self::AndMask(a, w) => {
                mix(18);
                mix(u64::from(a.0));
                mix(u64::from(w));
            }
            Self::Zext(a, b) => {
                mix(19);
                mix(u64::from(a.0));
                mix(u64::from(b));
            }
            Self::Sext(a, b) => {
                mix(20);
                mix(u64::from(a.0));
                mix(u64::from(b));
            }
            Self::Select {
                transform,
                cond,
                true_val,
                false_val,
            } => {
                mix(21);
                mix(transform.map_or(0, |t| t as u64 + 1));
                mix(cond as u64);
                mix(u64::from(true_val.0));
                mix(u64::from(false_val.0));
            }
            Self::ExternalVec(v) => {
                mix(22);
                mix(u64::from(v.0));
            }
            Self::VecZero => {
                mix(23);
            }
            Self::VecAddI16x8(a, b) => {
                mix(24);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecSubI16x8(a, b) => {
                mix(25);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecMulI16x8(a, b) => {
                mix(26);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecMulAddI16x8 { lhs, rhs, addend } => {
                mix(27);
                mix(u64::from(lhs.0));
                mix(u64::from(rhs.0));
                mix(u64::from(addend.0));
            }
            Self::VecMulSubI16x8 { lhs, rhs, minuend } => {
                mix(28);
                mix(u64::from(lhs.0));
                mix(u64::from(rhs.0));
                mix(u64::from(minuend.0));
            }
            Self::VecSraI16x8(a, c) => {
                mix(29);
                mix(u64::from(a.0));
                mix(u64::from(c));
            }
            Self::VecNarrowI16x8ToU8x8Sat(a) => {
                mix(30);
                mix(u64::from(a.0));
            }
            Self::VecSraNarrowI16x8ToU8x8Sat(a, c) => {
                mix(31);
                mix(u64::from(a.0));
                mix(u64::from(c));
            }
            Self::VecAddU32x4(a, b) => {
                mix(32);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecSubI32x4(a, b) => {
                mix(33);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecMulI32x4(a, b) => {
                mix(34);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecMulAddI32x4 { lhs, rhs, addend } => {
                mix(35);
                mix(u64::from(lhs.0));
                mix(u64::from(rhs.0));
                mix(u64::from(addend.0));
            }
            Self::VecAddF32x4(a, b) => {
                mix(36);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecSubF32x4(a, b) => {
                mix(37);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecMulF32x4(a, b) => {
                mix(38);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecFmaF32x4 { lhs, rhs, acc } => {
                mix(39);
                mix(u64::from(lhs.0));
                mix(u64::from(rhs.0));
                mix(u64::from(acc.0));
            }
            Self::VecAddF64x2(a, b) => {
                mix(40);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecSubF64x2(a, b) => {
                mix(41);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecMulF64x2(a, b) => {
                mix(42);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecFmaF64x2 { lhs, rhs, acc } => {
                mix(43);
                mix(u64::from(lhs.0));
                mix(u64::from(rhs.0));
                mix(u64::from(acc.0));
            }
            Self::VecXorU64x2(a, b) => {
                mix(44);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecXorU32x4(a, b) => {
                mix(45);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecAndU32x4(a, b) => {
                mix(46);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecOrU32x4(a, b) => {
                mix(47);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecAndI16x8(a, b) => {
                mix(48);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecWidenU8x8ToI16x8(a) => {
                mix(49);
                mix(u64::from(a.0));
            }
            Self::VecWidenLowI16x8ToI32x4(a) => {
                mix(50);
                mix(u64::from(a.0));
            }
            Self::VecWidenHighI16x8ToI32x4(a) => {
                mix(51);
                mix(u64::from(a.0));
            }
            Self::VecPackI32x4PairToI16x8Sat(lo, hi) => {
                mix(52);
                mix(u64::from(lo.0));
                mix(u64::from(hi.0));
            }
            Self::VecSraI32x4(a, c) => {
                mix(53);
                mix(u64::from(a.0));
                mix(u64::from(c));
            }
            Self::VecSatAddI16x8(a, b) => {
                mix(54);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::VecSatSubI16x8(a, b) => {
                mix(55);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::MaterializeBool(cond) => {
                mix(57);
                mix(cond as u64);
            }
        }
        h
    }
}

const EMPTY_SLOT: u32 = u32::MAX;

/// Flat open-addressed hash-cons table mapping `ENode -> (ENodeId, EClassId)`.
///
/// Uses power-of-two linear probing over a single `Vec<u32>` of `ENodeId` indices.
#[derive(Debug, Default)]
struct FlatHashCons {
    /// Each slot stores `ENodeId.0` or `EMPTY_SLOT`.
    slots: Vec<u32>,
    count: usize,
}

impl FlatHashCons {
    fn empty() -> Self {
        Self {
            slots: Vec::new(),
            count: 0,
        }
    }

    #[cfg(test)]
    fn with_capacity(min_entries: usize) -> Self {
        let cap = (min_entries.saturating_mul(2)).next_power_of_two().max(16);
        Self {
            slots: vec![EMPTY_SLOT; cap],
            count: 0,
        }
    }

    fn ensure_capacity(&mut self, min_entries: usize) {
        let cap = (min_entries.saturating_mul(2)).next_power_of_two().max(16);
        if self.slots.len() < cap {
            self.slots.resize(cap, EMPTY_SLOT);
        }
    }

    fn clear(&mut self) {
        if self.count != 0 {
            self.slots.fill(EMPTY_SLOT);
            self.count = 0;
        }
    }

    #[inline]
    fn lookup_with_hash(&self, node: &ENode, hash: u64, nodes: &[ENode]) -> Option<ENodeId> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            let slot = self.slots[idx];
            if slot == EMPTY_SLOT {
                return None;
            }
            if nodes[slot as usize] == *node {
                return Some(ENodeId(slot));
            }
            idx = (idx + 1) & mask;
        }
    }

    fn insert_with_hash(&mut self, node_id: ENodeId, hash: u64, nodes: &[ENode]) {
        if (self.count + 1) * 10 >= self.slots.len() * 7 {
            self.grow(nodes);
        }
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            let slot = self.slots[idx];
            if slot == EMPTY_SLOT {
                self.slots[idx] = node_id.0;
                self.count += 1;
                return;
            }
            if nodes[slot as usize] == nodes[node_id.0 as usize] {
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    /// Keep the first spelling for future lookups. Return its owner node
    /// on collision so rebuild can distinguish a local duplicate.
    fn insert_if_absent(&mut self, node_id: ENodeId, nodes: &[ENode]) -> Option<ENodeId> {
        if (self.count + 1) * 10 >= self.slots.len() * 7 {
            self.grow(nodes);
        }
        let needle = &nodes[node_id.0 as usize];
        let mask = self.slots.len() - 1;
        let mut idx = (needle.fast_hash() as usize) & mask;
        loop {
            let slot = self.slots[idx];
            if slot == EMPTY_SLOT {
                self.slots[idx] = node_id.0;
                self.count += 1;
                return None;
            }
            if nodes[slot as usize] == *needle {
                return Some(ENodeId(slot));
            }
            idx = (idx + 1) & mask;
        }
    }

    fn grow(&mut self, nodes: &[ENode]) {
        let new_cap = (self.slots.len() * 2).max(16);
        let mut new_slots = vec![EMPTY_SLOT; new_cap];
        let mask = new_cap - 1;
        for &slot in &self.slots {
            if slot == EMPTY_SLOT {
                continue;
            }
            let mut idx = (nodes[slot as usize].fast_hash() as usize) & mask;
            while new_slots[idx] != EMPTY_SLOT {
                idx = (idx + 1) & mask;
            }
            new_slots[idx] = slot;
        }
        self.slots = new_slots;
    }
}

const INLINE_CLASS_NODE_CAPACITY: usize = 4;

/// Inline-first storage for an e-class's member e-nodes.
/// Fits up to 4 `ENodeId`s inline in the same 24-byte footprint as `Vec<ENodeId>`,
/// avoiding per-e-class heap allocations for the common small-class case.
#[derive(Debug)]
enum ClassNodes {
    Inline {
        len: u8,
        items: [ENodeId; INLINE_CLASS_NODE_CAPACITY],
    },
    /// Boxed to keep `ClassNodes` at 24 bytes (same as `Vec<ENodeId>`).
    #[allow(clippy::box_collection)]
    Spill(Box<Vec<ENodeId>>),
}

impl Default for ClassNodes {
    #[inline]
    fn default() -> Self {
        Self::Inline {
            len: 0,
            items: [ENodeId(0); INLINE_CLASS_NODE_CAPACITY],
        }
    }
}

impl ClassNodes {
    #[inline]
    fn single(node_id: ENodeId) -> Self {
        Self::Inline {
            len: 1,
            items: [node_id, ENodeId(0), ENodeId(0), ENodeId(0)],
        }
    }

    #[inline]
    fn len(&self) -> usize {
        match self {
            Self::Inline { len, .. } => *len as usize,
            Self::Spill(nodes) => nodes.len(),
        }
    }

    #[inline]
    fn as_slice(&self) -> &[ENodeId] {
        match self {
            Self::Inline { len, items } => &items[..*len as usize],
            Self::Spill(nodes) => nodes.as_slice(),
        }
    }

    #[inline]
    fn push(&mut self, node_id: ENodeId) {
        match self {
            Self::Inline { len, items } => {
                let current_len = *len as usize;
                if current_len < INLINE_CLASS_NODE_CAPACITY {
                    items[current_len] = node_id;
                    *len += 1;
                } else {
                    let mut spilled = Vec::with_capacity(INLINE_CLASS_NODE_CAPACITY * 2);
                    spilled.extend_from_slice(&items[..current_len]);
                    spilled.push(node_id);
                    *self = Self::Spill(Box::new(spilled));
                }
            }
            Self::Spill(nodes) => nodes.push(node_id),
        }
    }

    #[inline]
    fn extend_from_slice(&mut self, extra: &[ENodeId]) {
        if extra.is_empty() {
            return;
        }
        match self {
            Self::Inline { len, items } => {
                let current_len = *len as usize;
                let total_len = current_len + extra.len();
                if total_len <= INLINE_CLASS_NODE_CAPACITY {
                    items[current_len..total_len].copy_from_slice(extra);
                    *len = total_len as u8;
                } else {
                    let mut spilled =
                        Vec::with_capacity(total_len.max(INLINE_CLASS_NODE_CAPACITY * 2));
                    spilled.extend_from_slice(&items[..current_len]);
                    spilled.extend_from_slice(extra);
                    *self = Self::Spill(Box::new(spilled));
                }
            }
            Self::Spill(nodes) => nodes.extend_from_slice(extra),
        }
    }

    #[inline]
    fn set(&mut self, slot_index: usize, node_id: ENodeId) {
        match self {
            Self::Inline { items, .. } => items[slot_index] = node_id,
            Self::Spill(nodes) => nodes[slot_index] = node_id,
        }
    }

    #[inline]
    fn truncate(&mut self, new_len: usize) {
        match self {
            Self::Inline { len, .. } => *len = new_len as u8,
            Self::Spill(nodes) => nodes.truncate(new_len),
        }
    }
}

/// Arena-backed acyclic e-graph over pure basic-block scalar expressions.
#[derive(Debug)]
pub(crate) struct AeGraph {
    /// All allocated e-nodes indexed by `ENodeId.0`.
    nodes: Vec<ENode>,
    /// E-class owning each e-node (`node_class[node_id]`).
    node_class: Vec<EClassId>,
    /// Union-find parent pointer (`parent[c] == c` for canonical representatives).
    parent: Vec<u32>,
    /// Member e-nodes for each canonical e-class.
    class_nodes: Vec<ClassNodes>,
    /// Known constant value for each canonical e-class, if any.
    const_val: Vec<Option<u64>>,
    /// Whether this canonical e-class is known to equal the 128-bit all-zero vector.
    is_vec_zero: Vec<bool>,
    /// Stage-03 proved integer range for each canonical e-class, if any.
    value_range: Vec<Option<ValueRange>>,
    /// Integer lane width for `value_range[c]` (for 128-bit vector classes).
    value_range_lane: Vec<VectorLaneWidth>,
    /// Open-addressed hash-cons table from canonical `ENode` to `ENodeId`.
    hashcons: FlatHashCons,
    /// True when `rebuild` left two distinct classes carrying the same canonical
    /// expression so each owner keeps its own checked-arithmetic obligations.
    has_shared_actions: bool,
    /// Reusable generation-stamped visited markers for acyclicity DFS.
    reach_marks: Vec<u32>,
    /// Current generation stamp for `reach_marks`.
    reach_epoch: u32,
    /// Reusable DFS stack for acyclicity checks.
    reach_stack: Vec<EClassId>,
    /// Reusable topological-sort scratch buffers for `rebuild()`.
    topo_state: Vec<u8>,
    topo_stack: Vec<(EClassId, usize)>,
    topo_order: Vec<EClassId>,
}

impl AeGraph {
    pub(crate) fn empty() -> Self {
        Self {
            nodes: Vec::new(),
            node_class: Vec::new(),
            parent: Vec::new(),
            class_nodes: Vec::new(),
            const_val: Vec::new(),
            is_vec_zero: Vec::new(),
            value_range: Vec::new(),
            value_range_lane: Vec::new(),
            hashcons: FlatHashCons::empty(),
            has_shared_actions: false,
            reach_marks: Vec::new(),
            reach_epoch: 0,
            reach_stack: Vec::new(),
            topo_state: Vec::new(),
            topo_stack: Vec::new(),
            topo_order: Vec::new(),
        }
    }

    pub(crate) fn reset_for(&mut self, estimated_nodes: usize) {
        self.nodes.clear();
        self.node_class.clear();
        self.parent.clear();
        self.class_nodes.clear();
        self.const_val.clear();
        self.is_vec_zero.clear();
        self.value_range.clear();
        self.value_range_lane.clear();
        self.hashcons.clear();
        self.hashcons.ensure_capacity(estimated_nodes);
        self.has_shared_actions = false;
        self.reach_stack.clear();
        self.topo_state.clear();
        self.topo_stack.clear();
        self.topo_order.clear();
    }

    #[cfg(test)]
    pub(crate) fn with_capacity(estimated_nodes: usize) -> Self {
        Self {
            nodes: Vec::with_capacity(estimated_nodes),
            node_class: Vec::with_capacity(estimated_nodes),
            parent: Vec::with_capacity(estimated_nodes),
            class_nodes: Vec::with_capacity(estimated_nodes),
            const_val: Vec::with_capacity(estimated_nodes),
            is_vec_zero: Vec::with_capacity(estimated_nodes),
            value_range: Vec::with_capacity(estimated_nodes),
            value_range_lane: Vec::with_capacity(estimated_nodes),
            hashcons: FlatHashCons::with_capacity(estimated_nodes),
            has_shared_actions: false,
            reach_marks: Vec::with_capacity(estimated_nodes),
            reach_epoch: 0,
            reach_stack: Vec::with_capacity(16),
            topo_state: Vec::new(),
            topo_stack: Vec::new(),
            topo_order: Vec::new(),
        }
    }

    /// Number of allocated e-classes (including merged aliases).
    #[inline]
    pub(crate) fn class_count(&self) -> usize {
        self.parent.len()
    }

    /// Number of allocated e-nodes in the graph.
    #[inline]
    pub(crate) fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Returns `true` iff no e-classes have been unioned.
    #[inline]
    pub(crate) fn all_canonical(&self) -> bool {
        self.parent
            .iter()
            .enumerate()
            .all(|(idx, &par)| par as usize == idx)
    }

    /// Canonical representative of `id` with path compression.
    #[inline]
    pub(crate) fn find(&mut self, id: EClassId) -> EClassId {
        let mut cur = id.0;
        while self.parent[cur as usize] != cur {
            cur = self.parent[cur as usize];
        }
        let root = cur;
        let mut walk = id.0;
        while self.parent[walk as usize] != root {
            let next = self.parent[walk as usize];
            self.parent[walk as usize] = root;
            walk = next;
        }
        EClassId(root)
    }

    /// Read-only canonical representative lookup (without path compression).
    #[inline]
    pub(crate) fn find_const(&self, id: EClassId) -> EClassId {
        let mut cur = id.0;
        while self.parent[cur as usize] != cur {
            cur = self.parent[cur as usize];
        }
        EClassId(cur)
    }

    #[inline]
    pub(crate) fn is_canonical(&self, id: EClassId) -> bool {
        self.parent[id.0 as usize] == id.0
    }

    #[inline]
    pub(crate) fn node(&self, id: ENodeId) -> ENode {
        self.nodes[id.0 as usize]
    }

    #[inline]
    pub(crate) fn class_nodes(&self, id: EClassId) -> &[ENodeId] {
        let root = self.find_const(id);
        self.class_nodes[root.0 as usize].as_slice()
    }

    #[inline]
    pub(crate) fn const_val(&self, id: EClassId) -> Option<u64> {
        let root = self.find_const(id);
        self.const_val[root.0 as usize]
    }

    #[inline]
    pub(crate) fn is_vec_zero(&self, id: EClassId) -> bool {
        let root = self.find_const(id);
        self.is_vec_zero[root.0 as usize]
    }

    #[inline]
    pub(crate) fn value_range(&self, id: EClassId) -> Option<ValueRange> {
        let root = self.find_const(id);
        self.value_range[root.0 as usize]
    }

    /// Returns the proved `ValueRange` for `id` only when its associated vector
    /// lane width is compatible with `expected` (or when `id` is known all-zero).
    #[inline]
    pub(crate) fn value_range_for_lane(
        &self,
        id: EClassId,
        expected: VectorLaneWidth,
    ) -> Option<ValueRange> {
        let root = self.find_const(id).0 as usize;
        if self.is_vec_zero[root] {
            return ValueRange::new(0, 0);
        }
        if self.value_range_lane[root].compatible_with(expected) {
            self.value_range[root]
        } else {
            None
        }
    }

    fn class_known_span(&self, root: usize) -> Option<i128> {
        let mut known_span: Option<i128> = None;
        for &node_id in self.class_nodes[root].as_slice() {
            if let Some(span) = self.nodes[node_id.0 as usize].lane_max_span() {
                known_span = Some(known_span.map_or(span, |prior| prior.min(span)));
            }
        }
        known_span
    }

    /// Refine the proved bounds without dropping a wrapped representation.
    pub(crate) fn refine_value_range(&mut self, id: EClassId, range: ValueRange) {
        self.refine_value_range_with_lane(id, range, VectorLaneWidth::Any);
    }

    /// Refine the proved bounds along with their vector lane-width tag.
    pub(crate) fn refine_value_range_with_lane(
        &mut self,
        id: EClassId,
        range: ValueRange,
        lane: VectorLaneWidth,
    ) {
        let root = self.find(id).0 as usize;
        let fallback_span = self.class_known_span(root);
        let (merged_range, merged_lane) = merge_lane_tagged_range(
            self.value_range[root],
            self.value_range_lane[root],
            range,
            lane,
            fallback_span,
        );
        self.value_range[root] = merged_range;
        self.value_range_lane[root] = merged_lane;
    }

    /// Inserts `node` into the e-graph (hash-consed) and returns its canonical `EClassId`.
    pub(crate) fn add(&mut self, node: ENode) -> EClassId {
        let canon = node.canonicalize(|c| self.find(c));
        let hash = canon.fast_hash();
        if let Some(existing_node) = self.hashcons.lookup_with_hash(&canon, hash, &self.nodes) {
            return self.find(self.node_class[existing_node.0 as usize]);
        }
        let class_id = EClassId(self.parent.len() as u32);
        let node_id = ENodeId(self.nodes.len() as u32);
        let const_val = if let ENode::Const(c) = canon {
            Some(c)
        } else {
            None
        };
        let is_vec_zero = matches!(canon, ENode::VecZero);
        let (derived_range, derived_lane) = match self.derive_node_range(&canon) {
            Some((r, lane)) => (Some(r), lane),
            None => (None, VectorLaneWidth::Any),
        };

        self.nodes.push(canon);
        self.node_class.push(class_id);
        self.parent.push(class_id.0);
        self.class_nodes.push(ClassNodes::single(node_id));
        self.const_val.push(const_val);
        self.is_vec_zero.push(is_vec_zero);
        self.value_range.push(derived_range);
        self.value_range_lane.push(derived_lane);
        self.hashcons.insert_with_hash(node_id, hash, &self.nodes);
        class_id
    }

    /// Adds an equivalent alternative `node` directly into `target_class` if it
    /// does not introduce a cycle (`target_class` must not be reachable from
    /// any child of `node`).
    ///
    /// Returns `true` if a new node was added or a merge occurred.
    pub(crate) fn add_equivalent(&mut self, target_class: EClassId, node: ENode) -> bool {
        let target = self.find(target_class);
        let canon = node.canonicalize(|c| self.find(c));

        // O(1) fast path: during saturation most rewrites rediscover an e-node
        // already present in `target`, so skip the O(V+E) acyclicity DFS.
        let hash = canon.fast_hash();
        let existing = self.hashcons.lookup_with_hash(&canon, hash, &self.nodes);
        let existing_class =
            existing.map(|existing_node| self.find(self.node_class[existing_node.0 as usize]));
        if existing_class == Some(target) {
            return false;
        }

        // Guard acyclicity: no child of `canon` may reach `target` (single multi-source DFS).
        let (children, arity) = canon.children();
        if arity > 0 && self.any_reaches_target(&children[..arity], target) {
            return false;
        }

        if let Some(existing_class) = existing_class {
            if !self.has_shared_actions {
                return self.union_acyclic(target, existing_class);
            }
            // Rebuild can leave a congruent spelling in two distinct
            // classes. Rediscovering a member of the target is a no-op,
            // not a reason to coalesce its checked result with another.
            if self.class_nodes[target.0 as usize]
                .as_slice()
                .iter()
                .any(|node| {
                    self.nodes[node.0 as usize].canonicalize(|child| self.find_const(child))
                        == canon
                })
            {
                return false;
            }
            // A new spelling (for example AddImm after Add) can belong to
            // both owners too. Keep the alternative without merging two
            // classes which already share a canonical expression.
            if !self.class_nodes[target.0 as usize]
                .as_slice()
                .iter()
                .any(|&member| {
                    let expression = self.node(member);
                    self.class_nodes[existing_class.0 as usize]
                        .as_slice()
                        .iter()
                        .any(|&other| self.node(other) == expression)
                })
            {
                return self.union_acyclic(target, existing_class);
            }
        }

        let node_id = ENodeId(self.nodes.len() as u32);
        self.nodes.push(canon);
        self.node_class.push(target);
        self.class_nodes[target.0 as usize].push(node_id);
        if let ENode::Const(c) = canon {
            self.const_val[target.0 as usize] = Some(c);
        }
        if matches!(canon, ENode::VecZero) {
            self.is_vec_zero[target.0 as usize] = true;
        }
        if let Some((r, lane)) = self.derive_node_range(&canon) {
            self.refine_value_range_with_lane(target, r, lane);
        }
        if existing.is_none() {
            self.hashcons.insert_with_hash(node_id, hash, &self.nodes);
        }
        true
    }

    /// Merges `a` and `b` while preserving strict acyclicity.
    ///
    /// When `a` reaches `b` (for example `Add(x, 0) -> x`, `Zext(x, 8) -> x`,
    /// or `Not(Not(x)) -> x`), `a` collapses into the simpler ancestor `b` and
    /// any wrapper nodes in `a` that depend on `b` (or `a`) are dropped so no
    /// self-cycle can ever enter the e-class DAG.
    pub(crate) fn union_acyclic(&mut self, a: EClassId, b: EClassId) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return false;
        }
        let a_reaches_b = self.reaches_either(ra, rb, None);
        let b_reaches_a = self.reaches_either(rb, ra, None);
        if a_reaches_b && b_reaches_a {
            return false;
        }
        let (keep, drop, filter_cyclic) = if a_reaches_b {
            (rb, ra, true)
        } else if b_reaches_a {
            (ra, rb, true)
        } else if ra.0 < rb.0 {
            (ra, rb, false)
        } else {
            (rb, ra, false)
        };

        let dropped_nodes = std::mem::take(&mut self.class_nodes[drop.0 as usize]);
        if !filter_cyclic {
            for &node_id in dropped_nodes.as_slice() {
                self.node_class[node_id.0 as usize] = keep;
            }
            self.class_nodes[keep.0 as usize].extend_from_slice(dropped_nodes.as_slice());
        } else {
            for &node_id in dropped_nodes.as_slice() {
                let (children, arity) = self.nodes[node_id.0 as usize].children();
                let would_cycle = children[..arity]
                    .iter()
                    .any(|&child_class| self.reaches_either(child_class, keep, Some(drop)));
                if would_cycle {
                    continue;
                }
                self.node_class[node_id.0 as usize] = keep;
                self.class_nodes[keep.0 as usize].push(node_id);
            }
        }

        self.parent[drop.0 as usize] = keep.0;
        if self.const_val[keep.0 as usize].is_none() {
            self.const_val[keep.0 as usize] = self.const_val[drop.0 as usize];
        }
        if self.is_vec_zero[drop.0 as usize] {
            self.is_vec_zero[keep.0 as usize] = true;
        }
        if let Some(r) = self.value_range[drop.0 as usize] {
            let lane = self.value_range_lane[drop.0 as usize];
            self.refine_value_range_with_lane(keep, r, lane);
        }
        true
    }

    /// Canonicalizes all stored e-nodes after union-find merges and rebuilds
    /// the hash-cons table. Prune self-references and duplicates within
    /// each class. Equal children do not transfer the parent's obligations.
    pub(crate) fn rebuild(&mut self) {
        self.hashcons.clear();
        self.has_shared_actions = false;
        let n_classes = self.parent.len();
        for class_index in 0..n_classes {
            if self.parent[class_index] != class_index as u32 {
                continue;
            }
            let class_id = EClassId(class_index as u32);
            let node_count = self.class_nodes[class_index].len();
            let mut write_index = 0usize;
            for read_index in 0..node_count {
                let node_id = self.class_nodes[class_index].as_slice()[read_index];
                let canon = self.nodes[node_id.0 as usize].canonicalize(|id| self.find_const(id));
                let (children, arity) = canon.children();
                if children[..arity].contains(&class_id) {
                    continue;
                }
                self.nodes[node_id.0 as usize] = canon;
                self.node_class[node_id.0 as usize] = class_id;
                if let Some(existing) = self.hashcons.insert_if_absent(node_id, &self.nodes) {
                    // A different owner can need the same expression for
                    // its own demanded output and exact arithmetic proof.
                    // Only this uncommon cross-class case needs a local scan.
                    if self.node_class[existing.0 as usize] == class_id
                        || self.class_nodes[class_index].as_slice()[..write_index]
                            .iter()
                            .any(|prior| self.nodes[prior.0 as usize] == canon)
                    {
                        continue;
                    }
                    self.has_shared_actions = true;
                }
                self.class_nodes[class_index].set(write_index, node_id);
                write_index += 1;
            }
            self.class_nodes[class_index].truncate(write_index);
        }
        // Re-derive sound intervals after union-find merges using hoisted scratch
        // buffers so newly refined child ranges propagate without fresh allocations.
        let mut topo_state = std::mem::take(&mut self.topo_state);
        let mut topo_stack = std::mem::take(&mut self.topo_stack);
        let mut topo_order = std::mem::take(&mut self.topo_order);
        self.topological_order_into(&mut topo_state, &mut topo_stack, &mut topo_order);
        for &class_id in &topo_order {
            let root = class_id.0 as usize;
            let mut merged = self.value_range[root];
            let mut merged_lane = self.value_range_lane[root];
            let fallback_span = self.class_known_span(root);
            for &node_id in self.class_nodes[root].as_slice() {
                let node = self.nodes[node_id.0 as usize];
                if let Some((r, lane)) = self.derive_node_range(&node) {
                    (merged, merged_lane) =
                        merge_lane_tagged_range(merged, merged_lane, r, lane, fallback_span);
                }
            }
            self.value_range[root] = merged;
            self.value_range_lane[root] = merged_lane;
        }
        self.topo_state = topo_state;
        self.topo_stack = topo_stack;
        self.topo_order = topo_order;
    }

    /// Advances the generation stamp on `reach_marks`, resizing and clearing
    /// only on first growth or `u32` wraparound.
    #[inline]
    fn next_reach_epoch(&mut self) -> u32 {
        let n = self.parent.len();
        if self.reach_marks.len() < n {
            self.reach_marks.resize(n, 0);
        }
        self.reach_epoch = self.reach_epoch.wrapping_add(1);
        if self.reach_epoch == 0 {
            self.reach_marks.fill(0);
            self.reach_epoch = 1;
        }
        self.reach_epoch
    }

    /// Runs the generation-stamped DFS already seeded in `self.reach_stack`.
    fn run_reach_dfs(&mut self, epoch: u32, target1: EClassId, target2: Option<EClassId>) -> bool {
        while let Some(cur) = self.reach_stack.pop() {
            for &nid in self.class_nodes[cur.0 as usize].as_slice() {
                let (children, arity) = self.nodes[nid.0 as usize].children();
                for &child in &children[..arity] {
                    let c = self.find_const(child);
                    if c == target1 || target2 == Some(c) {
                        return true;
                    }
                    let mark = &mut self.reach_marks[c.0 as usize];
                    if *mark != epoch {
                        *mark = epoch;
                        self.reach_stack.push(c);
                    }
                }
            }
        }
        false
    }

    /// Returns `true` if `target1` (or `target2`, if `Some`) is reachable from
    /// `start` through child edges, using reusable generation-stamped scratch.
    fn reaches_either(
        &mut self,
        start: EClassId,
        target1: EClassId,
        target2: Option<EClassId>,
    ) -> bool {
        let start = self.find_const(start);
        let target1 = self.find_const(target1);
        let target2 = target2.map(|t| self.find_const(t));
        if start == target1 || target2 == Some(start) {
            return true;
        }
        let epoch = self.next_reach_epoch();
        self.reach_stack.clear();
        self.reach_marks[start.0 as usize] = epoch;
        self.reach_stack.push(start);
        self.run_reach_dfs(epoch, target1, target2)
    }

    /// Multi-source DFS checking whether any class in `starts` reaches `target`
    /// in a single generation epoch.
    fn any_reaches_target(&mut self, starts: &[EClassId], target: EClassId) -> bool {
        let target = self.find_const(target);
        for &s in starts {
            if self.find_const(s) == target {
                return true;
            }
        }
        let epoch = self.next_reach_epoch();
        self.reach_stack.clear();
        for &s in starts {
            let c = self.find_const(s);
            let mark = &mut self.reach_marks[c.0 as usize];
            if *mark != epoch {
                *mark = epoch;
                self.reach_stack.push(c);
            }
        }
        self.run_reach_dfs(epoch, target, None)
    }

    /// Computes a bottom-up topological order of all canonical e-classes
    /// (children always appear before parents).
    #[cfg(any(test, feature = "dag-profile"))]
    pub(crate) fn topological_order(&self) -> Vec<EClassId> {
        let n = self.parent.len();
        let mut state = Vec::with_capacity(n);
        let mut stack = Vec::with_capacity(n);
        let mut order = Vec::with_capacity(n);
        self.topological_order_into(&mut state, &mut stack, &mut order);
        order
    }

    /// Computes a bottom-up topological order into caller-owned scratch buffers,
    /// avoiding repeated `Vec` allocations across saturation rounds.
    pub(crate) fn topological_order_into(
        &self,
        state: &mut Vec<u8>,
        stack: &mut Vec<(EClassId, usize)>,
        order: &mut Vec<EClassId>,
    ) {
        let n = self.parent.len();
        state.clear();
        state.resize(n, 0u8); // 0 = unvisited, 1 = visiting, 2 = done
        stack.clear();
        order.clear();

        for c in 0..n {
            if self.parent[c] != c as u32 || state[c] != 0 {
                continue;
            }
            state[c] = 1;
            stack.push((EClassId(c as u32), 0));
            while let Some((cur, idx)) = stack.last_mut() {
                let cur_id = *cur;
                let nodes = self.class_nodes[cur_id.0 as usize].as_slice();
                if *idx >= nodes.len() {
                    state[cur_id.0 as usize] = 2;
                    order.push(cur_id);
                    stack.pop();
                    continue;
                }
                let nid = nodes[*idx];
                let (children, arity) = self.nodes[nid.0 as usize].children();
                // Descend one edge at a time. A sibling may depend on this
                // child, so marking all siblings visiting can place a consumer
                // before its input. Each node has at most three children.
                if let Some(child) = children[..arity]
                    .iter()
                    .map(|&child| self.find_const(child))
                    .find(|child| state[child.0 as usize] == 0)
                {
                    state[child.0 as usize] = 1;
                    stack.push((child, 0));
                } else {
                    *idx += 1;
                }
            }
        }
    }

    /// Sound interval transfer for newly constructed nodes, returning `(range, lane_width)`.
    fn derive_node_range(&self, node: &ENode) -> Option<(ValueRange, VectorLaneWidth)> {
        let scalar = |range: Option<ValueRange>| range.map(|r| (r, VectorLaneWidth::Any));
        let lane16 = |range: Option<ValueRange>| range.map(|r| (r, VectorLaneWidth::Lane16));
        let lane32 = |range: Option<ValueRange>| range.map(|r| (r, VectorLaneWidth::Lane32));
        match *node {
            ENode::Const(c) => scalar(ValueRange::new(i128::from(c), i128::from(c))),
            ENode::ExtractBits(input, shift, width) => {
                scalar(extracted_range(self.value_range(input), shift, width))
            }
            ENode::AndMask(input, width) => scalar(low_bits_range(self.value_range(input), width)),
            ENode::Zext(input, width) if valid_extension_width(width) => {
                scalar(low_bits_range(self.value_range(input), width))
            }
            ENode::Sext(_, bits) if valid_extension_width(bits) => {
                let half = 1i128 << (bits - 1);
                scalar(ValueRange::new(-half, half - 1))
            }
            ENode::ShrUImm(a, s) if (1..=63).contains(&s) => {
                let max_shifted = i128::from(u64::MAX >> s);
                if let Some(r) = self.value_range(a)
                    && r.min >= 0
                    && r.max <= i128::from(u64::MAX)
                {
                    scalar(ValueRange::new(r.min >> s, r.max >> s))
                } else {
                    scalar(ValueRange::new(0, max_shifted))
                }
            }
            ENode::ShrSImm(a, s) if (1..=63).contains(&s) => {
                if let Some(r) = self.value_range(a)
                    && r.min >= i128::from(i64::MIN)
                    && r.max <= i128::from(i64::MAX)
                {
                    scalar(ValueRange::new(
                        i128::from((r.min as i64) >> s),
                        i128::from((r.max as i64) >> s),
                    ))
                } else {
                    None
                }
            }
            ENode::Select {
                transform: Some(_), ..
            } => None,
            ENode::Select {
                true_val,
                false_val,
                ..
            } => {
                if let (Some(rt), Some(rf)) =
                    (self.value_range(true_val), self.value_range(false_val))
                {
                    scalar(ValueRange::new(rt.min.min(rf.min), rt.max.max(rf.max)))
                } else {
                    None
                }
            }
            ENode::MaterializeBool(_) => scalar(ValueRange::new(0, 1)),
            ENode::Add(a, b) => {
                let (ra, rb) = (self.value_range(a)?, self.value_range(b)?);
                let lo = ra.min.checked_add(rb.min)?;
                let hi = ra.max.checked_add(rb.max)?;
                let fits_i64 = lo >= i128::from(i64::MIN) && hi <= i128::from(i64::MAX);
                let fits_u64 = lo >= 0 && hi <= i128::from(u64::MAX);
                scalar(
                    (fits_i64 || fits_u64)
                        .then(|| ValueRange::new(lo, hi))
                        .flatten(),
                )
            }
            ENode::Sub(a, b) => {
                let (ra, rb) = (self.value_range(a)?, self.value_range(b)?);
                let lo = ra.min.checked_sub(rb.max)?;
                let hi = ra.max.checked_sub(rb.min)?;
                let fits_i64 = lo >= i128::from(i64::MIN) && hi <= i128::from(i64::MAX);
                let fits_u64 = lo >= 0 && hi <= i128::from(u64::MAX);
                scalar(
                    (fits_i64 || fits_u64)
                        .then(|| ValueRange::new(lo, hi))
                        .flatten(),
                )
            }
            ENode::Mul(a, b) => {
                let (ra, rb) = (self.value_range(a)?, self.value_range(b)?);
                let p1 = ra.min.checked_mul(rb.min)?;
                let p2 = ra.min.checked_mul(rb.max)?;
                let p3 = ra.max.checked_mul(rb.min)?;
                let p4 = ra.max.checked_mul(rb.max)?;
                let lo = p1.min(p2).min(p3).min(p4);
                let hi = p1.max(p2).max(p3).max(p4);
                let fits_i64 = lo >= i128::from(i64::MIN) && hi <= i128::from(i64::MAX);
                let fits_u64 = lo >= 0 && hi <= i128::from(u64::MAX);
                scalar(
                    (fits_i64 || fits_u64)
                        .then(|| ValueRange::new(lo, hi))
                        .flatten(),
                )
            }
            ENode::And(a, b) => {
                let u64_carrier = ValueRange {
                    min: 0,
                    max: i128::from(u64::MAX),
                };
                scalar(match (self.value_range(a), self.value_range(b)) {
                    (Some(ra), Some(rb)) if ra.min >= 0 || rb.min >= 0 => {
                        Some(ra.bitwise_and(rb, u64_carrier))
                    }
                    (Some(ra), None) if ra.min >= 0 && ra.max <= u64_carrier.max => {
                        ValueRange::new(0, ra.max)
                    }
                    (None, Some(rb)) if rb.min >= 0 && rb.max <= u64_carrier.max => {
                        ValueRange::new(0, rb.max)
                    }
                    _ => None,
                })
            }
            ENode::VecZero => scalar(ValueRange::new(0, 0)),
            ENode::VecWidenU8x8ToI16x8(_) => lane16(ValueRange::new(0, 255)),
            ENode::VecWidenLowI16x8ToI32x4(a) | ENode::VecWidenHighI16x8ToI32x4(a) => {
                let i16_carrier = ValueRange {
                    min: i128::from(i16::MIN),
                    max: i128::from(i16::MAX),
                };
                // Sign-extension reinterprets lane bits outside `i16` as negative;
                // only preserve `r` when it was proved for 16-bit lanes and fits in `i16_carrier`.
                lane32(
                    self.value_range_for_lane(a, VectorLaneWidth::Lane16)
                        .filter(|r| r.min >= i16_carrier.min && r.max <= i16_carrier.max)
                        .or(Some(i16_carrier)),
                )
            }
            ENode::VecPackI32x4PairToI16x8Sat(lo, hi) => {
                let i16_min = i128::from(i16::MIN);
                let i16_max = i128::from(i16::MAX);
                let i32_min = i128::from(i32::MIN);
                let i32_max = i128::from(i32::MAX);
                if let (Some(r_lo), Some(r_hi)) = (
                    self.value_range_for_lane(lo, VectorLaneWidth::Lane32),
                    self.value_range_for_lane(hi, VectorLaneWidth::Lane32),
                ) && r_lo.min >= i32_min
                    && r_lo.max <= i32_max
                    && r_hi.min >= i32_min
                    && r_hi.max <= i32_max
                {
                    let hull = r_lo.union(r_hi);
                    lane16(ValueRange::new(
                        hull.min.clamp(i16_min, i16_max),
                        hull.max.clamp(i16_min, i16_max),
                    ))
                } else {
                    lane16(ValueRange::new(i16_min, i16_max))
                }
            }
            ENode::VecAddU32x4(a, b) => {
                let (ra, rb) = (
                    self.value_range_for_lane(a, VectorLaneWidth::Lane32)?,
                    self.value_range_for_lane(b, VectorLaneWidth::Lane32)?,
                );
                let i32_carrier = ValueRange {
                    min: i128::from(i32::MIN),
                    max: i128::from(i32::MAX),
                };
                let lo = ra.min.checked_add(rb.min)?;
                let hi = ra.max.checked_add(rb.max)?;
                lane32(
                    (lo >= i32_carrier.min && hi <= i32_carrier.max)
                        .then(|| ValueRange::new(lo, hi))
                        .flatten(),
                )
            }
            ENode::VecSubI32x4(a, b) => {
                let (ra, rb) = (
                    self.value_range_for_lane(a, VectorLaneWidth::Lane32)?,
                    self.value_range_for_lane(b, VectorLaneWidth::Lane32)?,
                );
                let i32_carrier = ValueRange {
                    min: i128::from(i32::MIN),
                    max: i128::from(i32::MAX),
                };
                let lo = ra.min.checked_sub(rb.max)?;
                let hi = ra.max.checked_sub(rb.min)?;
                lane32(
                    (lo >= i32_carrier.min && hi <= i32_carrier.max)
                        .then(|| ValueRange::new(lo, hi))
                        .flatten(),
                )
            }
            ENode::VecMulI32x4(a, b) => {
                let (ra, rb) = (
                    self.value_range_for_lane(a, VectorLaneWidth::Lane32)?,
                    self.value_range_for_lane(b, VectorLaneWidth::Lane32)?,
                );
                let i32_carrier = ValueRange {
                    min: i128::from(i32::MIN),
                    max: i128::from(i32::MAX),
                };
                let p1 = ra.min.checked_mul(rb.min)?;
                let p2 = ra.min.checked_mul(rb.max)?;
                let p3 = ra.max.checked_mul(rb.min)?;
                let p4 = ra.max.checked_mul(rb.max)?;
                let lo = p1.min(p2).min(p3).min(p4);
                let hi = p1.max(p2).max(p3).max(p4);
                lane32(
                    (lo >= i32_carrier.min && hi <= i32_carrier.max)
                        .then(|| ValueRange::new(lo, hi))
                        .flatten(),
                )
            }
            ENode::VecMulAddI32x4 { lhs, rhs, addend } => {
                let (rl, rr, ra) = (
                    self.value_range_for_lane(lhs, VectorLaneWidth::Lane32)?,
                    self.value_range_for_lane(rhs, VectorLaneWidth::Lane32)?,
                    self.value_range_for_lane(addend, VectorLaneWidth::Lane32)?,
                );
                let i32_carrier = ValueRange {
                    min: i128::from(i32::MIN),
                    max: i128::from(i32::MAX),
                };
                let p1 = rl.min.checked_mul(rr.min)?;
                let p2 = rl.min.checked_mul(rr.max)?;
                let p3 = rl.max.checked_mul(rr.min)?;
                let p4 = rl.max.checked_mul(rr.max)?;
                let p_lo = p1.min(p2).min(p3).min(p4);
                let p_hi = p1.max(p2).max(p3).max(p4);
                let lo = p_lo.checked_add(ra.min)?;
                let hi = p_hi.checked_add(ra.max)?;
                lane32(
                    (p_lo >= i32_carrier.min
                        && p_hi <= i32_carrier.max
                        && lo >= i32_carrier.min
                        && hi <= i32_carrier.max)
                        .then(|| ValueRange::new(lo, hi))
                        .flatten(),
                )
            }
            ENode::VecSraI32x4(a, count) if (1..=31).contains(&count) => {
                let ra = self.value_range_for_lane(a, VectorLaneWidth::Lane32)?;
                if ra.min >= i128::from(i32::MIN) && ra.max <= i128::from(i32::MAX) {
                    lane32(ValueRange::new(
                        i128::from((ra.min as i32) >> count),
                        i128::from((ra.max as i32) >> count),
                    ))
                } else {
                    None
                }
            }
            ENode::VecAddI16x8(a, b) => {
                let i16_carrier = ValueRange {
                    min: i128::from(i16::MIN),
                    max: i128::from(i16::MAX),
                };
                lane16(
                    match (
                        self.value_range_for_lane(a, VectorLaneWidth::Lane16),
                        self.value_range_for_lane(b, VectorLaneWidth::Lane16),
                    ) {
                        (Some(ra), Some(rb)) => Some(ra.add_wrapping(rb, i16_carrier)),
                        _ => Some(i16_carrier),
                    },
                )
            }
            ENode::VecSubI16x8(a, b) => {
                let i16_carrier = ValueRange {
                    min: i128::from(i16::MIN),
                    max: i128::from(i16::MAX),
                };
                lane16(
                    match (
                        self.value_range_for_lane(a, VectorLaneWidth::Lane16),
                        self.value_range_for_lane(b, VectorLaneWidth::Lane16),
                    ) {
                        (Some(ra), Some(rb)) => Some(ra.sub_wrapping(rb, i16_carrier)),
                        _ => Some(i16_carrier),
                    },
                )
            }
            ENode::VecMulI16x8(a, b) => {
                let i16_carrier = ValueRange {
                    min: i128::from(i16::MIN),
                    max: i128::from(i16::MAX),
                };
                lane16(
                    match (
                        self.value_range_for_lane(a, VectorLaneWidth::Lane16),
                        self.value_range_for_lane(b, VectorLaneWidth::Lane16),
                    ) {
                        (Some(ra), Some(rb)) => Some(ra.mul_wrapping(rb, i16_carrier)),
                        _ => Some(i16_carrier),
                    },
                )
            }
            ENode::VecSatAddI16x8(a, b) => {
                let i16_carrier = ValueRange {
                    min: i128::from(i16::MIN),
                    max: i128::from(i16::MAX),
                };
                lane16(
                    match (
                        self.value_range_for_lane(a, VectorLaneWidth::Lane16),
                        self.value_range_for_lane(b, VectorLaneWidth::Lane16),
                    ) {
                        (Some(ra), Some(rb))
                            if ra.min >= i16_carrier.min
                                && ra.max <= i16_carrier.max
                                && rb.min >= i16_carrier.min
                                && rb.max <= i16_carrier.max =>
                        {
                            Some(ra.saturating_add(rb, i16_carrier))
                        }
                        _ => Some(i16_carrier),
                    },
                )
            }
            ENode::VecSatSubI16x8(a, b) => {
                let i16_carrier = ValueRange {
                    min: i128::from(i16::MIN),
                    max: i128::from(i16::MAX),
                };
                lane16(
                    match (
                        self.value_range_for_lane(a, VectorLaneWidth::Lane16),
                        self.value_range_for_lane(b, VectorLaneWidth::Lane16),
                    ) {
                        (Some(ra), Some(rb))
                            if ra.min >= i16_carrier.min
                                && ra.max <= i16_carrier.max
                                && rb.min >= i16_carrier.min
                                && rb.max <= i16_carrier.max =>
                        {
                            Some(ra.saturating_sub(rb, i16_carrier))
                        }
                        _ => Some(i16_carrier),
                    },
                )
            }
            ENode::VecSraI16x8(a, count) if (1..=16).contains(&count) => {
                let i16_carrier = ValueRange {
                    min: i128::from(i16::MIN),
                    max: i128::from(i16::MAX),
                };
                if let Some(ra) = self.value_range_for_lane(a, VectorLaneWidth::Lane16)
                    && ra.min >= i16_carrier.min
                    && ra.max <= i16_carrier.max
                {
                    let shift = count.min(15);
                    lane16(ValueRange::new(
                        i128::from((ra.min as i16) >> shift),
                        i128::from((ra.max as i16) >> shift),
                    ))
                } else {
                    lane16(Some(i16_carrier))
                }
            }
            ENode::VecMulAddI16x8 { .. } | ENode::VecMulSubI16x8 { .. } => {
                lane16(ValueRange::new(i128::from(i16::MIN), i128::from(i16::MAX)))
            }
            ENode::External(_)
            | ENode::MulImm(..)
            | ENode::AddImm(..)
            | ENode::SubImm(..)
            | ENode::AddShiftedLeft { .. }
            | ENode::ShiftedAlu { .. }
            | ENode::Madd { .. }
            | ENode::ShlImm(..)
            | ENode::Or(..)
            | ENode::Xor(..)
            | ENode::Not(_)
            | ENode::Zext(..)
            | ENode::Sext(..)
            | ENode::ShrUImm(..)
            | ENode::ShrSImm(..)
            | ENode::ExternalVec(_)
            | ENode::VecSraI16x8(..)
            | ENode::VecSraI32x4(..)
            | ENode::VecNarrowI16x8ToU8x8Sat(_)
            | ENode::VecSraNarrowI16x8ToU8x8Sat(..)
            | ENode::VecAddF32x4(..)
            | ENode::VecSubF32x4(..)
            | ENode::VecMulF32x4(..)
            | ENode::VecFmaF32x4 { .. }
            | ENode::VecAddF64x2(..)
            | ENode::VecSubF64x2(..)
            | ENode::VecMulF64x2(..)
            | ENode::VecFmaF64x2 { .. }
            | ENode::VecXorU64x2(..)
            | ENode::VecXorU32x4(..)
            | ENode::VecAndU32x4(..)
            | ENode::VecOrU32x4(..)
            | ENode::VecAndI16x8(..) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_f32_keeps_operand_order_even_for_add_and_multiply() {
        let mut graph = AeGraph::with_capacity(8);
        let left = graph.add(ENode::ExternalVec(VirtualRegisterId(0)));
        let right = graph.add(ENode::ExternalVec(VirtualRegisterId(1)));
        for operation in [ENode::VecAddF32x4, ENode::VecSubF32x4, ENode::VecMulF32x4] {
            let forward = graph.add(operation(left, right));
            let reverse = graph.add(operation(right, left));
            assert_ne!(forward, reverse);
            assert_eq!(reverse, graph.add(operation(right, left)));
        }
    }

    #[test]
    fn rebuild_keeps_one_action_per_owner_after_operands_become_equal() {
        let mut graph = AeGraph::with_capacity(8);
        let variable = graph.add(ENode::External(VirtualRegisterId(0)));
        let constant = graph.add(ENode::Const(65536));
        let copy = graph.add(ENode::External(VirtualRegisterId(1)));
        let another = graph.add(ENode::External(VirtualRegisterId(2)));
        let expression = ENode::Add(variable, constant);
        let first = graph.add(expression);
        let second = graph.add(ENode::Add(copy, variable));
        // A second spelling within the same class must still disappear.
        assert!(graph.add_equivalent(second, ENode::Add(another, variable)));
        assert!(graph.union_acyclic(copy, constant));
        assert!(graph.union_acyclic(another, constant));
        for _ in 0..3 {
            graph.rebuild();
            for owner in [first, second] {
                assert_eq!(graph.find_const(owner), owner);
                let [action] = graph.class_nodes(owner) else {
                    panic!("each distinct root needs exactly one action");
                };
                assert_eq!(graph.node(*action), expression);
                assert_eq!(graph.node_class[action.0 as usize], owner);
                assert!(!graph.add_equivalent(owner, expression));
            }
            assert_eq!(graph.add(expression), first);
        }
        let immediate = ENode::AddImm(variable, 65536);
        assert!(graph.add_equivalent(first, immediate));
        assert!(graph.add_equivalent(second, immediate));
        graph.rebuild();
        for owner in [first, second] {
            assert_eq!(graph.find_const(owner), owner);
            assert_eq!(graph.class_nodes(owner).len(), 2);
            assert!(!graph.add_equivalent(owner, immediate));
        }
    }

    #[test]
    fn new_alternative_visits_a_shared_input_before_its_sibling() {
        let mut graph = AeGraph::with_capacity(4);
        let root = graph.add(ENode::Const(3));
        let input = graph.add(ENode::Const(1));
        let double = graph.add(ENode::ShlImm(input, 1));
        assert!(graph.add_equivalent(root, ENode::Add(input, double)));
        assert_eq!(graph.topological_order(), [input, double, root]);
    }

    #[test]
    fn inline_class_nodes_fit_vec_size_and_spill_and_compact_cleanly() {
        assert_eq!(
            std::mem::size_of::<ClassNodes>(),
            std::mem::size_of::<Vec<ENodeId>>()
        );
        let mut nodes = ClassNodes::single(ENodeId(10));
        assert_eq!(nodes.as_slice(), &[ENodeId(10)]);
        nodes.extend_from_slice(&[ENodeId(20), ENodeId(30)]);
        nodes.push(ENodeId(40));
        assert!(matches!(nodes, ClassNodes::Inline { len: 4, .. }));
        assert_eq!(
            nodes.as_slice(),
            &[ENodeId(10), ENodeId(20), ENodeId(30), ENodeId(40)]
        );
        nodes.push(ENodeId(50));
        assert!(matches!(nodes, ClassNodes::Spill(_)));
        nodes.set(1, ENodeId(99));
        nodes.truncate(3);
        assert_eq!(nodes.as_slice(), &[ENodeId(10), ENodeId(99), ENodeId(30)]);
    }

    #[test]
    fn add_equivalent_skips_dfs_for_existing_member_and_preserves_cycle_guard() {
        let mut graph = AeGraph::with_capacity(8);
        let input = graph.add(ENode::External(VirtualRegisterId(1)));
        let zero = graph.add(ENode::Const(0));
        let sum = graph.add(ENode::Add(input, zero));
        let other = graph.add(ENode::External(VirtualRegisterId(2)));

        // Re-adding an already-present canonical node to its own class must return
        // false in O(1) without advancing `reach_epoch` (no acyclicity DFS).
        let epoch_before = graph.reach_epoch;
        assert!(!graph.add_equivalent(sum, ENode::Add(zero, input)));
        assert_eq!(graph.reach_epoch, epoch_before);

        // Adding a node that already exists in another class (`sum`) whose child
        // reaches `target` (`input`) must still be rejected without merging.
        assert!(!graph.add_equivalent(input, ENode::Add(input, zero)));
        assert_ne!(graph.find(input), graph.find(sum));

        // Adding an existing node from an acyclic sibling class (`sum`) into an
        // unrelated class (`other`) must still merge the two classes.
        assert!(graph.add_equivalent(other, ENode::Add(input, zero)));
        assert_eq!(graph.find(other), graph.find(sum));
    }

    #[test]
    fn signed_simd_range_transfers_widen_when_inputs_exceed_signed_lane_carrier() {
        let i16_full = ValueRange::new(i128::from(i16::MIN), i128::from(i16::MAX)).unwrap();
        let mut graph = AeGraph::with_capacity(16);

        // Unsigned u16 lanes `[0, 40_000]` include negative i16 bit patterns when sign-extended.
        let unsigned_u16 = graph.add(ENode::ExternalVec(VirtualRegisterId(0)));
        graph.refine_value_range(unsigned_u16, ValueRange::new(0, 40_000).unwrap());
        let widened_low = graph.add(ENode::VecWidenLowI16x8ToI32x4(unsigned_u16));
        let widened_high = graph.add(ENode::VecWidenHighI16x8ToI32x4(unsigned_u16));
        assert_eq!(graph.value_range(widened_low), Some(i16_full));
        assert_eq!(graph.value_range(widened_high), Some(i16_full));

        // Unsigned u32 lanes `[0, 3_000_000_000]` reinterpret as negative i32 and saturate to i16::MIN.
        let unsigned_u32 = graph.add(ENode::ExternalVec(VirtualRegisterId(1)));
        graph.refine_value_range(unsigned_u32, ValueRange::new(0, 3_000_000_000).unwrap());
        let packed = graph.add(ENode::VecPackI32x4PairToI16x8Sat(
            unsigned_u32,
            unsigned_u32,
        ));
        assert_eq!(graph.value_range(packed), Some(i16_full));

        // Out-of-i16 saturating add/sub operands must widen instead of clamping unsigned values.
        let zero = graph.add(ENode::VecZero);
        let sat_add = graph.add(ENode::VecSatAddI16x8(unsigned_u16, zero));
        let sat_sub = graph.add(ENode::VecSatSubI16x8(unsigned_u16, zero));
        assert_eq!(graph.value_range(sat_add), Some(i16_full));
        assert_eq!(graph.value_range(sat_sub), Some(i16_full));

        // Narrow-lane refinement must not intersect signed [-1, 1] with unsigned [0, 65535].
        let signed_i16 = ValueRange::new(-1, 1).unwrap();
        let unsigned_u16_full = ValueRange::new(0, i128::from(u16::MAX)).unwrap();
        assert_eq!(
            refine_unknown_vector_lane_range(signed_i16, unsigned_u16_full),
            signed_i16
        );
        let vec_class = graph.add(ENode::VecAddI16x8(unsigned_u16, zero));
        graph.refine_value_range(vec_class, signed_i16);
        graph.refine_value_range(vec_class, unsigned_u16_full);
        assert_eq!(graph.value_range(vec_class), Some(signed_i16));
    }

    #[test]
    fn vector_ranges_reject_cross_lane_width_reinterpretation() {
        let i16_full = ValueRange::new(i128::from(i16::MIN), i128::from(i16::MAX)).unwrap();
        let i32_full = ValueRange::new(i128::from(i32::MIN), i128::from(i32::MAX)).unwrap();
        let mut graph = AeGraph::with_capacity(24);
        let raw_bytes = graph.add(ENode::ExternalVec(VirtualRegisterId(0)));
        let zero = graph.add(ENode::VecZero);

        // `VecWidenU8x8ToI16x8` proves `[0, 255]` at 16-bit lane width (`Lane16`).
        let widened_i16 = graph.add(ENode::VecWidenU8x8ToI16x8(raw_bytes));
        assert_eq!(
            graph.value_range_for_lane(widened_i16, VectorLaneWidth::Lane16),
            ValueRange::new(0, 255)
        );
        assert_eq!(
            graph.value_range_for_lane(widened_i16, VectorLaneWidth::Lane32),
            None
        );

        // Reinterpreting `i16x8` lanes `[0, 255]` as `i32x4` must NOT preserve `[0, 255]`:
        // adjacent `[1, 1]` i16 lanes form `0x0001_0001 = 65537i32`, which saturates to 32767.
        let packed_cross_width =
            graph.add(ENode::VecPackI32x4PairToI16x8Sat(widened_i16, widened_i16));
        assert_eq!(
            graph.value_range_for_lane(packed_cross_width, VectorLaneWidth::Lane16),
            Some(i16_full)
        );
        let added_as_u32 = graph.add(ENode::VecAddU32x4(widened_i16, widened_i16));
        assert_eq!(
            graph.value_range_for_lane(added_as_u32, VectorLaneWidth::Lane32),
            None
        );

        // Reverse direction: `i32x4` lanes `[0, 255]` reinterpreted as `i16x8` must not
        // propagate the 32-bit bound into 16-bit arithmetic.
        let widened_i32 = graph.add(ENode::VecWidenLowI16x8ToI32x4(widened_i16));
        assert_eq!(
            graph.value_range_for_lane(widened_i32, VectorLaneWidth::Lane32),
            ValueRange::new(0, 255)
        );
        assert_eq!(
            graph.value_range_for_lane(widened_i32, VectorLaneWidth::Lane16),
            None
        );
        let added_as_i16 = graph.add(ENode::VecAddI16x8(widened_i32, widened_i32));
        assert_eq!(
            graph.value_range_for_lane(added_as_i16, VectorLaneWidth::Lane16),
            Some(i16_full)
        );

        // Matching lane widths and `VecZero` (`Any`) still propagate exact tight ranges.
        let matched_i16_sum = graph.add(ENode::VecAddI16x8(widened_i16, zero));
        assert_eq!(
            graph.value_range_for_lane(matched_i16_sum, VectorLaneWidth::Lane16),
            ValueRange::new(0, 255)
        );
        let matched_i32_sum = graph.add(ENode::VecAddU32x4(widened_i32, zero));
        assert_eq!(
            graph.value_range_for_lane(matched_i32_sum, VectorLaneWidth::Lane32),
            ValueRange::new(0, 255)
        );
        let matched_packed = graph.add(ENode::VecPackI32x4PairToI16x8Sat(
            matched_i32_sum,
            matched_i32_sum,
        ));
        assert_eq!(
            graph.value_range_for_lane(matched_packed, VectorLaneWidth::Lane16),
            ValueRange::new(0, 255)
        );
        let sra_cross_width = graph.add(ENode::VecSraI32x4(widened_i16, 1));
        assert_eq!(
            graph.value_range_for_lane(sra_cross_width, VectorLaneWidth::Lane32),
            None
        );
        let full_i32_input = graph.add(ENode::ExternalVec(VirtualRegisterId(1)));
        graph.refine_value_range_with_lane(full_i32_input, i32_full, VectorLaneWidth::Lane32);
        let sra_matched = graph.add(ENode::VecSraI32x4(full_i32_input, 1));
        assert_eq!(
            graph.value_range_for_lane(sra_matched, VectorLaneWidth::Lane32),
            ValueRange::new(i128::from(i32::MIN >> 1), i128::from(i32::MAX >> 1))
        );
    }

    #[test]
    fn packed_fp_f64_and_fma_preserve_operand_order_for_nan_payloads() {
        let mut graph = AeGraph::with_capacity(16);
        let left = graph.add(ENode::ExternalVec(VirtualRegisterId(0)));
        let right = graph.add(ENode::ExternalVec(VirtualRegisterId(1)));
        let acc = graph.add(ENode::ExternalVec(VirtualRegisterId(2)));

        for operation in [ENode::VecAddF64x2, ENode::VecSubF64x2, ENode::VecMulF64x2] {
            let forward = graph.add(operation(left, right));
            let reverse = graph.add(operation(right, left));
            assert_ne!(forward, reverse, "f64 op must keep NaN operand order");
            assert_eq!(reverse, graph.add(operation(right, left)));
        }

        let fma32_fwd = graph.add(ENode::VecFmaF32x4 {
            lhs: left,
            rhs: right,
            acc,
        });
        let fma32_rev = graph.add(ENode::VecFmaF32x4 {
            lhs: right,
            rhs: left,
            acc,
        });
        assert_ne!(
            fma32_fwd, fma32_rev,
            "f32x4 FMA must keep NaN operand order"
        );
        assert_eq!(
            fma32_rev,
            graph.add(ENode::VecFmaF32x4 {
                lhs: right,
                rhs: left,
                acc,
            })
        );

        let fma64_fwd = graph.add(ENode::VecFmaF64x2 {
            lhs: left,
            rhs: right,
            acc,
        });
        let fma64_rev = graph.add(ENode::VecFmaF64x2 {
            lhs: right,
            rhs: left,
            acc,
        });
        assert_ne!(
            fma64_fwd, fma64_rev,
            "f64x2 FMA must keep NaN operand order"
        );
        assert_eq!(
            fma64_rev,
            graph.add(ENode::VecFmaF64x2 {
                lhs: right,
                rhs: left,
                acc,
            })
        );
    }
}
