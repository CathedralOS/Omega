// Plans x86-64 SSE/AVX2/AVX-512 register width and instruction mappings for a `VectorizableLoop` and schedules destructive two-address SSE operands.

use super::*;
use selected_instructions::{
    PackedDifferenceOp,
    instructions::{SseIntegerOp, SseUnaryOp},
};
use target::{X86FeatureSet, X86TargetFeature};

pub(super) fn plan(
    candidate: &VectorizableLoop,
    features: X86FeatureSet,
    memory: VectorMemory,
    xmm: RegisterClassId,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Option<(VectorMemory, RegisterClassId)> {
    let keys = constraints;
    let has_reduce = matches!(candidate.output, LoopOutput::Reduce(_));
    let reduce_mul = matches!(
        candidate.output,
        LoopOutput::Reduce(sum) if sum.multiplier.is_some()
    );
    let mut needs_sse4_1 = reduce_mul || candidate.widening;
    let mut needs_ssse3 = false;
    let mut needs_avx_128 = false;
    let mut has_f32_splat = false;
    let mut has_select = false;
    let mut avx2_select_legal = true;
    for node in &candidate.dag {
        match *node {
            VecDagNode::Broadcast(UniformScalar::Float32(_)) => has_f32_splat = true,
            VecDagNode::Binary {
                op:
                    VectorBinaryOp::MulI32x4
                    | VectorBinaryOp::MinU16x8
                    | VectorBinaryOp::MaxU16x8
                    | VectorBinaryOp::MinI32x4
                    | VectorBinaryOp::MaxI32x4
                    | VectorBinaryOp::MinU32x4
                    | VectorBinaryOp::MaxU32x4,
                ..
            } => needs_sse4_1 = true,
            VecDagNode::Binary {
                op: VectorBinaryOp::MinI8x16 | VectorBinaryOp::MaxI8x16,
                ..
            } => {
                needs_sse4_1 = true;
                needs_avx_128 = true;
            }
            VecDagNode::Select { compare, .. } => {
                has_select = true;
                needs_avx_128 = true;
                if compare.avx2_kind().is_none() {
                    avx2_select_legal = false;
                }
            }
            VecDagNode::Binary {
                op: VectorBinaryOp::Difference { operation, .. },
                ..
            } => match operation {
                absolute_difference::Operation::Ordered(
                    PackedDifferenceOp::AbsDiffU16x8
                    | PackedDifferenceOp::AbsDiffI32x4
                    | PackedDifferenceOp::AbsDiffU32x4,
                ) => needs_sse4_1 = true,
                absolute_difference::Operation::WrappedHalfwords
                | absolute_difference::Operation::WrappedWords => needs_ssse3 = true,
                absolute_difference::Operation::Ordered(PackedDifferenceOp::AbsDiffU8x16)
                | absolute_difference::Operation::SignedHalfwords => {}
                _ => return None,
            },
            VecDagNode::Widening(operation) => {
                if !matches!(operation, widening::Operation::Extend(..)) {
                    return None;
                }
                needs_sse4_1 = true;
            }
            VecDagNode::Broadcast(_)
            | VecDagNode::Load { .. }
            | VecDagNode::SignExtend { .. }
            | VecDagNode::Binary { .. } => {}
        }
    }
    if needs_sse4_1 && !features.contains(X86TargetFeature::Sse4_1) {
        return None;
    }
    if needs_ssse3 && !features.contains(X86TargetFeature::Ssse3) {
        return None;
    }
    if candidate.widening {
        keys.packed_load64_zero_extend_indexed?;
    }
    if let Some(narrow) = candidate.narrow {
        let NarrowConversion::Wrapping(shift) = narrow.conversion else {
            return None;
        };
        if shift.is_some() {
            keys.packed_from_gpr64_zero_extend?;
            keys.packed_binary_128_tied_left_reg?;
        }
    }
    let needs_avx512dq = candidate.dag.iter().any(|node| {
        matches!(
            node,
            VecDagNode::Select { compare, .. } if compare.zmm_operation().requires_avx512dq()
        )
    });
    // Use guarantees at the loop header. A VNNI or VL contract alone does
    // not authorize byte and word operations. Keep reductions, mixed widths
    // and unsupported expressions on their existing paths.
    if features.contains(X86TargetFeature::Avx512f)
        && (candidate.domain.elem_size() == 4 || features.contains(X86TargetFeature::Avx512bw))
        && (!needs_avx512dq || features.contains(X86TargetFeature::Avx512dq))
        && !has_reduce
        && !candidate.widening
        && candidate.narrow.is_none()
        && matches!(
            candidate.domain,
            ElementDomain::Int {
                elem_size: 1 | 2 | 4
            }
        )
        && !matches!(candidate.limit, LoopLimit::Constant(end) if end < candidate.domain.vector_lanes() * 4)
        && candidate.dag.iter().all(|node| match node {
            VecDagNode::Binary {
                op: VectorBinaryOp::Difference { operation, .. },
                ..
            } => {
                ordered_difference_ops(*operation, VectorWidth::Bits512, constraints).is_some()
                    || absolute_instruction(*operation, VectorWidth::Bits512, constraints).is_some()
            }
            VecDagNode::Binary { op: binary_op, .. } => binary_op.zmm_operation().is_some(),
            VecDagNode::Broadcast(UniformScalar::Gpr(_) | UniformScalar::Literal(_))
            | VecDagNode::SignExtend { .. }
            | VecDagNode::Select { .. } => true,
            VecDagNode::Load {
                lane_bytes,
                tap_elements,
                ..
            } => {
                *lane_bytes == candidate.domain.elem_size()
                    && tap_elements
                        .checked_mul(u32::from(*lane_bytes))
                        .is_some_and(|bytes| i32::try_from(bytes).is_ok())
            }
            VecDagNode::Widening(_) | VecDagNode::Broadcast(UniformScalar::Float32(_)) => false,
        })
        && let (Some(load), Some(store)) = (keys.packed_load_512, keys.packed_store_512)
        && let Some(row) = catalog.constraint(load)
        && let [_, output] = row.operands.as_slice()
        && keys.packed_add_f32x16.is_some()
        && keys.packed_copy_512_reg.is_some()
    {
        return Some((
            VectorMemory {
                load,
                store,
                indexed: false,
                width: VectorWidth::Bits512,
                ..memory
            },
            output.class,
        ));
    }
    let lanes = candidate.domain.vector_lanes() * 2;
    if features.contains(X86TargetFeature::Avx2)
        && (!has_select || avx2_select_legal)
        && !matches!(candidate.limit, LoopLimit::Constant(end) if end < lanes)
        && let (Some(load), Some(store)) =
            (keys.packed_load_256_indexed, keys.packed_store_256_indexed)
        && let Some(row) = catalog.constraint(load)
        && let [_, _, output] = row.operands.as_slice()
        && keys.packed_add_f32x8_reg.is_some()
        && keys.packed_sub_f32x8_reg.is_some()
        && keys.packed_mul_f32x8_reg.is_some()
        && keys.packed_copy_256_reg.is_some()
        && keys.packed_load_256.is_some()
        && (!has_f32_splat || keys.packed_splat_f32x8_reg.is_some())
        && (!candidate.widening || keys.packed_splat_f32x8_reg.is_some())
        && (!has_reduce
            || (keys.packed_materialize_zero_256.is_some()
                && keys.packed_extract_128_of_256_reg.is_some()
                && keys.packed_add_u32x4_reg.is_some()
                && keys.packed_reduce_int_reg.is_some()))
        && (candidate.narrow.is_none() || keys.packed_extract_128_of_256_reg.is_some())
    {
        let store = if candidate.narrow.is_some() {
            memory.store
        } else {
            store
        };
        return Some((
            VectorMemory {
                load,
                store,
                width: VectorWidth::Bits256,
                ..memory
            },
            output.class,
        ));
    }
    if needs_avx_128 && !features.contains(X86TargetFeature::Avx) {
        return None;
    }
    if has_select && keys.packed_bit_select_i16x8_reg.is_none() {
        return None;
    }
    keys.packed_binary_128_tied_left_reg?;
    keys.packed_copy_128_reg?;
    if has_reduce {
        keys.packed_materialize_zero?;
        keys.packed_reduce_int_reg?;
    }
    Some((memory, xmm))
}

pub(super) fn is_u8_sad(candidate: &VectorizableLoop, binary_op: VectorBinaryOp) -> bool {
    matches!(candidate.output, LoopOutput::Reduce(_))
        && matches!(
            binary_op,
            VectorBinaryOp::Difference {
                operation: absolute_difference::Operation::Ordered(
                    PackedDifferenceOp::AbsDiffU8x16
                ),
                ..
            }
        )
}

pub(super) fn widen_instruction(
    extension: widening::Extension,
    wide: bool,
    constraints: &SelectedConstraintKeys,
) -> Option<(SelectedInstructionKind, RegisterConstraintKey)> {
    use SelectedInstructionKind as Kind;
    use widening::Extension;
    if wide {
        let key = constraints.packed_splat_f32x8_reg?;
        let kind = match extension {
            Extension::UnsignedByte => Kind::PackedWidenU8x16ToI16x16Reg,
            Extension::UnsignedByteToWord => Kind::PackedWidenU8x8ToI32x8Reg,
            Extension::SignedHalfword => Kind::PackedWidenI16x8ToI32x8Reg,
        };
        return Some((kind, key));
    }
    let key = constraints.packed_copy_128_reg?;
    let operation = match extension {
        Extension::UnsignedByte => SseUnaryOp::ZeroExtendBytesToWords,
        Extension::UnsignedByteToWord => SseUnaryOp::ZeroExtendBytesToDoublewords,
        Extension::SignedHalfword => SseUnaryOp::SignExtendWordsToDoublewords,
    };
    Some((Kind::PackedSseUnary128Reg { operation }, key))
}

pub(super) fn ordered_difference_ops(
    operation: absolute_difference::Operation,
    width: VectorWidth,
    constraints: &SelectedConstraintKeys,
) -> Option<(
    (SelectedInstructionKind, RegisterConstraintKey),
    (SelectedInstructionKind, RegisterConstraintKey),
    (SelectedInstructionKind, RegisterConstraintKey),
)> {
    use SelectedInstructionKind as Kind;
    use absolute_difference::Operation;
    if width == VectorWidth::Bits512 {
        use selected_instructions::instructions::IntegerBinary512 as Binary;
        let key = constraints.packed_add_f32x16?;
        let binary = |operation| (Kind::PackedIntegerBinary512 { operation }, key);
        let (maximum, minimum, subtract) = match operation {
            Operation::Ordered(PackedDifferenceOp::AbsDiffU8x16) => (
                Binary::MaxUnsignedByte,
                Binary::MinUnsignedByte,
                Binary::SubByte,
            ),
            Operation::SignedHalfwords => (
                Binary::MaxSignedWord,
                Binary::MinSignedWord,
                Binary::SubWord,
            ),
            Operation::Ordered(PackedDifferenceOp::AbsDiffI32x4) => (
                Binary::MaxSignedDword,
                Binary::MinSignedDword,
                Binary::SubDword,
            ),
            Operation::Ordered(_) | Operation::WrappedHalfwords | Operation::WrappedWords => {
                return None;
            }
        };
        return Some((binary(maximum), binary(minimum), binary(subtract)));
    }
    if width == VectorWidth::Bits256 {
        let key = constraints.packed_add_f32x8_reg?;
        let (max, min, sub) = match operation {
            Operation::Ordered(PackedDifferenceOp::AbsDiffU8x16) => (
                Kind::PackedMaxU8x32Reg,
                Kind::PackedMinU8x32Reg,
                Kind::PackedSubU8x32Reg,
            ),
            Operation::Ordered(PackedDifferenceOp::AbsDiffU16x8) => (
                Kind::PackedMaxU16x16Reg,
                Kind::PackedMinU16x16Reg,
                Kind::PackedSubI16x16Reg,
            ),
            Operation::SignedHalfwords => (
                Kind::PackedMaxI16x16Reg,
                Kind::PackedMinI16x16Reg,
                Kind::PackedSubI16x16Reg,
            ),
            Operation::Ordered(PackedDifferenceOp::AbsDiffI32x4) => (
                Kind::PackedMaxI32x8Reg,
                Kind::PackedMinI32x8Reg,
                Kind::PackedSubI32x8Reg,
            ),
            Operation::Ordered(PackedDifferenceOp::AbsDiffU32x4) => (
                Kind::PackedMaxU32x8Reg,
                Kind::PackedMinU32x8Reg,
                Kind::PackedSubI32x8Reg,
            ),
            Operation::Ordered(_) | Operation::WrappedHalfwords | Operation::WrappedWords => {
                return None;
            }
        };
        return Some(((max, key), (min, key), (sub, key)));
    }
    let key = constraints.packed_binary_128_tied_left_reg?;
    let (max, min, sub) = match operation {
        Operation::Ordered(PackedDifferenceOp::AbsDiffU8x16) => (
            SseIntegerOp::MaxBytesUnsigned,
            SseIntegerOp::MinBytesUnsigned,
            SseIntegerOp::SubBytes,
        ),
        Operation::Ordered(PackedDifferenceOp::AbsDiffU16x8) => (
            SseIntegerOp::MaxWordsUnsigned,
            SseIntegerOp::MinWordsUnsigned,
            SseIntegerOp::SubWords,
        ),
        Operation::SignedHalfwords => (
            SseIntegerOp::MaxWordsSigned,
            SseIntegerOp::MinWordsSigned,
            SseIntegerOp::SubWords,
        ),
        Operation::Ordered(PackedDifferenceOp::AbsDiffI32x4) => (
            SseIntegerOp::MaxDoublewordsSigned,
            SseIntegerOp::MinDoublewordsSigned,
            SseIntegerOp::SubDoublewords,
        ),
        Operation::Ordered(PackedDifferenceOp::AbsDiffU32x4) => (
            SseIntegerOp::MaxDoublewordsUnsigned,
            SseIntegerOp::MinDoublewordsUnsigned,
            SseIntegerOp::SubDoublewords,
        ),
        Operation::Ordered(_) | Operation::WrappedHalfwords | Operation::WrappedWords => {
            return None;
        }
    };
    Some((
        (Kind::PackedSseBinary128Reg { operation: max }, key),
        (Kind::PackedSseBinary128Reg { operation: min }, key),
        (Kind::PackedSseBinary128Reg { operation: sub }, key),
    ))
}

pub(super) fn absolute_instruction(
    operation: absolute_difference::Operation,
    width: VectorWidth,
    constraints: &SelectedConstraintKeys,
) -> Option<(SelectedInstructionKind, RegisterConstraintKey)> {
    use SelectedInstructionKind as Kind;
    use absolute_difference::Operation;
    if width == VectorWidth::Bits512 {
        use selected_instructions::instructions::IntegerUnary512 as Unary;
        let operation = match operation {
            Operation::WrappedHalfwords => Unary::AbsWord,
            Operation::WrappedWords => Unary::AbsDword,
            Operation::Ordered(_) | Operation::SignedHalfwords => return None,
        };
        return Some((
            Kind::PackedIntegerUnary512 { operation },
            constraints.packed_copy_512_reg?,
        ));
    }
    if width == VectorWidth::Bits256 {
        let key = constraints.packed_copy_256_reg?;
        return match operation {
            Operation::WrappedHalfwords => Some((Kind::PackedAbsI16x16Reg, key)),
            Operation::WrappedWords => Some((Kind::PackedAbsI32x8Reg, key)),
            Operation::Ordered(_) | Operation::SignedHalfwords => None,
        };
    }
    let key = constraints.packed_copy_128_reg?;
    match operation {
        Operation::WrappedHalfwords => Some((
            Kind::PackedSseUnary128Reg {
                operation: SseUnaryOp::AbsWords,
            },
            key,
        )),
        Operation::WrappedWords => Some((
            Kind::PackedSseUnary128Reg {
                operation: SseUnaryOp::AbsDoublewords,
            },
            key,
        )),
        Operation::Ordered(_) | Operation::SignedHalfwords => None,
    }
}

impl VectorBinaryOp {
    fn sse_operation(self) -> Option<SseIntegerOp> {
        Some(match self {
            Self::AddU8x16 => SseIntegerOp::AddBytes,
            Self::SubU8x16 => SseIntegerOp::SubBytes,
            Self::AddI16x8 => SseIntegerOp::AddWords,
            Self::SubI16x8 => SseIntegerOp::SubWords,
            Self::MulI16x8 => SseIntegerOp::MulLowWords,
            Self::AddU32x4 => SseIntegerOp::AddDoublewords,
            Self::SubI32x4 => SseIntegerOp::SubDoublewords,
            Self::MulI32x4 => SseIntegerOp::MulLowDoublewords,
            Self::BitAndU8x16 | Self::BitAndU32x4 => SseIntegerOp::And,
            Self::BitOrU8x16 | Self::BitOrU32x4 => SseIntegerOp::Or,
            Self::BitXorU8x16 | Self::BitXorU32x4 => SseIntegerOp::Xor,
            Self::AddF32x4 => SseIntegerOp::AddFloat32,
            Self::SubF32x4 => SseIntegerOp::SubFloat32,
            Self::MulF32x4 => SseIntegerOp::MulFloat32,
            Self::Difference {
                operation: absolute_difference::Operation::WrappedHalfwords,
                ..
            } => SseIntegerOp::SubWords,
            Self::Difference {
                operation: absolute_difference::Operation::WrappedWords,
                ..
            } => SseIntegerOp::SubDoublewords,
            Self::SaturatingAddU8 => SseIntegerOp::AddBytesUnsignedSaturating,
            Self::SaturatingSubU8 => SseIntegerOp::SubBytesUnsignedSaturating,
            Self::SaturatingAddI16 => SseIntegerOp::AddWordsSignedSaturating,
            Self::SaturatingSubI16 => SseIntegerOp::SubWordsSignedSaturating,
            Self::MinU8x16 => SseIntegerOp::MinBytesUnsigned,
            Self::MaxU8x16 => SseIntegerOp::MaxBytesUnsigned,
            Self::MinI16x8 => SseIntegerOp::MinWordsSigned,
            Self::MaxI16x8 => SseIntegerOp::MaxWordsSigned,
            Self::MinU16x8 => SseIntegerOp::MinWordsUnsigned,
            Self::MaxU16x8 => SseIntegerOp::MaxWordsUnsigned,
            Self::MinI32x4 => SseIntegerOp::MinDoublewordsSigned,
            Self::MaxI32x4 => SseIntegerOp::MaxDoublewordsSigned,
            Self::MinU32x4 => SseIntegerOp::MinDoublewordsUnsigned,
            Self::MaxU32x4 => SseIntegerOp::MaxDoublewordsUnsigned,
            Self::MinI8x16 | Self::MaxI8x16 | Self::Difference { .. } => return None,
        })
    }

    fn zmm_operation(self) -> Option<selected_instructions::instructions::IntegerBinary512> {
        use selected_instructions::instructions::IntegerBinary512 as Binary;
        Some(match self {
            Self::SaturatingAddU8 => Binary::AddUnsignedByteSaturating,
            Self::SaturatingSubU8 => Binary::SubUnsignedByteSaturating,
            Self::SaturatingAddI16 => Binary::AddSignedWordSaturating,
            Self::SaturatingSubI16 => Binary::SubSignedWordSaturating,
            Self::Difference {
                operation: absolute_difference::Operation::WrappedHalfwords,
                ..
            } => Binary::SubWord,
            Self::Difference {
                operation: absolute_difference::Operation::WrappedWords,
                ..
            } => Binary::SubDword,
            Self::AddU8x16 => Binary::AddByte,
            Self::SubU8x16 => Binary::SubByte,
            Self::AddI16x8 => Binary::AddWord,
            Self::SubI16x8 => Binary::SubWord,
            Self::MulI16x8 => Binary::MulLowWord,
            Self::AddU32x4 => Binary::AddDword,
            Self::SubI32x4 => Binary::SubDword,
            Self::MulI32x4 => Binary::MulLowDword,
            Self::BitAndU8x16 | Self::BitAndU32x4 => Binary::And,
            Self::BitOrU8x16 | Self::BitOrU32x4 => Binary::Or,
            Self::BitXorU8x16 | Self::BitXorU32x4 => Binary::Xor,
            Self::MinU8x16 => Binary::MinUnsignedByte,
            Self::MaxU8x16 => Binary::MaxUnsignedByte,
            Self::MinI8x16 => Binary::MinSignedByte,
            Self::MaxI8x16 => Binary::MaxSignedByte,
            Self::MinI16x8 => Binary::MinSignedWord,
            Self::MaxI16x8 => Binary::MaxSignedWord,
            Self::MinU16x8 => Binary::MinUnsignedWord,
            Self::MaxU16x8 => Binary::MaxUnsignedWord,
            Self::MinI32x4 => Binary::MinSignedDword,
            Self::MaxI32x4 => Binary::MaxSignedDword,
            Self::MinU32x4
            | Self::MaxU32x4
            | Self::AddF32x4
            | Self::SubF32x4
            | Self::MulF32x4
            | Self::Difference { .. } => {
                return None;
            }
        })
    }

    fn avx2_operation(self) -> Option<SelectedInstructionKind> {
        use SelectedInstructionKind as Kind;
        Some(match self {
            Self::AddU8x16 => Kind::PackedAddU8x32Reg,
            Self::SubU8x16 => Kind::PackedSubU8x32Reg,
            Self::AddI16x8 => Kind::PackedAddI16x16Reg,
            Self::SubI16x8 => Kind::PackedSubI16x16Reg,
            Self::MulI16x8 => Kind::PackedMulI16x16Reg,
            Self::AddU32x4 => Kind::PackedAddI32x8Reg,
            Self::SubI32x4 => Kind::PackedSubI32x8Reg,
            Self::MulI32x4 => Kind::PackedMulI32x8Reg,
            Self::BitAndU8x16 | Self::BitAndU32x4 => Kind::PackedAndU8x32Reg,
            Self::BitOrU8x16 | Self::BitOrU32x4 => Kind::PackedOrU8x32Reg,
            Self::BitXorU8x16 | Self::BitXorU32x4 => Kind::PackedXorU8x32Reg,
            Self::AddF32x4 => Kind::PackedAddF32x8Reg,
            Self::SubF32x4 => Kind::PackedSubF32x8Reg,
            Self::MulF32x4 => Kind::PackedMulF32x8Reg,
            Self::Difference {
                operation: absolute_difference::Operation::WrappedHalfwords,
                ..
            } => Kind::PackedSubI16x16Reg,
            Self::Difference {
                operation: absolute_difference::Operation::WrappedWords,
                ..
            } => Kind::PackedSubI32x8Reg,
            Self::SaturatingAddU8 => Kind::PackedSaturatingAddU8x32Reg,
            Self::SaturatingSubU8 => Kind::PackedSaturatingSubU8x32Reg,
            Self::SaturatingAddI16 => Kind::PackedSaturatingAddI16x16Reg,
            Self::SaturatingSubI16 => Kind::PackedSaturatingSubI16x16Reg,
            Self::MinU8x16 => Kind::PackedMinU8x32Reg,
            Self::MaxU8x16 => Kind::PackedMaxU8x32Reg,
            Self::MinI8x16 => Kind::PackedMinI8x32Reg,
            Self::MaxI8x16 => Kind::PackedMaxI8x32Reg,
            Self::MinI16x8 => Kind::PackedMinI16x16Reg,
            Self::MaxI16x8 => Kind::PackedMaxI16x16Reg,
            Self::MinU16x8 => Kind::PackedMinU16x16Reg,
            Self::MaxU16x8 => Kind::PackedMaxU16x16Reg,
            Self::MinI32x4 => Kind::PackedMinI32x8Reg,
            Self::MaxI32x4 => Kind::PackedMaxI32x8Reg,
            Self::MinU32x4 => Kind::PackedMinU32x8Reg,
            Self::MaxU32x4 => Kind::PackedMaxU32x8Reg,
            Self::Difference { .. } => return None,
        })
    }
}

impl VectorMemory {
    pub(super) fn binary(
        self,
        binary_op: VectorBinaryOp,
        constraints: &SelectedConstraintKeys,
    ) -> Option<(SelectedInstructionKind, RegisterConstraintKey)> {
        if self.width == VectorWidth::Bits512 {
            return Some((
                SelectedInstructionKind::PackedIntegerBinary512 {
                    operation: binary_op.zmm_operation()?,
                },
                constraints.packed_add_f32x16?,
            ));
        }
        if self.wide() {
            let kind = binary_op.avx2_operation()?;
            let key = match binary_op {
                VectorBinaryOp::SubF32x4 => constraints.packed_sub_f32x8_reg?,
                VectorBinaryOp::MulF32x4 => constraints.packed_mul_f32x8_reg?,
                VectorBinaryOp::Difference { .. }
                | VectorBinaryOp::SaturatingAddU8
                | VectorBinaryOp::SaturatingSubU8
                | VectorBinaryOp::SaturatingAddI16
                | VectorBinaryOp::SaturatingSubI16
                | VectorBinaryOp::AddU8x16
                | VectorBinaryOp::SubU8x16
                | VectorBinaryOp::BitAndU8x16
                | VectorBinaryOp::BitOrU8x16
                | VectorBinaryOp::BitXorU8x16
                | VectorBinaryOp::AddI16x8
                | VectorBinaryOp::SubI16x8
                | VectorBinaryOp::MulI16x8
                | VectorBinaryOp::AddU32x4
                | VectorBinaryOp::SubI32x4
                | VectorBinaryOp::MulI32x4
                | VectorBinaryOp::BitAndU32x4
                | VectorBinaryOp::BitOrU32x4
                | VectorBinaryOp::BitXorU32x4
                | VectorBinaryOp::AddF32x4
                | VectorBinaryOp::MinU8x16
                | VectorBinaryOp::MaxU8x16
                | VectorBinaryOp::MinI8x16
                | VectorBinaryOp::MaxI8x16
                | VectorBinaryOp::MinI16x8
                | VectorBinaryOp::MaxI16x8
                | VectorBinaryOp::MinU16x8
                | VectorBinaryOp::MaxU16x8
                | VectorBinaryOp::MinI32x4
                | VectorBinaryOp::MaxI32x4
                | VectorBinaryOp::MinU32x4
                | VectorBinaryOp::MaxU32x4 => constraints.packed_add_f32x8_reg?,
            };
            return Some((kind, key));
        }
        if self.x86
            && let Some(operation) = binary_op.sse_operation()
        {
            return Some((
                SelectedInstructionKind::PackedSseBinary128Reg { operation },
                constraints.packed_binary_128_tied_left_reg?,
            ));
        }
        binary_op.kind_and_key(constraints)
    }
}

// SSE writes its left operand. Reuse a dying input wherever possible. Copy a
// shared value before the destructive use, including a splat live on the backedge.
// Never commute f32 operations so NaN payload propagation stays bit-exact.
pub(super) fn destructive_inputs(
    candidate: &VectorizableLoop,
    last_use: &[usize],
    position: usize,
    operation: VectorBinaryOp,
    left: usize,
    right: usize,
) -> (usize, usize, bool) {
    let live = |input| {
        matches!(candidate.dag[input], VecDagNode::Broadcast(_)) || last_use[input] > position
    };
    if !live(left) {
        return (left, right, false);
    }
    if !matches!(
        operation,
        VectorBinaryOp::SubU8x16
            | VectorBinaryOp::SaturatingSubU8
            | VectorBinaryOp::SaturatingSubI16
            | VectorBinaryOp::SubI16x8
            | VectorBinaryOp::SubI32x4
            | VectorBinaryOp::AddF32x4
            | VectorBinaryOp::SubF32x4
            | VectorBinaryOp::MulF32x4
            | VectorBinaryOp::Difference { .. }
    ) && !live(right)
    {
        return (right, left, false);
    }
    (left, right, true)
}

#[cfg(test)]
mod tests;
