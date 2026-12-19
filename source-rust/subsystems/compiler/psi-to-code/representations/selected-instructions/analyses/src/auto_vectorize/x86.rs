// Plans x86-64 SSE/AVX2 register width and instruction mappings for a `VectorizableLoop` and schedules destructive two-address SSE operands.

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
    constraints: &SelectedSelectionConstraints,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Option<(VectorMemory, RegisterClassId)> {
    let keys = &constraints.keys;
    let has_reduce = matches!(candidate.output, LoopOutput::Reduce(_));
    let reduce_mul = matches!(
        candidate.output,
        LoopOutput::Reduce(sum) if sum.multiplier.is_some()
    );
    let mut needs_sse4_1 = reduce_mul || candidate.widening;
    let mut needs_ssse3 = false;
    let mut has_f32_splat = false;
    for node in &candidate.dag {
        match *node {
            VecDagNode::Broadcast(UniformScalar::Float32(_)) => has_f32_splat = true,
            VecDagNode::Binary {
                op: VectorBinaryOp::MulI32x4,
                ..
            } => needs_sse4_1 = true,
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
    let lanes = candidate.domain.vector_lanes() * 2;
    if features.contains(X86TargetFeature::Avx2)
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
                wide: true,
                ..memory
            },
            output.class,
        ));
    }
    keys.packed_binary_128_tied_left_reg?;
    keys.packed_copy_128_reg?;
    if has_reduce {
        keys.packed_materialize_zero?;
        keys.packed_reduce_int_reg?;
    }
    Some((memory, xmm))
}

pub(super) fn is_u8_sad(candidate: &VectorizableLoop, op: VectorBinaryOp) -> bool {
    matches!(candidate.output, LoopOutput::Reduce(_))
        && matches!(
            op,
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
    constraints: &SelectedSelectionConstraints,
) -> Option<(SelectedInstructionKind, RegisterConstraintKey)> {
    use SelectedInstructionKind as Kind;
    use widening::Extension;
    if wide {
        let key = constraints.keys.packed_splat_f32x8_reg?;
        let kind = match extension {
            Extension::UnsignedByte => Kind::PackedWidenU8x16ToI16x16Reg,
            Extension::UnsignedByteToWord => Kind::PackedWidenU8x8ToI32x8Reg,
            Extension::SignedHalfword => Kind::PackedWidenI16x8ToI32x8Reg,
        };
        return Some((kind, key));
    }
    let key = constraints.keys.packed_copy_128_reg?;
    let operation = match extension {
        Extension::UnsignedByte => SseUnaryOp::ZeroExtendBytesToWords,
        Extension::UnsignedByteToWord => SseUnaryOp::ZeroExtendBytesToDoublewords,
        Extension::SignedHalfword => SseUnaryOp::SignExtendWordsToDoublewords,
    };
    Some((Kind::PackedSseUnary128Reg { operation }, key))
}

pub(super) fn ordered_difference_ops(
    operation: absolute_difference::Operation,
    wide: bool,
    constraints: &SelectedSelectionConstraints,
) -> Option<(
    (SelectedInstructionKind, RegisterConstraintKey),
    (SelectedInstructionKind, RegisterConstraintKey),
    (SelectedInstructionKind, RegisterConstraintKey),
)> {
    use SelectedInstructionKind as Kind;
    use absolute_difference::Operation;
    if wide {
        let key = constraints.keys.packed_add_f32x8_reg?;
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
    let key = constraints.keys.packed_binary_128_tied_left_reg?;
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
    wide: bool,
    constraints: &SelectedSelectionConstraints,
) -> Option<(SelectedInstructionKind, RegisterConstraintKey)> {
    use SelectedInstructionKind as Kind;
    use absolute_difference::Operation;
    if wide {
        let key = constraints.keys.packed_copy_256_reg?;
        return match operation {
            Operation::WrappedHalfwords => Some((Kind::PackedAbsI16x16Reg, key)),
            Operation::WrappedWords => Some((Kind::PackedAbsI32x8Reg, key)),
            Operation::Ordered(_) | Operation::SignedHalfwords => None,
        };
    }
    let key = constraints.keys.packed_copy_128_reg?;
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
            Self::Difference { .. } => return None,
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
            Self::Difference { .. } => return None,
        })
    }
}

impl VectorMemory {
    pub(super) fn binary(
        self,
        op: VectorBinaryOp,
        constraints: &SelectedSelectionConstraints,
    ) -> Option<(SelectedInstructionKind, RegisterConstraintKey)> {
        if self.wide {
            let kind = op.avx2_operation()?;
            let key = match op {
                VectorBinaryOp::SubF32x4 => constraints.keys.packed_sub_f32x8_reg?,
                VectorBinaryOp::MulF32x4 => constraints.keys.packed_mul_f32x8_reg?,
                VectorBinaryOp::Difference { .. }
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
                | VectorBinaryOp::AddF32x4 => constraints.keys.packed_add_f32x8_reg?,
            };
            return Some((kind, key));
        }
        if self.x86
            && let Some(operation) = op.sse_operation()
        {
            return Some((
                SelectedInstructionKind::PackedSseBinary128Reg { operation },
                constraints.keys.packed_binary_128_tied_left_reg?,
            ));
        }
        op.kind_and_key(constraints)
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
