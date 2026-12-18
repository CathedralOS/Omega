//! Choose a legal register width before changing the CFG. The index stays in
//! elements, so one SIB scale per access covers both sides of a narrowing map.
//! A 256-bit result always has a 256-bit scalar type, including spill slots.

use super::*;
use selected_instructions::instructions::SseIntegerOp;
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
    if candidate.domain == ElementDomain::Float32 {
        // Existing packed f32 arithmetic uses VEX even at 128 bits.
        return features
            .contains(X86TargetFeature::Avx)
            .then_some((memory, xmm));
    }
    if !features.contains(X86TargetFeature::Sse4_1)
        && candidate.dag.iter().any(|node| {
            matches!(
                node,
                VecDagNode::Binary {
                    op: VectorBinaryOp::MulI32x4,
                    ..
                }
            )
        })
    {
        return None;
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
        && keys.packed_copy_256_reg.is_some()
        && keys.packed_load_256.is_some()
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
    Some((memory, xmm))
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
            Self::Difference { .. } | Self::AddF32x4 | Self::SubF32x4 | Self::MulF32x4 => {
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
            Self::Difference { .. } | Self::AddF32x4 | Self::SubF32x4 | Self::MulF32x4 => {
                return None;
            }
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
            // Packed integer YMM operations share the three-register row.
            return Some((op.avx2_operation()?, constraints.keys.packed_add_f32x8_reg?));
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
        VectorBinaryOp::SubU8x16 | VectorBinaryOp::SubI16x8 | VectorBinaryOp::SubI32x4
    ) && !live(right)
    {
        return (right, left, false);
    }
    (left, right, true)
}

#[cfg(test)]
mod tests;
