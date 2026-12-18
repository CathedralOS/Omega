//! Pure-region instruction admission for `aegraph` construction.

use super::emit_rows::{EmitRows, integer_value_to_u64};
use register_model::RegisterOperandAccess;
use selected_instructions::{SelectedInstruction, SelectedInstructionId, SelectedInstructionKind};
use semantic_vocabulary::IntegerValue;

/// Returns `true` iff `inst` is a pure, side-effect-free, non-trapping 64-bit
/// scalar or 128-bit vector operation eligible for `AeGraph` construction.
pub(super) fn is_pure_aegraph_inst(
    inst: &SelectedInstruction,
    def_count: &[u32],
    is_gpr64: &[bool],
    is_vec128: &[bool],
    is_edge_transfer_arg: &[bool],
    mem_inst_ids: &[SelectedInstructionId],
    protected_foreign_ops: &[semantic_vocabulary::OperationId],
    emit_rows: &EmitRows<'_>,
) -> bool {
    let is_select = matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. });
    if (!is_select && !inst.implicit_uses.is_empty())
        || !inst.implicit_defs.is_empty()
        || !inst.provenance.edges.is_empty()
        || (!mem_inst_ids.is_empty() && mem_inst_ids.binary_search(&inst.id).is_ok())
        || (!protected_foreign_ops.is_empty()
            && crate::selected_rewrites::vector_promotion::cleanup::has_protected_foreign_op(
                inst,
                protected_foreign_ops,
            ))
    {
        return false;
    }

    let n_ops = inst.operands.len();
    if n_ops == 0 {
        return false;
    }
    let dst_idx = inst.operands[n_ops - 1].virtual_register.0 as usize;
    // Stage 07 assigns each edge-transfer argument and its target block
    // parameter to one `SameHomeComponent` and refuses if they interfere
    // (`UnsupportedEdgeTransfer`). Treat definitions of edge-transfer arguments
    // as region barriers so `aegraph` never folds snapshot copies into them or
    // reorders them ahead of a parallel-copy read of the target parameter.
    if dst_idx >= def_count.len() || def_count[dst_idx] != 1 || is_edge_transfer_arg[dst_idx] {
        return false;
    }

    let expect_vec = is_vec128[dst_idx];
    for (idx, op) in inst.operands.iter().enumerate() {
        let v_idx = op.virtual_register.0 as usize;
        if v_idx >= def_count.len() {
            return false;
        }
        if expect_vec {
            if !is_vec128[v_idx] {
                return false;
            }
        } else if !is_gpr64[v_idx] {
            return false;
        }
        if op.fixed_view.is_some() || op.tied_to.is_some() {
            return false;
        }
        let expected_access = if idx + 1 == n_ops {
            RegisterOperandAccess::Def
        } else {
            RegisterOperandAccess::Use
        };
        if op.access != expected_access {
            return false;
        }
    }

    if expect_vec {
        #[allow(clippy::wildcard_enum_match_arm)]
        // Conservative whitelist of pure, untied 128-bit vector register forms.
        return match inst.kind {
            SelectedInstructionKind::PackedMaterializeZero => {
                n_ops == 1 && emit_rows.vec.zero.is_some()
            }
            SelectedInstructionKind::PackedCopy128Reg => {
                n_ops == 2 && emit_rows.vec.copy_128.is_some()
            }
            SelectedInstructionKind::PackedAddI16x8Reg => {
                n_ops == 3 && emit_rows.vec.add_i16x8.is_some()
            }
            SelectedInstructionKind::PackedSubI16x8Reg => {
                n_ops == 3 && emit_rows.vec.sub_i16x8.is_some()
            }
            SelectedInstructionKind::PackedMulI16x8Reg => {
                n_ops == 3 && emit_rows.vec.mul_i16x8.is_some()
            }
            SelectedInstructionKind::PackedMulAddI16x8Reg
            | SelectedInstructionKind::PackedMulSubI16x8Reg => {
                n_ops == 4 && emit_rows.vec.mul_add_i16x8.is_some()
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count } => {
                n_ops == 2 && (1..=16).contains(&count) && emit_rows.vec.sra_i16x8.is_some()
            }
            SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg => {
                n_ops == 2 && emit_rows.vec.narrow_i16x8_u8x8.is_some()
            }
            SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                count,
            } => {
                n_ops == 2 && (1..=8).contains(&count) && emit_rows.vec.narrow_i16x8_u8x8.is_some()
            }
            SelectedInstructionKind::PackedAddU32x4Reg => {
                n_ops == 3 && emit_rows.vec.add_u32x4.is_some()
            }
            SelectedInstructionKind::PackedSubI32x4Reg => {
                n_ops == 3 && emit_rows.vec.sub_i32x4.is_some()
            }
            SelectedInstructionKind::PackedMulI32x4Reg => {
                n_ops == 3 && emit_rows.vec.mul_i32x4.is_some()
            }
            SelectedInstructionKind::PackedMulAddI32x4Reg => {
                n_ops == 4 && emit_rows.vec.fma_f32x4.is_some()
            }
            SelectedInstructionKind::PackedAddF32x4Reg => {
                n_ops == 3 && emit_rows.vec.add_f32x4.is_some()
            }
            SelectedInstructionKind::PackedSubF32x4Reg => {
                n_ops == 3 && emit_rows.vec.sub_f32x4.is_some()
            }
            SelectedInstructionKind::PackedMulF32x4Reg => {
                n_ops == 3 && emit_rows.vec.mul_f32x4.is_some()
            }
            SelectedInstructionKind::PackedFmaF32x4Reg => {
                n_ops == 4 && emit_rows.vec.fma_f32x4.is_some()
            }
            SelectedInstructionKind::PackedAddF64x2Reg => {
                n_ops == 3 && emit_rows.vec.add_f64x2.is_some()
            }
            SelectedInstructionKind::PackedSubF64x2Reg => {
                n_ops == 3 && emit_rows.vec.sub_f64x2.is_some()
            }
            SelectedInstructionKind::PackedMulF64x2Reg => {
                n_ops == 3 && emit_rows.vec.mul_f64x2.is_some()
            }
            SelectedInstructionKind::PackedFmaF64x2Reg => {
                n_ops == 4 && emit_rows.vec.fma_f64x2.is_some()
            }
            SelectedInstructionKind::PackedBitXorU64x2Reg => {
                n_ops == 3 && emit_rows.vec.xor_u64x2.is_some()
            }
            SelectedInstructionKind::PackedBitXorU32x4Reg => {
                n_ops == 3 && emit_rows.vec.xor_u32x4.is_some()
            }
            SelectedInstructionKind::PackedBitAndU32x4Reg => {
                n_ops == 3 && emit_rows.vec.and_u32x4.is_some()
            }
            SelectedInstructionKind::PackedBitOrU32x4Reg => {
                n_ops == 3 && emit_rows.vec.or_u32x4.is_some()
            }
            SelectedInstructionKind::PackedBitAndI16x8Reg => {
                n_ops == 3 && emit_rows.vec.and_i16x8.is_some()
            }
            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg => {
                n_ops == 2 && emit_rows.vec.widen_u8x8_i16x8.is_some()
            }
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg => {
                n_ops == 2 && emit_rows.vec.widen_low_i16x8_i32x4.is_some()
            }
            SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg => {
                n_ops == 2 && emit_rows.vec.widen_high_i16x8_i32x4.is_some()
            }
            SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg => {
                n_ops == 3 && emit_rows.vec.pack_i32x4_pair_i16x8_sat.is_some()
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count } => {
                n_ops == 2 && (1..=31).contains(&count) && emit_rows.vec.sra_i32x4.is_some()
            }
            SelectedInstructionKind::PackedSaturatingAddI16x8Reg => {
                n_ops == 3 && emit_rows.vec.sat_add_i16x8.is_some()
            }
            SelectedInstructionKind::PackedSaturatingSubI16x8Reg => {
                n_ops == 3 && emit_rows.vec.sat_sub_i16x8.is_some()
            }
            _ => false,
        };
    }

    #[allow(clippy::wildcard_enum_match_arm)]
    // Conservative whitelist of pure, side-effect-free, non-trapping 64-bit
    // scalar ALU forms; all other selected instructions act as barriers.
    match inst.kind {
        SelectedInstructionKind::MaterializeI64 { value } => {
            n_ops == 1 && integer_value_to_u64(value).is_some()
        }
        SelectedInstructionKind::CopyI64
        | SelectedInstructionKind::BitwiseNotI64
        | SelectedInstructionKind::ZeroExtendU8
        | SelectedInstructionKind::ZeroExtendU16
        | SelectedInstructionKind::ZeroExtendU32
        | SelectedInstructionKind::SignExtendI8
        | SelectedInstructionKind::SignExtendI16
        | SelectedInstructionKind::SignExtendI32 => n_ops == 2,
        SelectedInstructionKind::ShiftLeftI64Immediate { shift }
        | SelectedInstructionKind::ShiftRightU64Immediate { shift }
        | SelectedInstructionKind::ShiftRightI64Immediate { shift } => {
            n_ops == 2 && (1..=63).contains(&shift)
        }
        SelectedInstructionKind::ExtractBitsU64 { shift, width } => {
            n_ops == 2 && emit_rows.supports_unsigned_field(shift, width)
        }
        SelectedInstructionKind::BitwiseAndI64Mask { width } => {
            n_ops == 2 && (1..=63).contains(&width)
        }
        SelectedInstructionKind::WrappingAddI64Immediate { offset } => {
            n_ops == 2
                && emit_rows.add_imm_key.is_some()
                && register_environment::admits_scalar_add_offset(emit_rows.arch, offset)
        }
        SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
        | SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
        | SelectedInstructionKind::WrappingSubtractI64Immediate { immediate } => {
            let row = if matches!(
                inst.kind,
                SelectedInstructionKind::ExactAddI64Immediate { .. }
            ) {
                emit_rows.add_imm_key
            } else {
                emit_rows.sub_imm_key
            };
            n_ops == 2
                && row.is_some()
                && matches!(immediate, IntegerValue::Unsigned(_))
                && integer_value_to_u64(immediate).is_some_and(|value| {
                    register_environment::admits_scalar_unsigned_immediate(emit_rows.arch, value)
                })
        }
        SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::WrappingSubtractI64
        | SelectedInstructionKind::ExactSubtractI64 { .. }
        | SelectedInstructionKind::WrappingMultiplyI64
        | SelectedInstructionKind::ExactMultiplyI64 { .. }
        | SelectedInstructionKind::BitwiseAndI64
        | SelectedInstructionKind::BitwiseOrI64
        | SelectedInstructionKind::BitwiseXorI64 => n_ops == 3,
        SelectedInstructionKind::AddShiftedLeftI64 { shift } => {
            n_ops == 3 && (1..=63).contains(&shift)
        }
        SelectedInstructionKind::ShiftedAluI64 { shift, .. } => {
            n_ops == 3 && (1..=63).contains(&shift)
        }
        SelectedInstructionKind::MultiplyAddI64 => n_ops == 4,
        SelectedInstructionKind::SelectI64 { .. } => {
            n_ops == 3 && emit_rows.select_key.is_some() && inst.clobbers.is_empty()
        }
        _ => false,
    }
}
