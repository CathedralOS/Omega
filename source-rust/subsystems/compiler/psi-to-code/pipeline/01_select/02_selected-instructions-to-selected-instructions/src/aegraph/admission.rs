// Decide whether a selected instruction is a pure, single-def 64-bit scalar or packed register op eligible for `aegraph` region construction rather than a region barrier.

use super::emit_rows::{EmitRows, integer_value_to_u64};
use super::wide::WideOp;
use register_model::RegisterOperandAccess;
use selected_instructions::{SelectedInstruction, SelectedInstructionId, SelectedInstructionKind};
use semantic_vocabulary::IntegerValue;
use target::{X86FeatureSet, X86TargetFeature};

/// Fast read-only pre-check matching the exact superset of instruction kinds
/// accepted by `admits_instruction_kind` (both vector and scalar) so candidate-free
/// functions can exit before initializing per-vreg tables or range propagation.
// Subset pre-filter over the 600+ variant ISA `SelectedInstructionKind` catalog matching `admits_instruction_kind`.
#[allow(clippy::wildcard_enum_match_arm)]
pub(crate) fn might_be_pure_aegraph_kind(kind: SelectedInstructionKind) -> bool {
    if WideOp::from_kind(kind).is_some() {
        return true;
    }
    matches!(
        kind,
        SelectedInstructionKind::PackedMaterializeZero
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::PackedAddI16x8Reg
            | SelectedInstructionKind::PackedSubI16x8Reg
            | SelectedInstructionKind::PackedMulI16x8Reg
            | SelectedInstructionKind::PackedMulAddI16x8Reg
            | SelectedInstructionKind::PackedMulSubI16x8Reg
            | SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { .. }
            | SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
            | SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | SelectedInstructionKind::PackedAddU32x4Reg
            | SelectedInstructionKind::PackedSubI32x4Reg
            | SelectedInstructionKind::PackedMulI32x4Reg
            | SelectedInstructionKind::PackedMulAddI32x4Reg
            | SelectedInstructionKind::PackedMulSubI32x4Reg
            | SelectedInstructionKind::PackedAddF32x4Reg
            | SelectedInstructionKind::PackedSubF32x4Reg
            | SelectedInstructionKind::PackedMulF32x4Reg
            | SelectedInstructionKind::PackedFmaF32x4Reg
            | SelectedInstructionKind::PackedAddF64x2Reg
            | SelectedInstructionKind::PackedSubF64x2Reg
            | SelectedInstructionKind::PackedMulF64x2Reg
            | SelectedInstructionKind::PackedFmaF64x2Reg
            | SelectedInstructionKind::PackedBitXorU64x2Reg
            | SelectedInstructionKind::PackedBitXorU32x4Reg
            | SelectedInstructionKind::PackedBitAndU32x4Reg
            | SelectedInstructionKind::PackedBitOrU32x4Reg
            | SelectedInstructionKind::PackedBitAndI16x8Reg
            | SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg
            | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg
            | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg
            | SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
            | SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { .. }
            | SelectedInstructionKind::PackedSaturatingAddI16x8Reg
            | SelectedInstructionKind::PackedSaturatingSubI16x8Reg
            | SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::BitwiseNotI64
            | SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::SignExtendI8
            | SelectedInstructionKind::SignExtendI16
            | SelectedInstructionKind::SignExtendI32
            | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
            | SelectedInstructionKind::ShiftRightU64Immediate { .. }
            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
            | SelectedInstructionKind::ExtractBitsU64 { .. }
            | SelectedInstructionKind::BitwiseAndI64Mask { .. }
            | SelectedInstructionKind::WrappingAddI64Immediate { .. }
            | SelectedInstructionKind::ExactAddI64Immediate { .. }
            | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
            | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
            | SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::ExactAddI64 { .. }
            | SelectedInstructionKind::WrappingSubtractI64
            | SelectedInstructionKind::ExactSubtractI64 { .. }
            | SelectedInstructionKind::WrappingMultiplyI64
            | SelectedInstructionKind::ExactMultiplyI64 { .. }
            | SelectedInstructionKind::BitwiseAndI64
            | SelectedInstructionKind::BitwiseOrI64
            | SelectedInstructionKind::BitwiseXorI64
            | SelectedInstructionKind::AddShiftedLeftI64 { .. }
            | SelectedInstructionKind::ShiftedAluI64 { .. }
            | SelectedInstructionKind::MultiplyAddI64
            | SelectedInstructionKind::SelectI64 { .. }
    )
}

/// Returns `true` iff `inst` is a pure, side-effect-free, non-trapping 64-bit
/// scalar or packed register operation eligible for `AeGraph` construction.
pub(super) fn is_pure_aegraph_inst(
    instruction: &SelectedInstruction,
    def_count: &[u32],
    is_gpr64: &[bool],
    is_vec128: &[bool],
    is_vec256: &[bool],
    features: X86FeatureSet,
    is_edge_transfer_argument: &[bool],
    mem_inst_ids: &[SelectedInstructionId],
    protected_foreign_ops: &[semantic_vocabulary::OperationId],
    emit_rows: &EmitRows<'_>,
) -> bool {
    let operand_count = instruction.operands.len();
    if operand_count == 0 {
        return false;
    }
    let is_select = matches!(instruction.kind, SelectedInstructionKind::SelectI64 { .. });
    let select_uses_match = is_select
        && emit_rows
            .select_key
            .is_some_and(|(_, row)| instruction.implicit_uses == row.implicit_uses);
    if (!is_select && !instruction.implicit_uses.is_empty())
        || (is_select && !select_uses_match)
        || !instruction.implicit_defs.is_empty()
        || !instruction.provenance.edges.is_empty()
    {
        return false;
    }

    let destination_index = instruction.operands[operand_count - 1].virtual_register.0 as usize;
    // Stage 07 assigns each edge-transfer argument and its target block
    // parameter to one `SameHomeComponent` and refuses if they interfere
    // (`UnsupportedEdgeTransfer`). Treat definitions of edge-transfer arguments
    // as region barriers so `aegraph` never folds snapshot copies into them or
    // reorders them ahead of a parallel-copy read of the target parameter.
    if destination_index >= def_count.len()
        || def_count[destination_index] != 1
        || is_edge_transfer_argument[destination_index]
    {
        return false;
    }

    if emit_rows.arch == target::Architecture::X86_64
        && matches!(
            instruction.kind,
            SelectedInstructionKind::PackedFmaF32x4Reg | SelectedInstructionKind::PackedFmaF64x2Reg
        )
        && !features.contains(X86TargetFeature::Fma3)
    {
        return false;
    }
    let expect_vec = is_vec128[destination_index];
    let wide_row = if let Some(operation) = WideOp::from_kind(instruction.kind) {
        if emit_rows.arch != target::Architecture::X86_64
            || !features.contains(X86TargetFeature::Avx2)
            || (operation.requires_fma() && !features.contains(X86TargetFeature::Fma3))
        {
            return false;
        }
        let Some((key, row)) = emit_rows.wide.row(operation) else {
            return false;
        };
        if instruction.constraint != key
            || operand_count != row.operands.len()
            || instruction.clobbers != row.clobbers
        {
            return false;
        }
        Some(row)
    } else {
        if is_vec256[destination_index]
            || !admits_instruction_kind(instruction, operand_count, expect_vec, emit_rows)
        {
            return false;
        }
        None
    };

    if (!mem_inst_ids.is_empty() && mem_inst_ids.binary_search(&instruction.id).is_ok())
        || (!protected_foreign_ops.is_empty()
            && crate::selected_rewrites::vector_promotion::cleanup::has_protected_foreign_op(
                instruction,
                protected_foreign_ops,
            ))
    {
        return false;
    }

    for (operand_index, operand) in instruction.operands.iter().enumerate() {
        let register_index = operand.virtual_register.0 as usize;
        if register_index >= def_count.len() {
            return false;
        }
        if let Some(row) = wide_row {
            // Widening and broadcast rows explicitly name their XMM or GPR
            // sources. Check the actual vreg as well as the selected operand.
            let expected = &row.operands[operand_index];
            let actual_class = if is_vec256[register_index] {
                emit_rows.vec256_class
            } else if is_vec128[register_index] {
                emit_rows.vec128_class
            } else if is_gpr64[register_index] {
                Some(emit_rows.mat_row.operands[0].class)
            } else {
                None
            };
            if actual_class != Some(expected.class)
                || operand.class != expected.class
                || operand.operand != expected.operand
            {
                return false;
            }
        } else if expect_vec {
            if !is_vec128[register_index] {
                return false;
            }
        } else if !is_gpr64[register_index] {
            return false;
        }
        if operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber {
            return false;
        }
        let expected_access = if operand_index + 1 == operand_count {
            RegisterOperandAccess::Def
        } else {
            RegisterOperandAccess::Use
        };
        if operand.access != expected_access {
            return false;
        }
    }

    true
}

fn admits_instruction_kind(
    instruction: &SelectedInstruction,
    operand_count: usize,
    expect_vec: bool,
    emit_rows: &EmitRows<'_>,
) -> bool {
    if expect_vec {
        #[allow(clippy::wildcard_enum_match_arm)]
        // Conservative whitelist of pure, untied 128-bit vector register forms.
        return match instruction.kind {
            SelectedInstructionKind::PackedMaterializeZero => {
                operand_count == 1 && emit_rows.vec.zero.is_some()
            }
            SelectedInstructionKind::PackedCopy128Reg => {
                operand_count == 2 && emit_rows.vec.copy_128.is_some()
            }
            SelectedInstructionKind::PackedAddI16x8Reg => {
                operand_count == 3 && emit_rows.vec.add_i16x8.is_some()
            }
            SelectedInstructionKind::PackedSubI16x8Reg => {
                operand_count == 3 && emit_rows.vec.sub_i16x8.is_some()
            }
            SelectedInstructionKind::PackedMulI16x8Reg => {
                operand_count == 3 && emit_rows.vec.mul_i16x8.is_some()
            }
            SelectedInstructionKind::PackedMulAddI16x8Reg
            | SelectedInstructionKind::PackedMulSubI16x8Reg => {
                operand_count == 4 && emit_rows.vec.mul_add_i16x8.is_some()
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count } => {
                operand_count == 2 && (1..=16).contains(&count) && emit_rows.vec.sra_i16x8.is_some()
            }
            SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg => {
                operand_count == 2 && emit_rows.vec.narrow_i16x8_u8x8.is_some()
            }
            SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                count,
            } => {
                operand_count == 2
                    && emit_rows.arch == target::Architecture::Aarch64
                    && (1..=8).contains(&count)
                    && emit_rows.vec.narrow_i16x8_u8x8.is_some()
            }
            SelectedInstructionKind::PackedAddU32x4Reg => {
                operand_count == 3 && emit_rows.vec.add_u32x4.is_some()
            }
            SelectedInstructionKind::PackedSubI32x4Reg => {
                operand_count == 3 && emit_rows.vec.sub_i32x4.is_some()
            }
            SelectedInstructionKind::PackedMulI32x4Reg => {
                operand_count == 3 && emit_rows.vec.mul_i32x4.is_some()
            }
            SelectedInstructionKind::PackedMulAddI32x4Reg
            | SelectedInstructionKind::PackedMulSubI32x4Reg => {
                operand_count == 4
                    && emit_rows.arch == target::Architecture::Aarch64
                    && emit_rows.vec.fma_f32x4.is_some()
            }
            SelectedInstructionKind::PackedAddF32x4Reg => {
                operand_count == 3 && emit_rows.vec.add_f32x4.is_some()
            }
            SelectedInstructionKind::PackedSubF32x4Reg => {
                operand_count == 3 && emit_rows.vec.sub_f32x4.is_some()
            }
            SelectedInstructionKind::PackedMulF32x4Reg => {
                operand_count == 3 && emit_rows.vec.mul_f32x4.is_some()
            }
            SelectedInstructionKind::PackedFmaF32x4Reg => {
                operand_count == 4 && emit_rows.vec.fma_f32x4.is_some()
            }
            SelectedInstructionKind::PackedAddF64x2Reg => {
                operand_count == 3 && emit_rows.vec.add_f64x2.is_some()
            }
            SelectedInstructionKind::PackedSubF64x2Reg => {
                operand_count == 3 && emit_rows.vec.sub_f64x2.is_some()
            }
            SelectedInstructionKind::PackedMulF64x2Reg => {
                operand_count == 3 && emit_rows.vec.mul_f64x2.is_some()
            }
            SelectedInstructionKind::PackedFmaF64x2Reg => {
                operand_count == 4 && emit_rows.vec.fma_f64x2.is_some()
            }
            SelectedInstructionKind::PackedBitXorU64x2Reg => {
                operand_count == 3 && emit_rows.vec.xor_u64x2.is_some()
            }
            SelectedInstructionKind::PackedBitXorU32x4Reg => {
                operand_count == 3 && emit_rows.vec.xor_u32x4.is_some()
            }
            SelectedInstructionKind::PackedBitAndU32x4Reg => {
                operand_count == 3 && emit_rows.vec.and_u32x4.is_some()
            }
            SelectedInstructionKind::PackedBitOrU32x4Reg => {
                operand_count == 3 && emit_rows.vec.or_u32x4.is_some()
            }
            SelectedInstructionKind::PackedBitAndI16x8Reg => {
                operand_count == 3 && emit_rows.vec.and_i16x8.is_some()
            }
            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg => {
                operand_count == 2 && emit_rows.vec.widen_u8x8_i16x8.is_some()
            }
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg => {
                operand_count == 2 && emit_rows.vec.widen_low_i16x8_i32x4.is_some()
            }
            SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg => {
                operand_count == 2 && emit_rows.vec.widen_high_i16x8_i32x4.is_some()
            }
            SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg => {
                operand_count == 3 && emit_rows.vec.pack_i32x4_pair_i16x8_sat.is_some()
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count } => {
                operand_count == 2 && (1..=31).contains(&count) && emit_rows.vec.sra_i32x4.is_some()
            }
            SelectedInstructionKind::PackedSaturatingAddI16x8Reg => {
                operand_count == 3 && emit_rows.vec.sat_add_i16x8.is_some()
            }
            SelectedInstructionKind::PackedSaturatingSubI16x8Reg => {
                operand_count == 3 && emit_rows.vec.sat_sub_i16x8.is_some()
            }
            _ => false,
        };
    }

    #[allow(clippy::wildcard_enum_match_arm)]
    // Conservative whitelist of pure, side-effect-free, non-trapping 64-bit
    // scalar ALU forms; all other selected instructions act as barriers.
    match instruction.kind {
        SelectedInstructionKind::MaterializeI64 { value } => {
            operand_count == 1 && integer_value_to_u64(value).is_some()
        }
        SelectedInstructionKind::CopyI64
        | SelectedInstructionKind::BitwiseNotI64
        | SelectedInstructionKind::ZeroExtendU8
        | SelectedInstructionKind::ZeroExtendU16
        | SelectedInstructionKind::ZeroExtendU32
        | SelectedInstructionKind::SignExtendI8
        | SelectedInstructionKind::SignExtendI16
        | SelectedInstructionKind::SignExtendI32 => operand_count == 2,
        SelectedInstructionKind::ShiftLeftI64Immediate { shift }
        | SelectedInstructionKind::ShiftRightU64Immediate { shift }
        | SelectedInstructionKind::ShiftRightI64Immediate { shift } => {
            operand_count == 2 && (1..=63).contains(&shift)
        }
        SelectedInstructionKind::ExtractBitsU64 { shift, width } => {
            operand_count == 2 && emit_rows.supports_unsigned_field(shift, width)
        }
        SelectedInstructionKind::BitwiseAndI64Mask { width } => {
            let max_width = match emit_rows.arch {
                target::Architecture::Aarch64 => 63,
                target::Architecture::X86_64 => 31,
                target::Architecture::Alpha
                | target::Architecture::Riscv64
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64 => 0,
            };
            operand_count == 2 && (1..=max_width).contains(&width)
        }
        SelectedInstructionKind::WrappingAddI64Immediate { offset } => {
            operand_count == 2
                && emit_rows.add_imm_key.is_some()
                && register_environment::admits_scalar_add_offset(emit_rows.arch, offset)
        }
        SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
        | SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
        | SelectedInstructionKind::WrappingSubtractI64Immediate { immediate } => {
            let row = if matches!(
                instruction.kind,
                SelectedInstructionKind::ExactAddI64Immediate { .. }
            ) {
                emit_rows.add_imm_key
            } else {
                emit_rows.sub_imm_key
            };
            operand_count == 2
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
        | SelectedInstructionKind::BitwiseXorI64 => operand_count == 3,
        SelectedInstructionKind::AddShiftedLeftI64 { shift } => {
            let max_shift = match emit_rows.arch {
                target::Architecture::Aarch64 => 63,
                target::Architecture::X86_64 => 3,
                target::Architecture::Alpha
                | target::Architecture::Riscv64
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64 => 0,
            };
            operand_count == 3 && (1..=max_shift).contains(&shift)
        }
        SelectedInstructionKind::ShiftedAluI64 { shift, .. } => {
            operand_count == 3
                && emit_rows.arch == target::Architecture::Aarch64
                && (1..=63).contains(&shift)
        }
        SelectedInstructionKind::MultiplyAddI64 => {
            operand_count == 4 && emit_rows.madd_key.is_some()
        }
        SelectedInstructionKind::SelectI64 { .. } => {
            operand_count == 3 && emit_rows.select_key.is_some() && instruction.clobbers.is_empty()
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use register_model::RegisterConstraintKey;
    use selected_instructions::{
        SelectedInstructionProvenance, SelectedOperand, VirtualRegisterId,
    };
    use semantic_vocabulary::OperationId;
    use target::NativeTarget;

    #[test]
    fn admission_checks_scalar_vector_immediates_and_barriers() {
        let target = NativeTarget::macos_arm64();
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let emit_rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let gpr = environment
            .constraint(keys.materialize_i64)
            .unwrap()
            .operands[0]
            .class;
        let make_operand =
            |operand: u16, virtual_register: u32, access: RegisterOperandAccess| SelectedOperand {
                operand,
                virtual_register: VirtualRegisterId(virtual_register),
                class: gpr,
                access,
                early_clobber: false,
                fixed_view: None,
                tied_to: None,
            };
        let mut add = SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: SelectedInstructionKind::WrappingAddI64,
            constraint: RegisterConstraintKey::instruction(0),
            operands: (vec![
                make_operand(0, 0, RegisterOperandAccess::Use),
                make_operand(1, 1, RegisterOperandAccess::Use),
                make_operand(2, 2, RegisterOperandAccess::Def),
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let def_count = [1u32, 1, 1];
        let is_gpr64 = [true, true, true];
        let is_vec128 = [false, false, false];
        let edge_argument = [false, false, false];

        assert!(is_pure_aegraph_inst(
            &add,
            &def_count,
            &is_gpr64,
            &is_vec128,
            &[false; 3],
            X86FeatureSet::EMPTY,
            &edge_argument,
            &[],
            &[],
            &emit_rows,
        ));
        // Memory-associated instruction ID is rejected as a barrier.
        assert!(!is_pure_aegraph_inst(
            &add,
            &def_count,
            &is_gpr64,
            &is_vec128,
            &[false; 3],
            X86FeatureSet::EMPTY,
            &edge_argument,
            &[SelectedInstructionId(7)],
            &[],
            &emit_rows,
        ));
        // Edge-transfer argument destination is rejected as a barrier.
        assert!(!is_pure_aegraph_inst(
            &add,
            &def_count,
            &is_gpr64,
            &is_vec128,
            &[false; 3],
            X86FeatureSet::EMPTY,
            &[false, false, true],
            &[],
            &[],
            &emit_rows,
        ));
        // Protected foreign operation rejects admission.
        let foreign_op = OperationId::new(42).unwrap();
        add.provenance.operations.push(foreign_op);
        assert!(!is_pure_aegraph_inst(
            &add,
            &def_count,
            &is_gpr64,
            &is_vec128,
            &[false; 3],
            X86FeatureSet::EMPTY,
            &edge_argument,
            &[],
            &[foreign_op],
            &emit_rows,
        ));
        add.provenance.operations.clear();
        // Tied operand rejects admission.
        add.operands[0].tied_to = Some(2);
        assert!(!is_pure_aegraph_inst(
            &add,
            &def_count,
            &is_gpr64,
            &is_vec128,
            &[false; 3],
            X86FeatureSet::EMPTY,
            &edge_argument,
            &[],
            &[],
            &emit_rows,
        ));
        add.operands[0].tied_to = None;
        // Early-clobber operand rejects admission so re-emission never drops it.
        add.operands[2].early_clobber = true;
        assert!(!is_pure_aegraph_inst(
            &add,
            &def_count,
            &is_gpr64,
            &is_vec128,
            &[false; 3],
            X86FeatureSet::EMPTY,
            &edge_argument,
            &[],
            &[],
            &emit_rows,
        ));
        // Shift out of 1..=63 rejects admission before touching memory tables.
        let bad_shift = SelectedInstruction {
            id: SelectedInstructionId(8),
            kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 64 },
            constraint: RegisterConstraintKey::instruction(0),
            operands: (vec![
                make_operand(0, 0, RegisterOperandAccess::Use),
                make_operand(1, 2, RegisterOperandAccess::Def),
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        assert!(!is_pure_aegraph_inst(
            &bad_shift,
            &def_count,
            &is_gpr64,
            &is_vec128,
            &[false; 3],
            X86FeatureSet::EMPTY,
            &edge_argument,
            &[],
            &[],
            &emit_rows,
        ));

        // SelectI64 must match select_row.implicit_uses exactly.
        let select_key = keys.select_i64.unwrap();
        let select_row = environment.constraint(select_key).unwrap();
        let mut select_instruction = SelectedInstruction {
            id: SelectedInstructionId(9),
            kind: SelectedInstructionKind::SelectI64 {
                condition: selected_instructions::SelectI64Condition::Equal,
            },
            constraint: select_key,
            operands: (vec![
                make_operand(0, 0, RegisterOperandAccess::Use),
                make_operand(1, 1, RegisterOperandAccess::Use),
                make_operand(2, 2, RegisterOperandAccess::Def),
            ])
            .into(),
            implicit_uses: (select_row.implicit_uses.as_slice()).into(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        assert!(is_pure_aegraph_inst(
            &select_instruction,
            &def_count,
            &is_gpr64,
            &is_vec128,
            &[false; 3],
            X86FeatureSet::EMPTY,
            &edge_argument,
            &[],
            &[],
            &emit_rows,
        ));
        select_instruction.implicit_uses.clear();
        assert!(
            !is_pure_aegraph_inst(
                &select_instruction,
                &def_count,
                &is_gpr64,
                &is_vec128,
                &[false; 3],
                X86FeatureSet::EMPTY,
                &edge_argument,
                &[],
                &[],
                &emit_rows,
            ),
            "SelectI64 with mismatched implicit_uses must be rejected"
        );

        // x86-64 admission must match EmitRows::can_emit_node immediate/target bounds.
        let x64_target = NativeTarget::linux_x64();
        let x64_env = baseline_target_register_environment(x64_target).unwrap();
        let x64_keys = x64_env.selected_keys();
        let x64_rows = EmitRows::resolve(&x64_env, &x64_keys, x64_target.architecture).unwrap();
        let x64_gpr = x64_env
            .constraint(x64_keys.materialize_i64)
            .unwrap()
            .operands[0]
            .class;
        let make_x64_operand =
            |operand: u16, virtual_register: u32, access: RegisterOperandAccess| SelectedOperand {
                operand,
                virtual_register: VirtualRegisterId(virtual_register),
                class: x64_gpr,
                access,
                early_clobber: false,
                fixed_view: None,
                tied_to: None,
            };
        let make_x64_instruction =
            |kind, operands: Vec<selected_instructions::SelectedOperand>| SelectedInstruction {
                id: SelectedInstructionId(10),
                kind,
                constraint: RegisterConstraintKey::instruction(0),
                operands: (operands).into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            };
        let ok_lea = make_x64_instruction(
            SelectedInstructionKind::AddShiftedLeftI64 { shift: 3 },
            vec![
                make_x64_operand(0, 0, RegisterOperandAccess::Use),
                make_x64_operand(1, 1, RegisterOperandAccess::Use),
                make_x64_operand(2, 2, RegisterOperandAccess::Def),
            ],
        );
        let bad_lea = make_x64_instruction(
            SelectedInstructionKind::AddShiftedLeftI64 { shift: 4 },
            vec![
                make_x64_operand(0, 0, RegisterOperandAccess::Use),
                make_x64_operand(1, 1, RegisterOperandAccess::Use),
                make_x64_operand(2, 2, RegisterOperandAccess::Def),
            ],
        );
        let ok_mask = make_x64_instruction(
            SelectedInstructionKind::BitwiseAndI64Mask { width: 31 },
            vec![
                make_x64_operand(0, 0, RegisterOperandAccess::Use),
                make_x64_operand(1, 2, RegisterOperandAccess::Def),
            ],
        );
        let bad_mask = make_x64_instruction(
            SelectedInstructionKind::BitwiseAndI64Mask { width: 32 },
            vec![
                make_x64_operand(0, 0, RegisterOperandAccess::Use),
                make_x64_operand(1, 2, RegisterOperandAccess::Def),
            ],
        );
        assert!(is_pure_aegraph_inst(
            &ok_lea,
            &def_count,
            &is_gpr64,
            &is_vec128,
            &[false; 3],
            X86FeatureSet::EMPTY,
            &edge_argument,
            &[],
            &[],
            &x64_rows
        ));
        assert!(!is_pure_aegraph_inst(
            &bad_lea,
            &def_count,
            &is_gpr64,
            &is_vec128,
            &[false; 3],
            X86FeatureSet::EMPTY,
            &edge_argument,
            &[],
            &[],
            &x64_rows
        ));
        assert!(is_pure_aegraph_inst(
            &ok_mask,
            &def_count,
            &is_gpr64,
            &is_vec128,
            &[false; 3],
            X86FeatureSet::EMPTY,
            &edge_argument,
            &[],
            &[],
            &x64_rows
        ));
        assert!(!is_pure_aegraph_inst(
            &bad_mask,
            &def_count,
            &is_gpr64,
            &is_vec128,
            &[false; 3],
            X86FeatureSet::EMPTY,
            &edge_argument,
            &[],
            &[],
            &x64_rows
        ));
    }
}
