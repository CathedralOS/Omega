//! Region admission. Target rows own register shape and architectural
//! effects. The algebraic table owns value purity and required features.

use super::egraph::RegFileClass;
use super::emit_rows::{EmitRows, integer_value_to_u64};
use super::pure::always_total;
use selected_instruction_analyses::AvailableFeatures;
use selected_instructions::{
    AlgebraicProperties, OperandValueWidth, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind,
};
use semantic_vocabulary::IntegerValue;
use target::{Architecture, X86FeatureSet, X86TargetFeature};

/// Already-proven exact arithmetic retains its original fact during extraction.
/// Select is a separate flag-dependent node, isolated from flag writes.
pub(crate) fn might_be_pure_aegraph_kind(kind: SelectedInstructionKind) -> bool {
    always_total(kind)
        || matches!(kind, SelectedInstructionKind::SelectI64 { .. })
        || (kind.algebraic_properties().is_pure_value_op
            && matches!(
                kind,
                SelectedInstructionKind::ExactAddI64 { .. }
                    | SelectedInstructionKind::ExactSubtractI64 { .. }
                    | SelectedInstructionKind::ExactMultiplyI64 { .. }
                    | SelectedInstructionKind::ExactAddI64Immediate { .. }
                    | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
            ))
}

/// The selected form can require an encoding feature in addition to the
/// operation's feature. Check both at the point of execution or motion.
pub(crate) fn x86_supports(properties: AlgebraicProperties, available: X86FeatureSet) -> bool {
    properties.required_x86_feature.is_none_or(|required| {
        available.contains(required)
            && (required != X86TargetFeature::Fma3
                || properties.value_width != OperandValueWidth::Vec256
                || available.contains(X86TargetFeature::Avx2))
            && (required != X86TargetFeature::Avx512Vnni
                || properties.value_width == OperandValueWidth::Vec512
                || available.contains(X86TargetFeature::Avx512vl))
    })
}

pub(super) fn features_allow(
    kind: SelectedInstructionKind,
    arch: Architecture,
    features: AvailableFeatures,
) -> bool {
    let properties = kind.algebraic_properties();
    match arch {
        Architecture::X86_64 => x86_supports(properties, features.x86_features()),
        Architecture::Aarch64 => properties
            .required_aarch64_feature
            .is_none_or(|feature| features.aarch64_features().contains(feature)),
        Architecture::Alpha
        | Architecture::Riscv64
        | Architecture::Wasm32
        | Architecture::Wasm64 => false,
    }
}

pub(super) fn is_syntactically_pure_aegraph_inst(
    instruction: &SelectedInstruction,
    features: AvailableFeatures,
    emit_rows: &EmitRows<'_>,
) -> bool {
    let kind = instruction.kind;
    if !might_be_pure_aegraph_kind(kind)
        || !features_allow(kind, emit_rows.arch, features)
        || !instruction.provenance.edges_slice().is_empty()
        || !instruction.implicit_defs.is_empty()
    {
        return false;
    }

    let Some((key, row)) = emit_rows.selected_row(kind) else {
        return false;
    };
    let operand_count = instruction.operands.len();
    if instruction.constraint != key
        || operand_count != row.operands.len()
        || operand_count > 4
        || instruction.clobbers != row.clobbers
        || instruction.implicit_uses != row.implicit_uses
        || !valid_encoding(instruction, emit_rows)
    {
        return false;
    }
    instruction
        .operands
        .iter()
        .zip(&row.operands)
        .all(|(operand, expected)| {
            operand.class == expected.class
                && operand.operand == expected.operand
                && operand.access == expected.access
                && operand.fixed_view.is_none()
                && operand.tied_to.is_none()
                && operand.early_clobber == expected.early_clobber
        })
}

pub(super) fn is_pure_aegraph_inst(
    instruction: &SelectedInstruction,
    def_count: &[u32],
    banks: &[Option<RegFileClass>],
    features: AvailableFeatures,
    is_edge_transfer_argument: &[bool],
    mem_inst_ids: &[SelectedInstructionId],
    protected_foreign_ops: &[semantic_vocabulary::OperationId],
    emit_rows: &EmitRows<'_>,
) -> bool {
    if !is_syntactically_pure_aegraph_inst(instruction, features, emit_rows)
        || mem_inst_ids.binary_search(&instruction.id).is_ok()
        || (!protected_foreign_ops.is_empty()
            && crate::selected_rewrites::vector_promotion::cleanup::has_protected_foreign_op(
                instruction,
                protected_foreign_ops,
            ))
    {
        return false;
    }

    let Some((_, row)) = emit_rows.selected_row(instruction.kind) else {
        return false;
    };
    let operand_count = instruction.operands.len();

    // A parallel edge copy must not be rescheduled ahead of a read of its
    // target parameter. Do not change the producer of an edge argument.
    let destination = instruction.operands[operand_count - 1].virtual_register.0 as usize;
    if def_count.get(destination) != Some(&1) || is_edge_transfer_argument[destination] {
        return false;
    }
    instruction
        .operands
        .iter()
        .zip(&row.operands)
        .all(|(operand, expected)| {
            let index = operand.virtual_register.0 as usize;
            index < def_count.len()
                && match banks[index] {
                    Some(RegFileClass::Float32 | RegFileClass::Float64) => {
                        emit_rows.float_class == Some(expected.class)
                    }
                    Some(bank) => Some(bank) == emit_rows.bank(expected.class),
                    None => false,
                }
        })
}

// These bounds cover forms whose immediate is interpreted by the graph or
// carried by an encoding with a restricted domain. Other forms retain the
// selected payload unchanged and have already passed the purity and row gates.
#[allow(clippy::wildcard_enum_match_arm)]
fn valid_encoding(instruction: &SelectedInstruction, emit_rows: &EmitRows<'_>) -> bool {
    let operand_count = instruction.operands.len();
    match instruction.kind {
        SelectedInstructionKind::MaterializeI64 { value } => {
            operand_count == 1 && integer_value_to_u64(value.into_integer_value()).is_some()
        }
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
                && matches!(immediate.into_integer_value(), IntegerValue::Unsigned(_))
                && integer_value_to_u64(immediate.into_integer_value()).is_some_and(|value| {
                    register_environment::admits_scalar_unsigned_immediate(emit_rows.arch, value)
                })
        }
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

        SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count } => {
            (1..=16).contains(&count)
        }
        SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count } => {
            (1..=31).contains(&count)
        }
        SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
            count,
        } => (1..=8).contains(&count),
        SelectedInstructionKind::PackedBroadcastGpr256 { lane_bytes }
        | SelectedInstructionKind::PackedBroadcastGpr512 { lane_bytes } => {
            matches!(lane_bytes, 1 | 2 | 4 | 8)
        }
        SelectedInstructionKind::PackedAlignRightBytesU8x32Reg { count } => count <= 15,
        SelectedInstructionKind::PackedCmpF32x8Reg { predicate } => predicate <= 31,
        SelectedInstructionKind::SelectI64 { .. } => {
            emit_rows.select_key.is_some() && instruction.clobbers.is_empty()
        }
        SelectedInstructionKind::MultiplyAddI64 => emit_rows.madd_key.is_some(),
        selected => might_be_pure_aegraph_kind(selected),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use register_model::{RegisterConstraintKey, RegisterOperandAccess};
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
            constraint: keys.add_i64,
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
        let banks = [Some(RegFileClass::Gpr); 3];
        let edge_argument = [false, false, false];

        assert!(is_pure_aegraph_inst(
            &add,
            &def_count,
            &banks,
            AvailableFeatures::None,
            &edge_argument,
            &[],
            &[],
            &emit_rows,
        ));
        // Memory-associated instruction ID is rejected as a barrier.
        assert!(!is_pure_aegraph_inst(
            &add,
            &def_count,
            &banks,
            AvailableFeatures::None,
            &edge_argument,
            &[SelectedInstructionId(7)],
            &[],
            &emit_rows,
        ));
        // Edge-transfer argument destination is rejected as a barrier.
        assert!(!is_pure_aegraph_inst(
            &add,
            &def_count,
            &banks,
            AvailableFeatures::None,
            &[false, false, true],
            &[],
            &[],
            &emit_rows,
        ));
        // Protected foreign operation rejects admission.
        let foreign_op = OperationId::new(42).unwrap();
        add.provenance.extend_operations([foreign_op]);
        assert!(!is_pure_aegraph_inst(
            &add,
            &def_count,
            &banks,
            AvailableFeatures::None,
            &edge_argument,
            &[],
            &[foreign_op],
            &emit_rows,
        ));
        add.provenance.clear_operations();
        // Tied operand rejects admission.
        add.operands[0].tied_to = Some(2);
        assert!(!is_pure_aegraph_inst(
            &add,
            &def_count,
            &banks,
            AvailableFeatures::None,
            &edge_argument,
            &[],
            &[],
            &emit_rows,
        ));
        add.operands[0].tied_to = None;
        // An early clobber that disagrees with the selected row is malformed.
        add.operands[2].early_clobber = true;
        assert!(!is_pure_aegraph_inst(
            &add,
            &def_count,
            &banks,
            AvailableFeatures::None,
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
            &banks,
            AvailableFeatures::None,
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
            &banks,
            AvailableFeatures::None,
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
                &banks,
                AvailableFeatures::None,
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
                constraint: x64_rows.selected_row(kind).unwrap().0,
                operands: (operands).into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: x64_rows
                    .selected_row(kind)
                    .unwrap()
                    .1
                    .clobbers
                    .as_slice()
                    .into(),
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
            &banks,
            AvailableFeatures::None,
            &edge_argument,
            &[],
            &[],
            &x64_rows
        ));
        assert!(!is_pure_aegraph_inst(
            &bad_lea,
            &def_count,
            &banks,
            AvailableFeatures::None,
            &edge_argument,
            &[],
            &[],
            &x64_rows
        ));
        assert!(is_pure_aegraph_inst(
            &ok_mask,
            &def_count,
            &banks,
            AvailableFeatures::None,
            &edge_argument,
            &[],
            &[],
            &x64_rows
        ));
        assert!(!is_pure_aegraph_inst(
            &bad_mask,
            &def_count,
            &banks,
            AvailableFeatures::None,
            &edge_argument,
            &[],
            &[],
            &x64_rows
        ));
    }
}
