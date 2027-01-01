// Native IEEE-754 float instruction emission (`VECTOR128` / `FLOAT64`) and fused float branch compares.

use super::super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedInstructionKind, VirtualRegisterId,
};
use super::{NativeFloatRegKeys, SupportedFloatOp, classify_supported_float_op};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    obligation_provenance, operation_provenance,
};
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use register_model::RegisterClassId;
use selected_instructions::{
    IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation as FloatOp, SelectedInstructionId,
    VirtualRegister, VirtualRegisterOrigin,
};
use semantic_vocabulary::{ClosedScalarType, IeeeFloatFormat, ValueId};

fn alloc_vec_scratch(
    state: &mut Builder<'_>,
    vec128_class: RegisterClassId,
    scalar_type: ClosedScalarType,
    operand: u16,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let id = VirtualRegisterId(
        state
            .registers
            .len()
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let instruction = SelectedInstructionId(
        state
            .instructions
            .len()
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    // Preserve the actual IEEE float scalar type (`f32`/`f64`) rather than
    // mistyping the scratch as `u128`: on AArch64 `vec128_class` is `FLOAT64`
    // (64-bit `d0..d31`), and on x86-64 it is `VECTOR128` (`xmm0..xmm15`).
    // Typing scalar float scratch as `IeeeFloat(_)` lets `runtime_spill` spill
    // and reload directly through an 8-byte float spill slot (`str d`/`ldr d`
    // or `vmovsd`) on both architectures.
    state.registers.push(VirtualRegister {
        id,
        scalar_type: scalar_type.as_checking(),
        class: vec128_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    Ok(id)
}

fn ensure_vec_operand(
    value: ValueId,
    expected: semantic_vocabulary::ScalarType,
    keys: NativeFloatRegKeys,
    state: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if let Some((vec_reg, existing_type)) = state.live_float_registers.lookup(value) {
        if existing_type.as_checking() != expected {
            return Err(SelectedInstructionError::custody());
        }
        return Ok(vec_reg);
    }
    if let Some((_, f64_reg, site, value_type)) = state.resolve_float64(value) {
        if value_type.as_checking() != expected {
            return Err(SelectedInstructionError::custody());
        }
        if keys.uses_float64() {
            state.live_float_registers.insert_with_shadow_cap(
                value,
                f64_reg,
                site,
                value_type,
                false,
                keys.max_live_gpr_shadows,
            );
            return Ok(f64_reg);
        }
        let vec_reg = alloc_vec_scratch(state, keys.vec128_class, value_type, 1)?;
        state.emit(
            SelectedInstructionKind::Float64ToVector128,
            keys.float64_to_vec128_key
                .expect("non-unified float64 path requires float64_to_vec128_key"),
            &[f64_reg, vec_reg],
            super::super::super::value_provenance(value),
        )?;
        state.live_float_registers.insert_with_shadow_cap(
            value,
            vec_reg,
            site,
            value_type,
            false,
            keys.max_live_gpr_shadows,
        );
        return Ok(vec_reg);
    }
    let (_, gpr_reg, site, value_type) = state
        .resolve(value)
        .ok_or(SelectedInstructionError::custody())?;
    if value_type.as_checking() != expected {
        return Err(SelectedInstructionError::custody());
    }
    let vec_reg = alloc_vec_scratch(state, keys.vec128_class, value_type, 1)?;
    let (from_kind, from_key) = keys.gpr_to_vec_for(value_type);
    state.emit(
        from_kind,
        from_key,
        &[gpr_reg, vec_reg],
        super::super::super::value_provenance(value),
    )?;
    state.live_float_registers.insert_with_shadow_cap(
        value,
        vec_reg,
        site,
        value_type,
        false,
        keys.max_live_gpr_shadows,
    );
    Ok(vec_reg)
}

pub(crate) fn try_emit_immediate_constant(
    operation: &EmissionRow<'_>,
    state: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    let Some(reg_keys) = state.scalar_float_plan.keys else {
        return Ok(false);
    };
    let Some(imm_key) = reg_keys.materialize_imm_key else {
        return Ok(false);
    };
    let Some(result) = operation.result else {
        return Ok(false);
    };
    if !state.scalar_float_plan.is_vec_only(result.value) {
        return Ok(false);
    }
    let constant = if let legalized_operations::control_flow::slab::NativeOpKind::Constant(value) =
        operation.op_kind()
    {
        Some(value)
    } else {
        None
    };
    let Some((format, bits)) = super::encodable_float_constant_value(
        constant,
        operation.result,
        state.environment.target().architecture,
    ) else {
        return Ok(false);
    };
    let destination_vec =
        state.register(result.value, result.definition_site, result.scalar_type)?;
    state.registers[destination_vec.0 as usize].class = reg_keys.vec128_class;
    let provenance = operation_provenance(operation, [result.value]);
    state.emit(
        SelectedInstructionKind::MaterializeScalarFloatImmediate { format, bits },
        imm_key,
        &[destination_vec],
        provenance,
    )?;
    state.live_float_registers.insert(
        result.value,
        destination_vec,
        result.definition_site,
        result.scalar_type,
        true,
    );
    Ok(true)
}

pub(crate) fn fusable_branch_compare(
    kind: &LegalizedScalarInstructionKind,
    target: target::NativeTarget,
) -> Option<(
    IeeeFloatFormat,
    semantic_vocabulary::IeeeFloatComparisonOperation,
)> {
    if classify_supported_float_op(kind, target) != Some(SupportedFloatOp::Compare) {
        return None;
    }
    let LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { realization, .. } = kind
    else {
        return None;
    };
    let FloatOp::Compare(cmp) = realization.operation else {
        return None;
    };
    match (target.architecture, cmp) {
        (
            target::Architecture::X86_64,
            semantic_vocabulary::IeeeFloatComparisonOperation::Less
            | semantic_vocabulary::IeeeFloatComparisonOperation::LessOrEqual
            | semantic_vocabulary::IeeeFloatComparisonOperation::Greater
            | semantic_vocabulary::IeeeFloatComparisonOperation::GreaterOrEqual,
        ) => Some((realization.format, cmp)),
        (
            target::Architecture::Aarch64,
            semantic_vocabulary::IeeeFloatComparisonOperation::Equal
            | semantic_vocabulary::IeeeFloatComparisonOperation::NotEqual
            | semantic_vocabulary::IeeeFloatComparisonOperation::Less
            | semantic_vocabulary::IeeeFloatComparisonOperation::LessOrEqual
            | semantic_vocabulary::IeeeFloatComparisonOperation::Greater
            | semantic_vocabulary::IeeeFloatComparisonOperation::GreaterOrEqual,
        ) => Some((realization.format, cmp)),
        _ => None,
    }
}

pub(crate) fn emit_branch_compare(
    operation: &EmissionRow<'_>,
    state: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let result = operation
        .result
        .ok_or(SelectedInstructionError::custody())?;
    let LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic {
        realization,
        arguments: values,
        ..
    } = operation.payload()
    else {
        return Err(SelectedInstructionError::custody());
    };
    let Some((format, cmp)) =
        fusable_branch_compare(operation.payload(), state.environment.target())
    else {
        return Err(SelectedInstructionError::custody());
    };
    let register_keys = state
        .scalar_float_plan
        .keys
        .ok_or(SelectedInstructionError::custody())?;
    let compare_flags_key = register_keys
        .compare_flags_key
        .ok_or(SelectedInstructionError::custody())?;
    let scalar = realization.operation.result_type(format);
    let operand = realization.operation.operand_type(format);
    if result.scalar_type.as_checking() != scalar || values.len() != 2 {
        return Err(SelectedInstructionError::custody());
    }
    let left_operand = ensure_vec_operand(values[0], operand, register_keys, state)?;
    let right_operand = ensure_vec_operand(values[1], operand, register_keys, state)?;
    let swap_operands = match state.environment.target().architecture {
        target::Architecture::X86_64 => matches!(
            cmp,
            semantic_vocabulary::IeeeFloatComparisonOperation::Less
                | semantic_vocabulary::IeeeFloatComparisonOperation::LessOrEqual
        ),
        target::Architecture::Aarch64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64
        | target::Architecture::Alpha
        | target::Architecture::Riscv64 => matches!(
            cmp,
            semantic_vocabulary::IeeeFloatComparisonOperation::Greater
                | semantic_vocabulary::IeeeFloatComparisonOperation::GreaterOrEqual
        ),
    };
    let operands = if swap_operands {
        [right_operand, left_operand]
    } else {
        [left_operand, right_operand]
    };
    let provenance = operation_provenance(
        operation,
        values
            .iter()
            .copied()
            .chain([result.value])
            .collect::<Vec<_>>(),
    );
    state.emit(
        SelectedInstructionKind::ScalarFloatCompareFlags { format },
        compare_flags_key,
        &operands,
        provenance,
    )
}

pub(crate) fn emit(
    operation: &EmissionRow<'_>,
    state: &mut Builder<'_>,
) -> Result<Option<VirtualRegisterId>, SelectedInstructionError> {
    let result = operation
        .result
        .ok_or(SelectedInstructionError::custody())?;
    let LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic {
        realization,
        arguments: values,
        ..
    } = operation.payload()
    else {
        return Err(SelectedInstructionError::custody());
    };
    let (arithmetic, format) = (&realization.operation, &realization.format);
    let form = IeeeFloatArithmeticForm {
        operation: *arithmetic,
        format: *format,
    };
    let scalar = arithmetic.result_type(*format);
    let operand = arithmetic.operand_type(*format);
    if !realization.supports_target(state.environment.target()) {
        return Err(SelectedInstructionError::custody());
    }
    if result.scalar_type.as_checking() != scalar || values.len() != form.operand_count() {
        return Err(SelectedInstructionError::custody());
    }

    if let Some(reg_keys) = state.scalar_float_plan.keys
        && let Some(supported) =
            classify_supported_float_op(operation.payload(), state.environment.target())
    {
        let mut vec_operands = [VirtualRegisterId(0); 3];
        let mut vec_operand_len = 0usize;
        for &value in values.iter() {
            vec_operands[vec_operand_len] = ensure_vec_operand(value, operand, reg_keys, state)?;
            vec_operand_len += 1;
        }
        let provenance = operation_provenance(
            operation,
            values
                .iter()
                .copied()
                .chain([result.value])
                .collect::<Vec<_>>(),
        );
        match supported {
            SupportedFloatOp::Compare => {
                let output =
                    state.register(result.value, result.definition_site, result.scalar_type)?;
                state.emit(
                    SelectedInstructionKind::ScalarFloatCompareReg { form },
                    reg_keys.compare_key,
                    &[vec_operands[0], vec_operands[1], output],
                    provenance,
                )?;
                return Ok(Some(output));
            }
            SupportedFloatOp::Binary | SupportedFloatOp::Unary => {
                // A scratch result needs a second instruction to define the source
                // value. Preserve both identities there for exact foreign homes.
                // Only the arithmetic instruction settles the operation's work.
                let result_transport = || obligation_provenance(operation, &[result.value], &[]);
                let (kind, key, dst_operand_index) = match supported {
                    SupportedFloatOp::Binary => (
                        SelectedInstructionKind::ScalarFloatBinaryReg { form },
                        reg_keys.binary_key,
                        2u16,
                    ),
                    SupportedFloatOp::Unary => (
                        SelectedInstructionKind::ScalarFloatUnaryReg { form },
                        reg_keys.unary_key,
                        1u16,
                    ),
                    SupportedFloatOp::Compare => unreachable!(),
                };
                if matches!(supported, SupportedFloatOp::Binary) && reg_keys.binary_ties_left {
                    // Legacy SSE2 scalar binary ops (`addsd`/`subsd`/`mulsd`/`divsd`) tie
                    // destination operand 2 to left input operand 0. Copy `left` into a fresh
                    // scratch register so a still-live shared input never interferes with the
                    // tied destination (`TiedRegistersInterfere`); when `left` is dead, the
                    // allocator coalesces the copy away.
                    let copy_key = reg_keys
                        .copy_float64_key
                        .ok_or_else(SelectedInstructionError::custody)?;
                    let copied_left =
                        alloc_vec_scratch(state, reg_keys.vec128_class, result.scalar_type, 1)?;
                    state.emit(
                        SelectedInstructionKind::CopyFloat64,
                        copy_key,
                        &[vec_operands[0], copied_left],
                        super::super::super::value_provenance(values[0]),
                    )?;
                    vec_operands[0] = copied_left;
                }
                if state.scalar_float_plan.is_vec_only(result.value) {
                    let destination_vec =
                        state.register(result.value, result.definition_site, result.scalar_type)?;
                    state.registers[destination_vec.0 as usize].class = reg_keys.vec128_class;
                    vec_operands[vec_operand_len] = destination_vec;
                    vec_operand_len += 1;
                    state.emit(kind, key, &vec_operands[..vec_operand_len], provenance)?;
                    state.live_float_registers.insert(
                        result.value,
                        destination_vec,
                        result.definition_site,
                        result.scalar_type,
                        true,
                    );
                    return Ok(None);
                }
                if state.scalar_float_plan.is_float64(result.value) {
                    let f64_out =
                        state.register(result.value, result.definition_site, result.scalar_type)?;
                    state.registers[f64_out.0 as usize].class = reg_keys.float64_class;
                    let live_register = if reg_keys.uses_float64() {
                        vec_operands[vec_operand_len] = f64_out;
                        vec_operand_len += 1;
                        state.emit(kind, key, &vec_operands[..vec_operand_len], provenance)?;
                        f64_out
                    } else {
                        let destination_vec = alloc_vec_scratch(
                            state,
                            reg_keys.vec128_class,
                            result.scalar_type,
                            dst_operand_index,
                        )?;
                        vec_operands[vec_operand_len] = destination_vec;
                        vec_operand_len += 1;
                        state.emit(kind, key, &vec_operands[..vec_operand_len], provenance)?;
                        state.emit(
                            SelectedInstructionKind::Vector128ToFloat64,
                            reg_keys
                                .vec128_to_float64_key
                                .expect("non-unified float64 path requires vec128_to_float64_key"),
                            &[destination_vec, f64_out],
                            result_transport(),
                        )?;
                        destination_vec
                    };
                    state.float64_definitions.push((
                        result.value,
                        f64_out,
                        result.definition_site,
                        result.scalar_type,
                    ));
                    state.live_float_registers.insert_with_shadow_cap(
                        result.value,
                        live_register,
                        result.definition_site,
                        result.scalar_type,
                        false,
                        reg_keys.max_live_gpr_shadows,
                    );
                    return Ok(None);
                }
                let destination_vec = alloc_vec_scratch(
                    state,
                    reg_keys.vec128_class,
                    result.scalar_type,
                    dst_operand_index,
                )?;
                vec_operands[vec_operand_len] = destination_vec;
                vec_operand_len += 1;
                state.emit(kind, key, &vec_operands[..vec_operand_len], provenance)?;
                let output =
                    state.register(result.value, result.definition_site, result.scalar_type)?;
                let (to_kind, to_key) = reg_keys.vec_to_gpr_for(result.scalar_type);
                state.emit(
                    to_kind,
                    to_key,
                    &[destination_vec, output],
                    result_transport(),
                )?;
                state.live_float_registers.insert_with_shadow_cap(
                    result.value,
                    destination_vec,
                    result.definition_site,
                    result.scalar_type,
                    false,
                    reg_keys.max_live_gpr_shadows,
                );
                return Ok(Some(output));
            }
        }
    }

    let mut registers = Vec::with_capacity(values.len() + 1);
    for value in values.iter() {
        let (_, register, _, value_type) = state
            .resolve(*value)
            .ok_or(SelectedInstructionError::custody())?;
        if value_type.as_checking() != operand {
            return Err(SelectedInstructionError::custody());
        }
        registers.push(register);
    }
    let keys = state.constraints;
    let key = keys
        .for_semantic(selected_instructions::MachineSemanticKind::NearestIeeeFloatArithmetic(form))
        .ok_or(SelectedInstructionError::custody())?;
    let output = state.register(result.value, result.definition_site, result.scalar_type)?;
    registers.push(output);
    state.emit(
        SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
        key,
        &registers,
        operation_provenance(
            operation,
            values
                .iter()
                .copied()
                .chain([result.value])
                .collect::<Vec<_>>(),
        ),
    )?;
    Ok(Some(output))
}
