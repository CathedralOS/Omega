// Scalar integer/Boolean comparisons, `BooleanNot`, and fused branch comparison emission.

use super::super::{
    Builder, IntegerSign, IntegerValue, SelectedInstructionKind, VirtualRegisterId,
};
use super::integer_arithmetic::{
    ImmediateCapabilities, ImmediateConstants, merged_operation_provenance,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use legalized_operations::LegalizedScalarComparison;

fn compare_capabilities(state: &Builder<'_>) -> ImmediateCapabilities {
    ImmediateCapabilities {
        architecture: state.environment.target().architecture,
        add_i64_immediate: state
            .catalog
            .constraint(state.constraints.add_i64_immediate)
            .is_some(),
        subtract_i64_immediate: state
            .catalog
            .constraint(state.constraints.subtract_i64_immediate)
            .is_some(),
        compare_i64_immediate: state
            .catalog
            .constraint(state.constraints.compare_i64_immediate)
            .is_some(),
    }
}

pub(crate) fn emit(
    operation: &EmissionRow<'_>,
    immediate_constants: &ImmediateConstants<'_>,
    state: &mut Builder<'_>,
    prefer_less_than_flags: bool,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let result = operation
        .result
        .ok_or(SelectedInstructionError::custody())?;
    if !matches!(
        result.scalar_type,
        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
    ) {
        return Err(SelectedInstructionError::custody());
    }
    use legalized_operations::control_flow::slab::NativeOpKind;
    let (comparison, comparison_key, operands, operand_len, provenance, materialize) =
        match operation.op_kind() {
            NativeOpKind::Compare {
                predicate,
                operand_type: &operand_type,
                right_operand_type: &right_operand_type,
                left,
                right,
            } => {
                if let Some(folded) = immediate_constants.static_compare(operation) {
                    let left_folded = folded.folded_constant.is_some()
                        && folded.folded_constant_value == Some(left);
                    let right_folded = folded.folded_constant.is_some()
                        && folded.folded_constant_value == Some(right);
                    // An input used only by this folded comparison has no
                    // register. Retain the type checks on every live input.
                    if !left_folded && state.required_values.contains(&left) {
                        let (_, _, _, actual_left_type) = state
                            .resolve(left)
                            .ok_or(SelectedInstructionError::custody())?;
                        if actual_left_type != operand_type {
                            return Err(SelectedInstructionError::custody());
                        }
                    }
                    if !right_folded && state.required_values.contains(&right) {
                        let (_, _, _, actual_right_type) = state
                            .resolve(right)
                            .ok_or(SelectedInstructionError::custody())?;
                        if actual_right_type != right_operand_type {
                            return Err(SelectedInstructionError::custody());
                        }
                    }
                    let output =
                        state.register(result.value, result.definition_site, result.scalar_type)?;
                    state.emit_materialize_i64(
                        IntegerValue::Unsigned(u128::from(folded.result)),
                        output,
                        merged_operation_provenance(
                            folded.folded_constant,
                            operation,
                            vec![left, right, result.value],
                            Vec::new(),
                        ),
                    )?;
                    return Ok(output);
                }
                let caps = compare_capabilities(state);
                if let Some(folded) = immediate_constants.compare_immediate(operation, caps, false)
                {
                    let (_, register, _, actual_type) = state
                        .resolve(folded.operand)
                        .ok_or(SelectedInstructionError::custody())?;
                    if folded.folded_constant.is_none() {
                        let (_, _, _, constant_type) = state
                            .resolve(folded.constant)
                            .ok_or(SelectedInstructionError::custody())?;
                        if constant_type != operand_type {
                            return Err(SelectedInstructionError::custody());
                        }
                    }
                    if actual_type != operand_type || operand_type != right_operand_type {
                        return Err(SelectedInstructionError::custody());
                    }
                    let signed = comparison_signedness(operand_type, predicate)
                        .ok_or_else(SelectedInstructionError::custody)?;
                    let rewrite_le_to_lt = prefer_less_than_flags
                        && predicate == LegalizedScalarComparison::LessOrEqual
                        && folded.operand == left
                        && matches!(
                            operand_type,
                            semantic_vocabulary::ClosedScalarType::Integer(_)
                        )
                        && folded.immediate < 4095
                        && caps.compare_i64_immediate;
                    let (effective_predicate, effective_immediate) = if rewrite_le_to_lt {
                        (LegalizedScalarComparison::LessThan, folded.immediate + 1)
                    } else {
                        (predicate, folded.immediate)
                    };
                    let (kind, key) = if effective_immediate == 0 {
                        (
                            SelectedInstructionKind::CompareI64Zero,
                            state.constraints.compare_i64_zero,
                        )
                    } else {
                        (
                            SelectedInstructionKind::CompareI64Immediate {
                                immediate: selected_instructions::SelectedInt64Immediate::unsigned(
                                    effective_immediate.into(),
                                ),
                            },
                            state.constraints.compare_i64_immediate,
                        )
                    };
                    (
                        kind,
                        key,
                        [register, register],
                        1usize,
                        merged_operation_provenance(
                            folded.folded_constant,
                            operation,
                            vec![left, right, result.value],
                            Vec::new(),
                        ),
                        materialize_comparison(effective_predicate, signed),
                    )
                } else {
                    let (_, left_register, _, left_type) = state
                        .resolve(left)
                        .ok_or(SelectedInstructionError::custody())?;
                    let (_, right_register, _, right_type) = state
                        .resolve(right)
                        .ok_or(SelectedInstructionError::custody())?;
                    if left_type != operand_type || right_type != right_operand_type {
                        return Err(SelectedInstructionError::custody());
                    }
                    if left_type != right_type {
                        return mixed_integer(
                            operation,
                            state,
                            left_register,
                            right_register,
                            left_type,
                            right_type,
                            predicate,
                        );
                    }
                    let signed = comparison_signedness(operand_type, predicate)
                        .ok_or_else(SelectedInstructionError::custody)?;
                    let materialize = materialize_comparison(predicate, signed);
                    (
                        SelectedInstructionKind::CompareI64,
                        state.constraints.compare_i64,
                        [left_register, right_register],
                        2usize,
                        operation_provenance(operation, [left, right, result.value]),
                        materialize,
                    )
                }
            }
            NativeOpKind::BooleanNot { operand } => {
                let (_, input, _, carrier) = state
                    .resolve(operand)
                    .ok_or(SelectedInstructionError::custody())?;
                if !matches!(
                    carrier,
                    semantic_vocabulary::ClosedScalarType::BooleanBits(_)
                ) {
                    return Err(SelectedInstructionError::custody());
                }
                (
                    SelectedInstructionKind::CompareI64Zero,
                    state.constraints.compare_i64_zero,
                    [input, input],
                    1usize,
                    operation_provenance(operation, [operand, result.value]),
                    SelectedInstructionKind::MaterializeBooleanEqual,
                )
            }
            NativeOpKind::Constant(_)
            | NativeOpKind::Call(_)
            | NativeOpKind::NormalizedForeignCall(_)
            | NativeOpKind::BitwiseNot { .. }
            | NativeOpKind::WrappingAdd { .. }
            | NativeOpKind::WrappingSubtract { .. }
            | NativeOpKind::WrappingMultiply { .. }
            | NativeOpKind::WrappingShiftLeft { .. }
            | NativeOpKind::WrappingShiftRight { .. }
            | NativeOpKind::BitwiseAnd { .. }
            | NativeOpKind::BitwiseOr { .. }
            | NativeOpKind::BitwiseXor { .. }
            | NativeOpKind::ExactBinary { .. }
            | NativeOpKind::Structural(_) => return Err(SelectedInstructionError::custody()),
        };
    state.emit(
        comparison,
        comparison_key,
        &operands[..operand_len],
        provenance,
    )?;
    let output = state.register(result.value, result.definition_site, result.scalar_type)?;
    state.emit(
        materialize,
        state.constraints.materialize_boolean,
        &[output],
        super::super::value_provenance(result.value),
    )?;
    Ok(output)
}

pub(crate) fn emit_branch_comparison(
    function: usize,
    operation: &EmissionRow<'_>,
    immediate_constants: &ImmediateConstants<'_>,
    builder: &mut Builder<'_>,
    allow_static_fold: bool,
) -> Result<(), SelectedInstructionError> {
    let invalid = || SelectedInstructionError::unsupported_shape(function);
    let result = operation.result.ok_or_else(invalid)?;
    let scalar_type = result.scalar_type;
    let legalized_operations::control_flow::slab::NativeOpKind::Compare {
        predicate,
        operand_type,
        right_operand_type,
        left,
        right,
    } = operation.op_kind()
    else {
        return Err(invalid());
    };
    let (predicate, left, right) = (&predicate, &left, &right);
    if operand_type != right_operand_type {
        return Err(invalid());
    }
    comparison_signedness(*operand_type, *predicate).ok_or_else(invalid)?;
    if allow_static_fold && let Some(folded) = immediate_constants.static_compare(operation) {
        let left_folded =
            folded.folded_constant.is_some() && folded.folded_constant_value == Some(*left);
        let right_folded =
            folded.folded_constant.is_some() && folded.folded_constant_value == Some(*right);
        if !left_folded && builder.required_values.contains(left) {
            let (_, _, _, actual_left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            if actual_left_type != *operand_type {
                return Err(invalid());
            }
        }
        if !right_folded && builder.required_values.contains(right) {
            let (_, _, _, actual_right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            if actual_right_type != *right_operand_type {
                return Err(invalid());
            }
        }
        if !matches!(
            scalar_type,
            semantic_vocabulary::ClosedScalarType::BooleanBits(_)
        ) {
            return Err(invalid());
        }
        builder.branch_compare_inverted = false;
        builder.static_branch_result = Some((
            folded.result,
            merged_operation_provenance(
                folded.folded_constant,
                operation,
                vec![*left, *right, result.value],
                Vec::new(),
            ),
        ));
        return Ok(());
    }
    builder.static_branch_result = None;
    if let Some(folded) =
        immediate_constants.compare_immediate(operation, compare_capabilities(builder), true)
    {
        let (_, register, _, actual_type) = builder.resolve(folded.operand).ok_or_else(invalid)?;
        if folded.folded_constant.is_none() {
            let (_, _, _, constant_type) = builder.resolve(folded.constant).ok_or_else(invalid)?;
            if constant_type != *operand_type {
                return Err(invalid());
            }
        }
        if actual_type != *operand_type
            || !matches!(
                scalar_type,
                semantic_vocabulary::ClosedScalarType::BooleanBits(_)
            )
        {
            return Err(invalid());
        }
        let (kind, key) = if folded.immediate == 0 {
            (
                SelectedInstructionKind::CompareI64Zero,
                builder.constraints.compare_i64_zero,
            )
        } else {
            (
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::unsigned(
                        folded.immediate.into(),
                    ),
                },
                builder.constraints.compare_i64_immediate,
            )
        };
        builder.branch_compare_inverted = folded.invert_branch;
        return builder.emit(
            kind,
            key,
            &[register],
            merged_operation_provenance(
                folded.folded_constant,
                operation,
                vec![*left, *right, result.value],
                Vec::new(),
            ),
        );
    }
    builder.branch_compare_inverted = false;
    let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
    let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
    if left_type != *operand_type
        || right_type != left_type
        || !matches!(
            scalar_type,
            semantic_vocabulary::ClosedScalarType::BooleanBits(_)
        )
    {
        return Err(invalid());
    }
    let operands = if matches!(
        predicate,
        legalized_operations::LegalizedScalarComparison::LessOrEqual
    ) {
        [right_register, left_register]
    } else {
        [left_register, right_register]
    };
    builder.emit(
        SelectedInstructionKind::CompareI64,
        builder.constraints.compare_i64,
        &operands,
        operation_provenance(operation, [*left, *right, result.value]),
    )?;
    Ok(())
}

pub(crate) fn merge_static_branch_provenance(
    mut compare_provenance: super::super::SelectedInstructionProvenance,
    not_rows: &[legalized_operations::native_geometry::NativeRow<'_>],
    condition: semantic_vocabulary::ValueId,
) -> super::super::SelectedInstructionProvenance {
    for not_row in not_rows {
        if !compare_provenance
            .operations_slice()
            .contains(&not_row.operation)
        {
            compare_provenance.extend_operations([not_row.operation]);
        }
        if let Some(result_info) = not_row.result
            && !compare_provenance
                .values_slice()
                .contains(&result_info.value)
        {
            compare_provenance.extend_values([result_info.value]);
        }
        for &settlement in not_row.work.iter() {
            compare_provenance.merge_work(settlement);
        }
    }
    if not_rows.is_empty() && !compare_provenance.values_slice().contains(&condition) {
        compare_provenance.extend_values([condition]);
    }
    compare_provenance
}

pub(super) fn comparison_signedness(
    operand: semantic_vocabulary::ClosedScalarType,
    predicate: LegalizedScalarComparison,
) -> Option<bool> {
    match operand {
        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
            if predicate == LegalizedScalarComparison::Equal =>
        {
            Some(false)
        }
        semantic_vocabulary::ClosedScalarType::Integer(integer)
            if calling_conventions::ValueShape::for_internal_scalar(operand).is_some() =>
        {
            Some(integer.sign() == IntegerSign::Signed)
        }
        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
        | semantic_vocabulary::ClosedScalarType::Integer(_)
        | semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
        | semantic_vocabulary::ClosedScalarType::Callable(_) => None,
    }
}

fn mixed_integer(
    operation: &EmissionRow<'_>,
    state: &mut Builder<'_>,
    left_register: VirtualRegisterId,
    right_register: VirtualRegisterId,
    left_type: semantic_vocabulary::ClosedScalarType,
    right_type: semantic_vocabulary::ClosedScalarType,
    predicate: LegalizedScalarComparison,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let (
        semantic_vocabulary::ClosedScalarType::Integer(left_type),
        semantic_vocabulary::ClosedScalarType::Integer(right_type),
    ) = (left_type, right_type)
    else {
        return Err(SelectedInstructionError::custody());
    };
    if left_type.is_address()
        || right_type.is_address()
        || left_type.bits() > 64
        || right_type.bits() > 64
    {
        return Err(SelectedInstructionError::custody());
    }
    let result = operation
        .result
        .ok_or(SelectedInstructionError::custody())?;
    let legalized_operations::control_flow::slab::NativeOpKind::Compare { left, right, .. } =
        operation.op_kind()
    else {
        return Err(SelectedInstructionError::custody());
    };
    let semantic_vocabulary::ClosedScalarType::BooleanBits(comparison_width) = result.scalar_type
    else {
        return Err(SelectedInstructionError::custody());
    };
    let mut sequence = super::super::ValueSequence {
        state,
        comparison_width,
        value: result.value,
        site: result.definition_site,
        provenance: operation_provenance(operation, [left, right, result.value]),
    };
    let left = sequence.normalize(left_register, left_type)?;
    let right = sequence.normalize(right_register, right_type)?;
    if left_type.sign() == right_type.sign() {
        return sequence.compare(
            left,
            right,
            materialize_comparison(predicate, left_type.sign() == IntegerSign::Signed),
        );
    }
    let zero = sequence.signed_zero()?;
    let signed_left = left_type.sign() == IntegerSign::Signed;
    let signed = if signed_left { left } else { right };
    let signed_left_order = signed_left && predicate != LegalizedScalarComparison::Equal;
    // Compare the two operands in 64-bit unsigned form, then combine with a
    // sign test on the signed operand using boolean ordering (`0` < `1`):
    // - For `signed < unsigned` or `signed <= unsigned`, a negative `signed`
    //   makes the comparison true (`sign_condition` is `0 <= signed`, so
    //   `0 <= raw` is always true and `1 <= raw` requires `raw == 1`).
    // - For `==` or `unsigned <(=) signed`, a negative `signed` makes the
    //   comparison false (`sign_condition` is `signed < 0`, so `sign_condition < raw`
    //   holds only when `signed >= 0` and `raw == 1`).
    let sign_condition = if signed_left_order {
        sequence.compare(
            zero,
            signed,
            materialize_comparison(LegalizedScalarComparison::LessOrEqual, true),
        )?
    } else {
        sequence.compare(
            signed,
            zero,
            materialize_comparison(LegalizedScalarComparison::LessThan, true),
        )?
    };
    let raw = sequence.compare(left, right, materialize_comparison(predicate, false))?;
    sequence.compare(
        sign_condition,
        raw,
        materialize_comparison(
            if signed_left_order {
                LegalizedScalarComparison::LessOrEqual
            } else {
                LegalizedScalarComparison::LessThan
            },
            false,
        ),
    )
}

/// The boolean a comparison materializes after `CompareI64`.
fn materialize_comparison(
    predicate: LegalizedScalarComparison,
    signed: bool,
) -> SelectedInstructionKind {
    match (predicate, signed) {
        (LegalizedScalarComparison::Equal, _) => SelectedInstructionKind::MaterializeBooleanEqual,
        (LegalizedScalarComparison::LessThan, true) => {
            SelectedInstructionKind::MaterializeBooleanI64LessThan
        }
        (LegalizedScalarComparison::LessThan, false) => {
            SelectedInstructionKind::MaterializeBooleanU64LessThan
        }
        (LegalizedScalarComparison::LessOrEqual, true) => {
            SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
        }
        (LegalizedScalarComparison::LessOrEqual, false) => {
            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
        }
    }
}

impl super::super::ValueSequence<'_, '_> {
    fn normalize(
        &mut self,
        input: VirtualRegisterId,
        carrier: semantic_vocabulary::ClosedIntegerType,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let (kind, key) =
            crate::instruction_selection::selection::scalar_call_abi::integer_carrier_transfer(
                semantic_vocabulary::ClosedScalarType::Integer(carrier),
                self.state.constraints,
            );
        if kind == SelectedInstructionKind::CopyI64 {
            return Ok(input);
        }
        let carrier = semantic_vocabulary::ClosedIntegerType::new(carrier.sign(), 64)
            .map_err(|_| SelectedInstructionError::custody())?;
        let output = self.state.register(
            self.value,
            self.site,
            semantic_vocabulary::ClosedScalarType::Integer(carrier),
        )?;
        let provenance = self.provenance();
        self.state.emit(kind, key, &[input, output], provenance)?;
        Ok(output)
    }

    fn signed_zero(&mut self) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let carrier = semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Signed, 64)
            .map_err(|_| SelectedInstructionError::custody())?;
        let output = self.state.register(
            self.value,
            self.site,
            semantic_vocabulary::ClosedScalarType::Integer(carrier),
        )?;
        let provenance = self.provenance();
        self.state.emit_materialize_i64(
            semantic_vocabulary::IntegerValue::Signed(0),
            output,
            provenance,
        )?;
        Ok(output)
    }
}

#[cfg(test)]
mod tests {
    use super::merge_static_branch_provenance;
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use selected_instructions::{SelectedInstructionProvenance, SelectedInstructionProvenanceData};
    use semantic_vocabulary::{MachineId, ObligationId, OperationId, ValueId};

    #[test]
    fn merge_static_branch_provenance_preserves_inlined_metadata() {
        let operation = OperationId::new(1).unwrap();
        let cond = ValueId::new(2).unwrap();
        let machine = MachineId::new(7).unwrap();
        let obl = ObligationId::new(8).unwrap();

        let mut cmp_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![operation],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Operation(operation),
                    units: 1,
                }],
                ..Default::default()
            });
        cmp_prov.set_inlined_machine(machine);
        cmp_prov.push_inlined_obligation(machine, obl);

        let merged = merge_static_branch_provenance(cmp_prov, &[], cond);
        assert_eq!(merged.inlined_machine(), Some(machine));
        assert_eq!(merged.inlined_obligations(), &[(machine, obl)]);
        assert_eq!(merged.values_slice(), vec![cond]);
        assert!(merged.work_settles_only_claimed_sites());
    }
}
