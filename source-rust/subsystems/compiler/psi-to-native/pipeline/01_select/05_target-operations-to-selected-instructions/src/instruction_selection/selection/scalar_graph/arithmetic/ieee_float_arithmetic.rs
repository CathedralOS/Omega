use super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedInstructionKind, VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use selected_instructions::IeeeFloatArithmeticForm;

pub(crate) fn emit(
    operation: &legalized_operations::LegalizedScalarInstruction,
    state: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let result = operation
        .result
        .ok_or(SelectedInstructionError::custody())?;
    let LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic {
        realization,
        arguments: values,
        ..
    } = &operation.kind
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
    let mut registers = Vec::with_capacity(values.len() + 1);
    for value in values {
        let (_, register, _, value_type) = state
            .resolve(*value)
            .ok_or(SelectedInstructionError::custody())?;
        if value_type.as_checking() != operand {
            return Err(SelectedInstructionError::custody());
        }
        registers.push(register);
    }
    let keys = &state.constraints.keys;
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
            values.iter().copied().chain([result.value]).collect(),
        ),
    )?;
    Ok(output)
}
