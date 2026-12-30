// Instruction selection for trapping and saturating IEEE-754 float result policies.

use super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedInstructionKind, VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use selected_instructions::{FloatResultPolicyForm, FloatResultPolicyKind, MachineSemanticKind};
use semantic_vocabulary::ScalarType;
use terminal_psi::FloatResultPolicy;
pub(crate) fn emit(
    operation: &EmissionRow<'_>,
    state: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let result = operation
        .result
        .ok_or(SelectedInstructionError::custody())?;
    let LegalizedScalarInstructionKind::FloatResultPolicy { format, policy } = *operation.payload()
    else {
        return Err(SelectedInstructionError::custody());
    };
    let scalar_type = ScalarType::IeeeFloat(format);
    if result.scalar_type.as_checking() != scalar_type
        || !policy.accepts_operand_types(format, |value| {
            state
                .resolve(value)
                .map(|(_, _, _, kind)| kind.as_checking())
        })
    {
        return Err(SelectedInstructionError::custody());
    }
    let form = FloatResultPolicyForm {
        format,
        policy: match policy {
            FloatResultPolicy::Trapping { .. } => FloatResultPolicyKind::Trapping,
            FloatResultPolicy::Saturating { .. } => FloatResultPolicyKind::Saturating,
        },
    };
    // Provenance owns the inputs followed by the output. Only saturation
    // needs the extra eligibility register.
    let values: Vec<_> = policy.operands().chain([result.value]).collect();
    let input_count = values.len() - 1;
    let mut registers = [VirtualRegisterId(0); 3];
    for (index, &value) in values[..input_count].iter().enumerate() {
        let (_, register, _, _) = state
            .resolve(value)
            .ok_or(SelectedInstructionError::custody())?;
        registers[index] = register;
    }
    let key = state
        .constraints
        .for_semantic(MachineSemanticKind::FloatResultPolicy(form))
        .ok_or(SelectedInstructionError::custody())?;
    let output = state.register(result.value, result.definition_site, result.scalar_type)?;
    registers[input_count] = output;
    state.emit(
        SelectedInstructionKind::FloatResultPolicy { form },
        key,
        &registers[..values.len()],
        operation_provenance(operation, values),
    )?;
    Ok(output)
}
