use super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedInstructionKind, VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use selected_instructions::{FloatResultPolicyForm, FloatResultPolicyKind, MachineSemanticKind};
use semantic_vocabulary::ScalarType;
use terminal_psi::FloatResultPolicy;
pub(crate) fn emit(
    operation: &legalized_operations::LegalizedScalarInstruction,
    state: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let result = operation
        .result
        .ok_or(SelectedInstructionError::custody())?;
    let LegalizedScalarInstructionKind::FloatResultPolicy { format, policy } = operation.kind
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
    let mut values = policy.operands();
    let mut registers = Vec::with_capacity(values.len() + 1);
    for &value in &values {
        let (_, register, _, _) = state
            .resolve(value)
            .ok_or(SelectedInstructionError::custody())?;
        registers.push(register);
    }
    let key = state
        .constraints
        .keys
        .for_semantic(MachineSemanticKind::FloatResultPolicy(form))
        .ok_or(SelectedInstructionError::custody())?;
    let output = state.register(result.value, result.definition_site, result.scalar_type)?;
    registers.push(output);
    values.push(result.value);
    state.emit(
        SelectedInstructionKind::FloatResultPolicy { form },
        key,
        &registers,
        operation_provenance(operation, values),
    )?;
    Ok(output)
}
