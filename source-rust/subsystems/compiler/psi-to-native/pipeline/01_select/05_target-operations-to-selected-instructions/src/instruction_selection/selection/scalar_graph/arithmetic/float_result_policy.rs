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
    let values = policy.operands();
    let mut registers = values
        .iter()
        .map(|value| {
            state
                .resolve(*value)
                .map(|(_, register, _, _)| register)
                .ok_or(SelectedInstructionError::custody())
        })
        .collect::<Result<Vec<_>, _>>()?;
    let key = state
        .constraints
        .keys
        .for_semantic(MachineSemanticKind::FloatResultPolicy(form))
        .ok_or(SelectedInstructionError::custody())?;
    let output = state.register(result.value, result.definition_site, result.scalar_type)?;
    registers.push(output);
    state.emit(
        SelectedInstructionKind::FloatResultPolicy { form },
        key,
        &registers,
        operation_provenance(
            operation,
            values.into_iter().chain([result.value]).collect(),
        ),
    )?;
    Ok(output)
}
