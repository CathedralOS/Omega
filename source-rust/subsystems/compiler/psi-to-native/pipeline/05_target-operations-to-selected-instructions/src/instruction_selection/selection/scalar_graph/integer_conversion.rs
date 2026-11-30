use super::{Builder, LegalizedScalarInstructionKind, VirtualRegisterId};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use legalized_operations::LegalizedScalarInstruction;

pub(crate) fn emit(
    _source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    function: usize,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let invalid = || SelectedInstructionError::unsupported_shape(function);
    let result = operation.result.as_ref().ok_or_else(invalid)?;
    let scalar_type = result.scalar_type;
    let constraints = builder.constraints;
    let (operand, source_type) = match &operation.kind {
        LegalizedScalarInstructionKind::IntegerWiden {
            operand,
            source_type,
        }
        | LegalizedScalarInstructionKind::IntegerExactCast {
            operand,
            source_type,
            ..
        } => (
            operand,
            semantic_vocabulary::ClosedScalarType::Integer(*source_type),
        ),
        LegalizedScalarInstructionKind::ScalarRepresentationView {
            operand,
            source_type,
        } => (operand, *source_type),
        _ => return Err(invalid()),
    };
    let (_, input, _, actual_type) = builder.resolve(*operand).ok_or_else(invalid)?;
    if actual_type != source_type {
        return Err(invalid());
    }
    let normalization = crate::instruction_selection::selection::integer_conversion::normalization(
        &operation.kind,
        scalar_type,
    )
    .ok_or_else(invalid)?;
    let output = builder.register(result.value, result.definition_site, scalar_type)?;
    builder.emit(
        normalization,
        crate::instruction_selection::selection::scalar_call_abi::normalization_constraint(
            normalization,
            &constraints.keys,
        ),
        &[input, output],
        operation_provenance(operation, vec![*operand, result.value]),
    )?;
    Ok(output)
}
