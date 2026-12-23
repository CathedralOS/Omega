// Lowers bounded owned byte-sequence concatenation after verifying that both
// operands are non-aliasing shared borrows paired with their observed u64
// lengths.

use super::RowSite;
use super::aggregate_results::established_home;
use crate::target_lowering::LoweringError;
use crate::target_lowering::function_signature::PreparedFunctionSignature;
use crate::target_lowering::scalar::descriptor_operands::observes_count;
use abstract_operations::AbstractOperation;
use semantic_vocabulary::IntegerSign;
use target_operations::TargetUnitOperation;
use terminal_psi::control_flow::ByteSequenceOperand;
use terminal_psi::{StructuralAccess, StructuralMultiplicity};

pub(crate) fn lower<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
    prepared: &PreparedFunctionSignature,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::EstablishByteSequenceConcatenation {
        psi_operation,
        result,
        left,
        right,
        capacity_obligation,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    if result.multiplicity != StructuralMultiplicity::Unrestricted
        || !result.claims.is_empty()
        || !result.projected_qualifications.is_empty()
        || !result.qualification_establishments.is_empty()
        || !types
            .get(result.structural_type)
            .is_some_and(|declaration| declaration.shape.is_bounded_owned_byte_sequence())
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let values = super::observations::scalar_values(live, &prepared.scalar_parameters, types)?;
    for operand in [left, right] {
        let (source, length) = match operand {
            ByteSequenceOperand::Whole { source, length } => {
                if source.access != StructuralAccess::SharedBorrow || source.place == result.place {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
                let (selected, indices) =
                    crate::target_lowering::scalar::descriptor_operands::descriptor_projection(
                        function,
                        types,
                        live.element_view_backings(),
                        source,
                    )?;
                if !indices.is_empty()
                    || !types.get(selected).is_some_and(|declaration| {
                        matches!(
                            declaration.shape,
                            terminal_psi::StructuralTypeShape::ByteSequence(_)
                        )
                    })
                    || !observes_count(function, &values, *length, source, true)
                {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
                (source.place, *length)
            }
            ByteSequenceOperand::Field {
                source,
                field,
                length,
            } => {
                let authority = super::primitive_storage::byte_field_observation(
                    function,
                    types,
                    prepared,
                    live,
                    source.place,
                    &source.path,
                    *field,
                    terminal_semantics::SequenceFieldObservation::Contents,
                )?;
                if source.access != StructuralAccess::SharedBorrow
                    || authority.access == StructuralAccess::WriteOnlyBorrow
                    || !function.operations().any(|candidate| {
                        matches!(candidate,
                    AbstractOperation::StructuralByteSequenceFieldLength {
                        source: measured, path, field: measured_field, result, ..
                    } if *measured == source.place && *path == source.path
                        && measured_field == field && result.value == *length)
                    })
                {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
                (source.place, *length)
            }
        };
        if source == result.place {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        let scalar = live
            .integers
            .get(&length)
            .ok_or(LoweringError::unsupported_control_flow(function.machine))?
            .scalar_type();
        if scalar.sign() != IntegerSign::Unsigned
            || scalar.bits() != Some(64)
            || scalar.is_address()
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
    }
    established_home(live, *psi_operation, result, types, function.machine)?;
    if live
        .views
        .insert(result.place, (*psi_operation, result.structural_type))
        .is_some()
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    operations.push(TargetUnitOperation::EstablishByteSequenceConcatenation {
        psi_operation: *psi_operation,
        result: result.clone(),
        left: left.clone(),
        right: right.clone(),
        capacity_obligation: *capacity_obligation,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}
