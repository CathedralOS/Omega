// Validates `EstablishByteSequenceConcatenation` rows and resolves bounded
// owned byte-sequence result and parameter types.

use crate::instruction_selection::selection::aggregate_result_input::call_result;
use crate::instruction_selection::selection::place_declaration::declares_operation_result;

use legalized_operations::{LegalizedScalarInstruction, LegalizedScalarInstructionKind};
use semantic_vocabulary::{PlaceId, StructuralTypeId};
use terminal_psi::control_flow::ByteSequenceOperand;
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity, StructuralTypeShape,
};

pub(crate) fn owned_type(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> Option<StructuralTypeId> {
    let signature = function.structural.as_ref()?;
    let mut matching = function.instructions().filter_map(|row| {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        let result = match &row.kind {
            LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                result, ..
            } => result,
            LegalizedScalarInstructionKind::Call(call) => call_result(function, call)?.0,
            _ => return None,
        };
        (result.place == place
            && result.multiplicity == StructuralMultiplicity::Unrestricted
            && result.projected_qualifications.is_empty()
            && result.qualification_establishments.is_empty()
            && result.claims.is_empty()
            && signature
                .structural_type(result.structural_type)
                .is_some_and(|declaration| declaration.shape.is_bounded_owned_byte_sequence()))
        .then_some(result.structural_type)
    });
    let structural_type = matching.next()?;
    matching.next().is_none().then_some(structural_type)
}

pub(crate) fn owner_layout_type(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> Option<StructuralTypeId> {
    owned_type(function, place).or_else(|| {
        let signature = function.structural.as_ref()?;
        let mut parameters = signature
            .parameters
            .iter()
            .map(|parameter| &parameter.semantic)
            .chain(function.block_structural_parameters())
            .filter(|parameter| parameter.place == place);
        let parameter = parameters.next()?;
        (parameters.next().is_none()
            && parameter.multiplicity == StructuralMultiplicity::Unrestricted
            && parameter.projected_qualifications.is_empty()
            && signature
                .structural_type(parameter.structural_type)
                .is_some_and(|declaration| declaration.shape.is_bounded_owned_byte_sequence()))
        .then_some(parameter.structural_type)
    })
}

pub(crate) fn capacity(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
) -> Option<u32> {
    let LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
        result,
        left,
        right,
        ..
    } = &row.kind
    else {
        return None;
    };
    let signature = function.structural.as_ref()?;
    if row.result.is_some()
        || result.multiplicity != StructuralMultiplicity::Unrestricted
        || !result.claims.is_empty()
        || !result.qualification_establishments.is_empty()
        || !result.projected_qualifications.is_empty()
        || !declares_operation_result(
            signature,
            result.place,
            row.operation,
            result.structural_type,
        )
    {
        return None;
    }
    let StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity }) =
        signature.structural_type(result.structural_type)?.shape
    else {
        return None;
    };
    for operand in [left, right] {
        if operand.source() == result.place {
            return None;
        }
        match operand {
            ByteSequenceOperand::Whole { source, .. } => {
                let root = crate::instruction_selection::selection::reference_input::root_type(
                    function,
                    source.place,
                )?;
                let geometry = crate::instruction_selection::structural_inputs::structural_reference_input::descriptor_source_geometry(
                    root, &source.path, function.geometry(),
                )?;
                if source.access == StructuralAccess::WriteOnlyBorrow
                    || !geometry.readable
                    || !matches!(
                        signature.structural_type(geometry.selected)?.shape,
                        StructuralTypeShape::ByteSequence(_)
                    )
                {
                    return None;
                }
            }
            ByteSequenceOperand::Field { .. } => {
                field_offset(function, operand)?;
            }
        }
    }
    // Verify that the 8-byte length header plus the byte payload capacity fits
    // in `u32` before returning the payload capacity.
    u32::try_from(capacity).ok()?.checked_add(8)?;
    u32::try_from(capacity).ok()
}

pub(crate) fn field_offset(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operand: &ByteSequenceOperand,
) -> Option<u32> {
    let ByteSequenceOperand::Field { source, field, .. } = operand else {
        return None;
    };
    if source.access != StructuralAccess::SharedBorrow {
        return None;
    }
    crate::instruction_selection::selection::field_bytes::FieldBytes::resolve(
        function,
        source,
        *field,
        &[],
    )
    .map(|geometry| geometry.offset())
}
