use super::super::runtime_address::{cross_references, projection_origin, scale};
use super::super::{
    Builder, LegalizedScalarInstruction, LegalizedScalarInstructionKind, SelectedInstructionKind,
    VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::IntegerValue;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;

pub(crate) fn observe(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::StructuralCaseMembership {
        source: place,
        path,
        case_tag,
        tag_byte_offset,
        indices,
        pointer_slots,
        ..
    } = &row.kind
    else {
        return Err(invalid());
    };
    let result = row.result.ok_or_else(|| invalid())?;
    if result.scalar_type != semantic_vocabulary::ClosedScalarType::Boolean {
        return Err(invalid());
    }
    let place = *place;
    let tag = transport_register(builder, place, *tag_byte_offset)?;
    let provenance = operation_provenance(row, vec![result.value]);
    let (pointer, pointer_slots) =
        projection_origin(source, builder, row, place, *tag_byte_offset, pointer_slots)?;
    if let Some(pointer) = pointer {
        let (pointer, leaf_index) =
            cross_references(builder, row, place, pointer, indices, pointer_slots)?;
        let indices = indices.get(leaf_index..).ok_or(invalid())?;
        let pointer = scale(builder, row, place, *tag_byte_offset, pointer, indices)?;
        let (pointer, displacement) =
            super::super::memory_pointer(builder, row, place, pointer, *tag_byte_offset, 4)?;
        super::super::runtime_address::footprint(
            builder,
            row,
            place,
            *tag_byte_offset,
            4,
            indices,
            super::super::runtime_address::Written::None,
        )?;
        builder.emit(
            SelectedInstructionKind::Load32 {
                byte_offset: displacement,
            },
            builder.constraints.keys.load32.ok_or_else(|| invalid())?,
            &[pointer, tag],
            provenance,
        )?;
    } else {
        if !path.is_empty() || *tag_byte_offset != 0 || !indices.is_empty() {
            return Err(invalid());
        }
        let fragment = builder
            .transport
            .fragments
            .iter()
            .find(|(stored, offset, _)| *stored == place && *offset == 0)
            .map(|(_, _, register)| *register)
            .ok_or_else(|| invalid())?;
        builder.emit(
            SelectedInstructionKind::ZeroExtendU32,
            builder.constraints.keys.copy_i64,
            &[fragment, tag],
            provenance,
        )?;
    }
    let expected = transport_register(builder, place, 0)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(*case_tag)),
        expected,
        Default::default(),
    )?;
    builder.emit(
        SelectedInstructionKind::CompareI64,
        builder.constraints.keys.compare_i64,
        &[tag, expected],
        Default::default(),
    )?;
    let output = builder.register(
        result.value,
        result.definition_site,
        semantic_vocabulary::ClosedScalarType::Boolean,
    )?;
    builder.emit(
        SelectedInstructionKind::MaterializeBooleanEqual,
        builder.constraints.keys.materialize_boolean,
        &[output],
        crate::instruction_selection::selection::construction::scalar_graph::value_provenance(
            result.value,
        ),
    )?;
    Ok(output)
}
