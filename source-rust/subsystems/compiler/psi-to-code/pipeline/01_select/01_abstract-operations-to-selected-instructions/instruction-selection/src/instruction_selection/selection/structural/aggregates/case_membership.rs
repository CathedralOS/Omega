// Lowers `StructuralCaseMembership` checks by reading the sum discriminant from memory or a register fragment and comparing it against `case_tag`.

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
        tag_byte_size,
        discriminant,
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
    let width = u32::from(*tag_byte_size);
    let place = *place;
    let read = super::tag_storage::TagRead {
        place,
        offset: *tag_byte_offset,
        width,
        indices,
        origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(row.operation),
        provenance: operation_provenance(row, vec![result.value]),
    };
    let (pointer, pointer_slots) =
        projection_origin(source, builder, row, place, *tag_byte_offset, pointer_slots)?;
    let tag = if let Some(pointer) = pointer {
        let (pointer, leaf_index) =
            cross_references(builder, row, place, pointer, indices, pointer_slots)?;
        let indices = indices.get(leaf_index..).ok_or(invalid())?;
        let pointer = scale(builder, row, place, *tag_byte_offset, pointer, indices)?;
        super::tag_storage::TagRead { indices, ..read }.read_memory(builder, pointer, false)?
    } else {
        if !path.is_empty() || *tag_byte_offset != 0 || !indices.is_empty() {
            return Err(invalid());
        }
        let fragment = builder
            .transport
            .fragments
            .iter()
            .find(|fragment| fragment.place == place && fragment.byte_offset == 0)
            .map(|fragment| fragment.register)
            .ok_or_else(|| invalid())?;
        read.low_bits(builder, fragment)?
    };
    let output = builder.register(
        result.value,
        result.definition_site,
        semantic_vocabulary::ClosedScalarType::Boolean,
    )?;
    match discriminant {
        calling_conventions::SumDiscriminantEncoding::Tagged => {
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
            builder.emit(
                SelectedInstructionKind::MaterializeBooleanEqual,
                builder.constraints.keys.materialize_boolean,
                &[output],
                crate::instruction_selection::selection::construction::scalar_graph::value_provenance(
                    result.value,
                ),
            )?;
        }
        // Zero-sentinel sums encode case 0 as all-zero bits and case 1 as any
        // nonzero value (`0 < tag` unsigned).
        calling_conventions::SumDiscriminantEncoding::ZeroSentinel => {
            let zero = transport_register(builder, place, 0)?;
            builder.emit_materialize_i64(IntegerValue::Unsigned(0), zero, Default::default())?;
            let (operands, materialize) = match *case_tag {
                0 => (
                    [tag, zero],
                    SelectedInstructionKind::MaterializeBooleanEqual,
                ),
                1 => (
                    [zero, tag],
                    SelectedInstructionKind::MaterializeBooleanU64LessThan,
                ),
                _ => return Err(invalid()),
            };
            builder.emit(
                SelectedInstructionKind::CompareI64,
                builder.constraints.keys.compare_i64,
                &operands,
                Default::default(),
            )?;
            builder.emit(
                materialize,
                builder.constraints.keys.materialize_boolean,
                &[output],
                crate::instruction_selection::selection::construction::scalar_graph::value_provenance(
                    result.value,
                ),
            )?;
        }
    }
    Ok(output)
}
