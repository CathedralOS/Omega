use super::super::{
    Builder, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
    SelectedInstructionProvenance, SelectedMemoryAccessRole, VirtualRegisterId, memory,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::selection::construction::scalar_graph::{IntegerValue, ValueId};

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (ordinal, placements) =
        crate::instruction_selection::selection::aggregate_result_input::fields(source, row)
            .ok_or_else(|| invalid())?;
    let LegalizedScalarInstructionKind::EstablishCase {
        result,
        fields,
        layout,
        ..
    } = &row.kind
    else {
        return Err(invalid());
    };
    let pointer =
        super::super::record::initialize_storage(row, builder, result.place, layout.shape)?;
    match layout.discriminant {
        calling_conventions::SumDiscriminantEncoding::Tagged => {
            let selector = layout.case_selector(ordinal).ok_or_else(invalid)?;
            let width = u8::try_from(layout.tag_shape.byte_size).map_err(|_| invalid())?;
            let tag = transport_register(builder, result.place, layout.tag_byte_offset)?;
            builder.emit_materialize_i64(
                IntegerValue::Unsigned(u128::from(selector)),
                tag,
                provenance(row),
            )?;
            store(
                builder,
                row,
                pointer,
                layout.tag_byte_offset,
                width,
                tag,
                Vec::new(),
            )?;
        }
        calling_conventions::SumDiscriminantEncoding::ZeroSentinel => {
            // `initialize_storage` zero-fills the home. Case 0 is encoded as zero;
            // case 1 writes its nonzero payload at offset 0 in `write_fields`.
            if ordinal > 1 {
                return Err(invalid());
            }
        }
    }
    super::super::record::write_fields(
        source,
        row,
        builder,
        result.place,
        result.structural_type,
        pointer,
        fields,
        &placements,
    )?;
    builder.transport.pointers.push((result.place, pointer));
    Ok(())
}

fn store(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    pointer: VirtualRegisterId,
    offset: u32,
    width: u8,
    value: VirtualRegisterId,
    values: Vec<ValueId>,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::EstablishCase { result, .. } = &row.kind else {
        return Err(invalid());
    };
    memory(
        builder,
        row,
        result.place,
        offset,
        u32::from(width),
        SelectedMemoryAccessRole::WritePlace,
    )?;
    builder.emit_store(
        offset,
        width,
        pointer,
        value,
        SelectedInstructionProvenance {
            values,
            ..provenance(row)
        },
    )
}
