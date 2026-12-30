// Sum-case (`EstablishCase`) lowering: allocates and selectively zero-fills storage,
// emits tagged or zero-sentinel discriminants, and writes the active case's payload fields.

use super::super::{Builder, LegalizedScalarInstructionKind, SelectedMemoryAccessRole, memory};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::IntegerValue;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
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
    } = row.payload()
    else {
        return Err(invalid());
    };
    let mut covered = super::super::record::covered_field_ranges(
        source,
        builder,
        result.structural_type,
        fields,
        &placements,
        layout.shape.byte_size,
    );
    if matches!(
        layout.discriminant,
        calling_conventions::SumDiscriminantEncoding::Tagged
    ) && let Some(tag_end) = layout
        .tag_byte_offset
        .checked_add(layout.tag_shape.byte_size)
        && tag_end <= layout.shape.byte_size
    {
        covered.push((layout.tag_byte_offset, tag_end));
    }
    let pointer = super::super::record::initialize_storage_with_covered(
        row,
        builder,
        result.place,
        layout.shape,
        &covered,
    )?;
    match layout.discriminant {
        calling_conventions::SumDiscriminantEncoding::Tagged => {
            let selector = layout.case_selector(ordinal).ok_or_else(invalid)?;
            for (start, width) in super::tag_storage::chunks(layout.tag_shape.byte_size)? {
                let at = layout
                    .tag_byte_offset
                    .checked_add(start)
                    .ok_or_else(invalid)?;
                let tag = transport_register(builder, result.place, at)?;
                // Right-shifting `u64::MAX` avoids shift-overflow when `width == 8` (64 bits).
                let mask = u64::MAX >> (64 - width * 8);
                let word = (selector >> (start * 8)) & mask;
                let tag_provenance = builder.invocation_provenance(row.operation.into());
                builder.emit_materialize_i64(
                    IntegerValue::Unsigned(u128::from(word)),
                    tag,
                    tag_provenance.clone(),
                )?;
                let (base, displacement) =
                    super::super::memory_pointer(builder, row, result.place, pointer, at, width)?;
                memory(
                    builder,
                    row,
                    result.place,
                    at,
                    width,
                    SelectedMemoryAccessRole::WritePlace,
                )?;
                builder.emit_store(displacement, width as u8, base, tag, tag_provenance)?;
            }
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
