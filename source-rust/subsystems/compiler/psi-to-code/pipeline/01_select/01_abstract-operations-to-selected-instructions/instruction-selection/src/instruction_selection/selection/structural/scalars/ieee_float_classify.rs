// Lowers `IeeeFloatClassify` by emitting the target `Classify` float operation and storing
// its packed 8-byte classification result into a dedicated structural local slot.

use super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedInstructionKind, SelectedMemoryAccessRole,
    invalid, local_storage, memory, provenance, transport_register,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use selected_instructions::{IeeeFloatArithmeticForm, LocalStorageSlotId, MachineSemanticKind};
use target_vocabulary::IeeeFloatArithmeticOperation;

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::IeeeFloatClassify {
        format,
        argument,
        result,
        layout,
        ..
    } = row.payload()
    else {
        return Err(invalid());
    };
    source.structural.as_ref().ok_or_else(invalid)?;
    let declaration = source
        .geometry()
        .declaration(result.structural_type)
        .ok()
        .ok_or_else(invalid)?;
    if !result.is_unrestricted_plain()
        || !result.qualification_establishments.is_empty()
        || target_vocabulary::conventional_float_class_layout(declaration).as_ref() != Some(layout)
    {
        return Err(invalid());
    }
    let (_, input, _, scalar) = builder.resolve(*argument).ok_or_else(invalid)?;
    if scalar != semantic_vocabulary::ClosedScalarType::IeeeFloat(*format) {
        return Err(invalid());
    }
    let packed = transport_register(builder, result.place, 0)?;
    let form = IeeeFloatArithmeticForm {
        operation: IeeeFloatArithmeticOperation::Classify,
        format: *format,
    };
    let constraint = builder
        .constraints
        .for_semantic(MachineSemanticKind::NearestIeeeFloatArithmetic(form))
        .ok_or_else(invalid)?;
    let mut computation = provenance(row);
    computation.extend_values([*argument]);
    computation.set_work(row.work.to_vec());
    builder.emit(
        SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
        constraint,
        &[input, packed],
        computation,
    )?;
    let slot = LocalStorageSlotId::Structural {
        operation: row.operation,
        place: result.place,
    };
    if builder
        .transport
        .local_slots
        .iter()
        .any(|existing| existing.id == slot)
    {
        return Err(invalid());
    }
    builder.transport.push_structural_local_slot(
        row.operation,
        result.place,
        layout.shape.byte_size,
        layout.shape.alignment,
    );
    let pointer = local_storage::address(builder, row, slot, 0, layout.shape.byte_size, false)?;
    memory(
        builder,
        row,
        result.place,
        0,
        layout.shape.byte_size,
        SelectedMemoryAccessRole::WritePlace,
    )?;
    builder.emit_store(0, 8, pointer, packed, provenance(row))?;
    builder.transport.pointers.push((result.place, pointer));
    Ok(())
}
