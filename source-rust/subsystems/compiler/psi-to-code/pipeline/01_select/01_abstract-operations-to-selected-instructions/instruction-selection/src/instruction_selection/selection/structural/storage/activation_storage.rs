// Lowers activation claim establishment, release, split, and merge operations into stack-backed local slots.

use super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedInstructionKind, SelectedMemoryAccessRole,
    memory, provenance, transport_register,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use semantic_vocabulary::IntegerValue;

pub(crate) fn emit(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<(), SelectedInstructionError> {
    let invalid = SelectedInstructionError::custody;
    if matches!(
        *row.payload(),
        LegalizedScalarInstructionKind::SplitActivationClaim { .. }
            | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
    ) {
        return emit_division(builder, row);
    }
    if let LegalizedScalarInstructionKind::ReleaseActivationClaim { source, .. } = row.payload() {
        // Release has no runtime deallocation (the backing lives in the frame slot),
        // so we emit a zero materialization solely to anchor the row's provenance and work.
        let anchor = transport_register(builder, source.place, 0)?;
        let mut origin = provenance(row);
        origin.set_work(row.work.to_vec());
        return builder.emit_materialize_i64(IntegerValue::Unsigned(0), anchor, origin);
    }
    let LegalizedScalarInstructionKind::EstablishActivationClaim {
        result,
        bound,
        committed,
        established_case,
        rejected_case,
        layout,
        ..
    } = row.payload()
    else {
        return Err(invalid());
    };
    source.structural.as_ref().ok_or_else(invalid)?;
    let declarations = source.geometry();
    let declaration = declarations
        .declaration(result.structural_type)
        .ok()
        .ok_or_else(invalid)?;
    let terminal_psi::StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return Err(invalid());
    };
    if terminal_psi::structural_case_position(cases, *established_case) != Some(0)
        || terminal_psi::structural_case_position(cases, *rejected_case) != Some(1)
        || cases.len() != 2
        || cases[0].fields.len() != 1
        || !cases[1].fields.is_empty()
        || layout.cases.len() != 2
        || layout.cases[0].fields.len() != 1
    {
        return Err(invalid());
    }
    // Slot layout: [sum layout, padded to 8 bytes] [8-byte backing length] [bound-byte payload].
    let bound_bytes = u32::try_from(*bound).map_err(|_| invalid())?;
    let backing_offset = layout
        .shape
        .byte_size
        .checked_add(7)
        .map(|size| size & !7)
        .ok_or_else(invalid)?;
    let payload_offset = backing_offset.checked_add(8).ok_or_else(invalid)?;
    let storage_shape =
        crate::instruction_selection::selection::activation_storage_input::footprint(
            layout.shape,
            *bound,
        )
        .ok_or_else(invalid)?;
    let total = payload_offset
        .checked_add(bound_bytes)
        .ok_or_else(invalid)?;
    if total != storage_shape.byte_size {
        return Err(invalid());
    }
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        result.place,
        total,
        storage_shape.alignment,
    );
    let pointer = super::super::local_storage::address(builder, row, slot, 0, total, true)?;
    super::super::zero_fill::whole_home(
        builder,
        row,
        result.place,
        pointer,
        total,
        SelectedMemoryAccessRole::WriteLocal { slot },
    )?;
    let (_, committed_register, _, committed_type) =
        builder.resolve(*committed).ok_or_else(invalid)?;
    if !matches!(committed_type, semantic_vocabulary::ClosedScalarType::Integer(integer) if integer.bits() == 64 && integer.sign() == super::super::IntegerSign::Unsigned && integer.carrier() == semantic_vocabulary::IntegerCarrier::Fixed)
    {
        return Err(invalid());
    }
    let bound_register = transport_register(builder, result.place, 0)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(*bound)),
        bound_register,
        provenance(row),
    )?;
    let tag = transport_register(builder, result.place, 0)?;
    builder.emit(
        SelectedInstructionKind::CompareI64,
        builder.constraints.compare_i64,
        &[bound_register, committed_register],
        provenance(row),
    )?;
    builder.emit(
        SelectedInstructionKind::MaterializeBooleanU64LessThan,
        builder.constraints.materialize_boolean,
        &[tag],
        provenance(row),
    )?;
    memory(
        builder,
        row,
        result.place,
        layout.tag_byte_offset,
        4,
        SelectedMemoryAccessRole::WriteLocal { slot },
    )?;
    builder.emit_store(layout.tag_byte_offset, 4, pointer, tag, provenance(row))?;
    let data = transport_register(builder, result.place, payload_offset)?;
    builder.emit_address_offset(payload_offset, pointer, data, provenance(row))?;
    let descriptor_offset = layout.cases[0].fields[0].byte_offset;
    super::super::local_storage::store(builder, row, slot, descriptor_offset, data)?;
    super::super::local_storage::store(
        builder,
        row,
        slot,
        descriptor_offset.checked_add(8).ok_or_else(invalid)?,
        committed_register,
    )?;
    super::super::local_storage::store(builder, row, slot, backing_offset, committed_register)?;
    builder.transport.pointers.push((result.place, pointer));
    Ok(())
}

fn emit_division(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<(), SelectedInstructionError> {
    let invalid = SelectedInstructionError::custody;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (result, source, layout) = match row.payload() {
        LegalizedScalarInstructionKind::SplitActivationClaim {
            result,
            source,
            layout,
            ..
        } => (result, source, layout),
        LegalizedScalarInstructionKind::MergeActivationClaim {
            result,
            lower,
            layout,
            ..
        } => (result, lower, layout),
        _ => return Err(invalid()),
    };
    // Activation's builtin writes the fixed two-case result ABI.
    if layout.tag_shape.byte_size != 4
        || !layout.has_ordinal_case_tags()
        || layout.cases.len() != 2
        || layout.cases[0].fields.is_empty()
    {
        return Err(invalid());
    }
    let total = layout.shape.byte_size;
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        result.place,
        total,
        layout.shape.alignment,
    );
    let pointer = super::super::local_storage::address(builder, row, slot, 0, total, true)?;
    let count = transport_register(builder, result.place, 0)?;
    let cursor = transport_register(builder, result.place, 1)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(total)),
        count,
        provenance(row),
    )?;
    memory(
        builder,
        row,
        result.place,
        0,
        total,
        SelectedMemoryAccessRole::WriteLocal { slot },
    )?;
    let zero_bytes = builder.constraints.zero_bytes.ok_or_else(invalid)?;
    builder.emit(
        SelectedInstructionKind::ZeroBytes,
        zero_bytes,
        &[pointer, count, cursor],
        provenance(row),
    )?;
    let tag = transport_register(builder, result.place, 0)?;
    builder.emit_materialize_i64(IntegerValue::Unsigned(0), tag, provenance(row))?;
    memory(
        builder,
        row,
        result.place,
        layout.tag_byte_offset,
        4,
        SelectedMemoryAccessRole::WriteLocal { slot },
    )?;
    builder.emit_store(layout.tag_byte_offset, 4, pointer, tag, provenance(row))?;
    let claim = super::super::place_pointer(builder, row, source.place, 0)?;
    let parent_pointer = transport_register(builder, result.place, 2)?;
    let parent_length = transport_register(builder, result.place, 3)?;
    builder.emit_load64(0, claim, parent_pointer, provenance(row))?;
    builder.emit_load64(8, claim, parent_length, provenance(row))?;
    // Split populates both output claim fields with the parent descriptor; merge
    // populates only the single combined claim field.
    let fields = if matches!(
        *row.payload(),
        LegalizedScalarInstructionKind::SplitActivationClaim { .. }
    ) {
        &layout.cases[0].fields
    } else {
        &layout.cases[0].fields[..1]
    };
    for field in fields {
        super::super::local_storage::store(builder, row, slot, field.byte_offset, parent_pointer)?;
        super::super::local_storage::store(
            builder,
            row,
            slot,
            field.byte_offset.checked_add(8).ok_or_else(invalid)?,
            parent_length,
        )?;
    }
    builder.transport.pointers.push((result.place, pointer));
    Ok(())
}
