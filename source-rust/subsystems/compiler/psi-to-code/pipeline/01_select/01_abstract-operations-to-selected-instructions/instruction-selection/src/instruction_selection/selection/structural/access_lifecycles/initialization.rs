// Lowers `AccessLifecycleOperands::Initialize`: validates the runtime resource profile, stages the encoded image into zeroed scratch, and commits it to backing only when ready.

use super::{
    Builder, ImageDirection, ImageHome, LegalizedScalarInstruction, PlaceId,
    SelectedInstructionKind, TerminalAccessLifecyclePlan, VirtualRegisterId, coordinate, failure,
    fragmented_scalar, operand_indices, owner_word,
};
use crate::instruction_selection::SelectedInstructionError;

use super::{
    outcome::{PlacementDecision, decide, write_word},
    result_layout,
};

pub(crate) fn emit(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    plan: &TerminalAccessLifecyclePlan,
) -> Result<(), SelectedInstructionError> {
    use super::resource_profile::compatibility;
    use crate::instruction_selection::selection::construction::scalar_graph::operation_control;
    use crate::instruction_selection::selection::construction::scalar_graph::structural::{
        leaf_copy, record,
    };
    use operation_operands::access_lifecycles::AccessLifecycleOperands;
    use terminal_psi::TerminalAccessLifecycleExecution;
    let super::LegalizedScalarInstructionKind::AccessLifecycle {
        operands:
            AccessLifecycleOperands::Initialize {
                storage,
                value,
                profile,
            },
        indices,
        result,
        ..
    } = &row.kind
    else {
        return Err(failure(
            "initialization emitter requires its three retained operands",
        ));
    };
    let TerminalAccessLifecycleExecution::CompilerPrimitive {
        profile_type: Some(profile_type),
        ..
    } = plan.execution
    else {
        return Err(failure(
            "initialization lost its admitted core profile type",
        ));
    };
    source
        .structural
        .as_ref()
        .ok_or_else(|| failure("initialization lost its structural signature"))?;
    let types = source.geometry();
    let layout = result_layout::ResultLayout::derive(types, result.structural_type, plan)?;
    let result_layout::ReturnedLayout::Owned {
        owner: returned_owner,
        value: returned_value,
    } = layout.returned
    else {
        return Err(failure("initialization lost its owned rejection payloads"));
    };
    let mut remaining = indices.as_slice();
    let storage_indices = operand_indices(storage, &mut remaining)?;
    let value_indices = operand_indices(value, &mut remaining)?;
    let profile_indices = operand_indices(profile, &mut remaining)?;
    if !remaining.is_empty() {
        return Err(failure(
            "initialization retained selectors outside its operand projections",
        ));
    }
    let result_pointer = record::initialize_storage(row, builder, result.place, layout.shape)?;
    let result_home = ImageHome {
        storage: fragmented_scalar::StorageAccess::Place {
            indices: &[],
            byte_offset: 0,
        },
        place: result.place,
        pointer: result_pointer,
        byte_offset: 0,
    };
    // Populate the `Rejected` payload slots with the incoming owner and value
    // up front: if placement fails they are already in place, and if it
    // succeeds the `Ready` branch overwrites the union payload with the ready
    // owner/count.
    for (argument, selectors, field) in [
        (storage, storage_indices, returned_owner),
        (value, value_indices, returned_value),
    ] {
        leaf_copy::copy_operand(
            source,
            row,
            builder,
            argument,
            selectors,
            leaf_copy::CopyEnd {
                place: result.place,
                pointer: result_pointer,
                byte_offset: field.byte_offset,
                elements: &[],
            },
            field.shape,
        )?;
    }
    let owner_home = ImageHome {
        byte_offset: returned_owner.byte_offset,
        ..result_home
    };
    let base = owner_word(types, row, builder, plan, owner_home, plan.storage.base)?;
    let available = owner_word(types, row, builder, plan, owner_home, plan.storage.length)?;
    let projected = leaf_copy::project_operand(source, row, builder, profile, profile_indices)?;
    let profile_home = ImageHome {
        storage: fragmented_scalar::StorageAccess::Place {
            indices: projected.indices,
            byte_offset: 0,
        },
        place: profile.place,
        pointer: projected
            .pointer
            .ok_or_else(|| failure("borrowed initialization profile has no addressable home"))?,
        byte_offset: projected.byte_offset,
    };
    let image_length = plan
        .placement
        .layout()
        .size
        .ok_or_else(|| failure("initialization requires a fixed complete image"))?;
    let scratch_bytes = super::offset(compatibility::COMPATIBILITY_SCRATCH_BYTES, image_length)?;
    let scratch = ImageHome::scratch(builder, row, result.place, scratch_bytes)?;
    let assessment = compatibility::assess(
        types,
        profile_type,
        builder,
        row,
        profile_home,
        scratch,
        available,
        &plan.placement,
        plan.operation,
    )?;
    operation_control::require_nonzero(builder, row, assessment.well_formed)?;
    // Stage into zeroed boundary scratch rather than directly into backing so
    // a rejected placement leaves the caller's backing untouched and padding
    // bytes in the committed image are deterministically zero.
    let staged = ImageHome {
        byte_offset: compatibility::COMPATIBILITY_SCRATCH_BYTES,
        ..scratch
    };
    let value_home = ImageHome {
        byte_offset: returned_value.byte_offset,
        ..result_home
    };
    stage_image(types, builder, row, plan, value_home, staged)?;
    let compatible = if matches!(
        plan.storage.owner,
        terminal_psi::TerminalAccessOwner::Run { .. }
    ) {
        let required = fragmented_scalar::constant(builder, row, result.place, image_length)?;
        let exact = super::outcome::compare(
            builder,
            row,
            result.place,
            available,
            required,
            SelectedInstructionKind::MaterializeBooleanEqual,
        )?;
        fragmented_scalar::binary(
            builder,
            row,
            result.place,
            SelectedInstructionKind::BitwiseAndI64,
            assessment.compatible,
            exact,
        )?
    } else {
        assessment.compatible
    };
    let decision = decide(
        builder,
        row,
        result.place,
        base,
        available,
        image_length,
        assessment.modulus,
        assessment.residue,
        compatible,
    )?;

    let required = fragmented_scalar::constant(builder, row, result.place, image_length)?;
    super::outcome::write_failure(
        builder,
        row,
        result_home,
        &layout,
        &decision,
        [required, available],
        [assessment.modulus, assessment.residue],
    )?;
    let image_pointer =
        crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register(
            builder,
            result.place,
            staged.byte_offset,
        )?;
    builder.emit_address_offset(
        staged.byte_offset,
        staged.pointer,
        image_pointer,
        crate::instruction_selection::selection::construction::scalar_graph::structural::provenance(
            row,
        ),
    )?;
    staged.storage.footprint(
        builder,
        row,
        staged.place,
        staged.byte_offset,
        coordinate(image_length)?,
        crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::Written::None,
    )?;
    fragmented_scalar::StorageAccess::Backing.footprint(
        builder,
        row,
        storage.place,
        0,
        coordinate(image_length)?,
        crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::Written::Structural,
    )?;
    // `decision.copy_length` is `image_length * ready`, so `CopyBytes` writes
    // the full staged image on `Ready` and 0 bytes (no-op) on `Rejected`.
    commit(builder, row, storage.place, image_pointer, base, &decision)?;
    operation_control::when_nonzero(builder, row, decision.ready, |builder| {
        leaf_copy::copy_operand(
            source,
            row,
            builder,
            storage,
            storage_indices,
            leaf_copy::CopyEnd {
                place: result.place,
                pointer: result_pointer,
                byte_offset: layout.ready_backing.byte_offset,
                elements: &[],
            },
            layout.ready_backing.shape,
        )?;
        if let Some(count_offset) = layout.ready_count {
            let one = fragmented_scalar::constant(builder, row, result.place, 1)?;
            write_word(builder, row, result_home, count_offset, 8, one)?;
        }
        Ok(())
    })?;
    write_word(
        builder,
        row,
        result_home,
        layout.tag,
        4,
        decision.outcome_tag,
    )?;
    builder
        .transport
        .pointers
        .push((result.place, result_pointer));
    Ok(())
}

pub(crate) fn stage_image(
    declarations: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    plan: &TerminalAccessLifecyclePlan,
    value: ImageHome,
    staged: ImageHome,
) -> Result<(), SelectedInstructionError> {
    let byte_count = coordinate(
        plan.placement
            .layout()
            .size
            .ok_or_else(|| failure("resident initialization requires a fixed complete image"))?,
    )?;
    if byte_count != 0 {
        super::offset(staged.byte_offset, u64::from(byte_count))?;
        let pointer =
            crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register(
                builder,
                staged.place,
                staged.byte_offset,
            )?;
        builder.emit_address_offset(
            staged.byte_offset,
            staged.pointer,
            pointer,
            crate::instruction_selection::selection::construction::scalar_graph::structural::provenance(row),
        )?;
        let count = fragmented_scalar::constant(builder, row, staged.place, u64::from(byte_count))?;
        let cursor =
            crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register(
                builder,
                staged.place,
                staged.byte_offset,
            )?;
        staged.storage.footprint(
            builder,
            row,
            staged.place,
            staged.byte_offset,
            byte_count,
            crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::Written::Structural,
        )?;
        builder.emit(
            SelectedInstructionKind::ZeroBytes,
            builder
                .constraints
                .keys
                .zero_bytes
                .ok_or_else(|| failure("resident image target lacks exact byte zeroing"))?,
            &[pointer, count, cursor],
            crate::instruction_selection::selection::construction::scalar_graph::structural::provenance(row),
        )?;
    }
    super::transfer_image(
        declarations,
        row,
        builder,
        plan,
        staged,
        value,
        ImageDirection::Encode,
    )
}

pub(crate) fn commit(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    owner: PlaceId,
    staged: VirtualRegisterId,
    backing: VirtualRegisterId,
    decision: &PlacementDecision,
) -> Result<(), SelectedInstructionError> {
    let cursor = crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register(
        builder, owner, 0,
    )?;
    let byte = crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register(
        builder, owner, 0,
    )?;
    builder.emit(
        SelectedInstructionKind::CopyBytes,
        builder
            .constraints
            .keys
            .copy_bytes
            .ok_or_else(|| failure("resident initialization target lacks exact byte copy"))?,
        &[staged, backing, decision.copy_length, cursor, byte],
        crate::instruction_selection::selection::construction::scalar_graph::structural::provenance(
            row,
        ),
    )
}
