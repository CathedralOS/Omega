// Lowers `AccessLifecycleOperands::View`: validates the runtime profile and base congruence and writes the borrowed base pointer on Ready without touching backing bytes.

use super::{
    Builder, ImageHome, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
    TerminalAccessLifecyclePlan, failure, fragmented_scalar, operand_indices, outcome, owner_word,
    resource_profile, result_layout,
};
use crate::instruction_selection::SelectedInstructionError;

pub(crate) fn emit(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    plan: &TerminalAccessLifecyclePlan,
) -> Result<(), SelectedInstructionError> {
    use crate::instruction_selection::selection::construction::scalar_graph::operation_control;
    use crate::instruction_selection::selection::construction::scalar_graph::structural::{
        leaf_copy, record,
    };
    let LegalizedScalarInstructionKind::AccessLifecycle {
        operands:
            operation_operands::access_lifecycles::AccessLifecycleOperands::View { storage, profile },
        indices,
        result,
        ..
    } = &row.kind
    else {
        return Err(failure(
            "borrowed placement emitter lost its exact operands",
        ));
    };
    let terminal_psi::TerminalAccessLifecycleExecution::CompilerPrimitive {
        profile_type: Some(profile_type),
        ..
    } = plan.execution
    else {
        return Err(failure("borrowed placement lost its original profile type"));
    };
    source
        .structural
        .as_ref()
        .ok_or_else(|| failure("borrowed placement has no structural signature"))?;
    let types = source.geometry();
    let layout = result_layout::ResultLayout::derive(types, result.structural_type, plan)?;
    if !matches!(layout.returned, result_layout::ReturnedLayout::Borrowed)
        || layout.ready_owner.shape.byte_size != 8
    {
        return Err(failure(
            "borrowed placement result changed its reference or empty rejection",
        ));
    }
    let mut remaining = indices.as_slice();
    let storage_indices = operand_indices(storage, &mut remaining)?;
    let profile_indices = operand_indices(profile, &mut remaining)?;
    if !remaining.is_empty() {
        return Err(failure(
            "borrowed placement retained unrelated operand selectors",
        ));
    }
    let projected = leaf_copy::project_operand(source, row, builder, storage, storage_indices)?;
    let owner_home = ImageHome {
        storage: fragmented_scalar::StorageAccess::Place {
            indices: projected.indices,
            byte_offset: 0,
        },
        place: storage.place,
        pointer: projected
            .pointer
            .ok_or_else(|| failure("borrowed extent has no descriptor home"))?,
        byte_offset: projected.byte_offset,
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
            .ok_or_else(|| failure("borrowed profile has no original home"))?,
        byte_offset: projected.byte_offset,
    };
    let pointer = record::initialize_storage(row, builder, result.place, layout.shape)?;
    let home = ImageHome {
        storage: fragmented_scalar::StorageAccess::Place {
            indices: &[],
            byte_offset: 0,
        },
        place: result.place,
        pointer,
        byte_offset: 0,
    };
    let scratch = ImageHome::scratch(
        builder,
        row,
        result.place,
        resource_profile::compatibility::COMPATIBILITY_SCRATCH_BYTES,
    )?;
    let assessment = resource_profile::compatibility::assess(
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
    let required = plan
        .placement
        .layout()
        .size
        .ok_or_else(|| failure("borrowed placement requires fixed view geometry"))?;
    let decision = outcome::decide(
        builder,
        row,
        result.place,
        base,
        available,
        required,
        assessment.modulus,
        assessment.residue,
        assessment.compatible,
    )?;
    let required = fragmented_scalar::constant(builder, row, result.place, required)?;
    outcome::write_failure(
        builder,
        row,
        home,
        &layout,
        &decision,
        [required, available],
        [assessment.modulus, assessment.residue],
    )?;
    // A borrowed view never copies or modifies backing memory; on `Ready` we
    // only store the validated backing `base` address as the 8-byte reference.
    operation_control::when_nonzero(builder, row, decision.ready, |builder| {
        outcome::write_word(builder, row, home, layout.ready_owner.byte_offset, 8, base)
    })?;
    outcome::write_word(builder, row, home, layout.tag, 4, decision.outcome_tag)?;
    builder.transport.pointers.push((result.place, pointer));
    Ok(())
}
