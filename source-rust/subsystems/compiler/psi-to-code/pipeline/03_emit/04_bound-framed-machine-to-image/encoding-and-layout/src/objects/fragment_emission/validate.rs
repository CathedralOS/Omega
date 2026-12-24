// Independently validates an unframed `FunctionFragmentEmissionPlan` against
// `FragmentOrigins` and `ResolvedMachineLayout`, verifying byte spans, offsets,
// provenance, and fixup translations.

use super::*;

pub(crate) fn validate_resolved_function_fragments(
    program: &ResolvedMachineProgram,
    fragments: &FunctionFragmentEmissionPlan,
) -> Result<(), ResolvedFragmentEmissionError> {
    let selected = encoding_admission::fragment_origins::prepare_fragment_origins(&program.source);
    let selected = &selected;
    let layout = &program.layout;
    require(
        fragments.psi == selected.psi
            && fragments.work_schedule == selected.work_schedule
            && fragments.selected == layout.selected
            && layout.selected == selected.selected
            && fragments.target == selected.target
            && layout.target == selected.target
            && fragments.entry == selected.entry,
    )?;
    check_ordinary_fragments(selected, layout, fragments)
}

fn require(condition: bool) -> Result<(), ResolvedFragmentEmissionError> {
    if condition {
        Ok(())
    } else {
        Err(ResolvedFragmentEmissionError::ArtifactMismatch)
    }
}

fn check_ordinary_fragments(
    selected: &FragmentOrigins,
    layout: &ResolvedMachineLayout,
    fragments: &FunctionFragmentEmissionPlan,
) -> Result<(), ResolvedFragmentEmissionError> {
    require(
        selected.functions.len() == layout.functions.len()
            && fragments.functions.len() == selected.functions.len(),
    )?;
    for ((source, resolved), claimed) in selected
        .functions
        .iter()
        .zip(&layout.functions)
        .zip(&fragments.functions)
    {
        require(
            resolved.machine == source.machine
                && claimed.machine == source.machine
                && claimed.attachment == source.attachment
                && claimed.provenance == source.provenance
                && claimed.byte_count == resolved.byte_count
                && u64::try_from(claimed.bytes.len()).ok() == Some(claimed.byte_count)
                && claimed.blocks.len() == resolved.blocks.len()
                && resolved.blocks.len() == source.blocks.len(),
        )?;
        let claimed_bytes = claimed.bytes.as_slice();
        let mut block_lookup = None;
        let mut offset = 0_usize;
        for (block_index, (block, actual)) in
            resolved.blocks.iter().zip(&claimed.blocks).enumerate()
        {
            let selected_block =
                find_block_origin(source, block_index, block.block, &mut block_lookup)?;
            let block_offset_u64 = offset as u64;
            require(
                actual.block == block.block
                    && actual.offset == block.offset
                    && block.offset == block_offset_u64
                    && actual.byte_count == block.byte_count
                    && actual.instructions.len() == block.instructions.len()
                    && block.instructions.len() == selected_block.instructions.len(),
            )?;
            for ((row, span), selected_instruction) in block
                .instructions
                .iter()
                .zip(&actual.instructions)
                .zip(selected_block.instructions.iter())
            {
                require(row.offset == offset as u64 && row.instruction == selected_instruction.id)?;
                check_instruction_span(selected_instruction, row, span)?;
                let span_len = span.bytes.len();
                let Some(next_offset) = offset.checked_add(span_len) else {
                    return Err(ResolvedFragmentEmissionError::OffsetOverflow);
                };
                if claimed_bytes.get(offset..next_offset) != Some(span.bytes.as_slice()) {
                    return Err(ResolvedFragmentEmissionError::ArtifactMismatch);
                }
                offset = next_offset;
            }
            require((offset as u64).checked_sub(block.offset) == Some(block.byte_count))?;
        }
        require(offset == claimed_bytes.len())?;
    }
    Ok(())
}

fn check_foreign_call_fixup(
    selected: &FragmentInstructionOrigin,
    row: &ResolvedSelectedFormRow,
    span: &FunctionFragmentInstructionSpan,
) -> Result<(), ResolvedFragmentEmissionError> {
    let import_free = selected.import_free()?;
    let (source, placed) = match (
        &row.normalized_foreign_call_fixup,
        &span.normalized_foreign_call_fixup,
    ) {
        (None, None) if import_free => {
            return require(row.branch.is_none() && row.internal_machine_fixup.is_none());
        }
        (None, None) => return require(selected.foreign().is_none()),
        (Some(source), Some(placed)) if !import_free => (source, placed),
        _ => return Err(ResolvedFragmentEmissionError::ArtifactMismatch),
    };
    // Replay in the row's coordinate system. The emitter translates in the opposite direction.
    let matches_offset = |relative: u16, absolute: u64| {
        absolute.checked_sub(row.offset) == Some(u64::from(relative))
    };
    require(
        selected.foreign() == Some((source.boundary, source.ordinal))
            && row.branch.is_none()
            && row.internal_machine_fixup.is_none()
            && placed.boundary == source.boundary
            && placed.ordinal == source.ordinal
            && placed.kind == source.kind
            && placed.state == fragment_call_state(source.state)
            && matches_offset(source.opcode_row_offset, placed.opcode_function_offset)
            && matches_offset(source.patch_row_offset, placed.patch_function_offset)
            && matches_offset(
                source.reference_row_offset,
                placed.reference_function_offset,
            )
            && placed.patch_byte_width == source.patch_byte_width
            && placed.addend == source.addend
            && placed.callbacks.len() == source.callbacks.len(),
    )?;
    for (source, placed) in source.callbacks.iter().zip(&placed.callbacks) {
        use machine_code::{
            FunctionFragmentCallbackMaterializationEncoding as Placed,
            SelectedFormCallbackMaterializationEncoding as Row,
        };
        require(
            source.destination == placed.destination
                && matches_offset(source.code_row_offset, placed.code_function_offset)
                && u64::from(source.code_byte_count) == placed.code_byte_count,
        )?;
        require(match (source.encoding, placed.encoding) {
            (
                Row::X86_64Relative32 { patch_row_offset },
                Placed::X86_64Relative32 {
                    patch_function_offset,
                },
            ) => matches_offset(patch_row_offset, patch_function_offset),
            (
                Row::Aarch64PageAddress {
                    page_patch_row_offset,
                    page_offset_patch_row_offset,
                },
                Placed::Aarch64PageAddress {
                    page_patch_function_offset,
                    page_offset_patch_function_offset,
                },
            ) => {
                matches_offset(page_patch_row_offset, page_patch_function_offset)
                    && matches_offset(
                        page_offset_patch_row_offset,
                        page_offset_patch_function_offset,
                    )
            }
            _ => false,
        })?;
    }
    Ok(())
}

pub(super) fn check_instruction_span(
    selected: &FragmentInstructionOrigin,
    row: &ResolvedSelectedFormRow,
    span: &FunctionFragmentInstructionSpan,
) -> Result<(), ResolvedFragmentEmissionError> {
    require(
        span.instruction == row.instruction
            && span.alternative == row.alternative
            && span.offset == row.offset
            && span.bytes == row.bytes
            && selected.provenance_matches(&span.provenance),
    )?;
    require(selected.control()? == &span.control)?;
    check_foreign_call_fixup(selected, row, span)?;
    let reference = selected.image_reference();
    match (
        row.image_address_fixup(),
        span.image_address_fixup(),
        reference,
    ) {
        (None, None, None) => {}
        (Some(source), Some(actual), Some(reference)) => require(
            source.reference == reference
                && actual.reference == reference
                && source.fields.shifted(row.offset) == Some(actual.fields),
        )?,
        _ => return Err(ResolvedFragmentEmissionError::ArtifactMismatch),
    }
    require(row.branch == span.branch)?;
    match (
        &row.internal_machine_fixup,
        &span.internal_machine_fixup,
        selected.callee(),
    ) {
        (Some(source), Some(actual), Some(callee)) => require(
            row.branch.is_none()
                && source.callee == callee
                && actual.callee == callee
                && source.state == SelectedFormInternalMachineFixupState::UnresolvedZeroFieldV1
                && actual.state == FunctionFragmentInternalMachineFixupState::UnresolvedZeroFieldV1
                && source.kind == actual.kind
                && Some(actual.opcode_function_offset)
                    == row.offset.checked_add(u64::from(source.opcode_row_offset))
                && Some(actual.patch_function_offset)
                    == row.offset.checked_add(u64::from(source.patch_row_offset))
                && Some(actual.reference_function_offset)
                    == row
                        .offset
                        .checked_add(u64::from(source.reference_row_offset))
                && actual.patch_byte_width == source.patch_byte_width
                && actual.addend == source.addend,
        ),
        (None, None, None) => Ok(()),
        _ => Err(ResolvedFragmentEmissionError::ArtifactMismatch),
    }
}
