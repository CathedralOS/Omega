use super::*;

pub(crate) fn validate_resolved_function_fragments(
    program: &ResolvedMachineProgram,
    fragments: &FunctionFragmentEmissionPlan,
) -> Result<(), ResolvedFragmentEmissionError> {
    let selected = &program.fragment_origins;
    let layout = &program.layout;
    require(
        fragments.psi == selected.psi
            && fragments.work_schedule == selected.work_schedule
            && fragments.selected == layout.machine.selected
            && layout.machine.selected == selected.selected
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

fn byte_span(
    bytes: &[u8],
    offset: u64,
    content: &[u8],
) -> Result<(), ResolvedFragmentEmissionError> {
    let start =
        usize::try_from(offset).map_err(|_| ResolvedFragmentEmissionError::OffsetOverflow)?;
    let end = start
        .checked_add(content.len())
        .ok_or(ResolvedFragmentEmissionError::OffsetOverflow)?;
    require(bytes.get(start..end) == Some(content))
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
        let mut offset = 0_u64;
        for (block, actual) in resolved.blocks.iter().zip(&claimed.blocks) {
            let selected_block = source
                .block(block.block)
                .ok_or(ResolvedFragmentEmissionError::MissingBlock(block.block))?;
            require(
                actual.block == block.block
                    && actual.offset == block.offset
                    && block.offset == offset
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
                require(row.offset == offset && row.instruction == selected_instruction.id)?;
                check_instruction_span(selected_instruction, row, span)?;
                byte_span(&claimed.bytes, offset, &span.bytes)?;
                offset = offset
                    .checked_add(
                        u64::try_from(span.bytes.len())
                            .map_err(|_| ResolvedFragmentEmissionError::OffsetOverflow)?,
                    )
                    .ok_or(ResolvedFragmentEmissionError::OffsetOverflow)?;
            }
            require(offset.checked_sub(block.offset) == Some(block.byte_count))?;
        }
        require(offset == claimed.byte_count)?;
    }
    Ok(())
}

fn check_foreign_call_fixup(
    selected: &FragmentInstructionOrigin,
    row: &ResolvedSelectedFormRow,
    span: &FunctionFragmentInstructionSpan,
) -> Result<(), ResolvedFragmentEmissionError> {
    let import_free = *selected.import_free.as_ref().map_err(Clone::clone)?;
    let (source, placed) = match (
        &row.normalized_foreign_call_fixup,
        &span.normalized_foreign_call_fixup,
    ) {
        (None, None) if import_free => {
            return require(row.branch.is_none() && row.internal_machine_fixup.is_none());
        }
        (None, None) => return require(selected.foreign.is_none()),
        (Some(source), Some(placed)) if !import_free => (source, placed),
        _ => return Err(ResolvedFragmentEmissionError::ArtifactMismatch),
    };
    // Replay in the row's coordinate system. The emitter translates in the opposite direction.
    let matches_offset = |relative: u16, absolute: u64| {
        absolute.checked_sub(row.offset) == Some(u64::from(relative))
    };
    require(
        selected.foreign == Some((source.boundary, source.ordinal))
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
            && span.provenance == selected.provenance,
    )?;
    require(selected.control.as_ref().map_err(Clone::clone)? == &span.control)?;
    check_foreign_call_fixup(selected, row, span)?;
    let reference = selected.image_reference;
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
        selected.callee,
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
