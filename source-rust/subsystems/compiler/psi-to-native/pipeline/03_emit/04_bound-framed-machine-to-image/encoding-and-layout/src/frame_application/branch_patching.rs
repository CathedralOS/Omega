use super::*;

pub(crate) fn patch_branches(
    function: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
    architecture: Architecture,
    controls: &EncodedControlIndex,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    widen_out_of_range_branches(function, epilogues, controls)?;
    let block_offsets = function
        .blocks
        .iter()
        .map(|block| (block.block, block.offset))
        .collect::<BTreeMap<_, _>>();
    let function_bytes = &mut function.bytes;
    for block in &mut function.blocks {
        for row in &mut block.instructions {
            let Some(branch) = row.branch.as_mut() else {
                continue;
            };
            if row.bytes.is_empty() {
                let FunctionFragmentBranchEvidence::Jump(jump) = branch.as_mut() else {
                    return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
                };
                if block_offsets.get(&jump.target_block) != Some(&row.offset) {
                    return Err(
                        FunctionFragmentFrameApplicationError::BranchFallthroughMismatch(
                            row.instruction,
                        ),
                    );
                }
                jump.target_offset = row.offset;
                jump.byte_displacement = 0;
                continue;
            }
            let template = controls
                .get(row.instruction)
                .and_then(|forms| forms.matching(row.alternative, row.bytes.len()))
                .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
            let target = match branch.as_mut() {
                FunctionFragmentBranchEvidence::Jump(branch) => {
                    let target = block_offsets.get(&branch.target_block).copied().ok_or(
                        FunctionFragmentFrameApplicationError::MissingTargetBlock(
                            branch.target_block,
                        ),
                    )?;
                    let reference = match architecture {
                        Architecture::X86_64 => row
                            .offset
                            .checked_add(row.bytes.len() as u64)
                            .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?,
                        Architecture::Aarch64 | Architecture::Wasm32 | Architecture::Wasm64 => {
                            row.offset
                        }
                    };
                    branch.target_offset = target;
                    branch.byte_displacement = checked_delta(target, reference)?;
                    if template.footprint.encoded != branch.decoded_effects {
                        return Err(
                            FunctionFragmentFrameApplicationError::BranchEffectsMismatch(
                                row.instruction,
                            ),
                        );
                    }
                    target
                }
                FunctionFragmentBranchEvidence::Conditional(branch) => {
                    rewrite_branch_coordinates(
                        row.instruction,
                        row.offset,
                        row.bytes.len(),
                        branch,
                        architecture,
                        &block_offsets,
                    )?;
                    if template.footprint.encoded != branch.decoded_effects
                        || template.footprint.register_reads != branch.decoded_register_reads
                    {
                        return Err(
                            FunctionFragmentFrameApplicationError::BranchEffectsMismatch(
                                row.instruction,
                            ),
                        );
                    }
                    branch.when_taken_offset
                }
            };
            let encoded = template
                .patch(checked_delta(target, row.offset)?)
                .map_err(|error| {
                    FunctionFragmentFrameApplicationError::BranchEncoding(row.instruction, error)
                })?;
            let start = usize::try_from(row.offset)
                .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
            let end = start
                .checked_add(encoded.len())
                .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
            function_bytes
                .get_mut(start..end)
                .ok_or(FunctionFragmentFrameApplicationError::SourceShapeMismatch(
                    function.machine,
                ))?
                .copy_from_slice(&encoded);
            row.bytes = encoded;
        }
    }
    Ok(())
}

fn rewrite_branch_coordinates(
    instruction: SelectedInstructionId,
    row_offset: u64,
    row_byte_count: usize,
    branch: &mut FunctionFragmentConditionalBranchEvidence,
    architecture: Architecture,
    block_offsets: &BTreeMap<SelectedBlockId, u64>,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let taken = block_offsets.get(&branch.when_taken_block).copied().ok_or(
        FunctionFragmentFrameApplicationError::MissingTargetBlock(branch.when_taken_block),
    )?;
    let fallthrough = block_offsets
        .get(&branch.when_fallthrough_block)
        .copied()
        .ok_or(FunctionFragmentFrameApplicationError::MissingTargetBlock(
            branch.when_fallthrough_block,
        ))?;
    let row_len = u64::try_from(row_byte_count)
        .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    let end = row_offset
        .checked_add(row_len)
        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    if fallthrough != end {
        return Err(FunctionFragmentFrameApplicationError::BranchFallthroughMismatch(instruction));
    }
    branch.when_taken_offset = taken;
    branch.when_fallthrough_offset = fallthrough;
    branch.byte_displacement = checked_delta(
        taken,
        match architecture {
            Architecture::X86_64 => end,
            Architecture::Aarch64 | Architecture::Wasm32 | Architecture::Wasm64 => row_offset,
        },
    )?;
    Ok(())
}

fn checked_delta(
    target: u64,
    reference: u64,
) -> Result<i64, FunctionFragmentFrameApplicationError> {
    let target = i128::from(target);
    let reference = i128::from(reference);
    i64::try_from(target - reference)
        .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)
}

fn widen_out_of_range_branches(
    function: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
    controls: &EncodedControlIndex,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    loop {
        let rows = out_of_reach_short_rows(function, controls)?;
        if rows.is_empty() {
            return Ok(());
        }
        widen(function, epilogues, &rows)?;
    }
}

struct BranchWidening<'forms> {
    block: usize,
    row: usize,
    form: &'forms machine_code::EncodedBranchAlternative,
}

fn out_of_reach_short_rows<'forms>(
    function: &FunctionFragment,
    controls: &'forms EncodedControlIndex,
) -> Result<Vec<BranchWidening<'forms>>, FunctionFragmentFrameApplicationError> {
    let block_offsets = function
        .blocks
        .iter()
        .map(|block| (block.block, block.offset))
        .collect::<BTreeMap<_, _>>();
    let mut rows = Vec::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        for (row_index, row) in block.instructions.iter().enumerate() {
            let Some(FunctionFragmentBranchEvidence::Conditional(branch)) = row.branch.as_deref()
            else {
                continue;
            };
            let target = block_offsets.get(&branch.when_taken_block).copied().ok_or(
                FunctionFragmentFrameApplicationError::MissingTargetBlock(branch.when_taken_block),
            )?;
            if let Some(form) = required_widening(
                controls,
                row.instruction,
                row.alternative,
                row.bytes.len(),
                row.offset,
                target,
            )? {
                rows.push(BranchWidening {
                    block: block_index,
                    row: row_index,
                    form,
                });
            }
        }
    }
    Ok(rows)
}

pub(super) fn required_widening(
    controls: &EncodedControlIndex,
    instruction: SelectedInstructionId,
    alternative: MachineAlternativeKey,
    width: usize,
    offset: u64,
    target: u64,
) -> Result<Option<&machine_code::EncodedBranchAlternative>, FunctionFragmentFrameApplicationError>
{
    let forms = controls
        .get(instruction)
        .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
    let current = forms
        .matching(alternative, width)
        .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
    if current
        .reaches(checked_delta(target, offset)?)
        .map_err(|error| {
            FunctionFragmentFrameApplicationError::BranchEncoding(instruction, error)
        })?
    {
        return Ok(None);
    }
    forms.next_wider(current).map(Some).ok_or(
        FunctionFragmentFrameApplicationError::BranchEncoding(
            instruction,
            machine_code::BranchPatchError::DisplacementOverflow,
        ),
    )
}

fn widen(
    function: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
    rows: &[BranchWidening<'_>],
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let mut insertions = Vec::with_capacity(rows.len());
    let mut total_growth = 0_usize;
    for change in rows {
        let block = &mut function.blocks[change.block];
        let row = &mut block.instructions[change.row];
        let widened = change.form;
        let growth = widened.bytes.len() - row.bytes.len();
        let position = advance(row.offset, row.bytes.len())?;
        total_growth = total_growth
            .checked_add(growth)
            .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
        insertions.push((position, growth, total_growth));
        row.alternative = widened.alternative;
        row.bytes.resize(widened.bytes.len(), 0);
        block.byte_count = advance(block.byte_count, growth)?;
    }
    if insertions.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
    }

    let length = function
        .bytes
        .len()
        .checked_add(total_growth)
        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    let mut bytes = Vec::with_capacity(length);
    let mut cursor = 0;
    for &(insertion, growth, _) in &insertions {
        let position = usize::try_from(insertion)
            .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
        bytes.extend_from_slice(
            function
                .bytes
                .get(cursor..position)
                .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?,
        );
        bytes.resize(bytes.len() + growth, 0);
        cursor = position;
    }
    bytes.extend_from_slice(&function.bytes[cursor..]);
    function.bytes = bytes;
    function.byte_count = advance(function.byte_count, total_growth)?;

    let shift = |offset: u64| {
        let count = insertions.partition_point(|&(position, _, _)| position <= offset);
        let growth = count.checked_sub(1).map_or(0, |index| insertions[index].2);
        advance(offset, growth)
    };
    for block in &mut function.blocks {
        block.offset = shift(block.offset)?;
        for row in &mut block.instructions {
            let shifted = shift(row.offset)?;
            let delta = shifted - row.offset;
            row.offset = shifted;
            if delta != 0 {
                shift_row_fixups(row, delta)?;
            }
        }
    }
    for epilogue in epilogues {
        epilogue.function_offset = shift(epilogue.function_offset)?;
    }
    Ok(())
}
