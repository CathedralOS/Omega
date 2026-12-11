use super::*;
use machine_code::{FunctionTargetFrameLayout, TargetFrameLayoutPlan};

pub(crate) fn validate_frame_protocol_application(
    source: &FunctionFragmentEmissionPlan,
    protocol: &TargetFrameProtocolEncodingPlan,
    controls: &[EncodedControlIndex],
    frame_plan: Option<&TargetFrameLayoutPlan>,
    candidate: &FunctionFragmentFrameApplication,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    if source.target != protocol.target {
        return Err(FunctionFragmentFrameApplicationError::RootMismatch);
    }
    if source.functions.len() != controls.len() {
        return Err(FunctionFragmentFrameApplicationError::FunctionRosterMismatch);
    }
    if candidate.functions.len() != source.functions.len()
        || !same_plan_roots(source, &candidate.fragments)
    {
        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
    }
    let pgo_profile = crate::pgo_layout::PgoProfile::from_env();
    let mut frame_by_machine: Vec<_> = frame_plan
        .map(|plan| {
            plan.functions
                .iter()
                .map(|row| (row.machine, row))
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    frame_by_machine.sort_unstable_by_key(|(machine, _)| *machine);
    for (((source_function, candidate_function), application), controls) in source
        .functions
        .iter()
        .zip(&candidate.fragments.functions)
        .zip(&candidate.functions)
        .zip(controls)
    {
        let protocol_row = unique_protocol(protocol, source_function.machine)?;
        let prologue = protocol_row.prologue.bytes(&protocol.bytes).ok_or(
            FunctionFragmentFrameApplicationError::InvalidProtocolSpan(source_function.machine),
        )?;
        let epilogue = protocol_row.epilogue.bytes(&protocol.bytes).ok_or(
            FunctionFragmentFrameApplicationError::InvalidProtocolSpan(source_function.machine),
        )?;
        let frame_layout = frame_by_machine
            .binary_search_by_key(&source_function.machine, |(machine, _)| *machine)
            .ok()
            .map(|index| frame_by_machine[index].1);
        validate_function(
            source_function,
            candidate_function,
            application,
            prologue,
            epilogue,
            source.target.architecture,
            controls,
            &pgo_profile,
            frame_layout,
        )?;
    }
    if protocol.functions.len() != source.functions.len() {
        return Err(FunctionFragmentFrameApplicationError::FunctionRosterMismatch);
    }
    Ok(())
}

fn same_plan_roots(
    source: &FunctionFragmentEmissionPlan,
    candidate: &FunctionFragmentEmissionPlan,
) -> bool {
    source.psi == candidate.psi
        && source.work_schedule == candidate.work_schedule
        && source.selected == candidate.selected
        && source.target == candidate.target
        && source.entry == candidate.entry
        && source.functions.len() == candidate.functions.len()
}

pub(crate) fn unique_protocol(
    protocol: &TargetFrameProtocolEncodingPlan,
    machine: MachineId,
) -> Result<&FunctionTargetFrameProtocolEncoding, FunctionFragmentFrameApplicationError> {
    let mut rows = protocol
        .functions
        .iter()
        .filter(|row| row.machine == machine);
    let row = rows
        .next()
        .ok_or(FunctionFragmentFrameApplicationError::MissingFunction(
            machine,
        ))?;
    if rows.next().is_some() {
        return Err(FunctionFragmentFrameApplicationError::FunctionRosterMismatch);
    }
    Ok(row)
}

#[allow(clippy::too_many_arguments)]
fn validate_function(
    source: &FunctionFragment,
    candidate: &FunctionFragment,
    application: &FunctionAppliedFrameProtocol,
    prologue: &[u8],
    epilogue: &[u8],
    architecture: Architecture,
    controls: &EncodedControlIndex,
    pgo_profile: &crate::pgo_layout::PgoProfile,
    frame_layout: Option<&FunctionTargetFrameLayout>,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let (reordered, resolved_controls) =
        crate::pgo_layout::replay_reordered_source(source, architecture, controls, pgo_profile)?;
    let source = crate::post_alloc_opt::replay_optimized_source(
        &reordered,
        architecture,
        Some(&resolved_controls),
        frame_layout,
    )?;
    let source = &source;
    let controls = &resolved_controls;
    let loop_headers = super::branch_patching::x86_64_loop_header_blocks(source, architecture);
    validate_widths(
        source,
        candidate,
        prologue.len(),
        epilogue.len(),
        controls,
        &loop_headers,
    )?;
    if prologue.is_empty() != epilogue.is_empty()
        || source.machine != candidate.machine
        || source.machine != application.machine
        || source.attachment != candidate.attachment
        || source.provenance != candidate.provenance
        || source.blocks.len() != candidate.blocks.len()
        || application.prologue_function_offset != 0
        || application.prologue_byte_count != prologue.len() as u64
        || candidate.byte_count != candidate.bytes.len() as u64
        || candidate.bytes.get(..prologue.len()) != Some(prologue)
    {
        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
    }
    let mut block_offsets: Vec<_> = candidate
        .blocks
        .iter()
        .map(|block| (block.block, block.offset))
        .collect();
    if block_offsets.len() > 1 {
        block_offsets.sort_by_key(|&(block, _)| block);
        let mut write = 0usize;
        let len = block_offsets.len();
        for read in 0..len {
            if read + 1 < len && block_offsets[read].0 == block_offsets[read + 1].0 {
                continue;
            }
            block_offsets[write] = block_offsets[read];
            write += 1;
        }
        block_offsets.truncate(write);
    }
    let mut expected_epilogues = Vec::new();
    let mut cursor = prologue.len() as u64;
    for (block_index, (source_block, candidate_block)) in
        source.blocks.iter().zip(&candidate.blocks).enumerate()
    {
        if loop_headers.get(block_index).copied().unwrap_or(false) {
            let pad = ((16 - (cursor % 16)) % 16) as usize;
            if pad > 0 {
                let mut expected_pad = Vec::with_capacity(pad);
                crate::text_placement::append_x86_64_nop_padding(&mut expected_pad, pad);
                check_bytes(&candidate.bytes, cursor, &expected_pad)?;
                cursor = advance(cursor, pad)?;
            }
        }
        if source_block.block != candidate_block.block
            || source_block.instructions.len() != candidate_block.instructions.len()
            || candidate_block.offset != cursor
        {
            return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
        }
        let block_start = cursor;
        for (index, (source_row, candidate_row)) in source_block
            .instructions
            .iter()
            .zip(&candidate_block.instructions)
            .enumerate()
        {
            if source_row.instruction != candidate_row.instruction
                || source_row.provenance != candidate_row.provenance
                || source_row.control != candidate_row.control
            {
                return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
            }
            if matches!(
                source_row.control,
                FunctionFragmentControlProvenance::HostedExitProcess { .. }
                    | FunctionFragmentControlProvenance::OperationTrap { .. }
                    | FunctionFragmentControlProvenance::EliminateEmpty { .. }
                    | FunctionFragmentControlProvenance::Crash { .. }
                    | FunctionFragmentControlProvenance::PrivilegeExit { .. }
                    | FunctionFragmentControlProvenance::InternalCall {
                        owner: target_vocabulary::CallSiteOwner::InvokeNoNormal(_),
                        ..
                    }
            ) && (index + 1 != source_block.instructions.len() || source_row.bytes.is_empty())
            {
                return Err(FunctionFragmentFrameApplicationError::MissingFinalReturn(
                    source.machine,
                ));
            }
            if let FunctionFragmentControlProvenance::Return { psi_return_edge }
            | FunctionFragmentControlProvenance::TailCall {
                psi_return_edge, ..
            } = source_row.control
            {
                if index + 1 != source_block.instructions.len() {
                    return Err(FunctionFragmentFrameApplicationError::MissingFinalReturn(
                        source.machine,
                    ));
                }
                check_bytes(&candidate.bytes, cursor, epilogue)?;
                expected_epilogues.push(FunctionAppliedFrameEpilogue {
                    block: source_block.block,
                    return_instruction: source_row.instruction,
                    psi_return_edge,
                    function_offset: cursor,
                    byte_count: epilogue.len() as u64,
                });
                cursor = advance(cursor, epilogue.len())?;
            }
            if candidate_row.offset != cursor {
                return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
            }
            check_bytes(&candidate.bytes, cursor, &candidate_row.bytes)?;
            if let Some(branch) = source_row.branch.as_deref() {
                validate_branch_row(
                    branch,
                    source_row.bytes.is_empty(),
                    candidate_row,
                    &candidate_row.bytes,
                    architecture,
                    controls,
                    |block| {
                        block_offsets
                            .binary_search_by_key(&block, |&(id, _)| id)
                            .ok()
                            .map(|pos| block_offsets[pos].1)
                    },
                )?;
            } else if candidate_row.branch.is_some() || candidate_row.bytes != source_row.bytes {
                return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
            }
            let shift = candidate_row
                .offset
                .checked_sub(source_row.offset)
                .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
            validate_shifted_fixup(
                source_row.internal_machine_fixup(),
                candidate_row.internal_machine_fixup(),
                shift,
                shift_fixup,
            )?;
            validate_shifted_fixup(
                source_row.normalized_foreign_call_fixup().cloned(),
                candidate_row.normalized_foreign_call_fixup().cloned(),
                shift,
                shift_foreign_fixup,
            )?;
            let expected_address = source_row
                .image_address_fixup()
                .map(|fixup| {
                    fixup
                        .fields
                        .shifted(shift)
                        .map(|fields| machine_code::FunctionFragmentImageAddressFixup {
                            fields,
                            ..fixup
                        })
                        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)
                })
                .transpose()?;
            if candidate_row.image_address_fixup() != expected_address {
                return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
            }
            cursor = advance(cursor, candidate_row.bytes.len())?;
        }
        if candidate_block.byte_count != cursor - block_start {
            return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
        }
    }
    if application.epilogues != expected_epilogues || cursor != candidate.byte_count {
        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
    }
    Ok(())
}

fn validate_shifted_fixup<F>(
    source: Option<F>,
    candidate: Option<F>,
    shift: u64,
    shift_fixup: impl Fn(&mut F, u64) -> Result<(), FunctionFragmentFrameApplicationError>,
) -> Result<(), FunctionFragmentFrameApplicationError>
where
    F: PartialEq,
{
    let Some(mut expected) = source else {
        return if candidate.is_none() {
            Ok(())
        } else {
            Err(FunctionFragmentFrameApplicationError::ArtifactMismatch)
        };
    };
    shift_fixup(&mut expected, shift)?;
    if candidate != Some(expected) {
        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
    }
    Ok(())
}

fn check_bytes(
    bytes: &[u8],
    offset: u64,
    expected: &[u8],
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let start = usize::try_from(offset)
        .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    let end = start
        .checked_add(expected.len())
        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    if bytes.get(start..end) != Some(expected) {
        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
    }
    Ok(())
}

pub(super) fn advance(
    offset: u64,
    length: usize,
) -> Result<u64, FunctionFragmentFrameApplicationError> {
    offset
        .checked_add(
            u64::try_from(length)
                .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?,
        )
        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)
}

fn validate_widths(
    source: &FunctionFragment,
    candidate: &FunctionFragment,
    prologue: usize,
    epilogue: usize,
    controls: &crate::pgo_layout::ResolvedControls,
    loop_headers: &[bool],
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let mut widths = source
        .blocks
        .iter()
        .map(|block| {
            block
                .instructions
                .iter()
                .map(|row| (row.alternative, row.bytes.len()))
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let mut blocks = Vec::with_capacity(source.blocks.len());
    let mut offsets: Vec<Vec<u64>> = source
        .blocks
        .iter()
        .map(|block| Vec::with_capacity(block.instructions.len()))
        .collect();
    loop {
        let mut cursor = prologue as u64;
        blocks.clear();
        for (block_index, ((block, row_widths), rows)) in source
            .blocks
            .iter()
            .zip(&widths)
            .zip(&mut offsets)
            .enumerate()
        {
            if loop_headers.get(block_index).copied().unwrap_or(false) {
                let pad = (16 - (cursor % 16)) % 16;
                cursor = cursor
                    .checked_add(pad)
                    .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
            }
            blocks.push((block.block, cursor));
            rows.clear();
            for (row, (_, width)) in block.instructions.iter().zip(row_widths) {
                if matches!(
                    row.control,
                    FunctionFragmentControlProvenance::Return { .. }
                        | FunctionFragmentControlProvenance::TailCall { .. }
                ) {
                    cursor = cursor
                        .checked_add(epilogue as u64)
                        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
                }
                rows.push(cursor);
                cursor = cursor
                    .checked_add(*width as u64)
                    .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
            }
        }
        blocks.sort_unstable_by_key(|&(id, _)| id);
        if blocks.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
        }
        let mut changed = false;
        for (block_index, block) in source.blocks.iter().enumerate() {
            for (row_index, row) in block.instructions.iter().enumerate() {
                let Some(FunctionFragmentBranchEvidence::Conditional(branch)) =
                    row.branch.as_deref()
                else {
                    continue;
                };
                let target_pos = blocks
                    .binary_search_by_key(&branch.when_taken_block, |&(id, _)| id)
                    .map_err(|_| {
                        FunctionFragmentFrameApplicationError::MissingTargetBlock(
                            branch.when_taken_block,
                        )
                    })?;
                let target = blocks[target_pos].1;
                let (key, width) = widths[block_index][row_index];
                if let Some(form) = required_widening(
                    controls,
                    row.instruction,
                    key,
                    width,
                    offsets[block_index][row_index],
                    target,
                )? {
                    widths[block_index][row_index] = (form.alternative, form.bytes.len());
                    changed = true;
                }
            }
        }
        if !changed {
            if source.blocks.len() != candidate.blocks.len()
                || widths.iter().zip(&candidate.blocks).any(|(widths, block)| {
                    widths.len() != block.instructions.len()
                        || widths
                            .iter()
                            .zip(&block.instructions)
                            .any(|((key, width), row)| {
                                *key != row.alternative || *width != row.bytes.len()
                            })
                })
            {
                return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
            }
            return Ok(());
        }
    }
}
