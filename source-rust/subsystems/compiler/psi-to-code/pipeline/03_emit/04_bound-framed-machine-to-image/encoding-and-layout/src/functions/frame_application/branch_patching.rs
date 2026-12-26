// Loop-header alignment, fixed-point branch widening, and relative branch byte patching for `frame_application`.

use super::*;

#[derive(Clone, Copy)]
enum BlockOffsets<'a> {
    Direct(&'a [machine_code::FunctionFragmentBlockSpan]),
    Sorted(&'a [(SelectedBlockId, u64)]),
}

impl BlockOffsets<'_> {
    fn lookup(self, block: SelectedBlockId) -> Option<u64> {
        match self {
            Self::Direct(blocks) => lookup_sorted_block_offset(blocks, block),
            Self::Sorted(offsets) => lookup_block_offset(offsets, block),
        }
    }
}

fn fill_block_offsets(
    function: &FunctionFragment,
    block_offsets: &mut Vec<(SelectedBlockId, u64)>,
) {
    block_offsets.clear();
    block_offsets.reserve(function.blocks.len());
    for block in &function.blocks {
        block_offsets.push((block.block, block.offset));
    }
    if !block_offsets.is_sorted_by_key(|(id, _)| *id) {
        block_offsets.sort_unstable_by_key(|(id, _)| *id);
    }
}

fn lookup_sorted_block_offset(
    blocks: &[machine_code::FunctionFragmentBlockSpan],
    block: SelectedBlockId,
) -> Option<u64> {
    if let Some(entry) = blocks.get(block.0 as usize)
        && entry.block == block
    {
        return Some(entry.offset);
    }
    blocks
        .binary_search_by_key(&block, |entry| entry.block)
        .ok()
        .map(|position| blocks[position].offset)
}

fn lookup_block_offset(
    block_offsets: &[(SelectedBlockId, u64)],
    block: SelectedBlockId,
) -> Option<u64> {
    if let Some(&(id, offset)) = block_offsets.get(block.0 as usize)
        && id == block
    {
        return Some(offset);
    }
    block_offsets
        .binary_search_by_key(&block, |(id, _)| *id)
        .ok()
        .map(|position| block_offsets[position].1)
}

/// Compact bitset for x86-64 loop-header block indices: 256 blocks inline
/// (zero heap allocation), spilling transparently to a growable `Vec<u64>`
/// beyond 256 blocks.
pub(super) struct LoopHeaderSet {
    inline_words: [u64; 4], // Bitmask for block indices 0..256 without heap allocation.
    spill_words: Vec<u64>,  // Overflow words for block indices >= 256.
    len: usize,             // Total block count in the function.
    has_any: bool,          // Fast check so functions with no loop headers skip alignment passes.
}

impl LoopHeaderSet {
    #[inline]
    fn new(block_count: usize) -> Self {
        let word_count = block_count.div_ceil(64);
        let spill_words = if word_count > 4 {
            vec![0u64; word_count - 4]
        } else {
            Vec::new()
        };
        Self {
            inline_words: [0u64; 4],
            spill_words,
            len: block_count,
            has_any: false,
        }
    }

    #[inline]
    fn set(&mut self, block_index: usize) {
        debug_assert!(block_index < self.len);
        let word_index = block_index >> 6;
        let mask = 1u64 << (block_index & 63);
        if word_index < 4 {
            self.inline_words[word_index] |= mask;
        } else {
            self.spill_words[word_index - 4] |= mask;
        }
        self.has_any = true;
    }

    #[cfg(feature = "compact-loop-entry")]
    #[inline]
    fn clear_bit(&mut self, block_index: usize) {
        debug_assert!(block_index < self.len);
        let word_index = block_index >> 6;
        let mask = 1u64 << (block_index & 63);
        if word_index < 4 {
            self.inline_words[word_index] &= !mask;
        } else {
            self.spill_words[word_index - 4] &= !mask;
        }
    }

    #[inline]
    pub(super) fn contains(&self, block_index: usize) -> bool {
        if block_index >= self.len {
            return false;
        }
        let word_index = block_index >> 6;
        let mask = 1u64 << (block_index & 63);
        if word_index < 4 {
            (self.inline_words[word_index] & mask) != 0
        } else {
            (self.spill_words[word_index - 4] & mask) != 0
        }
    }

    #[inline]
    fn has_any(&self) -> bool {
        self.has_any
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }
}

/// Select alignment candidates among internal blocks (`index > 0`) on x86-64 that are targets of a
/// backward branch (`target_index <= source_index`) within the same function.
pub(super) fn x86_64_loop_header_blocks(
    function: &FunctionFragment,
    architecture: Architecture,
) -> LoopHeaderSet {
    let block_count = function.blocks.len();
    let mut headers = LoopHeaderSet::new(block_count);
    if architecture != Architecture::X86_64 || block_count <= 1 {
        return headers;
    }
    enum BlockIndex<'a> {
        Identity,
        DirectSorted(&'a [machine_code::FunctionFragmentBlockSpan]),
        Sorted(Vec<(SelectedBlockId, usize)>),
    }
    let block_index = if function
        .blocks
        .iter()
        .enumerate()
        .all(|(block_pos, block)| block.block.0 as usize == block_pos)
    {
        BlockIndex::Identity
    } else if function.blocks.is_sorted_by_key(|block| block.block) {
        BlockIndex::DirectSorted(&function.blocks)
    } else {
        let mut table: Vec<(SelectedBlockId, usize)> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(block_pos, block)| (block.block, block_pos))
            .collect();
        table.sort_unstable_by_key(|&(id, _)| id);
        BlockIndex::Sorted(table)
    };
    // A forward guard can skip over a join to an out-of-line arm. Its
    // jump back to the join is not a loop backedge. Track the guard and
    // arm entry across adjacent elided jumps, without using block IDs as
    // physical positions or allocating for straight-line functions.
    let mut guards: Vec<usize> = Vec::new();
    let mut arm = None;
    for (source_index, block) in function.blocks.iter().enumerate() {
        if let Some(&guard) = guards.get(source_index)
            && guard < source_index
        {
            arm = Some((guard, source_index));
        }
        for row in &block.instructions {
            let Some(branch) = row.branch.as_deref() else {
                continue;
            };
            let target = match branch {
                FunctionFragmentBranchEvidence::Jump(jump) => jump.target_block,
                FunctionFragmentBranchEvidence::Conditional(cond) => cond.when_taken_block,
            };
            let destination_index = match &block_index {
                BlockIndex::Identity => {
                    let candidate = target.0 as usize;
                    (candidate < block_count).then_some(candidate)
                }
                BlockIndex::DirectSorted(blocks) => {
                    let candidate = target.0 as usize;
                    if blocks
                        .get(candidate)
                        .is_some_and(|block| block.block == target)
                    {
                        Some(candidate)
                    } else {
                        blocks
                            .binary_search_by_key(&target, |block| block.block)
                            .ok()
                    }
                }
                BlockIndex::Sorted(id_to_idx) => id_to_idx
                    .binary_search_by_key(&target, |&(block_id, _)| block_id)
                    .ok()
                    .map(|position| id_to_idx[position].1),
            };
            let Some(destination_index) = destination_index else {
                continue;
            };
            if destination_index > source_index + 1
                && matches!(branch, FunctionFragmentBranchEvidence::Conditional(_))
            {
                if guards.is_empty() {
                    guards.resize(block_count, usize::MAX);
                }
                guards[destination_index] = guards[destination_index].min(source_index);
            } else if destination_index > 0 && destination_index <= source_index {
                let rejoin = arm.is_some_and(|(guard, entry)| {
                    guard < destination_index && destination_index < entry
                });
                if !rejoin {
                    headers.set(destination_index);
                }
            }
        }
        if !block.instructions.last().is_some_and(|row| {
            row.bytes.is_empty()
                && matches!(
                    row.branch.as_deref(),
                    Some(FunctionFragmentBranchEvidence::Jump(_))
                )
        }) {
            arm = None;
        }
    }
    // A zero-byte jump to the next block executes any intervening padding.
    // Use the final physical predecessor, independent of block numbering.
    #[cfg(feature = "compact-loop-entry")]
    {
        let mut remaining = false;
        for (block_index, adjacent) in function.blocks.windows(2).enumerate() {
            let header_index = block_index + 1;
            if headers.contains(header_index) {
                if let Some(last) = adjacent[0].instructions.last()
                    && last.bytes.is_empty()
                    && let Some(FunctionFragmentBranchEvidence::Jump(jump)) = last.branch.as_deref()
                    && jump.target_block == adjacent[1].block
                {
                    headers.clear_bit(header_index);
                } else {
                    remaining = true;
                }
            }
        }
        headers.has_any = remaining;
    }
    headers
}

pub(crate) fn patch_branches(
    function: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
    architecture: Architecture,
    controls: &crate::pgo_layout::ResolvedControls<'_>,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    enum BranchTargets {
        Jump(SelectedBlockId),
        Conditional {
            taken: SelectedBlockId,
            fallthrough: SelectedBlockId,
        },
    }

    let loop_headers = x86_64_loop_header_blocks(function, architecture);
    let blocks_sorted = function.blocks.is_sorted_by_key(|block| block.block);
    let mut block_offsets = if blocks_sorted {
        Vec::new()
    } else {
        Vec::with_capacity(function.blocks.len())
    };
    // When blocks are unsorted, `widen_out_of_range_branches` populates
    // `block_offsets` for the final layout on its terminating pass.
    widen_out_of_range_branches(
        function,
        epilogues,
        architecture,
        controls,
        &loop_headers,
        blocks_sorted,
        &mut block_offsets,
    )?;
    for block_index in 0..function.blocks.len() {
        for row_index in 0..function.blocks[block_index].instructions.len() {
            let targets = {
                let row = &function.blocks[block_index].instructions[row_index];
                let Some(branch) = row.branch.as_deref() else {
                    continue;
                };
                match branch {
                    FunctionFragmentBranchEvidence::Jump(jump) => {
                        BranchTargets::Jump(jump.target_block)
                    }
                    FunctionFragmentBranchEvidence::Conditional(condition) => {
                        BranchTargets::Conditional {
                            taken: condition.when_taken_block,
                            fallthrough: condition.when_fallthrough_block,
                        }
                    }
                }
            };
            let lookup_offsets = if blocks_sorted {
                BlockOffsets::Direct(&function.blocks)
            } else {
                BlockOffsets::Sorted(&block_offsets)
            };
            let resolved_offsets = match targets {
                BranchTargets::Jump(target_block) => {
                    let target = lookup_offsets.lookup(target_block).ok_or(
                        FunctionFragmentFrameApplicationError::MissingTargetBlock(target_block),
                    )?;
                    (target, 0u64)
                }
                BranchTargets::Conditional { taken, fallthrough } => {
                    let taken_offset = lookup_offsets.lookup(taken).ok_or(
                        FunctionFragmentFrameApplicationError::MissingTargetBlock(taken),
                    )?;
                    let fallthrough_offset = lookup_offsets.lookup(fallthrough).ok_or(
                        FunctionFragmentFrameApplicationError::MissingTargetBlock(fallthrough),
                    )?;
                    (taken_offset, fallthrough_offset)
                }
            };
            let machine = function.machine;
            let row = &mut function.blocks[block_index].instructions[row_index];
            let Some(branch) = row.branch.as_mut().map(std::sync::Arc::make_mut) else {
                return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
            };
            if row.bytes.is_empty() {
                if architecture == Architecture::Aarch64
                    && controls.is_fallthrough_guard(row.instruction)
                    && let FunctionFragmentBranchEvidence::Conditional(condition) = branch
                {
                    rewrite_branch_coordinates(
                        row.instruction,
                        row.offset,
                        0,
                        condition,
                        architecture,
                        resolved_offsets.0,
                        resolved_offsets.1,
                    )?;
                    continue;
                }
                let FunctionFragmentBranchEvidence::Jump(jump) = branch else {
                    return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
                };
                let target = resolved_offsets.0;
                let valid_fallthrough = target == row.offset
                    || (architecture == Architecture::X86_64
                        && target > row.offset
                        && target - row.offset < 16
                        && target.is_multiple_of(16));
                if !valid_fallthrough {
                    return Err(
                        FunctionFragmentFrameApplicationError::BranchFallthroughMismatch(
                            row.instruction,
                        ),
                    );
                }
                jump.target_offset = target;
                jump.byte_displacement = 0;
                continue;
            }
            let template = controls
                .get(row.instruction)
                .and_then(|forms| forms.matching(row.alternative, row.bytes.len()))
                .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
            let target = match branch {
                FunctionFragmentBranchEvidence::Jump(branch) => {
                    let target = resolved_offsets.0;
                    let reference = match architecture {
                        Architecture::X86_64 => row
                            .offset
                            .checked_add(row.bytes.len() as u64)
                            .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?,
                        Architecture::Aarch64
                        | Architecture::Riscv64
                        | Architecture::Alpha
                        | Architecture::Wasm32
                        | Architecture::Wasm64 => row.offset,
                    };
                    branch.target_offset = target;
                    branch.byte_displacement = checked_delta(target, reference)?;
                    if template.footprint.encoded != *branch.decoded_effects {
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
                        resolved_offsets.0,
                        resolved_offsets.1,
                    )?;
                    if template.footprint.encoded != *branch.decoded_effects
                        || template.footprint.register_reads.as_slice()
                            != branch.decoded_register_reads.as_ref()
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
            function
                .bytes
                .get_mut(start..end)
                .ok_or(FunctionFragmentFrameApplicationError::SourceShapeMismatch(
                    machine,
                ))?
                .copy_from_slice(&encoded);
            row.bytes = encoded.into();
        }
    }
    Ok(())
}

// On x86-64, PC-relative displacements measure from the end of the branch
// instruction, and up to 15 bytes of 16-byte loop-header NOP padding may sit
// between the branch end and the fallthrough block. On AArch64, displacements
// measure from the branch's own address and fallthrough must be exact.
fn rewrite_branch_coordinates(
    instruction: SelectedInstructionId,
    row_offset: u64,
    row_byte_count: usize,
    branch: &mut FunctionFragmentConditionalBranchEvidence,
    architecture: Architecture,
    taken: u64,
    fallthrough: u64,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let row_len = u64::try_from(row_byte_count)
        .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    let end = row_offset
        .checked_add(row_len)
        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    let valid_fallthrough = fallthrough == end
        || (architecture == Architecture::X86_64
            && fallthrough > end
            && fallthrough - end < 16
            && fallthrough.is_multiple_of(16));
    if !valid_fallthrough {
        return Err(FunctionFragmentFrameApplicationError::BranchFallthroughMismatch(instruction));
    }
    branch.when_taken_offset = taken;
    branch.when_fallthrough_offset = fallthrough;
    branch.byte_displacement = checked_delta(
        taken,
        match architecture {
            Architecture::X86_64 => end,
            Architecture::Aarch64
            | Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => row_offset,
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

// Widening a short branch or inserting 16-byte x86-64 loop-header NOP padding
// shifts downstream offsets, which can push another branch out of reach; we
// iterate until a pass produces no new widenings.
fn widen_out_of_range_branches(
    function: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
    architecture: Architecture,
    controls: &crate::pgo_layout::ResolvedControls<'_>,
    loop_headers: &LoopHeaderSet,
    blocks_sorted: bool,
    block_offsets: &mut Vec<(SelectedBlockId, u64)>,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let align_loops = architecture == Architecture::X86_64 && loop_headers.has_any();
    let mut rows = Vec::new();
    loop {
        if align_loops {
            rebuild_with_x86_64_loop_alignment(function, epilogues, loop_headers)?;
        }
        out_of_reach_short_rows(function, controls, blocks_sorted, block_offsets, &mut rows)?;
        if rows.is_empty() {
            return Ok(());
        }
        widen(function, epilogues, &rows)?;
    }
}

fn rebuild_with_x86_64_loop_alignment(
    function: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
    loop_headers: &LoopHeaderSet,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let needs_alignment = function
        .blocks
        .iter()
        .enumerate()
        .any(|(block_index, block)| loop_headers.contains(block_index) && (block.offset & 15) != 0);
    if !needs_alignment {
        return Ok(());
    }
    let old_bytes = std::mem::take(&mut function.bytes);
    let prologue_len = function
        .blocks
        .first()
        .map_or(old_bytes.len() as u64, |block| block.offset);
    let prologue_end = usize::try_from(prologue_len)
        .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    let prologue = old_bytes
        .get(..prologue_end)
        .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;

    let mut new_bytes = Vec::with_capacity(old_bytes.len() + loop_headers.len() * 16);
    new_bytes.extend_from_slice(prologue);

    let mut epilogue_cursor = 0usize;
    for (block_index, block) in function.blocks.iter_mut().enumerate() {
        if loop_headers.contains(block_index) {
            let pad = (16 - (new_bytes.len() % 16)) % 16;
            if pad > 0 {
                crate::text_placement::append_x86_64_nop_padding(&mut new_bytes, pad);
            }
        }
        let block_start = new_bytes.len() as u64;
        for row in &mut block.instructions {
            if let Some(epilogue) = epilogues.get_mut(epilogue_cursor)
                && epilogue.block == block.block
                && epilogue.return_instruction == row.instruction
            {
                let ep_start = usize::try_from(epilogue.function_offset)
                    .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
                let ep_len = usize::try_from(epilogue.byte_count)
                    .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
                let ep_end = ep_start
                    .checked_add(ep_len)
                    .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
                let ep_bytes = old_bytes
                    .get(ep_start..ep_end)
                    .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
                epilogue.function_offset = new_bytes.len() as u64;
                new_bytes.extend_from_slice(ep_bytes);
                epilogue_cursor += 1;
            }
            let old_offset = row.offset;
            let new_offset = new_bytes.len() as u64;
            let delta = i128::from(new_offset) - i128::from(old_offset);
            if delta != 0 {
                shift_row_fixups_signed(row, delta)?;
            }
            row.offset = new_offset;
            new_bytes.extend_from_slice(&row.bytes);
        }
        block.offset = block_start;
        block.byte_count = new_bytes.len() as u64 - block_start;
    }

    if epilogue_cursor != epilogues.len() {
        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
    }

    function.byte_count = new_bytes.len() as u64;
    function.bytes = new_bytes;
    Ok(())
}

fn shift_signed(
    offset: &mut u64,
    delta: i128,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let shifted = i128::from(*offset) + delta;
    *offset = u64::try_from(shifted)
        .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    Ok(())
}

fn shift_row_fixups_signed(
    row: &mut FunctionFragmentInstructionSpan,
    delta: i128,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    if let Some(fixup) = row
        .internal_machine_fixup
        .as_mut()
        .map(std::sync::Arc::make_mut)
    {
        shift_signed(&mut fixup.opcode_function_offset, delta)?;
        shift_signed(&mut fixup.patch_function_offset, delta)?;
        shift_signed(&mut fixup.reference_function_offset, delta)?;
    }
    if let Some(fixup) = row
        .normalized_foreign_call_fixup
        .as_mut()
        .map(std::sync::Arc::make_mut)
    {
        shift_signed(&mut fixup.opcode_function_offset, delta)?;
        shift_signed(&mut fixup.patch_function_offset, delta)?;
        shift_signed(&mut fixup.reference_function_offset, delta)?;
        for callback in &mut fixup.callbacks {
            shift_signed(&mut callback.code_function_offset, delta)?;
            match &mut callback.encoding {
                machine_code::FunctionFragmentCallbackMaterializationEncoding::X86_64Relative32 {
                    patch_function_offset,
                } => shift_signed(patch_function_offset, delta)?,
                machine_code::FunctionFragmentCallbackMaterializationEncoding::Aarch64PageAddress {
                    page_patch_function_offset,
                    page_offset_patch_function_offset,
                } => {
                    shift_signed(page_patch_function_offset, delta)?;
                    shift_signed(page_offset_patch_function_offset, delta)?;
                }
            }
        }
    }
    if let Some(fixup) = row
        .image_address_fixup
        .as_mut()
        .map(std::sync::Arc::make_mut)
    {
        match &mut fixup.fields {
            machine_code::ImageAddressFields::X86_64Relative32 { patch_offset } => {
                shift_signed(patch_offset, delta)?;
            }
            machine_code::ImageAddressFields::Aarch64PageAddress {
                page_patch_offset,
                page_offset_patch_offset,
            } => {
                shift_signed(page_patch_offset, delta)?;
                shift_signed(page_offset_patch_offset, delta)?;
            }
        }
    }
    Ok(())
}

struct BranchWidening<'forms> {
    block: usize,
    row: usize,
    form: &'forms machine_code::EncodedBranchAlternative,
}

fn out_of_reach_short_rows<'forms>(
    function: &FunctionFragment,
    controls: &'forms crate::pgo_layout::ResolvedControls<'_>,
    blocks_sorted: bool,
    block_offsets: &mut Vec<(SelectedBlockId, u64)>,
    rows: &mut Vec<BranchWidening<'forms>>,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    if !blocks_sorted {
        fill_block_offsets(function, block_offsets);
    }
    let lookup_offsets = if blocks_sorted {
        BlockOffsets::Direct(&function.blocks)
    } else {
        BlockOffsets::Sorted(block_offsets)
    };
    rows.clear();
    for (block_index, block) in function.blocks.iter().enumerate() {
        for (row_index, row) in block.instructions.iter().enumerate() {
            let Some(FunctionFragmentBranchEvidence::Conditional(branch)) = row.branch.as_deref()
            else {
                continue;
            };
            let target = lookup_offsets.lookup(branch.when_taken_block).ok_or(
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
    Ok(())
}

pub(super) fn required_widening<'a>(
    controls: &'a crate::pgo_layout::ResolvedControls<'_>,
    instruction: SelectedInstructionId,
    alternative: MachineAlternativeKey,
    width: usize,
    offset: u64,
    target: u64,
) -> Result<Option<&'a machine_code::EncodedBranchAlternative>, FunctionFragmentFrameApplicationError>
{
    let forms = controls
        .get(instruction)
        .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
    if width == 0
        && controls.is_fallthrough_guard(instruction)
        && forms.baseline.alternative == alternative
    {
        return Ok(None);
    }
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

#[cfg(test)]
mod loop_header_set_tests {
    use super::LoopHeaderSet;

    #[test]
    fn loop_header_set_tracks_inline_and_spilled_blocks() {
        let mut small = LoopHeaderSet::new(128);
        assert!(!small.has_any());
        assert!(small.spill_words.is_empty());
        small.set(1);
        small.set(63);
        small.set(64);
        small.set(127);
        assert!(small.has_any());
        assert!(small.contains(1));
        assert!(small.contains(63));
        assert!(small.contains(64));
        assert!(small.contains(127));
        assert!(!small.contains(0));
        assert!(!small.contains(62));
        assert!(!small.contains(128));

        let mut large = LoopHeaderSet::new(600);
        assert!(!large.spill_words.is_empty());
        large.set(5);
        large.set(255);
        large.set(256);
        large.set(599);
        assert!(large.has_any());
        assert!(large.contains(5));
        assert!(large.contains(255));
        assert!(large.contains(256));
        assert!(large.contains(599));
        assert!(!large.contains(257));
        assert!(!large.contains(600));
    }

    #[test]
    fn block_offsets_direct_and_sorted_agree_for_dense_sparse_and_unsorted_blocks() {
        use super::{BlockOffsets, fill_block_offsets};
        use machine_code::{FunctionFragment, FunctionFragmentBlockSpan};
        use selected_instructions::SelectedBlockId;
        use semantic_vocabulary::MachineId;

        let make_block = |id: u32, offset: u64| FunctionFragmentBlockSpan {
            block: SelectedBlockId(id),
            offset,
            byte_count: 4,
            instructions: Vec::new(),
        };

        let sorted_blocks = vec![
            make_block(10, 16),
            make_block(20, 32),
            make_block(30, 48),
            make_block(40, 64),
        ];
        let direct = BlockOffsets::Direct(&sorted_blocks);
        assert_eq!(direct.lookup(SelectedBlockId(10)), Some(16));
        assert_eq!(direct.lookup(SelectedBlockId(30)), Some(48));
        assert_eq!(direct.lookup(SelectedBlockId(25)), None);

        let unsorted_fragment = FunctionFragment {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance::default(),
            byte_count: 64,
            blocks: vec![
                make_block(40, 64),
                make_block(10, 16),
                make_block(30, 48),
                make_block(20, 32),
            ],
            bytes: Vec::new(),
        };
        let mut sorted_vec = Vec::new();
        fill_block_offsets(&unsorted_fragment, &mut sorted_vec);
        let sorted = BlockOffsets::Sorted(&sorted_vec);
        assert_eq!(sorted.lookup(SelectedBlockId(10)), Some(16));
        assert_eq!(sorted.lookup(SelectedBlockId(30)), Some(48));
        assert_eq!(sorted.lookup(SelectedBlockId(25)), None);
    }

    #[test]
    fn loop_header_detection_agrees_across_identity_sparse_sorted_and_unsorted_block_ids() {
        use super::x86_64_loop_header_blocks;
        use machine_code::{
            FunctionFragment, FunctionFragmentBlockSpan, FunctionFragmentBranchEvidence,
            FunctionFragmentControlProvenance, FunctionFragmentInstructionSpan,
            ResolvedJumpEvidence,
        };
        use selected_instructions::{
            MachineAlternativeFamily, MachineAlternativeKey, SelectedBlockId,
            SelectedInstructionId, SelectedInstructionProvenance,
        };
        use semantic_vocabulary::MachineId;
        use target::Architecture;

        let make_fragment = |ids: [u32; 4]| {
            let jump_row = FunctionFragmentInstructionSpan {
                instruction: SelectedInstructionId(1),
                alternative: MachineAlternativeKey {
                    family: MachineAlternativeFamily::Jump,
                    variant: 0,
                },
                offset: 12,
                bytes: (vec![0xe9, 0, 0, 0, 0]).into(),
                provenance: SelectedInstructionProvenance::default(),
                control: FunctionFragmentControlProvenance::None,
                branch: Some(std::sync::Arc::new(FunctionFragmentBranchEvidence::Jump(
                    ResolvedJumpEvidence {
                        source_block: SelectedBlockId(ids[3]),
                        target_edge: None,
                        target_block: SelectedBlockId(ids[1]),
                        target_offset: 4,
                        byte_displacement: -13,
                        decoded_effects: std::sync::Arc::new(
                            selected_instructions::MachineEncodedEffects::fallthrough_v1(
                                Vec::new(),
                                Vec::new(),
                            ),
                        ),
                    },
                ))),
                internal_machine_fixup: None,
                normalized_foreign_call_fixup: None,
                image_address_fixup: None,
            };
            FunctionFragment {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                byte_count: 17,
                blocks: vec![
                    FunctionFragmentBlockSpan {
                        block: SelectedBlockId(ids[0]),
                        offset: 0,
                        byte_count: 4,
                        instructions: Vec::new(),
                    },
                    FunctionFragmentBlockSpan {
                        block: SelectedBlockId(ids[1]),
                        offset: 4,
                        byte_count: 4,
                        instructions: Vec::new(),
                    },
                    FunctionFragmentBlockSpan {
                        block: SelectedBlockId(ids[2]),
                        offset: 8,
                        byte_count: 4,
                        instructions: Vec::new(),
                    },
                    FunctionFragmentBlockSpan {
                        block: SelectedBlockId(ids[3]),
                        offset: 12,
                        byte_count: 5,
                        instructions: vec![jump_row],
                    },
                ],
                bytes: vec![0; 17],
            }
        };

        for ids in [[0, 1, 2, 3], [10, 20, 30, 40], [40, 20, 10, 30]] {
            let headers = x86_64_loop_header_blocks(&make_fragment(ids), Architecture::X86_64);
            assert!(headers.has_any());
            assert!(!headers.contains(0));
            assert!(headers.contains(1));
            assert!(!headers.contains(2));
            assert!(!headers.contains(3));
        }
    }
}
