//! Post-allocation machine-code peephole and local basic-block latency
//! scheduling pass on framed `FunctionFragment`s.
//!
//! Runs right before `frame_application::patch_branches` so branch targets and
//! fixups automatically track tighter block layouts, and is replayed
//! deterministically by `frame_application::validate` under `--every-validator`.

mod aarch64_decode;
mod aarch64_ldpstp;
mod scheduler;
mod spill_reload;
mod x86_decode;
mod x86_peephole;

use crate::frame_application::FunctionFragmentFrameApplicationError;
use aarch64_decode::{DecodedInsn, REG_FLAGS, read_u32_le};
use aarch64_ldpstp::optimize_aarch64_region;
use machine_code::{
    FunctionAppliedFrameEpilogue, FunctionFragment, FunctionFragmentBranchEvidence,
    FunctionFragmentControlProvenance, FunctionFragmentInstructionSpan,
};
use scheduler::{MAX_SCHED_REGION, schedule_region_into};
use target::Architecture;
use x86_decode::decode_x86_64;
use x86_peephole::optimize_x86_64_region;

/// Optimize a framed `FunctionFragment` in place (AArch64 `ldp`/`stp` pairing +
/// post-index addressing, or x86-64 peepholes, fallthrough jump elision, short
/// conditional branch relaxation, and local basic-block latency scheduling).
/// Update fragment bytes, offsets, fixups, and epilogues when the layout changes.
pub(crate) fn optimize_function_fragment(
    fragment: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
    architecture: Architecture,
    controls: Option<&crate::pgo_layout::ResolvedControls>,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    if !matches!(architecture, Architecture::Aarch64 | Architecture::X86_64) {
        return Ok(());
    }

    let mut changed = false;
    changed |= spill_reload::eliminate_redundant_spill_reloads(fragment, architecture);
    for block in &mut fragment.blocks {
        changed |= optimize_block(&mut block.instructions, architecture);
    }
    if architecture == Architecture::X86_64 {
        changed |= elide_x86_64_fallthrough_jumps(fragment);
        if let Some(controls) = controls {
            changed |= shorten_x86_64_conditional_branches(fragment, controls);
        }
    }
    if !changed {
        return Ok(());
    }

    rebuild_fragment_layout(fragment, epilogues)
}

/// Deterministic replay of `optimize_function_fragment` on an unframed source
/// `FunctionFragment` for `FixedFrameCorrespondence` validation.
pub(crate) fn replay_optimized_source(
    source: &FunctionFragment,
    architecture: Architecture,
    controls: Option<&crate::pgo_layout::ResolvedControls>,
) -> Result<FunctionFragment, FunctionFragmentFrameApplicationError> {
    let mut optimized = source.clone();
    optimize_function_fragment(&mut optimized, &mut [], architecture, controls)?;
    Ok(optimized)
}

/// Elide trailing unconditional `jmp` instructions whose destination is the
/// immediately following block. `frame_application::patch_branches` and
/// `frame_application::validate` already preserve and verify zero-byte
/// fallthrough jumps.
fn elide_x86_64_fallthrough_jumps(fragment: &mut FunctionFragment) -> bool {
    let mut changed = false;
    for i in 0..fragment.blocks.len().saturating_sub(1) {
        let next_block = fragment.blocks[i + 1].block;
        let Some(row) = fragment.blocks[i].instructions.last_mut() else {
            continue;
        };
        let Some(FunctionFragmentBranchEvidence::Jump(jump)) = row.branch.as_deref() else {
            continue;
        };
        if !row.bytes.is_empty() && jump.target_block == next_block {
            row.bytes.clear();
            changed = true;
        }
    }
    changed
}

/// Optimistically select 2-byte `jcc rel8` alternatives for x86-64 conditional
/// branches. `frame_application::patch_branches` (and `validate_widths`) run
/// the exact widening fixed point afterward to widen any out-of-range branches
/// back to 6-byte `jcc rel32`.
fn shorten_x86_64_conditional_branches(
    fragment: &mut FunctionFragment,
    controls: &crate::pgo_layout::ResolvedControls,
) -> bool {
    let mut changed = false;
    for block in &mut fragment.blocks {
        for row in &mut block.instructions {
            let Some(FunctionFragmentBranchEvidence::Conditional(_)) = row.branch.as_deref() else {
                continue;
            };
            if row.bytes.is_empty() {
                continue;
            }
            let Some(short) = controls
                .get(row.instruction)
                .and_then(|forms| forms.shortened.as_ref())
            else {
                continue;
            };
            if short.bytes.len() < row.bytes.len() {
                row.alternative = short.alternative;
                row.bytes = short.bytes.clone();
                changed = true;
            }
        }
    }
    changed
}

fn row_belongs_to_foreign_call(
    row: &FunctionFragmentInstructionSpan,
    foreign_sites: &[semantic_vocabulary::InvocationSite],
) -> bool {
    foreign_sites.iter().any(|site| match *site {
        semantic_vocabulary::InvocationSite::Operation(operation) => {
            row.provenance.operations.contains(&operation)
        }
        semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
        | semantic_vocabulary::InvocationSite::InvokeNoNormal(edge)
        | semantic_vocabulary::InvocationSite::Cleanup { edge, .. } => {
            row.provenance.edges.contains(&edge)
        }
    })
}

fn is_region_eligible(
    row: &FunctionFragmentInstructionSpan,
    architecture: Architecture,
    foreign_sites: &[semantic_vocabulary::InvocationSite],
) -> bool {
    if row.branch.is_some()
        || row.internal_machine_fixup.is_some()
        || row.normalized_foreign_call_fixup.is_some()
        || row.image_address_fixup.is_some()
        || !matches!(row.control, FunctionFragmentControlProvenance::None)
        || (!foreign_sites.is_empty() && row_belongs_to_foreign_call(row, foreign_sites))
    {
        return false;
    }
    match architecture {
        Architecture::Aarch64 => row.bytes.len() == 4,
        Architecture::X86_64 => !row.bytes.is_empty(),
        Architecture::Wasm32 | Architecture::Wasm64 => false,
    }
}

fn optimize_block(
    rows: &mut [FunctionFragmentInstructionSpan],
    architecture: Architecture,
) -> bool {
    let mut foreign_sites = Vec::new();
    for row in rows.iter() {
        if let FunctionFragmentControlProvenance::NormalizedForeignCall {
            invocation_site, ..
        } = row.control
        {
            foreign_sites.push(invocation_site);
        }
    }
    let mut changed = false;
    let len = rows.len();
    let mut start = 0;

    while start < len {
        if !is_region_eligible(&rows[start], architecture, &foreign_sites) {
            start += 1;
            continue;
        }
        let mut end = start + 1;
        while end < len && is_region_eligible(&rows[end], architecture, &foreign_sites) {
            end += 1;
        }
        let flags_dead_at_end = end < len
            && matches!(
                rows[end].control,
                FunctionFragmentControlProvenance::Return { .. }
                    | FunctionFragmentControlProvenance::TailCall { .. }
                    | FunctionFragmentControlProvenance::InternalCall { .. }
                    | FunctionFragmentControlProvenance::NormalizedForeignCall { .. }
            );
        changed |= optimize_region(&mut rows[start..end], architecture, flags_dead_at_end);
        start = end;
    }

    changed
}

fn optimize_region(
    region: &mut [FunctionFragmentInstructionSpan],
    architecture: Architecture,
    flags_dead_at_end: bool,
) -> bool {
    let mut changed = false;

    // Pass 1 (AArch64): `ldp`/`stp` pairing + post-index addressing.
    if architecture == Architecture::Aarch64 && region.len() >= 2 {
        let mut words: Vec<Option<u32>> =
            region.iter().map(|row| read_u32_le(&row.bytes)).collect();
        if optimize_aarch64_region(&mut words) {
            changed = true;
            for (row, maybe_word) in region.iter_mut().zip(words) {
                match maybe_word {
                    Some(word) => {
                        let encoded = word.to_le_bytes();
                        if row.bytes.len() == 4 {
                            row.bytes.copy_from_slice(&encoded);
                        } else {
                            row.bytes.clear();
                            row.bytes.extend_from_slice(&encoded);
                        }
                    }
                    None => row.bytes.clear(),
                }
            }
        }
    }

    // Wide out-of-order AArch64 cores schedule locally and benefit from keeping
    // flag producers adjacent to their conditional branches.
    if architecture == Architecture::Aarch64 {
        return changed;
    }

    // Pass 1 (x86-64): redundant `test` elision, `mov r32, 0 -> xor r32, r32`,
    // and double-`sete` collapse.
    if optimize_x86_64_region(region, flags_dead_at_end) {
        changed = true;
    }

    let mut active_indices = [0usize; MAX_SCHED_REGION];
    let mut decoded = [DecodedInsn::BARRIER; MAX_SCHED_REGION];
    let mut order = [0usize; MAX_SCHED_REGION];
    let mut sub_start = 0;
    while sub_start < region.len() {
        let mut active_len = 0usize;
        let mut cursor = sub_start;
        while cursor < region.len() && active_len < MAX_SCHED_REGION {
            if region[cursor].bytes.is_empty() {
                cursor += 1;
                continue;
            }
            let d = decode_x86_64(&region[cursor].bytes);
            if d.is_barrier {
                break;
            }
            active_indices[active_len] = cursor;
            decoded[active_len] = d;
            active_len += 1;
            cursor += 1;
        }
        // Keep cmp/test adjacent to a branch at the region boundary.
        if active_len > 0 && decoded[active_len - 1].writes & REG_FLAGS != 0 {
            active_len -= 1;
        }
        if active_len >= 3 && schedule_region_into(&decoded[..active_len], &mut order) {
            changed = true;
            // Apply `new[active[k]] = old[active[order[k]]]` in place via
            // cycle decomposition: zero heap allocations and zero deep clones.
            let mut visited = [false; MAX_SCHED_REGION];
            for start in 0..active_len {
                if visited[start] || order[start] == start {
                    visited[start] = true;
                    continue;
                }
                let mut cur = start;
                while order[cur] != start {
                    let next = order[cur];
                    region.swap(active_indices[cur], active_indices[next]);
                    visited[cur] = true;
                    cur = next;
                }
                visited[cur] = true;
            }
        }
        sub_start = if cursor == sub_start {
            sub_start + 1
        } else {
            cursor
        };
    }

    changed
}

fn rebuild_fragment_layout(
    fragment: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let old_bytes = std::mem::take(&mut fragment.bytes);
    let prologue_len = fragment
        .blocks
        .first()
        .map_or(old_bytes.len() as u64, |b| b.offset);
    let prologue_end = usize::try_from(prologue_len)
        .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    let prologue = old_bytes
        .get(..prologue_end)
        .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;

    let mut new_bytes = Vec::with_capacity(old_bytes.len());
    new_bytes.extend_from_slice(prologue);

    let mut epilogue_cursor = 0usize;
    for block in &mut fragment.blocks {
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

    fragment.byte_count = new_bytes.len() as u64;
    fragment.bytes = new_bytes;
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
    if let Some(fixup) = &mut row.internal_machine_fixup {
        shift_signed(&mut fixup.opcode_function_offset, delta)?;
        shift_signed(&mut fixup.patch_function_offset, delta)?;
        shift_signed(&mut fixup.reference_function_offset, delta)?;
    }
    if let Some(fixup) = &mut row.normalized_foreign_call_fixup {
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
    if let Some(fixup) = &mut row.image_address_fixup {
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

#[cfg(test)]
mod tests;
