//! Post-allocation machine-code peephole and local basic-block latency
//! scheduling pass on framed `FunctionFragment`s.
//!
//! Runs right before `frame_application::patch_branches` so branch targets and
//! fixups automatically track tighter block layouts, and is replayed
//! deterministically by `frame_application::validate` under `--every-validator`.

mod aarch64_decode;
mod aarch64_ldpstp;
mod scheduler;
mod x86_decode;

use crate::frame_application::FunctionFragmentFrameApplicationError;
use aarch64_decode::{DecodedInsn, decode_aarch64, read_u32_le};
use aarch64_ldpstp::optimize_aarch64_region;
use machine_code::{
    FunctionAppliedFrameEpilogue, FunctionFragment, FunctionFragmentControlProvenance,
    FunctionFragmentInstructionSpan,
};
use scheduler::{MAX_SCHED_REGION, schedule_region_into};
use semantic_vocabulary::{EdgeId, OperationId};
use target::Architecture;
use x86_decode::decode_x86_64;

/// Optimize a framed `FunctionFragment` in place (AArch64 `ldp`/`stp` pairing +
/// post-index addressing + local basic-block latency list scheduling on AArch64
/// and x86-64), updating `fragment.bytes`, block/instruction offsets, fixups,
/// and `epilogues` when any change is made.
pub(crate) fn optimize_function_fragment(
    fragment: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
    architecture: Architecture,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    if !matches!(architecture, Architecture::Aarch64 | Architecture::X86_64) {
        return Ok(());
    }

    let mut changed = false;
    for block in &mut fragment.blocks {
        changed |= optimize_block(&mut block.instructions, architecture);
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
) -> Result<FunctionFragment, FunctionFragmentFrameApplicationError> {
    let mut optimized = source.clone();
    optimize_function_fragment(&mut optimized, &mut [], architecture)?;
    Ok(optimized)
}

fn is_foreign_call_anchor(row: &FunctionFragmentInstructionSpan, architecture: Architecture) -> bool {
    if row.normalized_foreign_call_fixup.is_some() {
        return true;
    }
    let bytes = &row.bytes;
    match architecture {
        Architecture::X86_64 => {
            let mut idx = 0;
            if bytes.get(idx).is_some_and(|&b| (b & 0xf0) == 0x40) {
                idx += 1;
            }
            bytes.get(idx) == Some(&0xff)
                && bytes.get(idx + 1).is_some_and(|&modrm| ((modrm >> 3) & 7) == 2)
        }
        Architecture::Aarch64 => {
            read_u32_le(bytes).is_some_and(|word| (word & 0xffff_fc1f) == 0xd63f_0000)
        }
        Architecture::Wasm32 | Architecture::Wasm64 => false,
    }
}

fn is_pinned_foreign_transport(
    row: &FunctionFragmentInstructionSpan,
    pinned_ops: &[OperationId],
    pinned_edges: &[EdgeId],
) -> bool {
    if pinned_ops.is_empty() && pinned_edges.is_empty() {
        return false;
    }
    let prov = row.provenance.as_data();
    (prov.edges.is_empty()
        && prov
            .operations
            .last()
            .is_some_and(|op| pinned_ops.contains(op)))
        || (prov.edges.len() == 1 && pinned_edges.contains(&prov.edges[0]))
}

fn is_region_eligible(
    row: &FunctionFragmentInstructionSpan,
    architecture: Architecture,
    pinned_ops: &[OperationId],
    pinned_edges: &[EdgeId],
) -> bool {
    if row.branch.is_some()
        || row.internal_machine_fixup.is_some()
        || row.normalized_foreign_call_fixup.is_some()
        || row.image_address_fixup.is_some()
        || !matches!(row.control, FunctionFragmentControlProvenance::None)
        || is_pinned_foreign_transport(row, pinned_ops, pinned_edges)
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
    // Foreign-call plans require exact contiguous / ordered instruction spans
    // (e.g. `FrameAddress(Outgoing)` + `Store`, result normalization, floating
    // control) sharing the call's invocation-site provenance. Pin those rows
    // out of scheduling and pairing so `published-object` projection stays exact.
    let mut pinned_ops = Vec::new();
    let mut pinned_edges = Vec::new();
    for row in rows.iter() {
        if is_foreign_call_anchor(row, architecture) {
            let prov = row.provenance.as_data();
            if prov.edges.is_empty() {
                if let Some(&op) = prov.operations.last()
                    && !pinned_ops.contains(&op)
                {
                    pinned_ops.push(op);
                }
            } else if prov.edges.len() == 1 {
                let edge = prov.edges[0];
                if !pinned_edges.contains(&edge) {
                    pinned_edges.push(edge);
                }
            }
        }
    }

    let mut changed = false;
    let len = rows.len();
    let mut start = 0;

    while start < len {
        if !is_region_eligible(&rows[start], architecture, &pinned_ops, &pinned_edges) {
            start += 1;
            continue;
        }
        let mut end = start + 1;
        while end < len
            && is_region_eligible(&rows[end], architecture, &pinned_ops, &pinned_edges)
        {
            end += 1;
        }
        changed |= optimize_region(&mut rows[start..end], architecture);
        start = end;
    }

    changed
}

fn optimize_region(
    region: &mut [FunctionFragmentInstructionSpan],
    architecture: Architecture,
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

    // Pass 2 (AArch64 & x86-64): Local latency list scheduling on pure non-barrier sub-regions.
    // Empty (elided/folded) 0-byte rows are skipped when building the active scheduling slice
    // so paired `ldp` and post-index `ldr` instructions still schedule together with their
    // consumers and independent ALU ops.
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
            let d = decode_for_arch(&region[cursor].bytes, architecture);
            if d.is_barrier {
                break;
            }
            active_indices[active_len] = cursor;
            decoded[active_len] = d;
            active_len += 1;
            cursor += 1;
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

fn decode_for_arch(bytes: &[u8], architecture: Architecture) -> DecodedInsn {
    match architecture {
        Architecture::Aarch64 => read_u32_le(bytes).map_or(DecodedInsn::BARRIER, decode_aarch64),
        Architecture::X86_64 => decode_x86_64(bytes),
        Architecture::Wasm32 | Architecture::Wasm64 => DecodedInsn::BARRIER,
    }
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
