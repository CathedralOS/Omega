// Forward CFG dataflow pass for redundant stack-slot reload elimination and
// store-to-load forwarding over framed `FunctionFragment`s on x86-64 and AArch64.
//
// For each physical GPR we track which stack slot `(rsp/sp + offset, size)`
// holds an identical value, intersecting incoming states at CFG joins:
// 1. Same-register redundant reload -> clear `row.bytes`.
// 2. Cross-register reload / store-to-load forwarding -> replace memory load
//    with a register-to-register move.
// 3. Register-to-register copy propagation -> copy the cached slot binding.
// 4. Conservative aliasing & call safety: overlapping SP-relative stores
//    invalidate affected slots; if a stack address escapes (`StackEscapeInfo`),
//    non-SP stores and calls invalidate escaping slots while preserving
//    non-escaping slots and universal callee-saved GPRs across calls.

use std::collections::VecDeque;
use std::num::NonZeroU8;

use machine_code::{
    FunctionFragment, FunctionFragmentBranchEvidence, FunctionFragmentControlProvenance,
    FunctionFragmentInstructionSpan, FunctionTargetFrameLayout,
};
use selected_instructions::{MachineAlternativeFamily, SelectedBlockId};
use target::Architecture;

use super::ForeignSiteSet;
use super::aarch64_decode::{
    MemAccess, MemLoc, REG_SP, SingleRegClass, decode_aarch64, match_single_mem_op, read_u32_le,
};
use super::x86_decode::decode_x86_64;
use super::x86_peephole::{VexMemEffect, classify_vex_simd_mem};

const MAX_REGS: usize = 31;
const X86_RSP: u8 = 4;
const AARCH64_SP: u8 = 31;

/// Universal callee-saved GPRs on x86-64 (callee-saved on both System V and Win64):
/// `rbx (3), rbp (5), r12 (12), r13 (13), r14 (14), r15 (15)`.
const X86_CALLEE_SAVED_MASK: u32 =
    (1 << 3) | (1 << 5) | (1 << 12) | (1 << 13) | (1 << 14) | (1 << 15);

/// Universal callee-saved GPRs on AArch64 (`x19..=x29`).
const AARCH64_CALLEE_SAVED_MASK: u32 = 0x3ff8_0000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SlotKey {
    offset: i32,
    size: NonZeroU8,
}

impl SlotKey {
    #[inline]
    fn new(offset: i64, size: u8) -> Option<Self> {
        let offset = i32::try_from(offset).ok()?;
        let size = NonZeroU8::new(size)?;
        Some(Self { offset, size })
    }

    #[inline]
    fn overlaps(self, other_offset: i64, other_size: u8) -> bool {
        let a_start = i64::from(self.offset);
        let a_end = a_start.saturating_add(i64::from(self.size.get()));
        let b_start = other_offset;
        let b_end = b_start.saturating_add(i64::from(other_size));
        a_start < b_end && b_start < a_end
    }
}

#[derive(Debug, Clone, Copy, Eq)]
struct SlotState {
    occupied: u32, // Bit `r` is set iff `regs[r]` holds a valid cached `SlotKey`.
    regs: [SlotKey; MAX_REGS], // Valid only at indices where `occupied` bit is set; stale entries ignored.
}

impl PartialEq for SlotState {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        if self.occupied != other.occupied {
            return false;
        }
        let mut mask = self.occupied;
        while mask != 0 {
            let reg = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if self.regs[reg] != other.regs[reg] {
                return false;
            }
        }
        true
    }
}

impl SlotState {
    const DUMMY_KEY: SlotKey = SlotKey {
        offset: 0,
        size: NonZeroU8::MIN,
    };

    const EMPTY: Self = Self {
        occupied: 0,
        regs: [Self::DUMMY_KEY; MAX_REGS],
    };

    #[inline]
    fn clear(&mut self) {
        self.occupied = 0;
    }

    #[inline]
    fn get(&self, reg: usize) -> Option<SlotKey> {
        ((self.occupied & (1u32 << reg)) != 0).then(|| self.regs[reg])
    }

    #[inline]
    fn set(&mut self, reg: usize, slot: Option<SlotKey>) {
        let bit = 1u32 << reg;
        match slot {
            Some(key) => {
                self.regs[reg] = key;
                self.occupied |= bit;
            }
            None => {
                self.occupied &= !bit;
            }
        }
    }

    #[inline]
    fn clear_mask(&mut self, mask: u32) {
        self.occupied &= !mask;
    }

    #[inline]
    fn keep_only_non_escaping(&mut self, escape: &StackEscapeInfo) {
        if !escape.any_escape || self.occupied == 0 {
            return;
        }
        if escape.unknown_escape {
            self.clear();
            return;
        }
        let mut mask = self.occupied;
        while mask != 0 {
            let reg = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if !escape.is_slot_non_escaping(self.regs[reg]) {
                self.occupied &= !(1u32 << reg);
            }
        }
    }

    #[inline]
    fn keep_only_mask_and_non_escaping(&mut self, keep_mask: u32, escape: &StackEscapeInfo) {
        if escape.unknown_escape {
            self.clear();
            return;
        }
        self.occupied &= keep_mask;
        self.keep_only_non_escaping(escape);
    }

    #[inline]
    fn invalidate_overlapping_slot(&mut self, offset: i64, size: u8) {
        let mut mask = self.occupied;
        while mask != 0 {
            let reg = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if self.regs[reg].overlaps(offset, size) {
                self.occupied &= !(1u32 << reg);
            }
        }
    }

    #[inline]
    fn find_reg_holding(&self, key: SlotKey, reg_count: usize) -> Option<u8> {
        let reg_limit_mask = if reg_count >= 32 {
            u32::MAX
        } else {
            (1u32 << reg_count) - 1
        };
        let mut mask = self.occupied & reg_limit_mask;
        while mask != 0 {
            let reg = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if self.regs[reg] == key {
                return Some(reg as u8);
            }
        }
        None
    }

    #[inline]
    fn intersect(&self, other: &Self, reg_count: usize) -> Self {
        let reg_limit_mask = if reg_count >= 32 {
            u32::MAX
        } else {
            (1u32 << reg_count) - 1
        };
        let mut out = Self::EMPTY;
        let mut mask = self.occupied & other.occupied & reg_limit_mask;
        while mask != 0 {
            let reg = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if self.regs[reg] == other.regs[reg] {
                out.regs[reg] = self.regs[reg];
                out.occupied |= 1u32 << reg;
            }
        }
        out
    }
}

#[cfg(test)]
pub(super) fn eliminate_redundant_spill_reloads(
    fragment: &mut FunctionFragment,
    architecture: Architecture,
    frame_layout: Option<&FunctionTargetFrameLayout>,
) -> bool {
    build_successors(fragment).is_some_and(|successors| {
        forward_reloads(fragment, architecture, frame_layout, &successors)
    })
}

/// Eliminate redundant stack-slot reloads and forward stack-slot stores to
/// subsequent loads across the fragment CFG. Returns `true` if any instruction
/// bytes were modified or cleared.
pub(super) fn forward_reloads(
    fragment: &mut FunctionFragment,
    architecture: Architecture,
    frame_layout: Option<&FunctionTargetFrameLayout>,
    succs: &SuccessorGraph,
) -> bool {
    if !matches!(architecture, Architecture::X86_64 | Architecture::Aarch64)
        || fragment.blocks.is_empty()
    {
        return false;
    }

    let reg_count = match architecture {
        Architecture::X86_64 => 16,
        Architecture::Aarch64 => 31,
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => return false,
    };

    let escape = StackEscapeInfo::build(fragment, architecture, frame_layout);
    let block_count = fragment.blocks.len();

    // Forward dataflow fixed point over `SlotState`.
    let mut in_state: Vec<Option<SlotState>> = vec![None; block_count];
    in_state[0] = Some(SlotState::EMPTY);
    let mut queue: VecDeque<u32> = VecDeque::with_capacity(block_count);
    let mut in_queue = vec![false; block_count];
    queue.push_back(0);
    in_queue[0] = true;

    while let Some(block_u32) = queue.pop_front() {
        let block_idx = block_u32 as usize;
        in_queue[block_idx] = false;
        let mut state = in_state[block_idx].unwrap_or(SlotState::EMPTY);
        for row in &fragment.blocks[block_idx].instructions {
            step_row_analyze(row, &mut state, architecture, &escape);
        }
        for &succ_u32 in succs.of(block_idx) {
            let succ = succ_u32 as usize;
            let merged = match in_state[succ] {
                None => state,
                Some(existing) => existing.intersect(&state, reg_count),
            };
            if in_state[succ] != Some(merged) {
                in_state[succ] = Some(merged);
                if !in_queue[succ] {
                    in_queue[succ] = true;
                    queue.push_back(succ_u32);
                }
            }
        }
    }

    // Rewrite pass using converged `in_state`.
    let mut changed = false;
    let mut foreign_sites = ForeignSiteSet::default();
    for (block_idx, block) in fragment.blocks.iter_mut().enumerate() {
        foreign_sites.populate_from_rows(&block.instructions);
        let mut state = in_state[block_idx].unwrap_or(SlotState::EMPTY);
        for row in &mut block.instructions {
            changed |= step_row_rewrite(
                row,
                &mut state,
                architecture,
                reg_count,
                &escape,
                &foreign_sites,
            );
        }
    }

    changed
}

// Flat CSR adjacency list over block indices (`0..fragment.blocks.len()`).
pub(super) struct SuccessorGraph {
    offsets: Vec<u32>, // Length `block_count + 1`; block `b` owns `targets[offsets[b]..offsets[b + 1]]`.
    targets: Vec<u32>, // Deduplicated successor block indices per source block.
}

impl SuccessorGraph {
    #[inline]
    pub(super) fn of(&self, block: usize) -> &[u32] {
        let start = self.offsets[block] as usize;
        let end = self.offsets[block + 1] as usize;
        &self.targets[start..end]
    }

    #[cfg(test)]
    pub(super) fn from_edges(edges: &[&[usize]]) -> Self {
        let mut offsets = Vec::with_capacity(edges.len() + 1);
        let mut targets = Vec::new();
        offsets.push(0);
        for succs in edges {
            for &target in *succs {
                targets.push(target as u32);
            }
            offsets.push(targets.len() as u32);
        }
        Self { offsets, targets }
    }
}

pub(super) fn build_successors(fragment: &FunctionFragment) -> Option<SuccessorGraph> {
    let n = fragment.blocks.len();
    if n >= u32::MAX as usize {
        return None;
    }
    let blocks_sorted = fragment.blocks.is_sorted_by_key(|block| block.block);
    let id_to_idx: Vec<(SelectedBlockId, u32)> = if blocks_sorted {
        Vec::new()
    } else {
        let mut positions: Vec<(SelectedBlockId, u32)> = fragment
            .blocks
            .iter()
            .enumerate()
            .map(|(block_pos, block)| (block.block, block_pos as u32))
            .collect();
        positions.sort_unstable_by_key(|&(id, _)| id);
        positions
    };
    let index_of = |id: SelectedBlockId| -> Option<u32> {
        if blocks_sorted {
            let direct = id.0 as usize;
            if fragment
                .blocks
                .get(direct)
                .is_some_and(|block| block.block == id)
            {
                return Some(id.0);
            }
            fragment
                .blocks
                .binary_search_by_key(&id, |block| block.block)
                .ok()
                .map(|pos| pos as u32)
        } else {
            id_to_idx
                .binary_search_by_key(&id, |&(bid, _)| bid)
                .ok()
                .map(|pos| id_to_idx[pos].1)
        }
    };

    let mut offsets: Vec<u32> = Vec::with_capacity(n + 1);
    let mut targets: Vec<u32> = Vec::with_capacity(n.saturating_mul(2));
    offsets.push(0);
    for (src, block) in fragment.blocks.iter().enumerate() {
        let start = targets.len();
        let mut terminated = false;
        for row in &block.instructions {
            if let Some(branch) = row.branch.as_deref() {
                match branch {
                    FunctionFragmentBranchEvidence::Jump(jump) => {
                        if let Some(dst) = index_of(jump.target_block)
                            && !targets[start..].contains(&dst)
                        {
                            targets.push(dst);
                        }
                        terminated = true;
                    }
                    FunctionFragmentBranchEvidence::Conditional(cond) => {
                        if let Some(t) = index_of(cond.when_taken_block)
                            && !targets[start..].contains(&t)
                        {
                            targets.push(t);
                        }
                        if let Some(f) = index_of(cond.when_fallthrough_block)
                            && !targets[start..].contains(&f)
                        {
                            targets.push(f);
                        }
                        terminated = true;
                    }
                }
            }
            if matches!(
                row.control,
                FunctionFragmentControlProvenance::Return { .. }
                    | FunctionFragmentControlProvenance::TailCall { .. }
                    | FunctionFragmentControlProvenance::EliminateEmpty { .. }
                    | FunctionFragmentControlProvenance::OperationTrap { .. }
                    | FunctionFragmentControlProvenance::Crash { .. }
                    | FunctionFragmentControlProvenance::PrivilegeExit { .. }
                    | FunctionFragmentControlProvenance::HostedExitProcess { .. }
                    | FunctionFragmentControlProvenance::InternalCall {
                        owner: target_vocabulary::CallSiteOwner::InvokeNoNormal(_),
                        ..
                    }
            ) {
                terminated = true;
            }
        }
        if !terminated && src + 1 < n {
            let next_block = (src + 1) as u32;
            if !targets[start..].contains(&next_block) {
                targets.push(next_block);
            }
        }
        let edge_end = u32::try_from(targets.len()).ok()?;
        offsets.push(edge_end);
    }
    Some(SuccessorGraph { offsets, targets })
}

/// Per-function stack-escape classification distinguishing non-escaping compiler
/// spill/local slots from address-taken `stable_address_loans` slots.
struct StackEscapeInfo {
    /// True if any instruction in the function materializes a stack address.
    any_escape: bool,
    /// True if an untracked stack escape exists (no `FunctionTargetFrameLayout`
    /// or non-`FrameAddress` SP-reading instruction / hosted byte op).
    unknown_escape: bool,
    /// SP-relative `[start, end)` intervals of local/spill slots guaranteed not to
    /// be address-taken (not in `layout.stable_address_loans` and with fixed SP offset).
    non_escaping_ranges: Vec<(i64, i64)>,
}

impl StackEscapeInfo {
    fn build(
        fragment: &FunctionFragment,
        architecture: Architecture,
        frame_layout: Option<&FunctionTargetFrameLayout>,
    ) -> Self {
        let mut any_escape = false;
        let mut unknown_escape = false;
        let mut frame_address_offsets: Vec<i64> = Vec::new();
        for block in &fragment.blocks {
            for row in &block.instructions {
                if matches!(
                    row.alternative.family,
                    MachineAlternativeFamily::HostedWriteByteI32
                        | MachineAlternativeFamily::SaveFloatingControl
                        | MachineAlternativeFamily::RestoreFloatingControl
                ) {
                    any_escape = true;
                    unknown_escape = true;
                    break;
                }
                if row.alternative.family == MachineAlternativeFamily::FrameAddress {
                    if row.bytes.is_empty() {
                        continue;
                    }
                    any_escape = true;
                    if let Some(off) = match_frame_address_sp_offset(&row.bytes, architecture) {
                        frame_address_offsets.push(off);
                    } else {
                        unknown_escape = true;
                        break;
                    }
                    continue;
                }
                if row.bytes.is_empty()
                    || row.branch.is_some()
                    || !matches!(row.control, FunctionFragmentControlProvenance::None)
                {
                    continue;
                }
                match architecture {
                    Architecture::X86_64 => {
                        let d = decode_x86_64(&row.bytes);
                        let decoded_sp_escape = !d.is_barrier
                            && ((matches!(d.mem, MemAccess::None)
                                && (d.reads & (1u128 << X86_RSP)) != 0)
                                || (matches!(d.mem, MemAccess::Store(_))
                                    && x86_64_stores_rsp(&row.bytes)));
                        let barrier_sp_escape =
                            d.is_barrier && x86_64_barrier_escapes_rsp(&row.bytes);
                        if decoded_sp_escape || barrier_sp_escape {
                            any_escape = true;
                            unknown_escape = true;
                            break;
                        }
                    }
                    Architecture::Aarch64 => {
                        let (chunks, remainder) = row.bytes.as_chunks::<4>();
                        if !remainder.is_empty() {
                            any_escape = true;
                            unknown_escape = true;
                            break;
                        }
                        for &chunk in chunks {
                            let word = u32::from_le_bytes(chunk);
                            let d = decode_aarch64(word);
                            let decoded_sp_escape = !d.is_barrier
                                && matches!(d.mem, MemAccess::None)
                                && (d.reads & REG_SP) != 0;
                            // `add`/`adds`/`sub`/`subs` (extended register) with `Rn = SP (31)`
                            // and a GPR destination (`Rd != 31`) escapes an SP-derived address.
                            let extended_sp_escape = (word & 0x1fe0_0000) == 0x0b20_0000
                                && ((word >> 5) & 0x1f) == 31
                                && (word & 0x1f) != 31;
                            if decoded_sp_escape || extended_sp_escape {
                                any_escape = true;
                                unknown_escape = true;
                                break;
                            }
                        }
                        if unknown_escape {
                            break;
                        }
                    }
                    Architecture::Riscv64
                    | Architecture::Alpha
                    | Architecture::Wasm32
                    | Architecture::Wasm64 => {}
                }
            }
            if unknown_escape {
                break;
            }
        }

        let mut non_escaping_ranges = Vec::new();
        if any_escape && !unknown_escape {
            if let Some(layout) = frame_layout
                && let Ok(red_zone) = i64::try_from(layout.red_zone_resident_bytes)
            {
                let mut escaping_ranges = Vec::new();
                for slot in &layout.local_storage_slots {
                    if layout.stable_address_loans.binary_search(&slot.id).is_ok() {
                        if let Ok(off) = i64::try_from(slot.frame_offset_bytes)
                            && let Some(start) = off.checked_sub(red_zone)
                            && let Some(end) = start.checked_add(i64::from(slot.size_bytes))
                        {
                            escaping_ranges.push((start, end));
                        } else {
                            unknown_escape = true;
                            break;
                        }
                    }
                }
                if !unknown_escape {
                    for slot in &layout.local_storage_slots {
                        if layout.stable_address_loans.binary_search(&slot.id).is_ok()
                            || slot.alignment_bytes > layout.abi_stack_alignment_bytes
                        {
                            continue;
                        }
                        if let Ok(off) = i64::try_from(slot.frame_offset_bytes)
                            && let Some(start) = off.checked_sub(red_zone)
                            && let Some(end) = start.checked_add(i64::from(slot.size_bytes))
                            && !escaping_ranges
                                .iter()
                                .any(|&(esc_start, esc_end)| start < esc_end && esc_start < end)
                            && !frame_address_offsets
                                .iter()
                                .any(|&addr_off| start <= addr_off && addr_off < end)
                        {
                            non_escaping_ranges.push((start, end));
                        }
                    }
                }
            } else {
                unknown_escape = true;
            }
        }

        canonicalize_non_escaping_ranges(&mut non_escaping_ranges);

        Self {
            any_escape,
            unknown_escape,
            non_escaping_ranges,
        }
    }

    #[inline]
    fn is_slot_non_escaping(&self, slot: SlotKey) -> bool {
        if !self.any_escape {
            return true;
        }
        if self.unknown_escape {
            return false;
        }
        let start = i64::from(slot.offset);
        let end = start.saturating_add(i64::from(slot.size.get()));
        let position = self
            .non_escaping_ranges
            .partition_point(|&(lo, _)| lo <= start);
        position > 0 && end <= self.non_escaping_ranges[position - 1].1
    }
}

/// Sort `(lo, hi)` ranges by `(lo, Reverse(hi))` and drop any interval
/// dominated by an earlier one (`hi <= max_hi`), leaving both `lo` and `hi`
/// strictly increasing so exact containment reduces to one `partition_point`.
fn canonicalize_non_escaping_ranges(ranges: &mut Vec<(i64, i64)>) {
    if ranges.len() <= 1 {
        return;
    }
    ranges.sort_unstable_by_key(|&(lo, hi)| (lo, std::cmp::Reverse(hi)));
    let mut write_index = 0usize;
    let mut max_hi = i64::MIN;
    for read_index in 0..ranges.len() {
        let (lo, hi) = ranges[read_index];
        if write_index > 0 && hi <= max_hi {
            continue;
        }
        ranges[write_index] = (lo, hi);
        write_index += 1;
        max_hi = hi;
    }
    ranges.truncate(write_index);
}

fn is_rewritable_row(
    row: &FunctionFragmentInstructionSpan,
    foreign_sites: &ForeignSiteSet,
) -> bool {
    row.branch.is_none()
        && row.internal_machine_fixup.is_none()
        && row.normalized_foreign_call_fixup.is_none()
        && row.image_address_fixup.is_none()
        && matches!(row.control, FunctionFragmentControlProvenance::None)
        && !row.alternative.family.is_external_effect_barrier()
        && (foreign_sites.is_empty() || !foreign_sites.matches_row(row))
}

fn step_row_analyze(
    row: &FunctionFragmentInstructionSpan,
    state: &mut SlotState,
    architecture: Architecture,
    escape: &StackEscapeInfo,
) {
    if row.branch.is_some() {
        return;
    }
    match row.control {
        FunctionFragmentControlProvenance::None => {}
        FunctionFragmentControlProvenance::InternalCall { .. }
        | FunctionFragmentControlProvenance::NormalizedForeignCall { .. } => {
            apply_call_effect(state, architecture, escape);
            return;
        }
        FunctionFragmentControlProvenance::EliminateEmpty { .. }
        | FunctionFragmentControlProvenance::OperationTrap { .. }
        | FunctionFragmentControlProvenance::Crash { .. }
        | FunctionFragmentControlProvenance::PrivilegeExit { .. }
        | FunctionFragmentControlProvenance::HostedExitProcess { .. }
        | FunctionFragmentControlProvenance::Jump { .. }
        | FunctionFragmentControlProvenance::TailCall { .. }
        | FunctionFragmentControlProvenance::ConditionalBranch { .. }
        | FunctionFragmentControlProvenance::Return { .. } => {
            state.clear();
            return;
        }
    }
    if row.alternative.family.is_external_effect_barrier() {
        state.clear();
        return;
    }
    if row.bytes.is_empty() {
        return;
    }
    match architecture {
        Architecture::X86_64 => step_x86_64_bytes(&row.bytes, state, escape),
        Architecture::Aarch64 => step_aarch64_bytes(&row.bytes, state, escape),
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => state.clear(),
    }
}

fn step_row_rewrite(
    row: &mut FunctionFragmentInstructionSpan,
    state: &mut SlotState,
    architecture: Architecture,
    reg_count: usize,
    escape: &StackEscapeInfo,
    foreign_sites: &ForeignSiteSet,
) -> bool {
    if row.branch.is_some() {
        return false;
    }
    match row.control {
        FunctionFragmentControlProvenance::None => {}
        FunctionFragmentControlProvenance::InternalCall { .. }
        | FunctionFragmentControlProvenance::NormalizedForeignCall { .. } => {
            apply_call_effect(state, architecture, escape);
            return false;
        }
        FunctionFragmentControlProvenance::EliminateEmpty { .. }
        | FunctionFragmentControlProvenance::OperationTrap { .. }
        | FunctionFragmentControlProvenance::Crash { .. }
        | FunctionFragmentControlProvenance::PrivilegeExit { .. }
        | FunctionFragmentControlProvenance::HostedExitProcess { .. }
        | FunctionFragmentControlProvenance::Jump { .. }
        | FunctionFragmentControlProvenance::TailCall { .. }
        | FunctionFragmentControlProvenance::ConditionalBranch { .. }
        | FunctionFragmentControlProvenance::Return { .. } => {
            state.clear();
            return false;
        }
    }
    if row.alternative.family.is_external_effect_barrier() {
        state.clear();
        return false;
    }
    if row.bytes.is_empty() {
        return false;
    }

    if is_rewritable_row(row, foreign_sites) {
        match architecture {
            Architecture::X86_64 => {
                if let Some((dst, key)) = match_x86_64_stack_operand(&row.bytes, 0x8b) {
                    // A dword store establishes only the low bits. Even a
                    // same-register reload must zero the high half.
                    if key.size.get() == 8 && state.get(usize::from(dst)) == Some(key) {
                        row.bytes.clear();
                        return true;
                    }
                    if let Some(src) = state.find_reg_holding(key, reg_count) {
                        encode_x86_64_copy(src, dst, key.size.get(), &mut row.bytes);
                        state.set(usize::from(dst), Some(key));
                        return true;
                    }
                    state.set(usize::from(dst), Some(key));
                    return false;
                }
            }
            Architecture::Aarch64 => {
                if let Some(word) = read_u32_le(&row.bytes)
                    && let Some(op) = match_single_mem_op(word)
                    && op.is_load
                    && op.class == SingleRegClass::X
                    && op.rn == u32::from(AARCH64_SP)
                    && op.rt < 31
                    && let Some(key) = SlotKey::new(op.offset, 8)
                {
                    let dst = op.rt as u8;
                    if state.get(usize::from(dst)) == Some(key) {
                        row.bytes.clear();
                        return true;
                    }
                    if let Some(src) = state.find_reg_holding(key, reg_count) {
                        let mov = encode_aarch64_mov_x(dst, src);
                        row.bytes.clear();
                        row.bytes.extend_from_slice(&mov.to_le_bytes());
                        state.set(usize::from(dst), Some(key));
                        return true;
                    }
                    state.set(usize::from(dst), Some(key));
                    return false;
                }
            }
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => {}
        }
    }

    match architecture {
        Architecture::X86_64 => step_x86_64_bytes(&row.bytes, state, escape),
        Architecture::Aarch64 => step_aarch64_bytes(&row.bytes, state, escape),
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => state.clear(),
    }
    false
}

#[inline]
fn apply_call_effect(state: &mut SlotState, architecture: Architecture, escape: &StackEscapeInfo) {
    match architecture {
        Architecture::X86_64 => {
            state.keep_only_mask_and_non_escaping(X86_CALLEE_SAVED_MASK, escape);
        }
        Architecture::Aarch64 => {
            state.keep_only_mask_and_non_escaping(AARCH64_CALLEE_SAVED_MASK, escape);
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => state.clear(),
    }
}

// Decode the canonical packed instruction so EVEX disp8 is scaled exactly once.
fn classify_wide_frame_move(bytes: &[u8]) -> Option<VexMemEffect> {
    use isa_x86_64::x86_64_encoding::packed_integer::Instruction;
    if bytes.first() != Some(&0x62) {
        return None;
    }
    let (instruction, []) = Instruction::decode(bytes)? else {
        return None;
    };
    if let Instruction::LoadIntegerZmm { base: X86_RSP, .. }
    | Instruction::VmovupsYmmLoad { base: X86_RSP, .. } = instruction
    {
        return Some(VexMemEffect::NoneOrLoad);
    }
    let (displacement, size) = if let Instruction::StoreIntegerZmm {
        base: X86_RSP,
        displacement,
        ..
    } = instruction
    {
        (displacement, 64)
    } else if let Instruction::VmovupsYmmStore {
        base: X86_RSP,
        disp,
        ..
    } = instruction
    {
        (disp, 32)
    } else {
        return None;
    };
    Some(VexMemEffect::StoreSp {
        offset: i64::from(displacement),
        size,
    })
}

fn step_x86_64_bytes(bytes: &[u8], state: &mut SlotState, escape: &StackEscapeInfo) {
    if let Some((dst, key)) = match_x86_64_stack_operand(bytes, 0x8b) {
        state.set(usize::from(dst), Some(key));
        return;
    }
    if let Some((src, key)) = match_x86_64_stack_operand(bytes, 0x89) {
        state.invalidate_overlapping_slot(i64::from(key.offset), key.size.get());
        state.set(usize::from(src), Some(key));
        return;
    }
    if let Some((src, dst)) = match_x86_64_mov_r64_r64(bytes) {
        if dst == X86_RSP {
            state.clear();
        } else if src == X86_RSP {
            state.set(usize::from(dst), None);
        } else {
            let copied = state.get(usize::from(src));
            state.set(usize::from(dst), copied);
        }
        return;
    }
    // Lightweight reg-only non-memory instructions not decoded by `decode_x86_64`
    // (`cmovcc`, `setcc`, `movsxd` reg-reg) so we don't flush the cache unnecessarily.
    if let Some(dst) = match_x86_64_reg_only_write(bytes) {
        if dst == X86_RSP {
            state.clear();
        } else {
            state.set(usize::from(dst), None);
        }
        return;
    }

    // Register-only BMI2 shifts and copy/ALU spans have known clobbers
    // even when the scheduler keeps their instruction boundaries fixed.
    let d = super::x86_decode::decode_liveness(bytes);
    if d.is_barrier {
        match classify_wide_frame_move(bytes).or_else(|| classify_vex_simd_mem(bytes)) {
            Some(VexMemEffect::NoneOrLoad) => return,
            Some(VexMemEffect::StoreSp { offset, size }) => {
                state.invalidate_overlapping_slot(offset, size);
                return;
            }
            Some(VexMemEffect::StoreOther) => {
                state.keep_only_non_escaping(escape);
                return;
            }
            None => {
                state.clear();
                return;
            }
        }
    }
    if (d.writes & (1u128 << X86_RSP)) != 0 {
        state.clear();
        return;
    }
    match d.mem {
        MemAccess::Store(MemLoc::BaseOffset {
            base: X86_RSP,
            offset,
            size,
        }) => {
            state.invalidate_overlapping_slot(offset, size);
        }
        MemAccess::Store(_) => {
            state.keep_only_non_escaping(escape);
        }
        MemAccess::None | MemAccess::Load(_) => {}
    }
    let written_gprs = (d.writes as u32) & 0xffff;
    state.clear_mask(written_gprs);
}

fn step_aarch64_bytes(bytes: &[u8], state: &mut SlotState, escape: &StackEscapeInfo) {
    let Some(word) = read_u32_le(bytes) else {
        state.clear();
        return;
    };
    if let Some(op) = match_single_mem_op(word)
        && op.class == SingleRegClass::X
        && op.rn == u32::from(AARCH64_SP)
        && op.rt < 31
    {
        if op.is_load {
            state.set(op.rt as usize, SlotKey::new(op.offset, 8));
            return;
        }
        state.invalidate_overlapping_slot(op.offset, 8);
        state.set(op.rt as usize, SlotKey::new(op.offset, 8));
        return;
    }
    if let Some((src, dst)) = match_aarch64_mov_x(word) {
        let copied = state.get(usize::from(src));
        state.set(usize::from(dst), copied);
        return;
    }

    let d = decode_aarch64(word);
    if d.is_barrier || (d.writes & REG_SP) != 0 {
        state.clear();
        return;
    }
    match d.mem {
        MemAccess::Store(MemLoc::BaseOffset {
            base: AARCH64_SP,
            offset,
            size,
        }) => {
            state.invalidate_overlapping_slot(offset, size);
        }
        MemAccess::Store(_) => {
            state.keep_only_non_escaping(escape);
        }
        MemAccess::None | MemAccess::Load(_) => {}
    }
    let written_gprs = (d.writes as u32) & 0x7fff_ffff;
    state.clear_mask(written_gprs);
}

/// Exact dword/qword MOV or LEA with no index and an unextended RSP base.
fn match_x86_64_stack_operand(bytes: &[u8], opcode: u8) -> Option<(u8, SlotKey)> {
    let (rex, body) = match bytes {
        [prefix @ (0x40 | 0x44 | 0x48 | 0x4c), rest @ ..] => (*prefix, rest),
        _ => (0, bytes),
    };
    let &[operation, modrm, 0x24, ref displacement @ ..] = body else {
        return None;
    };
    if operation != opcode || modrm & 7 != 4 {
        return None;
    }
    let reg = ((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3);
    if reg == X86_RSP {
        return None;
    }
    let offset = match (modrm >> 6, displacement) {
        (0, []) => 0,
        (1, [byte]) => i64::from(*byte as i8),
        (2, bytes) => i64::from(i32::from_le_bytes(bytes.try_into().ok()?)),
        _ => return None,
    };
    let size = if rex & 8 == 0 { 4 } else { 8 };
    Some((reg, SlotKey::new(offset, size)?))
}

/// Match 64-bit `mov dst, src` (`REX.W 0x89 /r` or `REX.W 0x8b /r` with `mod == 3`).
/// Returns `Some((src, dst))`.
fn match_x86_64_mov_r64_r64(bytes: &[u8]) -> Option<(u8, u8)> {
    let [rex, op, modrm] = *bytes else {
        return None;
    };
    if (rex & 0xfa) != 0x48 || (modrm >> 6) != 3 {
        return None;
    }
    let reg = ((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3);
    let rm = (modrm & 7) | ((rex & 1) << 3);
    match op {
        0x89 => Some((reg, rm)),
        0x8b => Some((rm, reg)),
        _ => None,
    }
}

fn encode_x86_64_copy(src: u8, dst: u8, size: u8, out: &mut machine_code::InstructionBytes) {
    let rex = 0x40 | (size & 8) | ((src >> 3) << 2) | (dst >> 3);
    let modrm = 0xc0 | ((src & 7) << 3) | (dst & 7);
    out.clear();
    if rex != 0x40 {
        out.push(rex);
    }
    out.extend_from_slice(&[0x89, modrm]);
}

/// Recognize register-only x86-64 instructions not covered by `decode_x86_64`
/// (`cmovcc r, r`, `setcc r8`, `movsxd r64, r32`) and return the single written GPR.
fn match_x86_64_reg_only_write(bytes: &[u8]) -> Option<u8> {
    match bytes {
        // `movsxd r64, r32` (`REX.W 0x63 /r` with `mod == 3`)
        [rex, 0x63, modrm] if (*rex & 0xfa) == 0x48 && (*modrm >> 6) == 3 => {
            Some(((*modrm >> 3) & 7) | (((*rex >> 2) & 1) << 3))
        }
        // `cmovcc r, r` (`[REX]? 0x0f 0x40..=0x4f /r` with `mod == 3`)
        [0x0f, 0x40..=0x4f, modrm] if (*modrm >> 6) == 3 => Some((*modrm >> 3) & 7),
        [rex, 0x0f, 0x40..=0x4f, modrm] if (*rex & 0xf2) == 0x40 && (*modrm >> 6) == 3 => {
            Some(((*modrm >> 3) & 7) | (((*rex >> 2) & 1) << 3))
        }
        // `setcc r8` (`[REX]? 0x0f 0x90..=0x9f /0` with `mod == 3`)
        [0x0f, 0x90..=0x9f, modrm] if (*modrm >> 6) == 3 && ((*modrm >> 3) & 7) == 0 => {
            let rm = *modrm & 7;
            // Without REX, rm 4..7 are ah/ch/dh/bh (bits of rax/rcx/rdx/rbx).
            Some(if rm < 4 { rm } else { rm - 4 })
        }
        [rex, 0x0f, 0x90..=0x9f, modrm]
            if (*rex & 0xf2) == 0x40 && (*modrm >> 6) == 3 && ((*modrm >> 3) & 7) == 0 =>
        {
            Some((*modrm & 7) | ((*rex & 1) << 3))
        }
        _ => None,
    }
}

/// Decode the exact SP-relative displacement materialized by a `FrameAddress`
/// instruction row. Returns `None` for multi-instruction large-offset forms or
/// unrecognized encodings so `StackEscapeInfo` fails closed to `unknown_escape`.
fn match_frame_address_sp_offset(bytes: &[u8], architecture: Architecture) -> Option<i64> {
    match architecture {
        Architecture::X86_64 => {
            if let Some((_, address)) = match_x86_64_stack_operand(bytes, 0x8d)
                && address.size.get() == 8
            {
                return Some(i64::from(address.offset));
            }
            if let Some((src, _)) = match_x86_64_mov_r64_r64(bytes)
                && src == X86_RSP
            {
                return Some(0);
            }
            None
        }
        Architecture::Aarch64 => {
            if let Some(word) = read_u32_le(bytes) {
                return decode_aarch64_sp_add_sub_imm(word).map(|(_, off)| off);
            }
            if bytes.len() == 8 {
                let w0 = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
                let w1 = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
                let (rd, off0) = decode_aarch64_sp_add_sub_imm(w0)?;
                // Second instruction: `add xd, xd, #imm12[, lsl #12]` (same Rd and Rn).
                if (w1 & 0xff80_0000) == 0x9100_0000
                    && ((w1 >> 5) & 0x1f) == rd
                    && (w1 & 0x1f) == rd
                {
                    let imm12 = i64::from((w1 >> 10) & 0xfff);
                    let shift = ((w1 >> 22) & 1) * 12;
                    return off0.checked_add(imm12 << shift);
                }
            }
            None
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    }
}

/// Decode AArch64 `add`/`sub xd, sp, #imm12[, lsl #12]` (`rd != 31`), returning `(rd, signed_offset)`.
fn decode_aarch64_sp_add_sub_imm(word: u32) -> Option<(u32, i64)> {
    let rd = word & 0x1f;
    if rd == 31 {
        return None;
    }
    let imm12 = i64::from((word >> 10) & 0xfff);
    let shift = ((word >> 22) & 1) * 12;
    let delta = imm12 << shift;
    match word & 0xff80_03e0 {
        0x9100_03e0 => Some((rd, delta)),
        0xd100_03e0 => Some((rd, -delta)),
        _ => None,
    }
}

/// Returns `true` if a decoded x86-64 `mov [mem], r` (`0x89`/`0x88`) stores `%rsp`
/// (or `%esp`/`%spl`) into memory.
fn x86_64_stores_rsp(bytes: &[u8]) -> bool {
    let mut idx = usize::from(bytes.first() == Some(&0x66));
    let rex = if let Some(&b) = bytes.get(idx)
        && (b & 0xf0) == 0x40
    {
        idx += 1;
        b
    } else {
        0
    };
    let Some(&op) = bytes.get(idx) else {
        return false;
    };
    if !matches!(op, 0x88 | 0x89) {
        return false;
    }
    if op == 0x88 && rex == 0 {
        return false;
    }
    let Some(&modrm) = bytes.get(idx + 1) else {
        return false;
    };
    let reg = ((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3);
    reg == X86_RSP
}

/// Detect x86-64 forms that `decode_x86_64` treats as barriers yet copy or move
/// `%rsp` into another register or memory (`push rsp`, `xchg` with `rsp`,
/// `cmovcc` reading `rsp`, `vmovd`/`vmovq xmm, rsp`, BMI2 shifts reading `rsp`).
fn x86_64_barrier_escapes_rsp(bytes: &[u8]) -> bool {
    let dl = super::x86_decode::decode_liveness(bytes);
    if !dl.is_barrier && (dl.reads & (1u128 << X86_RSP)) != 0 {
        return true;
    }
    // Strip optional 0x66 operand-size prefix for legacy forms.
    let has_66 = bytes.first() == Some(&0x66);
    let body = bytes.strip_prefix(&[0x66]).unwrap_or(bytes);
    if has_66 {
        // 16-bit `mov`/`lea` (`0x66 [REX]? 0x89/0x8b/0x8d`) reading or storing `%sp`
        // and legacy SSE `movd`/`movq xmm, rsp` (`0x66 [REX]? 0x0f 0x6e`, mod 3, rm 4).
        let (rex, rest) = match body {
            [rex, rest @ ..] if (*rex & 0xf0) == 0x40 => (*rex, rest),
            _ => (0u8, body),
        };
        let rex_r = ((rex >> 2) & 1) << 3;
        let rex_b = (rex & 1) << 3;
        match rest {
            [0x89, modrm, ..] => {
                let reg = ((*modrm >> 3) & 7) | rex_r;
                if reg == X86_RSP {
                    return true;
                }
            }
            [0x8b, modrm] if (*modrm >> 6) == 3 => {
                let rm = (*modrm & 7) | rex_b;
                if rm == X86_RSP {
                    return true;
                }
            }
            [0x8d, modrm, tail @ ..] if (*modrm >> 6) != 3 => {
                let rm_low = *modrm & 7;
                if rm_low == 4
                    && let Some(&sib) = tail.first()
                    && ((sib & 7) | rex_b) == X86_RSP
                {
                    return true;
                }
            }
            [0x0f, 0x6e, modrm] if (*modrm >> 6) == 3 && ((*modrm & 7) | rex_b) == X86_RSP => {
                return true;
            }
            _ => {}
        }
    }
    match body {
        // `push %rsp` (with or without REX)
        [0x54] => return true,
        [rex, 0x54] if (*rex & 0xf0) == 0x40 => return true,
        // `xchg %rax, %rsp` (`0x94`, REX.B=0)
        [0x94] => return true,
        [rex, 0x94] if (*rex & 0xf0) == 0x40 && (*rex & 1) == 0 => return true,
        // `xchg r, r/m` (`0x87 /r`) touching `rsp` in reg or rm
        [0x87, modrm, ..] => {
            if ((*modrm >> 3) & 7) == X86_RSP || ((*modrm >> 6) == 3 && (*modrm & 7) == X86_RSP) {
                return true;
            }
        }
        [rex, 0x87, modrm, ..] if (*rex & 0xf0) == 0x40 => {
            let reg = ((*modrm >> 3) & 7) | (((*rex >> 2) & 1) << 3);
            let rm = (*modrm & 7) | ((*rex & 1) << 3);
            if reg == X86_RSP || ((*modrm >> 6) == 3 && rm == X86_RSP) {
                return true;
            }
        }
        // `cmovcc r, rsp` (`0x0f 0x40..=0x4f`, mod == 3)
        [0x0f, 0x40..=0x4f, modrm] if (*modrm >> 6) == 3 => {
            if (*modrm & 7) == X86_RSP {
                return true;
            }
        }
        [rex, 0x0f, 0x40..=0x4f, modrm] if (*rex & 0xf2) == 0x40 && (*modrm >> 6) == 3 => {
            if ((*modrm & 7) | ((*rex & 1) << 3)) == X86_RSP {
                return true;
            }
        }
        // VEX `vmovd`/`vmovq xmm, rsp` (`map 1, pp 1, op 0x6e`) or `vpinsrw xmm, xmm, rsp, imm8` (`map 1, pp 1, op 0xc4`)
        [0xc5, b1, 0x6e, modrm] | [0xc5, b1, 0xc4, modrm, _]
            if (*b1 & 3) == 1 && (*modrm >> 6) == 3 && (*modrm & 7) == 4 =>
        {
            return true;
        }
        [0xc4, b1, b2, 0x6e, modrm] | [0xc4, b1, b2, 0xc4, modrm, _]
            if (*b1 & 0x1f) == 1
                && (*b2 & 3) == 1
                && (*modrm >> 6) == 3
                && (((*modrm & 7) | ((((*b1 >> 5) & 1) ^ 1) << 3)) == 4) =>
        {
            return true;
        }
        // VEX `vpinsrb`/`vpinsrd`/`vpinsrq xmm, xmm, rsp, imm8` (`map 3, pp 1, op 0x20|0x22, mod 3, rm 4`)
        [0xc4, b1, b2, 0x20 | 0x22, modrm, _]
            if (*b1 & 0x1f) == 3
                && (*b2 & 3) == 1
                && (*modrm >> 6) == 3
                && (((*modrm & 7) | ((((*b1 >> 5) & 1) ^ 1) << 3)) == 4) =>
        {
            return true;
        }
        _ => {}
    }
    false
}

/// Match AArch64 `mov xDst, xSrc` (`orr xDst, xzr, xSrc`, both `< 31`).
/// Returns `Some((src, dst))`.
fn match_aarch64_mov_x(word: u32) -> Option<(u8, u8)> {
    if (word & 0xffe0_ffe0) != 0xaa00_03e0 {
        return None;
    }
    let dst = (word & 0x1f) as u8;
    let src = ((word >> 16) & 0x1f) as u8;
    if dst < 31 && src < 31 {
        Some((src, dst))
    } else {
        None
    }
}

/// Encode AArch64 `mov xDst, xSrc` (`orr xDst, xzr, xSrc`).
#[inline]
const fn encode_aarch64_mov_x(dst: u8, src: u8) -> u32 {
    0xaa00_03e0 | ((src as u32 & 0x1f) << 16) | (dst as u32 & 0x1f)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wide_frame_stores_invalidate_only_overlapping_words() {
        let escape = StackEscapeInfo {
            any_escape: false,
            unknown_escape: false,
            non_escaping_ranges: Vec::new(),
        };
        for (bytes, start, width) in [
            (&[0xc5, 0xfe, 0x7f, 0x44, 0x24, 0x40][..], 64, 32),
            (&[0x62, 0xe1, 0x7e, 0x28, 0x7f, 0x44, 0x24, 0xfe], -64, 32),
            (&[0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x44, 0x24, 0x02], 128, 64),
            (
                &[0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x84, 0x24, 0x30, 0, 0, 0],
                48,
                64,
            ),
        ] {
            let mut state = SlotState::EMPTY;
            for (register, offset) in [start - 8, start, start + width - 8, start + width]
                .into_iter()
                .enumerate()
            {
                state.set(register, SlotKey::new(offset, 8));
            }
            let mut load = bytes.to_vec();
            load[if bytes[0] == 0xc5 { 2 } else { 4 }] = 0x6f;
            step_x86_64_bytes(&load, &mut state, &escape);
            assert_eq!(state.occupied, 0b1111);
            step_x86_64_bytes(bytes, &mut state, &escape);
            assert_eq!(state.occupied, 0b1001, "{bytes:x?}");
        }
    }

    #[test]
    fn canonicalized_non_escaping_ranges_match_linear_scan() {
        let raw = vec![
            (16i64, 24i64),
            (-16i64, -8i64),
            (0i64, 8i64),
            (2i64, 6i64),
            (0i64, 4i64),
            (4i64, 12i64),
            (24i64, 32i64),
        ];
        let mut canonical = raw.clone();
        canonicalize_non_escaping_ranges(&mut canonical);
        let escape = StackEscapeInfo {
            any_escape: true,
            unknown_escape: false,
            non_escaping_ranges: canonical,
        };
        for offset in -20i64..=36i64 {
            for size in [1u8, 2, 4, 8, 12] {
                let slot = SlotKey::new(offset, size).expect("in-range test slot");
                let end = offset + i64::from(size);
                let expected = raw.iter().any(|&(lo, hi)| offset >= lo && end <= hi);
                assert_eq!(
                    escape.is_slot_non_escaping(slot),
                    expected,
                    "mismatch for slot [{offset}, {end})"
                );
            }
        }
    }
}
