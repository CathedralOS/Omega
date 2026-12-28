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
use super::aarch64::decode::{
    MemAccess, MemLoc, REG_SP, SingleRegClass, decode_aarch64, match_single_mem_op, read_u32_le,
};
use super::x86::decode::decode_x86_64;
use super::x86::peephole::{VexMemEffect, classify_vex_simd_mem};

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
            let register = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if self.regs[register] != other.regs[register] {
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
    fn get(&self, register: usize) -> Option<SlotKey> {
        ((self.occupied & (1u32 << register)) != 0).then(|| self.regs[register])
    }

    #[inline]
    fn set(&mut self, register: usize, slot: Option<SlotKey>) {
        let bit = 1u32 << register;
        match slot {
            Some(key) => {
                self.regs[register] = key;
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
            let register = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if !escape.is_slot_non_escaping(self.regs[register]) {
                self.occupied &= !(1u32 << register);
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
            let register = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if self.regs[register].overlaps(offset, size) {
                self.occupied &= !(1u32 << register);
            }
        }
    }

    #[inline]
    fn find_reg_holding(&self, key: SlotKey, register_count: usize) -> Option<u8> {
        let register_limit_mask = if register_count >= 32 {
            u32::MAX
        } else {
            (1u32 << register_count) - 1
        };
        let mut mask = self.occupied & register_limit_mask;
        while mask != 0 {
            let register = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if self.regs[register] == key {
                return Some(register as u8);
            }
        }
        None
    }

    #[inline]
    fn intersect(&self, other: &Self, register_count: usize) -> Self {
        let register_limit_mask = if register_count >= 32 {
            u32::MAX
        } else {
            (1u32 << register_count) - 1
        };
        let mut out = Self::EMPTY;
        let mut mask = self.occupied & other.occupied & register_limit_mask;
        while mask != 0 {
            let register = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if self.regs[register] == other.regs[register] {
                out.regs[register] = self.regs[register];
                out.occupied |= 1u32 << register;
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

/// Fast O(V + E) DFS back-edge check across all blocks. Also returns `true`
/// when an unreachable non-entry block has an outgoing edge, preserving exact
/// parity with `promote_loop_invariant_reloads` (whose dominator table leaves
/// `preds_of(block).is_empty()` blocks initialized to all-ones, so such edges
/// satisfy `dominates(header, pred)`). Acyclic DAGs without orphan edges skip
/// CSR predecessor and dominator allocation.
pub(super) fn has_any_cycle(
    block_count: usize,
    successors: &SuccessorGraph,
    scratch: &mut ForwardReloadScratch,
) -> bool {
    if block_count == 0 {
        return false;
    }
    if scratch.blocks.len() < block_count {
        scratch
            .blocks
            .resize(block_count, ForwardReloadBlock::EMPTY);
    }
    let blocks = &mut scratch.blocks[..block_count];
    for block in blocks.iter_mut() {
        block.flags = 0;
    }
    // Bit `0x80` marks blocks that have at least one incoming edge.
    for source in 0..block_count {
        for &destination in successors.of(source) {
            let destination_index = destination as usize;
            if destination_index < block_count {
                blocks[destination_index].flags |= 0x80;
            }
        }
    }
    for (block, entry) in blocks.iter().enumerate().skip(1) {
        if (entry.flags & 0x80) == 0 && !successors.of(block).is_empty() {
            return true;
        }
    }
    for block in blocks.iter_mut() {
        block.flags = 0;
    }
    // Iterative DFS stack of `(block, next_edge_index)`.
    let mut stack: Vec<(usize, usize)> = Vec::with_capacity(block_count.min(64));
    for start in 0..block_count {
        if blocks[start].flags != 0 {
            continue;
        }
        blocks[start].flags = 1;
        stack.push((start, 0));
        while let Some((node, edge_index)) = stack.last_mut() {
            let edges = successors.of(*node);
            if *edge_index < edges.len() {
                let next = edges[*edge_index] as usize;
                *edge_index += 1;
                if next >= block_count {
                    continue;
                }
                match blocks[next].flags {
                    1 => return true,
                    0 => {
                        blocks[next].flags = 1;
                        stack.push((next, 0));
                    }
                    2 => {}
                    _ => unreachable!("invalid cycle traversal state"),
                }
            } else {
                blocks[*node].flags = 2;
                stack.pop();
            }
        }
    }
    false
}

#[derive(Clone, Copy)]
struct ForwardReloadBlock {
    in_state: Option<SlotState>,
    // Stores `in_queue` (0/1) during `forward_reloads_with_escape` and DFS
    // traversal flags (`0x80` incoming-edge mark, then 0/1/2 color) during
    // `has_any_cycle`; the two phases never overlap.
    flags: u8,
}

impl ForwardReloadBlock {
    const EMPTY: Self = Self {
        in_state: None,
        flags: 0,
    };
}

/// Reusable scratch buffers for [`ForwardReloadScratch::forward_reloads`] and `has_any_cycle`.
#[derive(Default)]
pub(super) struct ForwardReloadScratch {
    blocks: Vec<ForwardReloadBlock>,
    queue: VecDeque<u32>,
}

impl ForwardReloadScratch {
    pub(super) fn buffer_bytes(&self) -> usize {
        self.blocks.capacity() * size_of::<ForwardReloadBlock>()
            + self.queue.capacity() * size_of::<u32>()
    }

    pub(super) fn forward_reloads(
        &mut self,
        fragment: &mut FunctionFragment,
        architecture: Architecture,
        successors: &SuccessorGraph,
        escape: &StackEscapeInfo,
        foreign_sites: &mut ForeignSiteSet,
    ) -> bool {
        forward_reloads_into(
            fragment,
            architecture,
            successors,
            escape,
            foreign_sites,
            self,
        )
    }
}

/// Eliminate redundant stack-slot reloads and forward stack-slot stores to
/// subsequent loads across the fragment CFG. Returns `true` if any instruction
/// bytes were modified or cleared.
#[cfg(test)]
pub(super) fn forward_reloads(
    fragment: &mut FunctionFragment,
    architecture: Architecture,
    frame_layout: Option<&FunctionTargetFrameLayout>,
    successors: &SuccessorGraph,
) -> bool {
    let mut scratch = ForwardReloadScratch::default();
    let mut foreign_sites = ForeignSiteSet::default();
    let escape = StackEscapeInfo::build(fragment, architecture, frame_layout);
    scratch.forward_reloads(
        fragment,
        architecture,
        successors,
        &escape,
        &mut foreign_sites,
    )
}

fn forward_reloads_into(
    fragment: &mut FunctionFragment,
    architecture: Architecture,
    successors: &SuccessorGraph,
    escape: &StackEscapeInfo,
    foreign_sites: &mut ForeignSiteSet,
    scratch: &mut ForwardReloadScratch,
) -> bool {
    if !matches!(architecture, Architecture::X86_64 | Architecture::Aarch64)
        || fragment.blocks.is_empty()
    {
        return false;
    }

    let register_count = match architecture {
        Architecture::X86_64 => 16,
        Architecture::Aarch64 => 31,
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => return false,
    };

    let block_count = fragment.blocks.len();
    if block_count == 1 {
        foreign_sites.populate_from_rows(&fragment.blocks[0].instructions);
        let mut state = SlotState::EMPTY;
        let mut changed = false;
        for row in &mut fragment.blocks[0].instructions {
            changed |= step_row_rewrite(
                row,
                &mut state,
                architecture,
                register_count,
                escape,
                foreign_sites,
            );
        }
        return changed;
    }

    // Forward dataflow fixed point over `SlotState`.
    scratch.blocks.clear();
    scratch
        .blocks
        .resize(block_count, ForwardReloadBlock::EMPTY);
    scratch.blocks[0].in_state = Some(SlotState::EMPTY);
    scratch.blocks[0].flags = 1;
    scratch.queue.clear();
    scratch.queue.push_back(0);

    while let Some(block_u32) = scratch.queue.pop_front() {
        let block_index = block_u32 as usize;
        scratch.blocks[block_index].flags = 0;
        let mut state = scratch.blocks[block_index]
            .in_state
            .unwrap_or(SlotState::EMPTY);
        for row in &fragment.blocks[block_index].instructions {
            step_row_analyze(row, &mut state, architecture, escape);
        }
        for &succ_u32 in successors.of(block_index) {
            let succ = succ_u32 as usize;
            let entry = &mut scratch.blocks[succ];
            let merged = match entry.in_state {
                None => state,
                Some(existing) => existing.intersect(&state, register_count),
            };
            if entry.in_state != Some(merged) {
                entry.in_state = Some(merged);
                if entry.flags == 0 {
                    entry.flags = 1;
                    scratch.queue.push_back(succ_u32);
                }
            }
        }
    }

    // Rewrite pass using converged `in_state`.
    let mut changed = false;
    for (block_index, block) in fragment.blocks.iter_mut().enumerate() {
        foreign_sites.populate_from_rows(&block.instructions);
        let mut state = scratch.blocks[block_index]
            .in_state
            .unwrap_or(SlotState::EMPTY);
        for row in &mut block.instructions {
            changed |= step_row_rewrite(
                row,
                &mut state,
                architecture,
                register_count,
                escape,
                foreign_sites,
            );
        }
    }

    changed
}

/// Promote loop-invariant 8-byte x86-64 stack-slot reloads inside natural loops
/// into caller-saved GPRs that are unused in the loop and dead on every loop exit.
/// Hoists each slot load once into every non-loop predecessor of the loop header
/// (and immediately after any rare internal/foreign call inside the loop when
/// the slot is provably non-escaping).
pub(super) fn promote_loop_invariant_reloads(
    fragment: &mut FunctionFragment,
    successors: &SuccessorGraph,
    live_in: &[u32],
    escape: &StackEscapeInfo,
) -> bool {
    let block_count = fragment.blocks.len();
    if !(2..=512).contains(&block_count) || live_in.len() != block_count {
        return false;
    }
    if escape.unknown_escape {
        return false;
    }

    // Build flat predecessor CSR lists from `succs`.
    let mut pred_builder = arena::CsrBuilder::new(block_count as u32);
    for source in 0..block_count {
        for &destination in successors.of(source) {
            pred_builder
                .count(destination)
                .expect("predecessor CSR count fits in u32");
        }
    }
    let mut pred_fill = pred_builder
        .start_fill::<u32>()
        .expect("predecessor CSR offsets fit in u32");
    for source in 0..block_count {
        for &destination in successors.of(source) {
            pred_fill
                .push(destination, source as u32)
                .expect("predecessor CSR scatter matches count pass");
        }
    }
    let preds = pred_fill
        .finish()
        .expect("predecessor CSR fill matches count pass");
    let preds_of = |block: usize| -> &[u32] { preds.row(block as u32) };

    // Bitset dominators (`words` * 64 >= block_count, at most 8 words for <= 512 blocks).
    let words = block_count.div_ceil(64);
    let mut dom = vec![u64::MAX; block_count * words];
    let last_bits = block_count % 64;
    let tail_mask = if last_bits == 0 {
        u64::MAX
    } else {
        (1u64 << last_bits) - 1
    };
    for block in 0..block_count {
        dom[block * words + (words - 1)] &= tail_mask;
    }
    // Entry block 0 is dominated only by itself.
    dom[..words].fill(0);
    dom[0] = 1;
    let mut changed_dom = true;
    while changed_dom {
        changed_dom = false;
        for block in 1..block_count {
            let preds = preds_of(block);
            if preds.is_empty() {
                continue;
            }
            let mut next = [u64::MAX; 8];
            for word in 0..words {
                let mut value = u64::MAX;
                for &pred in preds {
                    value &= dom[pred as usize * words + word];
                }
                next[word] = value;
            }
            next[block / 64] |= 1u64 << (block % 64);
            let base = block * words;
            for word in 0..words {
                if dom[base + word] != next[word] {
                    dom[base + word] = next[word];
                    changed_dom = true;
                }
            }
        }
    }
    let dominates = |candidate_dominator: usize, target_block: usize| -> bool {
        (dom[target_block * words + candidate_dominator / 64]
            & (1u64 << (candidate_dominator % 64)))
            != 0
    };

    // Caller-saved preference order keeps `rax`/`rcx`/`rdx` free for implicit ops.
    const CALLER_SAVED_ORDER: [u8; 9] = [8, 9, 10, 11, 6, 7, 0, 1, 2];
    const CALLER_SAVED_MASK: u32 = (1 << 0)
        | (1 << 1)
        | (1 << 2)
        | (1 << 6)
        | (1 << 7)
        | (1 << 8)
        | (1 << 9)
        | (1 << 10)
        | (1 << 11);

    let mut next_inst_id = fragment
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter().map(|row| row.instruction.0))
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut claimed_blocks = vec![false; block_count];
    let mut in_loop = vec![false; block_count];
    let mut members: Vec<usize> = Vec::new();
    let mut work: Vec<usize> = Vec::new();
    let mut preheaders: Vec<usize> = Vec::new();
    let mut slot_counts: Vec<(SlotKey, u32)> = Vec::new();
    let mut changed = false;

    for header in 1..block_count {
        if claimed_blocks[header] {
            continue;
        }
        let mut has_backedge = false;
        work.clear();
        for &pred_u32 in preds_of(header) {
            let pred = pred_u32 as usize;
            if dominates(header, pred) {
                has_backedge = true;
                work.push(pred);
            }
        }
        if !has_backedge {
            continue;
        }

        // Collect natural loop members.
        members.clear();
        members.push(header);
        in_loop[header] = true;
        let mut loop_ok = true;
        while let Some(node) = work.pop() {
            if in_loop[node] {
                continue;
            }
            if !dominates(header, node) || claimed_blocks[node] {
                loop_ok = false;
                break;
            }
            in_loop[node] = true;
            members.push(node);
            if members.len() > 160 {
                loop_ok = false;
                break;
            }
            for &pred_u32 in preds_of(node) {
                let pred = pred_u32 as usize;
                if !in_loop[pred] {
                    work.push(pred);
                }
            }
        }

        if loop_ok {
            // Require 1..=4 clean single-successor non-loop predecessors for `header`.
            preheaders.clear();
            for &pred_u32 in preds_of(header) {
                let pred = pred_u32 as usize;
                if in_loop[pred] {
                    continue;
                }
                let pred_succs = successors.of(pred);
                if pred_succs.len() != 1 || pred_succs[0] != header as u32 {
                    loop_ok = false;
                    break;
                }
                let last_branch = fragment.blocks[pred]
                    .instructions
                    .iter()
                    .rev()
                    .find_map(|row| row.branch.as_deref());
                if matches!(
                    last_branch,
                    Some(FunctionFragmentBranchEvidence::Conditional(_))
                ) {
                    loop_ok = false;
                    break;
                }
                preheaders.push(pred);
                if preheaders.len() > 4 {
                    loop_ok = false;
                    break;
                }
            }
            if preheaders.is_empty() {
                loop_ok = false;
            }
        }

        let mut used_gprs: u32 = 1 << X86_RSP;
        let mut exit_live_in: u32 = 0;
        let mut has_call_in_loop = false;
        let mut written_slots: Vec<SlotKey> = Vec::new();
        let mut foreign_sites = ForeignSiteSet::default();
        slot_counts.clear();

        if loop_ok {
            for &member in &members {
                let block = &fragment.blocks[member];
                foreign_sites.populate_from_rows(&block.instructions);
                for &succ_u32 in successors.of(member) {
                    let succ = succ_u32 as usize;
                    if !in_loop[succ] {
                        if let Some(ret_live) = pure_return_exit_live_in(&fragment.blocks[succ]) {
                            exit_live_in |= ret_live;
                        } else {
                            exit_live_in |= live_in[succ];
                        }
                    }
                }
                for row in &block.instructions {
                    if row.branch.is_some() {
                        continue;
                    }
                    match row.control {
                        FunctionFragmentControlProvenance::None => {}
                        FunctionFragmentControlProvenance::InternalCall {
                            owner: target_vocabulary::CallSiteOwner::InvokeNoNormal(_),
                            ..
                        } => {
                            loop_ok = false;
                            break;
                        }
                        FunctionFragmentControlProvenance::InternalCall { .. }
                        | FunctionFragmentControlProvenance::NormalizedForeignCall { .. } => {
                            has_call_in_loop = true;
                            continue;
                        }
                        FunctionFragmentControlProvenance::Jump { .. }
                        | FunctionFragmentControlProvenance::ConditionalBranch { .. } => {
                            continue;
                        }
                        FunctionFragmentControlProvenance::Return { .. }
                        | FunctionFragmentControlProvenance::TailCall { .. }
                        | FunctionFragmentControlProvenance::EliminateEmpty { .. }
                        | FunctionFragmentControlProvenance::OperationTrap { .. }
                        | FunctionFragmentControlProvenance::Crash { .. }
                        | FunctionFragmentControlProvenance::PrivilegeExit { .. }
                        | FunctionFragmentControlProvenance::HostedExitProcess { .. } => {
                            loop_ok = false;
                            break;
                        }
                    }
                    if row.alternative.family.is_external_effect_barrier() {
                        loop_ok = false;
                        break;
                    }
                    if row.bytes.is_empty() || row.bytes.as_slice() == [0xc5, 0xf8, 0x77] {
                        continue;
                    }
                    let decoded = super::x86::decode::decode_liveness(&row.bytes);
                    if decoded.is_barrier {
                        // Allow known pure register-only ops (`cmovcc`, `setcc`, `movsxd`).
                        if let Some(written) = match_x86_64_reg_only_write(&row.bytes) {
                            used_gprs |= 1u32 << (written & 15);
                            if let Some(reads) = match_x86_64_reg_only_source(&row.bytes) {
                                used_gprs |= 1u32 << (reads & 15);
                            }
                            continue;
                        }
                        loop_ok = false;
                        break;
                    }
                    used_gprs |= ((decoded.reads | decoded.writes) as u32) & 0xffff;
                    if let Some(vex_reads) =
                        super::x86::peephole::decode_vex_simd_gpr_reads(&row.bytes)
                    {
                        used_gprs |= u32::from(vex_reads);
                    }
                    if (decoded.writes & (1u128 << X86_RSP)) != 0 {
                        loop_ok = false;
                        break;
                    }
                    if matches!(decoded.mem, MemAccess::Store(_)) {
                        if let Some((_, store_key)) = match_x86_64_stack_operand(&row.bytes, 0x89) {
                            written_slots.push(store_key);
                        } else if (decoded.reads & (1u128 << X86_RSP)) != 0 {
                            // Unmatched SP-relative store (e.g., byte/imm/indexed): fail closed.
                            loop_ok = false;
                            break;
                        }
                    } else if is_rewritable_row(row, &foreign_sites)
                        && let Some((_, key)) = match_x86_64_stack_operand(&row.bytes, 0x8b)
                        && key.size.get() == 8
                    {
                        if let Some(entry) = slot_counts
                            .iter_mut()
                            .find(|(slot_key, _)| *slot_key == key)
                        {
                            entry.1 = entry.1.saturating_add(1);
                        } else {
                            slot_counts.push((key, 1));
                        }
                    }
                }
                if !loop_ok {
                    break;
                }
            }
        }

        if loop_ok && !slot_counts.is_empty() {
            // Keep only invariant slots that are safe across calls (if any) and stores.
            slot_counts.retain(|&(key, _)| {
                let not_stored = !written_slots
                    .iter()
                    .any(|store| store.overlaps(i64::from(key.offset), key.size.get()));
                let escape_safe = !escape.any_escape || escape.is_slot_non_escaping(key);
                not_stored && escape_safe && (!has_call_in_loop || escape_safe)
            });
            let return_regs = if has_call_in_loop {
                (1u32 << 0) | (1u32 << 2)
            } else {
                0
            };
            // Hoisted loads overwrite the chosen register at the end of every preheader,
            // so any register live-in to `header` (including implicit arguments to calls
            // inside the loop) must never be selected.
            let available =
                CALLER_SAVED_MASK & !used_gprs & !exit_live_in & !live_in[header] & !return_regs;
            if !slot_counts.is_empty() && available != 0 {
                // Sort hottest first; break ties by offset for determinism.
                slot_counts.sort_unstable_by(|left, right| {
                    right
                        .1
                        .cmp(&left.1)
                        .then_with(|| left.0.offset.cmp(&right.0.offset))
                });
                let mut assignments: Vec<(SlotKey, u8)> = Vec::new();
                for &reg in &CALLER_SAVED_ORDER {
                    if (available & (1u32 << reg)) == 0 {
                        continue;
                    }
                    let Some((key, _)) = slot_counts.get(assignments.len()) else {
                        break;
                    };
                    assignments.push((*key, reg));
                }
                if !assignments.is_empty() {
                    // 1. Emit hoisted loads in every non-loop predecessor of `header`.
                    for &preheader in &preheaders {
                        let block = &mut fragment.blocks[preheader];
                        let trailing_jump = block
                            .instructions
                            .iter()
                            .rposition(|row| {
                                matches!(
                                    row.branch.as_deref(),
                                    Some(FunctionFragmentBranchEvidence::Jump(_))
                                )
                            })
                            .unwrap_or(block.instructions.len());
                        let original_len = block.instructions.len();
                        let template = block.instructions.first().cloned();
                        for &(key, reg) in &assignments {
                            let bytes = encode_x86_64_stack_load(reg, key.offset);
                            let id = selected_instructions::SelectedInstructionId(next_inst_id);
                            next_inst_id = next_inst_id.saturating_add(1);
                            let provenance = template
                                .as_ref()
                                .map(|row| row.provenance.clone())
                                .unwrap_or_default();
                            block.instructions.push(FunctionFragmentInstructionSpan {
                                instruction: id,
                                alternative: selected_instructions::MachineAlternativeKey {
                                    family: MachineAlternativeFamily::CopyI64,
                                    variant: 0,
                                },
                                offset: 0,
                                bytes,
                                branch: None,
                                internal_machine_fixup: None,
                                normalized_foreign_call_fixup: None,
                                image_address_fixup: None,
                                provenance,
                                control: FunctionFragmentControlProvenance::None,
                            });
                        }
                        if trailing_jump < original_len {
                            block.instructions[trailing_jump..].rotate_right(assignments.len());
                        }
                    }

                    // 2. Rewrite reloads inside `L` into 1-cycle register copies, and
                    //    reload after any rare call inside `L`.
                    for &member in &members {
                        claimed_blocks[member] = true;
                        let block = &mut fragment.blocks[member];
                        foreign_sites.populate_from_rows(&block.instructions);
                        let mut rebuilt = Vec::with_capacity(
                            block.instructions.len()
                                + if has_call_in_loop {
                                    assignments.len()
                                } else {
                                    0
                                },
                        );
                        for mut row in block.instructions.drain(..) {
                            let is_call = matches!(
                                row.control,
                                FunctionFragmentControlProvenance::InternalCall { .. }
                                    | FunctionFragmentControlProvenance::NormalizedForeignCall { .. }
                            );
                            if is_rewritable_row(&row, &foreign_sites)
                                && let Some((destination, key)) =
                                    match_x86_64_stack_operand(&row.bytes, 0x8b)
                                && key.size.get() == 8
                                && let Some(&(_, reg)) =
                                    assignments.iter().find(|&&(slot_key, _)| slot_key == key)
                            {
                                encode_x86_64_copy(reg, destination, 8, &mut row.bytes);
                            }
                            let provenance_for_reload = is_call.then(|| row.provenance.clone());
                            rebuilt.push(row);
                            if let Some(provenance) = provenance_for_reload {
                                for &(key, reg) in &assignments {
                                    let bytes = encode_x86_64_stack_load(reg, key.offset);
                                    let id =
                                        selected_instructions::SelectedInstructionId(next_inst_id);
                                    next_inst_id = next_inst_id.saturating_add(1);
                                    rebuilt.push(FunctionFragmentInstructionSpan {
                                        instruction: id,
                                        alternative: selected_instructions::MachineAlternativeKey {
                                            family: MachineAlternativeFamily::CopyI64,
                                            variant: 0,
                                        },
                                        offset: 0,
                                        bytes,
                                        branch: None,
                                        internal_machine_fixup: None,
                                        normalized_foreign_call_fixup: None,
                                        image_address_fixup: None,
                                        provenance: provenance.clone(),
                                        control: FunctionFragmentControlProvenance::None,
                                    });
                                }
                            }
                        }
                        block.instructions = rebuilt;
                    }
                    changed = true;
                }
            }
        }

        for &member in &members {
            in_loop[member] = false;
        }
    }

    changed
}

fn pure_return_exit_live_in(block: &machine_code::FunctionFragmentBlockSpan) -> Option<u32> {
    let mut saw_return = false;
    let mut live: u32 = (1u32 << 0) | (1u32 << 2);
    for row in block.instructions.iter().rev() {
        if row.branch.is_some() || row.alternative.family.is_external_effect_barrier() {
            return None;
        }
        match row.control {
            FunctionFragmentControlProvenance::None => {}
            FunctionFragmentControlProvenance::Return { .. } => {
                saw_return = true;
                continue;
            }
            FunctionFragmentControlProvenance::InternalCall { .. }
            | FunctionFragmentControlProvenance::NormalizedForeignCall { .. }
            | FunctionFragmentControlProvenance::TailCall { .. }
            | FunctionFragmentControlProvenance::Jump { .. }
            | FunctionFragmentControlProvenance::ConditionalBranch { .. }
            | FunctionFragmentControlProvenance::EliminateEmpty { .. }
            | FunctionFragmentControlProvenance::OperationTrap { .. }
            | FunctionFragmentControlProvenance::Crash { .. }
            | FunctionFragmentControlProvenance::PrivilegeExit { .. }
            | FunctionFragmentControlProvenance::HostedExitProcess { .. } => return None,
        }
        if !saw_return || row.bytes.is_empty() {
            continue;
        }
        let decoded = super::x86::decode::decode_liveness(&row.bytes);
        if decoded.is_barrier {
            return None;
        }
        let writes = if super::x86::peephole::is_partial_gpr_write(&row.bytes) {
            0
        } else {
            (decoded.writes as u32) & 0xffff
        };
        let reads = (decoded.reads as u32) & 0xffff;
        live = (live & !writes) | reads;
    }
    saw_return.then_some(live)
}

fn encode_x86_64_stack_load(register: u8, offset: i32) -> machine_code::InstructionBytes {
    let rex = 0x48 | ((register >> 3) << 2);
    let mut bytes = [0u8; 8];
    let len = if offset == 0 {
        bytes[..4].copy_from_slice(&[rex, 0x8b, ((register & 7) << 3) | 0x04, 0x24]);
        4
    } else if let Ok(disp8) = i8::try_from(offset) {
        bytes[..5].copy_from_slice(&[rex, 0x8b, 0x44 | ((register & 7) << 3), 0x24, disp8 as u8]);
        5
    } else {
        bytes[..4].copy_from_slice(&[rex, 0x8b, 0x84 | ((register & 7) << 3), 0x24]);
        bytes[4..8].copy_from_slice(&offset.to_le_bytes());
        8
    };
    machine_code::InstructionBytes::from_slice(&bytes[..len])
}

fn match_x86_64_reg_only_source(bytes: &[u8]) -> Option<u8> {
    match bytes {
        [rex, 0x63, modrm] if (*rex & 0xfa) == 0x48 && (*modrm >> 6) == 3 => {
            Some((*modrm & 7) | ((*rex & 1) << 3))
        }
        [0x0f, 0x40..=0x4f, modrm] if (*modrm >> 6) == 3 => Some(*modrm & 7),
        [rex, 0x0f, 0x40..=0x4f, modrm] if (*rex & 0xf2) == 0x40 && (*modrm >> 6) == 3 => {
            Some((*modrm & 7) | ((*rex & 1) << 3))
        }
        _ => None,
    }
}

// Single flat CSR adjacency buffer over block indices (`0..fragment.blocks.len()`):
// `data[0..=block_count]` stores absolute start/end indices into `data`, and
// `data[block_count + 1..]` stores deduplicated successor block indices.
pub(super) struct SuccessorGraph {
    data: Vec<u32>,
}

impl SuccessorGraph {
    #[inline]
    pub(super) fn of(&self, block: usize) -> &[u32] {
        let start = self.data[block] as usize;
        let end = self.data[block + 1] as usize;
        &self.data[start..end]
    }

    #[cfg(test)]
    pub(super) fn from_edges(edges: &[&[usize]]) -> Self {
        let header_len = edges.len() + 1;
        let edge_count: usize = edges.iter().map(|succs| succs.len()).sum();
        let mut data = Vec::with_capacity(header_len + edge_count);
        data.resize(header_len, 0);
        data[0] = header_len as u32;
        for (block, succs) in edges.iter().enumerate() {
            for &target in *succs {
                data.push(target as u32);
            }
            data[block + 1] = data.len() as u32;
        }
        Self { data }
    }
}

pub(super) fn build_successors(fragment: &FunctionFragment) -> Option<SuccessorGraph> {
    let block_count = fragment.blocks.len();
    let header_len = block_count.checked_add(1)?;
    let header_len_u32 = u32::try_from(header_len).ok()?;
    let blocks_sorted = fragment.blocks.is_sorted_by_key(|block| block.block);
    let id_to_index: Vec<(SelectedBlockId, u32)> = if blocks_sorted {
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
                .map(|position| position as u32)
        } else {
            id_to_index
                .binary_search_by_key(&id, |&(block_id, _)| block_id)
                .ok()
                .map(|position| id_to_index[position].1)
        }
    };

    let mut data: Vec<u32> =
        Vec::with_capacity(header_len.saturating_add(block_count.saturating_mul(2)));
    data.resize(header_len, 0);
    data[0] = header_len_u32;
    for (source_index, block) in fragment.blocks.iter().enumerate() {
        let start = data.len();
        let mut terminated = false;
        for row in &block.instructions {
            if let Some(branch) = row.branch.as_deref() {
                match branch {
                    FunctionFragmentBranchEvidence::Jump(jump) => {
                        if let Some(destination) = index_of(jump.target_block)
                            && !data[start..].contains(&destination)
                        {
                            data.push(destination);
                        }
                        terminated = true;
                    }
                    FunctionFragmentBranchEvidence::Conditional(cond) => {
                        if let Some(taken) = index_of(cond.when_taken_block)
                            && !data[start..].contains(&taken)
                        {
                            data.push(taken);
                        }
                        if let Some(fallthrough) = index_of(cond.when_fallthrough_block)
                            && !data[start..].contains(&fallthrough)
                        {
                            data.push(fallthrough);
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
        if !terminated && source_index + 1 < block_count {
            let next_block = (source_index + 1) as u32;
            if !data[start..].contains(&next_block) {
                data.push(next_block);
            }
        }
        let edge_end = u32::try_from(data.len()).ok()?;
        data[source_index + 1] = edge_end;
    }
    Some(SuccessorGraph { data })
}

/// Per-function stack-escape classification distinguishing non-escaping compiler
/// spill/local slots from address-taken `stable_address_loans` slots.
pub(super) struct StackEscapeInfo {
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
    pub(super) fn build(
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
                    if row.bytes.is_empty() || row.bytes.as_slice() == [0xc5, 0xf8, 0x77] {
                        continue;
                    }
                    any_escape = true;
                    if let Some(offset) = match_frame_address_sp_offset(&row.bytes, architecture) {
                        frame_address_offsets.push(offset);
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
                        let decoded = decode_x86_64(&row.bytes);
                        let decoded_sp_escape = !decoded.is_barrier
                            && ((matches!(decoded.mem, MemAccess::None)
                                && (decoded.reads & (1u128 << X86_RSP)) != 0)
                                || (matches!(decoded.mem, MemAccess::Store(_))
                                    && x86_64_stores_rsp(&row.bytes)));
                        let barrier_sp_escape =
                            decoded.is_barrier && x86_64_barrier_escapes_rsp(&row.bytes);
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
                            let decoded = decode_aarch64(word);
                            let decoded_sp_escape = !decoded.is_barrier
                                && matches!(decoded.mem, MemAccess::None)
                                && (decoded.reads & REG_SP) != 0;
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
                        if let Ok(offset) = i64::try_from(slot.frame_offset_bytes)
                            && let Some(start) = offset.checked_sub(red_zone)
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
                        if let Ok(offset) = i64::try_from(slot.frame_offset_bytes)
                            && let Some(start) = offset.checked_sub(red_zone)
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
    pub(super) fn is_range_non_escaping(&self, offset: i64, size: u8) -> bool {
        if !self.any_escape {
            return true;
        }
        if self.unknown_escape || size == 0 {
            return false;
        }
        let Some(end) = offset.checked_add(i64::from(size)) else {
            return false;
        };
        let position = self
            .non_escaping_ranges
            .partition_point(|&(range_low, _)| range_low <= offset);
        position > 0 && end <= self.non_escaping_ranges[position - 1].1
    }

    #[inline]
    fn is_slot_non_escaping(&self, slot: SlotKey) -> bool {
        self.is_range_non_escaping(i64::from(slot.offset), slot.size.get())
    }
}

/// Sort `(lo, hi)` ranges by `(lo, Reverse(hi))` and drop any interval
/// dominated by an earlier one (`hi <= max_hi`), leaving both `lo` and `hi`
/// strictly increasing so exact containment reduces to one `partition_point`.
fn canonicalize_non_escaping_ranges(ranges: &mut Vec<(i64, i64)>) {
    if ranges.len() <= 1 {
        return;
    }
    ranges.sort_unstable_by_key(|&(range_low, range_high)| {
        (range_low, std::cmp::Reverse(range_high))
    });
    let mut write_index = 0usize;
    let mut max_hi = i64::MIN;
    for read_index in 0..ranges.len() {
        let (range_low, range_high) = ranges[read_index];
        if write_index > 0 && range_high <= max_hi {
            continue;
        }
        ranges[write_index] = (range_low, range_high);
        write_index += 1;
        max_hi = range_high;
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum StackMove {
    Load,
    Store,
}

/// Only whole, single-instruction GPR moves with an unmodified stack base.
fn stack_move(
    bytes: &[u8],
    architecture: Architecture,
    direction: StackMove,
) -> Option<(u8, SlotKey)> {
    match architecture {
        Architecture::X86_64 => match_x86_64_stack_operand(
            bytes,
            match direction {
                StackMove::Load => 0x8b,
                StackMove::Store => 0x89,
            },
        ),
        Architecture::Aarch64 => {
            let access = match_single_mem_op(read_u32_le(bytes)?)?;
            if access.is_load != (direction == StackMove::Load)
                || access.class != SingleRegClass::X
                || access.rn != u32::from(AARCH64_SP)
                || access.rt >= 31
            {
                return None;
            }
            Some((access.rt as u8, SlotKey::new(access.offset, 8)?))
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    }
}

pub(super) fn has_stack_reload(fragment: &FunctionFragment, architecture: Architecture) -> bool {
    fragment
        .instructions()
        .any(|row| stack_move(&row.bytes, architecture, StackMove::Load).is_some())
}

/// A second full store to the same private slot kills the first. Never
/// infer that a trailing store is dead just because the block ends.
pub(super) fn remove_overwritten_stores(
    rows: &mut [FunctionFragmentInstructionSpan],
    architecture: Architecture,
    foreign_sites: &ForeignSiteSet,
    escape: &StackEscapeInfo,
) -> bool {
    let mut changed = false;
    let mut previous: Option<(usize, SlotKey)> = None;
    for index in 0..rows.len() {
        let row = &rows[index];
        if !is_rewritable_row(row, foreign_sites) {
            previous = None;
            continue;
        }
        if row.bytes.is_empty() {
            continue;
        }
        let Some((_, slot)) = stack_move(&row.bytes, architecture, StackMove::Store) else {
            previous = None;
            continue;
        };
        if let Some((prior, prior_slot)) = previous
            && prior_slot == slot
            && escape.is_slot_non_escaping(slot)
        {
            rows[prior].bytes.clear();
            changed = true;
        }
        previous = Some((index, slot));
    }
    changed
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
    register_count: usize,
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

    if is_rewritable_row(row, foreign_sites)
        && let Some((destination, key)) = stack_move(&row.bytes, architecture, StackMove::Load)
    {
        // A dword store establishes only the low bits. Even a
        // same-register reload must zero the high half.
        if key.size.get() == 8 && state.get(usize::from(destination)) == Some(key) {
            row.bytes.clear();
            return true;
        }
        let source = state.find_reg_holding(key, register_count);
        state.set(usize::from(destination), Some(key));
        let Some(source) = source else {
            return false;
        };
        match architecture {
            Architecture::X86_64 => {
                encode_x86_64_copy(source, destination, key.size.get(), &mut row.bytes);
            }
            Architecture::Aarch64 => {
                let mov = encode_aarch64_mov_x(destination, source);
                row.bytes.clear();
                row.bytes.extend_from_slice(&mov.to_le_bytes());
            }
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => unreachable!("no stack moves on this target"),
        }
        return true;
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
    if let Some((destination, key)) = match_x86_64_stack_operand(bytes, 0x8b) {
        state.set(usize::from(destination), Some(key));
        return;
    }
    if let Some((source, key)) = match_x86_64_stack_operand(bytes, 0x89) {
        state.invalidate_overlapping_slot(i64::from(key.offset), key.size.get());
        state.set(usize::from(source), Some(key));
        return;
    }
    if let Some((source, destination)) = match_x86_64_mov_r64_r64(bytes) {
        if destination == X86_RSP {
            state.clear();
        } else if source == X86_RSP {
            state.set(usize::from(destination), None);
        } else {
            let copied = state.get(usize::from(source));
            state.set(usize::from(destination), copied);
        }
        return;
    }
    // Lightweight reg-only non-memory instructions not decoded by `decode_x86_64`
    // (`cmovcc`, `setcc`, `movsxd` reg-reg) so we don't flush the cache unnecessarily.
    if let Some(destination) = match_x86_64_reg_only_write(bytes) {
        if destination == X86_RSP {
            state.clear();
        } else {
            state.set(usize::from(destination), None);
        }
        return;
    }

    // Register-only BMI2 shifts and copy/ALU spans have known clobbers
    // even when the scheduler keeps their instruction boundaries fixed.
    let decoded = super::x86::decode::decode_liveness(bytes);
    if decoded.is_barrier {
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
    if (decoded.writes & (1u128 << X86_RSP)) != 0 {
        state.clear();
        return;
    }
    match decoded.mem {
        MemAccess::Store(MemLoc::BaseOffset {
            base: X86_RSP,
            offset,
            size,
        }) => {
            state.invalidate_overlapping_slot(offset, size);
        }
        // An indexed stack store can reach even a private slot without
        // first materializing its address in another register.
        MemAccess::Store(MemLoc::Unknown) if decoded.reads & (1u128 << X86_RSP) != 0 => {
            state.clear();
        }
        MemAccess::Store(_) => {
            state.keep_only_non_escaping(escape);
        }
        MemAccess::None | MemAccess::Load(_) => {}
    }
    let written_gprs = (decoded.writes as u32) & 0xffff;
    state.clear_mask(written_gprs);
}

fn step_aarch64_bytes(bytes: &[u8], state: &mut SlotState, escape: &StackEscapeInfo) {
    let Some(word) = read_u32_le(bytes) else {
        state.clear();
        return;
    };
    if let Some(mem_op) = match_single_mem_op(word)
        && mem_op.class == SingleRegClass::X
        && mem_op.rn == u32::from(AARCH64_SP)
        && mem_op.rt < 31
    {
        if mem_op.is_load {
            state.set(mem_op.rt as usize, SlotKey::new(mem_op.offset, 8));
            return;
        }
        state.invalidate_overlapping_slot(mem_op.offset, 8);
        state.set(mem_op.rt as usize, SlotKey::new(mem_op.offset, 8));
        return;
    }
    if let Some((source, destination)) = match_aarch64_mov_x(word) {
        let copied = state.get(usize::from(source));
        state.set(usize::from(destination), copied);
        return;
    }

    let decoded = decode_aarch64(word);
    if decoded.is_barrier || (decoded.writes & REG_SP) != 0 {
        state.clear();
        return;
    }
    match decoded.mem {
        MemAccess::Store(MemLoc::BaseOffset {
            base: AARCH64_SP,
            offset,
            size,
        }) => {
            state.invalidate_overlapping_slot(offset, size);
        }
        MemAccess::Store(MemLoc::Unknown) if decoded.reads & REG_SP != 0 => state.clear(),
        MemAccess::Store(_) => {
            state.keep_only_non_escaping(escape);
        }
        MemAccess::None | MemAccess::Load(_) => {}
    }
    let written_gprs = (decoded.writes as u32) & 0x7fff_ffff;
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
    let register = ((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3);
    if register == X86_RSP {
        return None;
    }
    let offset = match (modrm >> 6, displacement) {
        (0, []) => 0,
        (1, [byte]) => i64::from(*byte as i8),
        (2, bytes) => i64::from(i32::from_le_bytes(bytes.try_into().ok()?)),
        _ => return None,
    };
    let size = if rex & 8 == 0 { 4 } else { 8 };
    Some((register, SlotKey::new(offset, size)?))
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
    let register = ((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3);
    let rm = (modrm & 7) | ((rex & 1) << 3);
    match op {
        0x89 => Some((register, rm)),
        0x8b => Some((rm, register)),
        _ => None,
    }
}

fn encode_x86_64_copy(
    source: u8,
    destination: u8,
    size: u8,
    instruction_bytes: &mut machine_code::InstructionBytes,
) {
    let rex = 0x40 | (size & 8) | ((source >> 3) << 2) | (destination >> 3);
    let modrm = 0xc0 | ((source & 7) << 3) | (destination & 7);
    instruction_bytes.clear();
    if rex != 0x40 {
        instruction_bytes.push(rex);
    }
    instruction_bytes.extend_from_slice(&[0x89, modrm]);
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
            if let Some((source, _)) = match_x86_64_mov_r64_r64(bytes)
                && source == X86_RSP
            {
                return Some(0);
            }
            None
        }
        Architecture::Aarch64 => {
            if let Some(word) = read_u32_le(bytes) {
                return decode_aarch64_sp_add_sub_imm(word).map(|(_, offset)| offset);
            }
            if bytes.len() == 8 {
                let first_word = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
                let second_word = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
                let (destination_register, base_offset) =
                    decode_aarch64_sp_add_sub_imm(first_word)?;
                // Second instruction: `add xd, xd, #imm12[, lsl #12]` (same Rd and Rn).
                if (second_word & 0xff80_0000) == 0x9100_0000
                    && ((second_word >> 5) & 0x1f) == destination_register
                    && (second_word & 0x1f) == destination_register
                {
                    let imm12 = i64::from((second_word >> 10) & 0xfff);
                    let shift = ((second_word >> 22) & 1) * 12;
                    return base_offset.checked_add(imm12 << shift);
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
    let destination_register = word & 0x1f;
    if destination_register == 31 {
        return None;
    }
    let imm12 = i64::from((word >> 10) & 0xfff);
    let shift = ((word >> 22) & 1) * 12;
    let delta = imm12 << shift;
    match word & 0xff80_03e0 {
        0x9100_03e0 => Some((destination_register, delta)),
        0xd100_03e0 => Some((destination_register, -delta)),
        _ => None,
    }
}

/// Returns `true` if a decoded x86-64 `mov [mem], r` (`0x89`/`0x88`) stores `%rsp`
/// (or `%esp`/`%spl`) into memory.
fn x86_64_stores_rsp(bytes: &[u8]) -> bool {
    let mut index = usize::from(bytes.first() == Some(&0x66));
    let rex = if let Some(&byte) = bytes.get(index)
        && (byte & 0xf0) == 0x40
    {
        index += 1;
        byte
    } else {
        0
    };
    let Some(&opcode) = bytes.get(index) else {
        return false;
    };
    if !matches!(opcode, 0x88 | 0x89) {
        return false;
    }
    if opcode == 0x88 && rex == 0 {
        return false;
    }
    let Some(&modrm) = bytes.get(index + 1) else {
        return false;
    };
    let register = ((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3);
    register == X86_RSP
}

/// Detect x86-64 forms that `decode_x86_64` treats as barriers yet copy or move
/// `%rsp` into another register or memory (`push rsp`, `xchg` with `rsp`,
/// `cmovcc` reading `rsp`, `vmovd`/`vmovq xmm, rsp`, BMI2 shifts reading `rsp`).
fn x86_64_barrier_escapes_rsp(bytes: &[u8]) -> bool {
    let decoded = super::x86::decode::decode_liveness(bytes);
    if !decoded.is_barrier && (decoded.reads & (1u128 << X86_RSP)) != 0 {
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
        let reads_stack = match rest {
            [0x89, modrm, ..] => (((*modrm >> 3) & 7) | rex_r) == X86_RSP,
            [0x8b, modrm] | [0x0f, 0x6e, modrm] if (*modrm >> 6) == 3 => {
                ((*modrm & 7) | rex_b) == X86_RSP
            }
            [0x8d, modrm, sib, ..] if (*modrm >> 6) != 3 && (*modrm & 7) == 4 => {
                ((*sib & 7) | rex_b) == X86_RSP
            }
            _ => false,
        };
        if reads_stack {
            return true;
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
            let register = ((*modrm >> 3) & 7) | (((*rex >> 2) & 1) << 3);
            let rm = (*modrm & 7) | ((*rex & 1) << 3);
            if register == X86_RSP || ((*modrm >> 6) == 3 && rm == X86_RSP) {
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
        _ => return false,
    }
    false
}

/// Match AArch64 `mov xDst, xSrc` (`orr xDst, xzr, xSrc`, both `< 31`).
/// Returns `Some((src, dst))`.
fn match_aarch64_mov_x(word: u32) -> Option<(u8, u8)> {
    if (word & 0xffe0_ffe0) != 0xaa00_03e0 {
        return None;
    }
    let destination = (word & 0x1f) as u8;
    let source = ((word >> 16) & 0x1f) as u8;
    if destination < 31 && source < 31 {
        Some((source, destination))
    } else {
        None
    }
}

/// Encode AArch64 `mov xDst, xSrc` (`orr xDst, xzr, xSrc`).
#[inline]
const fn encode_aarch64_mov_x(destination: u8, source: u8) -> u32 {
    0xaa00_03e0 | ((source as u32 & 0x1f) << 16) | (destination as u32 & 0x1f)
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

    #[test]
    fn x86_decode_handles_bmi1_not_neg_and_low_byte_store() {
        use super::super::x86::decode::decode_liveness;
        // `blsr r14, r14`
        let blsr = decode_liveness(&[0xc4, 0xc2, 0x88, 0xf3, 0xce]);
        assert!(!blsr.is_barrier);
        assert_eq!(blsr.reads, 1u128 << 14);
        assert_eq!(blsr.writes & 0xffff, 1u128 << 14);
        // `tzcnt rax, r14`
        let tzcnt = decode_liveness(&[0xf3, 0x49, 0x0f, 0xbc, 0xc6]);
        assert!(!tzcnt.is_barrier);
        assert_eq!(tzcnt.reads, 1u128 << 14);
        assert_eq!(tzcnt.writes & 0xffff, 1u128 << 0);
        // `mov rcx, r14; not rcx`
        let mov_not = decode_liveness(&[0x4c, 0x89, 0xf1, 0x48, 0xf7, 0xd1]);
        assert!(!mov_not.is_barrier);
        assert_eq!(mov_not.reads, 1u128 << 14);
        assert_eq!(mov_not.writes, 1u128 << 1);
        // `bsf rdi, rcx; jne +5; mov edi, 0x40`
        let bsf = decode_liveness(&[0x48, 0x0f, 0xbc, 0xf9, 0x75, 0x05, 0xbf, 0x40, 0, 0, 0]);
        assert!(!bsf.is_barrier);
        assert_eq!(bsf.reads, 1u128 << 1);
        assert_eq!(bsf.writes & 0xffff, 1u128 << 7);
        // `mov byte [rbx+rcx], al` (no REX, low byte reg `al`)
        let store_al = decode_liveness(&[0x88, 0x04, 0x0b]);
        assert!(!store_al.is_barrier);
        assert_eq!(store_al.writes, 0);
        assert_eq!(store_al.reads, (1u128 << 0) | (1u128 << 1) | (1u128 << 3));
        // `mov byte [rbx+rcx], ah` (no REX, high byte reg `ah` -> barrier)
        let store_ah = decode_liveness(&[0x88, 0x24, 0x0b]);
        assert!(store_ah.is_barrier);
    }

    #[test]
    fn encode_x86_64_stack_load_matches_expected_encodings() {
        assert_eq!(
            encode_x86_64_stack_load(8, 0).as_slice(),
            &[0x4c, 0x8b, 0x04, 0x24]
        );
        assert_eq!(
            encode_x86_64_stack_load(9, 16).as_slice(),
            &[0x4c, 0x8b, 0x4c, 0x24, 0x10]
        );
        assert_eq!(
            encode_x86_64_stack_load(10, 256).as_slice(),
            &[0x4c, 0x8b, 0x94, 0x24, 0x00, 0x01, 0x00, 0x00]
        );
    }
}
