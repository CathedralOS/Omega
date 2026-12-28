// CFG dominator trees, descriptor mutability analysis, entry parameter hoisting,
// and dominator-tree descriptor load reuse for `view_descriptor_loads`.

use super::*;

#[cfg(test)]
pub(super) fn compute_dominator_euler_tour(
    block_count: usize,
    entry: usize,
    dom_child_offsets: &[u32],
    dom_child_targets: &[u32],
) -> (Vec<u32>, Vec<u32>) {
    let mut dom_tin = vec![0u32; block_count];
    let mut dom_tout = vec![0u32; block_count];
    if entry >= block_count {
        return (dom_tin, dom_tout);
    }
    let mut timer = 0u32;
    let mut stack: Vec<(u32, u32)> = Vec::with_capacity(block_count.min(64));
    stack.push((entry as u32, 0));
    while let Some((node_u32, next_child)) = stack.pop() {
        let node = node_u32 as usize;
        if next_child == 0 {
            timer += 1;
            dom_tin[node] = timer;
        }
        let child_start = dom_child_offsets.get(node).copied().unwrap_or(0) as usize;
        let child_end = dom_child_offsets.get(node + 1).copied().unwrap_or(0) as usize;
        let next_pos = child_start + next_child as usize;
        if next_pos < child_end {
            stack.push((node_u32, next_child + 1));
            let child = dom_child_targets[next_pos];
            stack.push((child, 0));
        } else {
            dom_tout[node] = timer;
        }
    }
    (dom_tin, dom_tout)
}

pub(super) use super::CfgDomScratch;

impl CfgDominators {
    #[cfg(test)]
    pub(super) fn block_count(&self) -> usize {
        self.blocks.len()
    }

    pub(super) fn idom(&self, block_index: usize) -> u32 {
        self.blocks[block_index].idom
    }

    pub(super) fn in_loop(&self, block_index: usize) -> bool {
        self.blocks[block_index].in_loop
    }

    pub(super) fn edge_pred_count(&self, block_index: usize) -> u32 {
        self.blocks[block_index].edge_pred_count
    }

    pub(super) fn preds(&self, block_index: usize) -> &[u32] {
        let Some(block) = self.blocks.get(block_index) else {
            return &[];
        };
        &self.targets[block.pred_start as usize..block.pred_end as usize]
    }

    pub(super) fn succs(&self, block_index: usize) -> &[u32] {
        let Some(block) = self.blocks.get(block_index) else {
            return &[];
        };
        &self.targets[block.succ_start as usize..block.succ_end as usize]
    }

    pub(super) fn dom_children(&self, block_index: usize) -> &[u32] {
        let Some(block) = self.blocks.get(block_index) else {
            return &[];
        };
        &self.targets[block.dom_child_start as usize..block.dom_child_end as usize]
    }

    pub(super) fn dominates(&self, ancestor: usize, node: usize) -> bool {
        let (Some(ancestor_block), Some(node_block)) =
            (self.blocks.get(ancestor), self.blocks.get(node))
        else {
            return false;
        };
        ancestor_block.dom_tin != 0
            && node_block.dom_tin != 0
            && ancestor_block.dom_tin <= node_block.dom_tin
            && node_block.dom_tout <= ancestor_block.dom_tout
    }

    #[cfg(test)]
    pub(super) fn compute(function: &SelectedFunction) -> Self {
        let mut cfg = Self::default();
        let mut scratch = CfgDomScratch::default();
        cfg.rebuild_with_scratch(function, &mut scratch);
        cfg
    }

    pub(super) fn compute_with_scratch(
        function: &SelectedFunction,
        target: Option<Self>,
        scratch: &mut CfgDomScratch,
    ) -> Self {
        let mut cfg = target.unwrap_or_default();
        cfg.rebuild_with_scratch(function, scratch);
        cfg
    }

    pub(super) fn rebuild_with_scratch(
        &mut self,
        function: &SelectedFunction,
        scratch: &mut CfgDomScratch,
    ) {
        let block_count = function.blocks.len();
        let max_block_id = function
            .blocks
            .iter()
            .map(|b| b.id.0 as usize + 1)
            .max()
            .unwrap_or(0);
        // Phase 1 layout in `scratch.words`:
        //   [0..max_block_id] = `id_to_idx`
        //   [max_block_id..max_block_id + block_count] = `seen_succ_stamp` (lazily zeroed if deg > 8)
        let phase1_len = max_block_id + block_count;
        scratch.words.clear();
        scratch.words.resize(phase1_len, NONE_BLOCK_IDX);
        let (id_to_index, seen_succ_stamp) = scratch.words.split_at_mut(max_block_id);
        let mut entry_index = None;
        for (block_index, block) in function.blocks.iter().enumerate() {
            id_to_index[block.id.0 as usize] = block_index as u32;
            if block.id == function.entry_block {
                entry_index = Some(block_index);
            }
        }

        // Build flat CSR successor and predecessor tables in `self.targets`,
        // using `pred_end` as the temporary degree counter and scatter cursor.
        let blocks = &mut self.blocks;
        blocks.clear();
        blocks.resize(block_count, CfgBlockInfo::default());
        let targets = &mut self.targets;
        targets.clear();
        let seen_succ_epoch = &mut scratch.seen_succ_epoch;
        let mut seen_succ_ready = false;
        for (source_index, block) in function.blocks.iter().enumerate() {
            let start = targets.len();
            let mut block_epoch = 0u32;
            for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
                let target_u32 = id_to_index
                    .get(succ.block.0 as usize)
                    .copied()
                    .unwrap_or(NONE_BLOCK_IDX);
                if target_u32 != NONE_BLOCK_IDX {
                    let target_index = target_u32 as usize;
                    blocks[target_index].edge_pred_count =
                        blocks[target_index].edge_pred_count.saturating_add(1);
                    let deg = targets.len() - start;
                    let is_dup = if deg <= 8 {
                        targets[start..].contains(&target_u32)
                    } else {
                        if block_epoch == 0 {
                            if !seen_succ_ready {
                                seen_succ_stamp.fill(0);
                                seen_succ_ready = true;
                                *seen_succ_epoch = 0;
                            }
                            *seen_succ_epoch = seen_succ_epoch.wrapping_add(1);
                            if *seen_succ_epoch == 0 {
                                seen_succ_stamp.fill(0);
                                *seen_succ_epoch = 1;
                            }
                            block_epoch = *seen_succ_epoch;
                            for &prev in &targets[start..] {
                                seen_succ_stamp[prev as usize] = block_epoch;
                            }
                        }
                        if seen_succ_stamp[target_index] == block_epoch {
                            true
                        } else {
                            seen_succ_stamp[target_index] = block_epoch;
                            false
                        }
                    };
                    if !is_dup {
                        targets.push(target_u32);
                        blocks[target_index].pred_end =
                            blocks[target_index].pred_end.saturating_add(1);
                    }
                }
            }
            blocks[source_index].succ_start = start as u32;
            blocks[source_index].succ_end = targets.len() as u32;
        }

        let pred_base = targets.len() as u32;
        let mut pred_total = pred_base;
        for block in blocks.iter_mut() {
            let count = block.pred_end;
            block.pred_start = pred_total;
            block.pred_end = pred_total;
            pred_total += count;
        }
        targets.resize(pred_total as usize, 0u32);
        for source_index in 0..block_count {
            let start = blocks[source_index].succ_start as usize;
            let end = blocks[source_index].succ_end as usize;
            for pos in start..end {
                let target_u32 = targets[pos];
                let target = &mut blocks[target_u32 as usize];
                let write_pos = target.pred_end as usize;
                targets[write_pos] = source_index as u32;
                target.pred_end += 1;
            }
        }

        let Some(entry) = entry_index else {
            self.entry_idx = None;
            self.entry_has_preds = false;
            self.has_any_loop = false;
            return;
        };
        let entry_u32 = entry as u32;
        let entry_has_preds = blocks[entry].pred_start < blocks[entry].pred_end;

        // Phase 2 layout in `scratch.words` (`id_to_idx` and `seen_succ_stamp` are dead):
        //   [0..block_count] = `rpo_num`
        //   [block_count..2 * block_count] = `rpo` / loop `worklist`
        //   [2 * block_count..4 * block_count] = DFS `(node, next_edge)` stack pairs
        let phase2_len = block_count.saturating_mul(4);
        if scratch.words.len() < phase2_len {
            scratch.words.resize(phase2_len, 0);
        }
        let (rpo_num, rest) = scratch.words[..phase2_len].split_at_mut(block_count);
        let (rpo_buf, stack_buf) = rest.split_at_mut(block_count);

        // Iterative postorder DFS from entry to build RPO without deep recursion.
        // Uses `rpo_num[b] != NONE_BLOCK_IDX` as the visited marker before assigning final RPO indices.
        rpo_num.fill(NONE_BLOCK_IDX);
        let mut rpo_len = 0usize;
        let mut stack_len = 0usize;
        stack_buf[0] = entry_u32;
        stack_buf[1] = 0;
        stack_len += 1;
        rpo_num[entry] = 0;
        while stack_len > 0 {
            stack_len -= 1;
            let node_u32 = stack_buf[stack_len * 2];
            let next_edge = stack_buf[stack_len * 2 + 1];
            let node = node_u32 as usize;
            let succ_start = blocks[node].succ_start as usize;
            let succ_end = blocks[node].succ_end as usize;
            let next_pos = succ_start + next_edge as usize;
            if next_pos < succ_end {
                stack_buf[stack_len * 2] = node_u32;
                stack_buf[stack_len * 2 + 1] = next_edge + 1;
                stack_len += 1;
                let target_u32 = targets[next_pos];
                let target = target_u32 as usize;
                if rpo_num[target] == NONE_BLOCK_IDX {
                    rpo_num[target] = 0;
                    stack_buf[stack_len * 2] = target_u32;
                    stack_buf[stack_len * 2 + 1] = 0;
                    stack_len += 1;
                }
            } else {
                rpo_buf[rpo_len] = node_u32;
                rpo_len += 1;
            }
        }
        let rpo = &mut rpo_buf[..rpo_len];
        rpo.reverse();
        for (order, &node_u32) in rpo.iter().enumerate() {
            rpo_num[node_u32 as usize] = order as u32;
        }

        // Cooper-Harvey-Kennedy iterative immediate dominators.
        blocks[entry].idom = entry_u32;
        if rpo.len() <= 1 {
            let entry_start = blocks[entry].succ_start as usize;
            let entry_end = blocks[entry].succ_end as usize;
            let has_any_loop = targets[entry_start..entry_end].contains(&entry_u32);
            if has_any_loop {
                blocks[entry].in_loop = true;
            }
            blocks[entry].dom_tin = 1;
            blocks[entry].dom_tout = 1;
            self.entry_idx = Some(entry);
            self.entry_has_preds = entry_has_preds;
            self.has_any_loop = has_any_loop;
            return;
        }
        let intersect = |mut a: u32, mut b: u32, blocks: &[CfgBlockInfo]| -> u32 {
            while a != b {
                while rpo_num[a as usize] > rpo_num[b as usize] {
                    a = blocks[a as usize].idom;
                }
                while rpo_num[b as usize] > rpo_num[a as usize] {
                    b = blocks[b as usize].idom;
                }
            }
            a
        };

        let mut changed = true;
        while changed {
            changed = false;
            for &b_u32 in rpo.iter().skip(1) {
                let b = b_u32 as usize;
                let mut new_idom = NONE_BLOCK_IDX;
                let pred_start = blocks[b].pred_start as usize;
                let pred_end = blocks[b].pred_end as usize;
                for &p in &targets[pred_start..pred_end] {
                    if blocks[p as usize].idom != NONE_BLOCK_IDX {
                        new_idom = if new_idom == NONE_BLOCK_IDX {
                            p
                        } else {
                            intersect(p, new_idom, blocks)
                        };
                    }
                }
                if new_idom != NONE_BLOCK_IDX && blocks[b].idom != new_idom {
                    blocks[b].idom = new_idom;
                    changed = true;
                }
            }
        }

        // Build dominator children CSR in place in `self.targets` using `dom_child_end` as count + scatter cursor.
        for block_index in 0..block_count {
            let dom = blocks[block_index].idom;
            if block_index != entry && dom != NONE_BLOCK_IDX {
                blocks[dom as usize].dom_child_end += 1;
            }
        }
        let dom_base = targets.len() as u32;
        let mut dom_child_total = dom_base;
        for block in blocks.iter_mut() {
            let count = block.dom_child_end;
            block.dom_child_start = dom_child_total;
            block.dom_child_end = dom_child_total;
            dom_child_total += count;
        }
        targets.resize(dom_child_total as usize, 0u32);
        for block_index in 0..block_count {
            let dom = blocks[block_index].idom;
            if block_index != entry && dom != NONE_BLOCK_IDX {
                let dom_block = &mut blocks[dom as usize];
                let write_pos = dom_block.dom_child_end as usize;
                targets[write_pos] = block_index as u32;
                dom_block.dom_child_end += 1;
            }
        }

        if entry < block_count {
            let mut timer = 0u32;
            stack_len = 0;
            stack_buf[0] = entry_u32;
            stack_buf[1] = 0;
            stack_len += 1;
            while stack_len > 0 {
                stack_len -= 1;
                let node_u32 = stack_buf[stack_len * 2];
                let next_child = stack_buf[stack_len * 2 + 1];
                let node = node_u32 as usize;
                if next_child == 0 {
                    timer += 1;
                    blocks[node].dom_tin = timer;
                }
                let child_start = blocks[node].dom_child_start as usize;
                let child_end = blocks[node].dom_child_end as usize;
                let next_pos = child_start + next_child as usize;
                if next_pos < child_end {
                    stack_buf[stack_len * 2] = node_u32;
                    stack_buf[stack_len * 2 + 1] = next_child + 1;
                    stack_len += 1;
                    let child = targets[next_pos];
                    stack_buf[stack_len * 2] = child;
                    stack_buf[stack_len * 2 + 1] = 0;
                    stack_len += 1;
                } else {
                    blocks[node].dom_tout = timer;
                }
            }
        }

        // Mark blocks belonging to any natural loop (edge `u -> h` where `h` dominates `u`).
        // Reuse `rpo_buf` as the loop-body worklist now that dominator convergence is done.
        let mut has_any_loop = false;
        let mut worklist_len = 0usize;
        for u in 0..block_count {
            if blocks[u].idom == NONE_BLOCK_IDX {
                continue;
            }
            let succ_start = blocks[u].succ_start as usize;
            let succ_end = blocks[u].succ_end as usize;
            for &h_u32 in &targets[succ_start..succ_end] {
                let h = h_u32 as usize;
                let h_dominates_u = {
                    let anc = blocks[h];
                    let node = blocks[u];
                    anc.dom_tin != 0
                        && node.dom_tin != 0
                        && anc.dom_tin <= node.dom_tin
                        && node.dom_tout <= anc.dom_tout
                };
                if rpo_num[h] <= rpo_num[u] && h_dominates_u {
                    has_any_loop = true;
                    blocks[h].in_loop = true;
                    if !blocks[u].in_loop {
                        blocks[u].in_loop = true;
                        rpo_buf[worklist_len] = u as u32;
                        worklist_len += 1;
                    }
                    while worklist_len > 0 {
                        worklist_len -= 1;
                        let curr = rpo_buf[worklist_len] as usize;
                        let pred_start = blocks[curr].pred_start as usize;
                        let pred_end = blocks[curr].pred_end as usize;
                        for &p_u32 in &targets[pred_start..pred_end] {
                            let p = p_u32 as usize;
                            if blocks[p].idom != NONE_BLOCK_IDX && !blocks[p].in_loop {
                                blocks[p].in_loop = true;
                                rpo_buf[worklist_len] = p_u32;
                                worklist_len += 1;
                            }
                        }
                    }
                }
            }
        }

        self.entry_idx = Some(entry);
        self.entry_has_preds = entry_has_preds;
        self.has_any_loop = has_any_loop;
    }
}

impl DescriptorMutability {
    pub(super) fn analyze(
        function: &SelectedFunction,
        instruction_accesses: &InstructionAccessIndex,
        aliases: Vec<(PlaceId, PlaceId)>,
    ) -> Self {
        let mut result = Self {
            has_opaque_write: false,
            has_any_call: false,
            written_places: Vec::new(),
            written_slots: Vec::new(),
            aliases,
        };

        for block in &function.blocks {
            for inst in &block.instructions {
                result.record_instruction(
                    inst,
                    &function.memory_accesses,
                    instruction_accesses.of(inst.id),
                );
            }
            let term = terminator_instruction(&block.terminator);
            if term.kind.call_target().is_some() {
                result.has_any_call = true;
                if !is_internal_omega_call(term.kind) {
                    result.has_opaque_write = true;
                }
            }
        }
        if !result.written_places.is_sorted() {
            result.written_places.sort_unstable();
        }
        result.written_places.dedup();
        if !result.has_opaque_write {
            expand_aliased_written_places(&result.aliases, &mut result.written_places);
        }
        if !result.written_slots.is_sorted() {
            result.written_slots.sort_unstable();
        }
        result.written_slots.dedup();
        result
    }

    pub(super) fn aliases_place(&self, written: PlaceId, root: PlaceId) -> bool {
        self.aliases.binary_search(&(written, root)).is_ok()
    }
}

pub(super) fn expand_aliased_written_places(
    aliases: &[(PlaceId, PlaceId)],
    written_places: &mut Vec<PlaceId>,
) {
    if aliases.is_empty() || written_places.is_empty() {
        return;
    }
    let mut extra = Vec::new();
    loop {
        extra.clear();
        for &(access_place, root_place) in aliases {
            let access_written = written_places.binary_search(&access_place).is_ok();
            let root_written = written_places.binary_search(&root_place).is_ok();
            if access_written && !root_written {
                extra.push(root_place);
            } else if root_written && !access_written {
                extra.push(access_place);
            }
        }
        if extra.is_empty() {
            break;
        }
        written_places.extend(extra.iter().copied());
        written_places.sort_unstable();
        written_places.dedup();
    }
}

impl DescriptorMutability {
    fn record_instruction(
        &mut self,
        instruction: &SelectedInstruction,
        all_accesses: &[SelectedMemoryAccess],
        indices: &[u32],
    ) {
        if is_non_writing_instruction(instruction.kind) {
            return;
        }
        if is_internal_omega_call(instruction.kind) {
            self.has_any_call = true;
            return;
        }
        if !is_plain_store_with_explicit_writes(instruction.kind, all_accesses, indices) {
            self.has_opaque_write = true;
            if instruction.kind.call_target().is_some()
                || matches!(
                    instruction.kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                )
            {
                self.has_any_call = true;
            }
            return;
        }
        for &idx in indices {
            let access = &all_accesses[idx as usize];
            match access.role {
                SelectedMemoryAccessRole::WriteByteSpan { .. }
                    if matches!(instruction.kind, SelectedInstructionKind::Store { .. }) => {}
                SelectedMemoryAccessRole::WriteByteSequence { .. }
                | SelectedMemoryAccessRole::WriteElementView { .. }
                | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                | SelectedMemoryAccessRole::WriteOutgoing { .. }
                | SelectedMemoryAccessRole::ReadPlace
                | SelectedMemoryAccessRole::ReadByteSequence { .. }
                | SelectedMemoryAccessRole::ReadByteSpan { .. }
                | SelectedMemoryAccessRole::ReadElementView { .. }
                | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::AddressLocal { .. }
                | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
                SelectedMemoryAccessRole::WritePlace => {
                    self.written_places.push(access.place);
                }
                SelectedMemoryAccessRole::WriteLocal { slot } => {
                    // Writing to a function-local stack slot can only mutate
                    // that slot, never a caller-owned `StructuralParameter`
                    // descriptor (`slot_opt == None`).
                    self.written_slots.push(slot);
                }
                SelectedMemoryAccessRole::ReadReturnedView { .. }
                | SelectedMemoryAccessRole::WriteByteSpan { .. }
                | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                | SelectedMemoryAccessRole::ReadBacking
                | SelectedMemoryAccessRole::WriteBacking
                | SelectedMemoryAccessRole::ReadBackingSpan
                | SelectedMemoryAccessRole::WriteBackingSpan
                | SelectedMemoryAccessRole::ReadLocal { .. } => {
                    self.has_opaque_write = true;
                }
            }
        }
    }

    pub(super) fn is_function_immutable(
        &self,
        place: PlaceId,
        slot_opt: Option<LocalStorageSlotId>,
    ) -> bool {
        if self.has_opaque_write || self.written_places.binary_search(&place).is_ok() {
            return false;
        }
        if let Some(slot) = slot_opt {
            !self.has_any_call && self.written_slots.binary_search(&slot).is_err()
        } else {
            true
        }
    }
}

pub(super) fn is_internal_omega_call(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CallUnit { .. }
            | SelectedInstructionKind::CallScalar { .. }
            | SelectedInstructionKind::CallAggregate { .. }
            | SelectedInstructionKind::TailCall { .. }
            | SelectedInstructionKind::InvokeNoNormal { .. }
    )
}

pub(super) fn is_plain_store_instruction(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::Store { .. }
            | SelectedInstructionKind::Store64 { .. }
            | SelectedInstructionKind::Store8Frame { .. }
            | SelectedInstructionKind::Store16Frame { .. }
            | SelectedInstructionKind::Store32Frame { .. }
            | SelectedInstructionKind::PackedStore128Frame { .. }
            | SelectedInstructionKind::StoreIndexed { .. }
            | SelectedInstructionKind::PackedStore32Indexed
            | SelectedInstructionKind::PackedStore128Indexed { .. }
            | SelectedInstructionKind::PackedStore256Indexed { .. }
            | SelectedInstructionKind::PackedStore64Indexed { .. }
            | SelectedInstructionKind::StoreEncodedScalar
            | SelectedInstructionKind::StorePacked { .. }
            | SelectedInstructionKind::PackedStore32 { .. }
            | SelectedInstructionKind::PackedStore64 { .. }
            | SelectedInstructionKind::PackedStore128 { .. }
            | SelectedInstructionKind::PackedStore256 { .. }
            | SelectedInstructionKind::ZeroBytes
    )
}

pub(super) fn is_packed_memory_write_instruction(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::PackedAddI16x8
            | SelectedInstructionKind::PackedSubI16x8
            | SelectedInstructionKind::PackedShuffleI16x8 { .. }
            | SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. }
            | SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { .. }
            | SelectedInstructionKind::PackedWidenU8x8ToI16x8
            | SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating
            | SelectedInstructionKind::PackedLoadI16x4ZeroExtend
            | SelectedInstructionKind::PackedWidenU8x4ToI16x8
            | SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating
            | SelectedInstructionKind::PackedAddU8x16
            | SelectedInstructionKind::PackedMinI16x8
            | SelectedInstructionKind::PackedCmpGtI16x8
            | SelectedInstructionKind::PackedBitAndI16x8
            | SelectedInstructionKind::PackedBitAndNotI16x8
            | SelectedInstructionKind::PackedAddU32x4
            | SelectedInstructionKind::PackedUdotU8x16ToU32x4
            | SelectedInstructionKind::PackedBitXorU64x2
            | SelectedInstructionKind::PackedClmulStepU64x2
            | SelectedInstructionKind::PackedAddF32x4
            | SelectedInstructionKind::PackedSubF32x4
            | SelectedInstructionKind::PackedMulF32x4
            | SelectedInstructionKind::PackedFmaF32x4
            | SelectedInstructionKind::PackedFmaF64x2
            | SelectedInstructionKind::PackedTableLookup2U8x16
            | SelectedInstructionKind::PackedAbsDiffI16x8
            | SelectedInstructionKind::PackedMulI16x8
            | SelectedInstructionKind::PackedTblU8x16
            | SelectedInstructionKind::PackedBitOrU8x16
            | SelectedInstructionKind::PackedCmpEqU8x16
            | SelectedInstructionKind::PackedCmpGtI8x16
            | SelectedInstructionKind::PackedBitAndU8x16
            | SelectedInstructionKind::PackedMovemaskU8x16
            | SelectedInstructionKind::PackedMovemaskU32x4
            | SelectedInstructionKind::PackedMovemaskU64x2
            | SelectedInstructionKind::PackedShiftLeftU32x4 { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalU32x4 { .. }
            | SelectedInstructionKind::PackedShiftLeftI16x8 { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalI16x8 { .. }
            | SelectedInstructionKind::PackedShiftLeftU64x2 { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalU64x2 { .. }
            | SelectedInstructionKind::PackedShiftLeftBytesU8x16 { .. }
            | SelectedInstructionKind::PackedShiftRightBytesU8x16 { .. }
            | SelectedInstructionKind::PackedShuffleU32x4 { .. }
            | SelectedInstructionKind::PackedAlignRightBytesU8x16 { .. }
            | SelectedInstructionKind::PackedBitAndU32x4
            | SelectedInstructionKind::PackedBitAndNotU32x4
            | SelectedInstructionKind::PackedBitXorU32x4
            | SelectedInstructionKind::PackedBitOrU32x4
            | SelectedInstructionKind::PackedSubU8x16
            | SelectedInstructionKind::PackedMinU8x16
            | SelectedInstructionKind::PackedMaxU8x16
            | SelectedInstructionKind::PackedCmpEqU32x4
            | SelectedInstructionKind::PackedCmpGtI32x4
            | SelectedInstructionKind::PackedDivF32x4
            | SelectedInstructionKind::PackedAddF64x2
            | SelectedInstructionKind::PackedSubF64x2
            | SelectedInstructionKind::PackedMulF64x2
            | SelectedInstructionKind::PackedDivF64x2
            | SelectedInstructionKind::PackedMinF32x4
            | SelectedInstructionKind::PackedMaxF32x4
            | SelectedInstructionKind::PackedMinF64x2
            | SelectedInstructionKind::PackedMaxF64x2
            | SelectedInstructionKind::PackedNegF32x4
            | SelectedInstructionKind::PackedBitSelectF32x4
            | SelectedInstructionKind::PackedCmpEqF32x4
            | SelectedInstructionKind::PackedCmpLtF32x4
            | SelectedInstructionKind::PackedCmpLeF32x4
            | SelectedInstructionKind::PackedCmpEqF64x2
            | SelectedInstructionKind::PackedCmpLtF64x2
            | SelectedInstructionKind::PackedCmpLeF64x2
            | SelectedInstructionKind::PackedMulHighI16x8
            | SelectedInstructionKind::PackedMulHighRoundScaleI16x8
            | SelectedInstructionKind::PackedAddU64x2
            | SelectedInstructionKind::PackedSubU64x2
            | SelectedInstructionKind::PackedMaxI16x8
            | SelectedInstructionKind::PackedCmpEqI16x8
            | SelectedInstructionKind::PackedSaturatingAddU8x16
            | SelectedInstructionKind::PackedSaturatingSubU8x16
            | SelectedInstructionKind::PackedSaturatingAddI8x16
            | SelectedInstructionKind::PackedSaturatingSubI8x16
            | SelectedInstructionKind::PackedSaturatingAddI16x8
            | SelectedInstructionKind::PackedSaturatingSubI16x8
            | SelectedInstructionKind::PackedSaturatingAddU16x8
            | SelectedInstructionKind::PackedSaturatingSubU16x8
            | SelectedInstructionKind::PackedMinI8x16
            | SelectedInstructionKind::PackedMaxI8x16
            | SelectedInstructionKind::PackedMinU16x8
            | SelectedInstructionKind::PackedMaxU16x8
            | SelectedInstructionKind::PackedMinI32x4
            | SelectedInstructionKind::PackedMaxI32x4
            | SelectedInstructionKind::PackedMinU32x4
            | SelectedInstructionKind::PackedMaxU32x4
            | SelectedInstructionKind::PackedAvgU8x16
            | SelectedInstructionKind::PackedAvgU16x8
            | SelectedInstructionKind::PackedMulHighU16x8
            | SelectedInstructionKind::PackedMulAddWordsToI32x4
            | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8
            | SelectedInstructionKind::PackedCmpEqU64x2
            | SelectedInstructionKind::PackedCmpGtI64x2
            | SelectedInstructionKind::PackedMulI32x4
            | SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { .. }
            | SelectedInstructionKind::PackedWidenI16x4ToI32x4
            | SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating
            | SelectedInstructionKind::PackedSubI32x4
            | SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating
            | SelectedInstructionKind::PackedDeinterleave3U8x16
            | SelectedInstructionKind::PackedInterleave3U8x16
            | SelectedInstructionKind::PackedDeinterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x8
            | SelectedInstructionKind::PackedConcatU8x8
            | SelectedInstructionKind::PackedWidenAddU8x8ToI16x8
            | SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8
            | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8
            | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating
            | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8
            | SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 { .. }
            | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4
            | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4
            | SelectedInstructionKind::PackedAbsI16x8
            | SelectedInstructionKind::PackedAbsI8x16
            | SelectedInstructionKind::PackedAbsI32x4
            | SelectedInstructionKind::PackedSqrtF32x4
            | SelectedInstructionKind::PackedSqrtF64x2
            | SelectedInstructionKind::PackedConvertI32x4ToF32x4
            | SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating
            | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
            | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
            | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
    )
}

pub(super) fn is_explicit_write_memory_role(role: &SelectedMemoryAccessRole) -> bool {
    matches!(
        role,
        SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::WritePlace
            | SelectedMemoryAccessRole::WriteLocal { .. }
            | SelectedMemoryAccessRole::WriteBacking
            | SelectedMemoryAccessRole::WriteBackingSpan
    )
}

pub(super) fn is_plain_store_with_explicit_writes(
    kind: SelectedInstructionKind,
    all_accesses: &[SelectedMemoryAccess],
    indices: &[u32],
) -> bool {
    if indices.is_empty() {
        return false;
    }
    if is_plain_store_instruction(kind)
        || matches!(
            kind,
            SelectedInstructionKind::CopyBytes | SelectedInstructionKind::StreamingCopy
        )
        || is_packed_memory_write_instruction(kind)
    {
        return indices
            .iter()
            .any(|&idx| is_explicit_write_memory_role(&all_accesses[idx as usize].role));
    }
    false
}

#[derive(Clone)]
struct HoistCandidate {
    already_in_entry: bool,
    distinct_blocks: usize,
    last_block_idx: Option<usize>,
    in_loop: bool,
    constraint: register_model::RegisterConstraintKey,
    dst_vreg: VirtualRegister,
}

pub(super) fn hoist_entry_parameter_descriptor_loads(
    function: &mut SelectedFunction,
    instruction_accesses: &InstructionAccessIndex,
    usage: &RegisterUsage,
    base_view: &[Option<(PlaceId, Option<LocalStorageSlotId>)>],
    view_places: &[PlaceId],
    cfg: &CfgDominators,
    mutability: &DescriptorMutability,
) -> Vec<VirtualRegisterId> {
    let Some(entry_idx) = cfg.entry_idx else {
        return Vec::new();
    };
    if cfg.entry_has_preds {
        return Vec::new();
    }

    // Collect immutable entry `StructuralParameter` borrowed view descriptors.
    let mut entry_parameters: Vec<(PlaceId, VirtualRegisterId)> = Vec::new();
    for virtual_register in &function.virtual_registers {
        if let VirtualRegisterOrigin::StructuralParameter { place, .. } = virtual_register.origin
            && view_places.binary_search(&place).is_ok()
            && usage.is_ssa_value(virtual_register.id)
            && mutability.is_function_immutable(place, None)
            && !entry_parameters.iter().any(|&(p, _)| p == place)
        {
            entry_parameters.push((place, virtual_register.id));
        }
    }
    if entry_parameters.is_empty() {
        return Vec::new();
    }
    if entry_parameters.len() > 1 && !entry_parameters.is_sorted_by_key(|&(place, _)| place) {
        entry_parameters.sort_unstable_by_key(|&(place, _)| place);
    }

    // Parallel table indexed by `(param_idx * 2 + word_slot)` where `word_slot` is 0 for offset 0 and 1 for offset 8.
    let mut candidates: Vec<Option<HoistCandidate>> = vec![None; entry_parameters.len() * 2];
    for (block_index, block) in function.blocks.iter().enumerate() {
        let is_entry = block_index == entry_idx;
        let is_loop = cfg.in_loop(block_index);
        for instruction in &block.instructions {
            if let SelectedInstructionKind::Load64 {
                byte_offset: offset @ (0 | 8),
            } = instruction.kind
                && instruction.clobbers.is_empty()
                && instruction.implicit_defs.is_empty()
                && instruction.implicit_uses.is_empty()
                && instruction.operands.len() == 2
                && instruction.operands[0].access == RegisterOperandAccess::Use
                && instruction.operands[1].access == RegisterOperandAccess::Def
                && instruction.operands[0].fixed_view.is_none()
                && instruction.operands[1].fixed_view.is_none()
                && instruction.operands[0].tied_to.is_none()
                && instruction.operands[1].tied_to.is_none()
                && !instruction.operands[0].early_clobber
                && !instruction.operands[1].early_clobber
            {
                let base = instruction.operands[0].virtual_register;
                let destination_register = instruction.operands[1].virtual_register;
                if !is_entry_fixed(function, destination_register)
                    && usage.is_ssa_value(destination_register)
                    && !usage.has_tied_use(destination_register)
                    && !usage.has_fixed_operand(destination_register)
                    && usage.uses_of(destination_register) > 0
                    && let Some((place, None)) = base_view.get(base.0 as usize).copied().flatten()
                    && let Ok(param_idx) =
                        entry_parameters.binary_search_by_key(&place, |&(p, _)| p)
                    && is_any_view_descriptor_read(
                        &function.memory_accesses,
                        instruction_accesses.of(instruction.id),
                        view_places,
                        offset,
                    )
                    && let Some(dst_vreg) = function
                        .virtual_registers
                        .get(destination_register.0 as usize)
                {
                    let word_slot = usize::from(offset == 8);
                    let slot_index = param_idx * 2 + word_slot;
                    let entry = candidates[slot_index].get_or_insert_with(|| HoistCandidate {
                        already_in_entry: false,
                        distinct_blocks: 0,
                        last_block_idx: None,
                        in_loop: false,
                        constraint: instruction.constraint,
                        dst_vreg: dst_vreg.clone(),
                    });
                    if is_entry {
                        entry.already_in_entry = true;
                    }
                    if entry.last_block_idx != Some(block_index) {
                        entry.distinct_blocks += 1;
                        entry.last_block_idx = Some(block_index);
                    }
                    entry.in_loop |= is_loop;
                }
            }
        }
    }

    let mut to_hoist: Vec<(PlaceId, u32, VirtualRegisterId, HoistCandidate)> = Vec::new();
    for (param_idx, &(place, param_reg)) in entry_parameters.iter().enumerate() {
        for (word_slot, offset) in [(0usize, 0u32), (1usize, 8u32)] {
            if let Some(candidate) = candidates[param_idx * 2 + word_slot].take()
                && !candidate.already_in_entry
                && (candidate.in_loop || candidate.distinct_blocks >= 2)
            {
                to_hoist.push((place, offset, param_reg, candidate));
            }
        }
    }
    if to_hoist.is_empty() {
        return Vec::new();
    }

    let mut next_inst_id = function
        .instructions_and_terminators()
        .map(|instruction| instruction.id.0)
        .max()
        .map_or(0, |max_id| max_id.saturating_add(1));
    let entry_block_id = function.blocks[entry_idx].id;
    let entry_source_block = function.blocks[entry_idx].source_block();
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    let mut hoisted_insts = Vec::with_capacity(to_hoist.len());
    let mut hoisted_vregs = Vec::with_capacity(to_hoist.len());

    for (place, offset, param_reg, candidate) in to_hoist {
        let Some(param_vreg) = contracts.virtual_registers.get(param_reg.0 as usize) else {
            continue;
        };
        let parameter_class = param_vreg.class;
        let Ok(vreg_idx) = u32::try_from(contracts.virtual_registers.len()) else {
            break;
        };
        let instruction_id = SelectedInstructionId(next_inst_id);
        let Some(next_id) = next_inst_id.checked_add(1) else {
            break;
        };
        next_inst_id = next_id;

        let hoisted_register = VirtualRegisterId(vreg_idx);
        contracts.virtual_registers.push(VirtualRegister {
            id: hoisted_register,
            scalar_type: candidate.dst_vreg.scalar_type,
            class: candidate.dst_vreg.class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: instruction_id,
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        hoisted_insts.push(SelectedInstruction {
            id: instruction_id,
            kind: SelectedInstructionKind::Load64 {
                byte_offset: offset,
            },
            constraint: candidate.constraint,
            operands: (vec![
                SelectedOperand {
                    operand: 0,
                    virtual_register: param_reg,
                    class: parameter_class,
                    access: RegisterOperandAccess::Use,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                SelectedOperand {
                    operand: 1,
                    virtual_register: hoisted_register,
                    class: candidate.dst_vreg.class,
                    access: RegisterOperandAccess::Def,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        });
        contracts.memory_accesses.push(SelectedMemoryAccess {
            instruction: instruction_id,
            origin: SelectedMemoryAccessOrigin::Block(entry_source_block),
            place,
            byte_offset: offset,
            byte_count: 8,
            role: SelectedMemoryAccessRole::ReadPlace,
        });
        hoisted_vregs.push(hoisted_register);
    }

    if hoisted_insts.is_empty() {
        return Vec::new();
    }

    let shift = hoisted_insts.len() as u32;
    for settlement in &mut contracts.boundary_settlements {
        if settlement.block == entry_block_id {
            settlement.instruction_index = settlement.instruction_index.saturating_add(shift);
        }
    }
    let entry_block = &mut function.blocks[entry_idx];
    hoisted_insts.append(&mut entry_block.instructions);
    entry_block.instructions = hoisted_insts;
    hoisted_vregs
}

#[derive(Clone, Copy)]
pub(super) struct DescriptorReuseContext<'a> {
    pub(super) function: &'a SelectedFunction,
    pub(super) inst_accesses: &'a InstructionAccessIndex,
    pub(super) usage: &'a RegisterUsage,
    pub(super) base_view: &'a [Option<(PlaceId, Option<LocalStorageSlotId>)>],
    pub(super) view_places: &'a [PlaceId],
    pub(super) mutability: &'a DescriptorMutability,
    pub(super) foreign_call_ops: &'a [semantic_vocabulary::OperationId],
    pub(super) is_hoisted_vreg: &'a [bool],
}

pub(super) fn reuse_in_dom_tree(
    block_index: usize,
    context: DescriptorReuseContext<'_>,
    cfg: &CfgDominators,
    available_words: &mut Vec<(DescriptorWordKey, VirtualRegisterId)>,
    active_start: usize,
    blocks: &mut [PureCseBlockSlot],
    (vregs, any_substituted): (&mut Vec<PureCseVregSlot>, &mut bool),
) {
    blocks[block_index].flags = 1;
    reuse_in_block(
        block_index,
        context,
        available_words,
        active_start,
        vregs,
        any_substituted,
    );

    let children = cfg.dom_children(block_index);
    if children.is_empty() {
        return;
    }

    // Only function-wide immutable descriptor words survive across arbitrary
    // CFG paths between a dominator and its dominated children.
    retain_available_words_from(
        available_words,
        active_start,
        |&((place, slot_opt, _), _)| context.mutability.is_function_immutable(place, slot_opt),
    );

    if children.len() == 1 {
        reuse_in_dom_tree(
            children[0] as usize,
            context,
            cfg,
            available_words,
            active_start,
            blocks,
            (vregs, any_substituted),
        );
        return;
    }

    let saved_end = available_words.len();
    for &child_idx in children {
        available_words.extend_from_within(active_start..saved_end);
        reuse_in_dom_tree(
            child_idx as usize,
            context,
            cfg,
            available_words,
            saved_end,
            blocks,
            (vregs, any_substituted),
        );
        available_words.truncate(saved_end);
    }
}

pub(super) fn reuse_in_block(
    block_index: usize,
    context: DescriptorReuseContext<'_>,
    available_words: &mut Vec<(DescriptorWordKey, VirtualRegisterId)>,
    active_start: usize,
    virtual_registers: &mut Vec<PureCseVregSlot>,
    any_substituted: &mut bool,
) {
    let DescriptorReuseContext {
        function,
        inst_accesses,
        usage,
        base_view,
        view_places,
        mutability,
        foreign_call_ops,
        is_hoisted_vreg,
    } = context;
    let block = &function.blocks[block_index];
    for instruction in &block.instructions {
        if let SelectedInstructionKind::Load64 {
            byte_offset: offset @ (0 | 8),
        } = instruction.kind
            && instruction.clobbers.is_empty()
            && instruction.implicit_defs.is_empty()
            && instruction.implicit_uses.is_empty()
            && instruction.operands.len() == 2
            && instruction.operands[0].access == RegisterOperandAccess::Use
            && instruction.operands[1].access == RegisterOperandAccess::Def
            && instruction.operands[0].fixed_view.is_none()
            && instruction.operands[1].fixed_view.is_none()
            && instruction.operands[0].tied_to.is_none()
            && instruction.operands[1].tied_to.is_none()
            && !instruction.operands[0].early_clobber
            && !instruction.operands[1].early_clobber
        {
            let base = instruction.operands[0].virtual_register;
            let destination_register = instruction.operands[1].virtual_register;
            let hoisted = is_hoisted_vreg
                .get(destination_register.0 as usize)
                .copied()
                .unwrap_or(false);
            if !is_entry_fixed(function, destination_register)
                && usage.is_ssa_value(destination_register)
                && !usage.has_tied_use(destination_register)
                && !usage.has_fixed_operand(destination_register)
                && (usage.uses_of(destination_register) > 0 || hoisted)
                && let Some((place, slot_opt)) = base_view.get(base.0 as usize).copied().flatten()
                && is_any_view_descriptor_read(
                    &function.memory_accesses,
                    inst_accesses.of(instruction.id),
                    view_places,
                    offset,
                )
            {
                let key = (place, slot_opt, offset);
                if let Some(rel_pos) = available_words[active_start..]
                    .iter()
                    .position(|&(k, _)| k == key)
                {
                    let word_pos = active_start + rel_pos;
                    let existing = available_words[word_pos].1;
                    let instruction_reads_parameter_place = {
                        let accesses = inst_accesses.of(instruction.id);
                        !accesses.is_empty()
                            && accesses
                                .iter()
                                .all(|&idx| function.memory_accesses[idx as usize].place == place)
                    };
                    let entry_parameter_length_ok = slot_opt.is_none()
                        && offset == 8
                        && instruction_reads_parameter_place
                        && mutability.is_function_immutable(place, None)
                        && is_entry_parameter_length_load(
                            function,
                            inst_accesses,
                            base_view,
                            place,
                            existing,
                            is_hoisted_vreg,
                        );
                    if same_register_class(function, existing, destination_register)
                        && !inst_in_sorted_foreign_call_ops(foreign_call_ops, instruction)
                        && (preserves_exact_arithmetic_provenance(
                            function,
                            usage,
                            destination_register,
                            existing,
                        ) || entry_parameter_length_ok)
                    {
                        if virtual_registers.is_empty() {
                            virtual_registers.resize(
                                function.virtual_registers.len(),
                                PureCseVregSlot::default(),
                            );
                        }
                        virtual_registers[destination_register.0 as usize].substitution =
                            Some(existing);
                        *any_substituted = true;
                    } else {
                        available_words[word_pos].1 = destination_register;
                    }
                } else {
                    available_words.push((key, destination_register));
                }
            }
            continue;
        }

        if available_words.len() > active_start {
            invalidate_available_for_instruction(
                instruction,
                &function.memory_accesses,
                inst_accesses.of(instruction.id),
                mutability,
                available_words,
                active_start,
            );
        }
    }
}

/// True when `existing` is a verified entry-block `Load64 { byte_offset: 8 }`
/// (either hoisted by `hoist_entry_parameter_descriptor_loads` or already
/// present as an `InstructionResult` in `function.entry_block`) reading the
/// length word of an immutable `StructuralParameter` view descriptor `place`.
/// Independent fact-transport verification (`entry_lengths::collect_hoisted`
/// and `lengths::collect`) forwards repeated length observations of the same
/// immutable parameter descriptor to that entry load, so reusing it in exact
/// arithmetic preserves sound provenance without keeping redundant loop loads.
fn is_entry_parameter_length_load(
    function: &SelectedFunction,
    instruction_accesses: &InstructionAccessIndex,
    base_view: &[Option<(PlaceId, Option<LocalStorageSlotId>)>],
    place: PlaceId,
    existing: VirtualRegisterId,
    is_hoisted_vreg: &[bool],
) -> bool {
    let is_structural_parameter = function.virtual_registers.iter().any(|vreg| {
        matches!(
            vreg.origin,
            VirtualRegisterOrigin::StructuralParameter { place: param_place, .. }
                if param_place == place
        )
    });
    if !is_structural_parameter {
        return false;
    }
    if is_hoisted_vreg
        .get(existing.0 as usize)
        .copied()
        .unwrap_or(false)
    {
        return true;
    }
    if !matches!(
        function.virtual_register(existing).map(|vreg| vreg.origin),
        Some(VirtualRegisterOrigin::InstructionResult { .. })
    ) {
        return false;
    }
    let Some(entry) = function.block(function.entry_block) else {
        return false;
    };
    entry.instructions.iter().any(|inst| {
        let accesses = instruction_accesses.of(inst.id);
        matches!(
            inst.kind,
            SelectedInstructionKind::Load64 { byte_offset: 8 }
        ) && inst.operands.len() == 2
            && inst.operands[1].virtual_register == existing
            && !accesses.is_empty()
            && accesses
                .iter()
                .all(|&idx| function.memory_accesses[idx as usize].place == place)
            && base_view
                .get(inst.operands[0].virtual_register.0 as usize)
                .copied()
                .flatten()
                == Some((place, None))
    })
}
