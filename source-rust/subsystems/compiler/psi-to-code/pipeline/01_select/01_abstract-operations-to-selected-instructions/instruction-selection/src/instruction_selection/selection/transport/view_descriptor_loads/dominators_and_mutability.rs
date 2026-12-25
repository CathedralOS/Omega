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

#[derive(Default)]
pub(super) struct CfgDomScratch {
    id_to_idx: Vec<u32>,
    pred_counts: Vec<u32>,
    visited: Vec<bool>,
    postorder: Vec<u32>,
    rpo_num: Vec<u32>,
    stack: Vec<(u32, u32)>,
    dom_child_counts: Vec<u32>,
    worklist: Vec<u32>,
    seen_succ_stamp: Vec<u32>,
    seen_succ_epoch: u32,
}

impl CfgDominators {
    pub(super) fn block_count(&self) -> usize {
        self.idom.len()
    }

    pub(super) fn preds(&self, block_index: usize) -> &[u32] {
        if block_index + 1 >= self.pred_offsets.len() {
            return &[];
        }
        let start = self.pred_offsets[block_index] as usize;
        let end = self.pred_offsets[block_index + 1] as usize;
        &self.pred_targets[start..end]
    }

    pub(super) fn succs(&self, block_index: usize) -> &[u32] {
        if block_index + 1 >= self.succ_offsets.len() {
            return &[];
        }
        let start = self.succ_offsets[block_index] as usize;
        let end = self.succ_offsets[block_index + 1] as usize;
        &self.succ_targets[start..end]
    }

    pub(super) fn dom_children(&self, block_index: usize) -> &[u32] {
        if block_index + 1 >= self.dom_child_offsets.len() {
            return &[];
        }
        let start = self.dom_child_offsets[block_index] as usize;
        let end = self.dom_child_offsets[block_index + 1] as usize;
        &self.dom_child_targets[start..end]
    }

    pub(super) fn dominates(&self, ancestor: usize, node: usize) -> bool {
        if ancestor >= self.dom_tin.len() || node >= self.dom_tin.len() {
            return false;
        }
        let ancestor_in = self.dom_tin[ancestor];
        let node_in = self.dom_tin[node];
        ancestor_in != 0
            && node_in != 0
            && ancestor_in <= node_in
            && self.dom_tout[node] <= self.dom_tout[ancestor]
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
        let id_to_idx = &mut scratch.id_to_idx;
        id_to_idx.clear();
        id_to_idx.resize(max_block_id, NONE_BLOCK_IDX);
        let mut entry_idx = None;
        for (block_index, block) in function.blocks.iter().enumerate() {
            id_to_idx[block.id.0 as usize] = block_index as u32;
            if block.id == function.entry_block {
                entry_idx = Some(block_index);
            }
        }

        // Build flat CSR successor and predecessor tables alongside raw incoming
        // edge counts (including multi-edges) without per-block heap Vecs.
        let succ_offsets = &mut self.succ_offsets;
        succ_offsets.clear();
        succ_offsets.reserve(block_count + 1);
        succ_offsets.push(0u32);
        let succ_targets = &mut self.succ_targets;
        succ_targets.clear();
        let pred_counts = &mut scratch.pred_counts;
        pred_counts.clear();
        pred_counts.resize(block_count, 0u32);
        let edge_pred_counts = &mut self.edge_pred_counts;
        edge_pred_counts.clear();
        edge_pred_counts.resize(block_count, 0u32);
        let seen_succ_stamp = &mut scratch.seen_succ_stamp;
        let seen_succ_epoch = &mut scratch.seen_succ_epoch;
        for block in &function.blocks {
            let start = succ_targets.len();
            let mut block_epoch = 0u32;
            for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
                let target_u32 = id_to_idx
                    .get(succ.block.0 as usize)
                    .copied()
                    .unwrap_or(NONE_BLOCK_IDX);
                if target_u32 != NONE_BLOCK_IDX {
                    let target_index = target_u32 as usize;
                    edge_pred_counts[target_index] =
                        edge_pred_counts[target_index].saturating_add(1);
                    let deg = succ_targets.len() - start;
                    let is_dup = if deg <= 8 {
                        succ_targets[start..].contains(&target_u32)
                    } else {
                        if block_epoch == 0 {
                            if seen_succ_stamp.len() < block_count {
                                seen_succ_stamp.resize(block_count, 0);
                            }
                            *seen_succ_epoch = seen_succ_epoch.wrapping_add(1);
                            if *seen_succ_epoch == 0 {
                                seen_succ_stamp.fill(0);
                                *seen_succ_epoch = 1;
                            }
                            block_epoch = *seen_succ_epoch;
                            for &prev in &succ_targets[start..] {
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
                        succ_targets.push(target_u32);
                        pred_counts[target_index] = pred_counts[target_index].saturating_add(1);
                    }
                }
            }
            succ_offsets.push(succ_targets.len() as u32);
        }

        let pred_offsets = &mut self.pred_offsets;
        pred_offsets.clear();
        pred_offsets.resize(block_count + 1, 0u32);
        for block_index in 0..block_count {
            pred_offsets[block_index + 1] = pred_offsets[block_index] + pred_counts[block_index];
        }
        // Reuse `pred_counts` as write cursors for the CSR scatter.
        pred_counts.copy_from_slice(&pred_offsets[..block_count]);
        let pred_targets = &mut self.pred_targets;
        pred_targets.clear();
        pred_targets.resize(pred_offsets[block_count] as usize, 0u32);
        for source_index in 0..block_count {
            let start = succ_offsets[source_index] as usize;
            let end = succ_offsets[source_index + 1] as usize;
            for &target_u32 in &succ_targets[start..end] {
                let target_index = target_u32 as usize;
                let write_pos = pred_counts[target_index] as usize;
                pred_targets[write_pos] = source_index as u32;
                pred_counts[target_index] += 1;
            }
        }

        let Some(entry) = entry_idx else {
            self.entry_idx = None;
            self.entry_has_preds = false;
            self.has_any_loop = false;
            self.idom.clear();
            self.idom.resize(block_count, NONE_BLOCK_IDX);
            self.dom_child_offsets.clear();
            self.dom_child_targets.clear();
            self.dom_tin.clear();
            self.dom_tout.clear();
            self.in_loop.clear();
            self.in_loop.resize(block_count, false);
            return;
        };
        let entry_u32 = entry as u32;
        let entry_has_preds = pred_offsets[entry] < pred_offsets[entry + 1];

        // Iterative postorder DFS from entry to build RPO without deep recursion.
        let visited = &mut scratch.visited;
        visited.clear();
        visited.resize(block_count, false);
        let rpo = &mut scratch.postorder;
        rpo.clear();
        let stack = &mut scratch.stack;
        stack.clear();
        stack.push((entry_u32, 0));
        visited[entry] = true;
        while let Some((node_u32, next_edge)) = stack.pop() {
            let node = node_u32 as usize;
            let succ_start = succ_offsets[node] as usize;
            let succ_end = succ_offsets[node + 1] as usize;
            let next_pos = succ_start + next_edge as usize;
            if next_pos < succ_end {
                stack.push((node_u32, next_edge + 1));
                let target_u32 = succ_targets[next_pos];
                let target = target_u32 as usize;
                if !visited[target] {
                    visited[target] = true;
                    stack.push((target_u32, 0));
                }
            } else {
                rpo.push(node_u32);
            }
        }
        rpo.reverse();
        let rpo_num = &mut scratch.rpo_num;
        rpo_num.clear();
        rpo_num.resize(block_count, NONE_BLOCK_IDX);
        for (order, &node_u32) in rpo.iter().enumerate() {
            rpo_num[node_u32 as usize] = order as u32;
        }

        // Cooper-Harvey-Kennedy iterative immediate dominators.
        let idom = &mut self.idom;
        idom.clear();
        idom.resize(block_count, NONE_BLOCK_IDX);
        idom[entry] = entry_u32;
        if rpo.len() <= 1 {
            let in_loop = &mut self.in_loop;
            in_loop.clear();
            in_loop.resize(block_count, false);
            let entry_start = succ_offsets[entry] as usize;
            let entry_end = succ_offsets[entry + 1] as usize;
            let has_any_loop = succ_targets[entry_start..entry_end].contains(&entry_u32);
            if has_any_loop {
                in_loop[entry] = true;
            }
            self.dom_tin.clear();
            self.dom_tin.resize(block_count, 0u32);
            self.dom_tout.clear();
            self.dom_tout.resize(block_count, 0u32);
            self.dom_tin[entry] = 1;
            self.dom_tout[entry] = 1;
            self.entry_idx = Some(entry);
            self.entry_has_preds = entry_has_preds;
            self.has_any_loop = has_any_loop;
            self.dom_child_offsets.clear();
            self.dom_child_targets.clear();
            return;
        }
        let intersect = |mut a: u32, mut b: u32, idom: &[u32]| -> u32 {
            while a != b {
                while rpo_num[a as usize] > rpo_num[b as usize] {
                    a = idom[a as usize];
                }
                while rpo_num[b as usize] > rpo_num[a as usize] {
                    b = idom[b as usize];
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
                let pred_start = pred_offsets[b] as usize;
                let pred_end = pred_offsets[b + 1] as usize;
                for &p in &pred_targets[pred_start..pred_end] {
                    if idom[p as usize] != NONE_BLOCK_IDX {
                        new_idom = if new_idom == NONE_BLOCK_IDX {
                            p
                        } else {
                            intersect(p, new_idom, idom)
                        };
                    }
                }
                if new_idom != NONE_BLOCK_IDX && idom[b] != new_idom {
                    idom[b] = new_idom;
                    changed = true;
                }
            }
        }

        let dom_child_counts = &mut scratch.dom_child_counts;
        dom_child_counts.clear();
        dom_child_counts.resize(block_count, 0u32);
        for (block_index, &dom) in idom.iter().enumerate() {
            if block_index != entry && dom != NONE_BLOCK_IDX {
                dom_child_counts[dom as usize] += 1;
            }
        }
        let dom_child_offsets = &mut self.dom_child_offsets;
        dom_child_offsets.clear();
        dom_child_offsets.resize(block_count + 1, 0u32);
        for block_index in 0..block_count {
            dom_child_offsets[block_index + 1] =
                dom_child_offsets[block_index] + dom_child_counts[block_index];
        }
        dom_child_counts.copy_from_slice(&dom_child_offsets[..block_count]);
        let dom_child_targets = &mut self.dom_child_targets;
        dom_child_targets.clear();
        dom_child_targets.resize(dom_child_offsets[block_count] as usize, 0u32);
        for (block_index, &dom) in idom.iter().enumerate() {
            if block_index != entry && dom != NONE_BLOCK_IDX {
                let dom_idx = dom as usize;
                let write_pos = dom_child_counts[dom_idx] as usize;
                dom_child_targets[write_pos] = block_index as u32;
                dom_child_counts[dom_idx] += 1;
            }
        }

        self.dom_tin.clear();
        self.dom_tin.resize(block_count, 0u32);
        self.dom_tout.clear();
        self.dom_tout.resize(block_count, 0u32);
        if entry < block_count {
            let mut timer = 0u32;
            stack.clear();
            stack.push((entry_u32, 0));
            while let Some((node_u32, next_child)) = stack.pop() {
                let node = node_u32 as usize;
                if next_child == 0 {
                    timer += 1;
                    self.dom_tin[node] = timer;
                }
                let child_start = dom_child_offsets.get(node).copied().unwrap_or(0) as usize;
                let child_end = dom_child_offsets.get(node + 1).copied().unwrap_or(0) as usize;
                let next_pos = child_start + next_child as usize;
                if next_pos < child_end {
                    stack.push((node_u32, next_child + 1));
                    let child = dom_child_targets[next_pos];
                    stack.push((child, 0));
                } else {
                    self.dom_tout[node] = timer;
                }
            }
        }

        // Mark blocks belonging to any natural loop (edge `u -> h` where `h` dominates `u`).
        let dom_tin = &self.dom_tin;
        let dom_tout = &self.dom_tout;
        let dominates = |ancestor: usize, node: usize| -> bool {
            let ancestor_in = dom_tin[ancestor];
            let node_in = dom_tin[node];
            ancestor_in != 0
                && node_in != 0
                && ancestor_in <= node_in
                && dom_tout[node] <= dom_tout[ancestor]
        };

        let in_loop = &mut self.in_loop;
        in_loop.clear();
        in_loop.resize(block_count, false);
        let mut has_any_loop = false;
        let worklist = &mut scratch.worklist;
        worklist.clear();
        for u in 0..block_count {
            if idom[u] == NONE_BLOCK_IDX {
                continue;
            }
            let succ_start = succ_offsets[u] as usize;
            let succ_end = succ_offsets[u + 1] as usize;
            for &h_u32 in &succ_targets[succ_start..succ_end] {
                let h = h_u32 as usize;
                if rpo_num[h] <= rpo_num[u] && dominates(h, u) {
                    has_any_loop = true;
                    in_loop[h] = true;
                    if !in_loop[u] {
                        in_loop[u] = true;
                        worklist.push(u as u32);
                    }
                    while let Some(curr_u32) = worklist.pop() {
                        let curr = curr_u32 as usize;
                        let pred_start = pred_offsets[curr] as usize;
                        let pred_end = pred_offsets[curr + 1] as usize;
                        for &p_u32 in &pred_targets[pred_start..pred_end] {
                            let p = p_u32 as usize;
                            if idom[p] != NONE_BLOCK_IDX && !in_loop[p] {
                                in_loop[p] = true;
                                worklist.push(p_u32);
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
        inst_accesses: &InstructionAccessIndex,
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
                    inst_accesses.of(inst.id),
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
        inst: &SelectedInstruction,
        all_accesses: &[SelectedMemoryAccess],
        indices: &[u32],
    ) {
        if is_non_writing_instruction(inst.kind) {
            return;
        }
        if is_internal_omega_call(inst.kind) {
            self.has_any_call = true;
            return;
        }
        if !is_plain_store_with_explicit_writes(inst.kind, all_accesses, indices) {
            self.has_opaque_write = true;
            if inst.kind.call_target().is_some()
                || matches!(
                    inst.kind,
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
                    if matches!(inst.kind, SelectedInstructionKind::Store { .. }) => {}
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
    inst_accesses: &InstructionAccessIndex,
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
    let mut entry_params: Vec<(PlaceId, VirtualRegisterId)> = Vec::new();
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::StructuralParameter { place, .. } = vreg.origin
            && view_places.binary_search(&place).is_ok()
            && usage.is_ssa_value(vreg.id)
            && mutability.is_function_immutable(place, None)
            && !entry_params.iter().any(|&(p, _)| p == place)
        {
            entry_params.push((place, vreg.id));
        }
    }
    if entry_params.is_empty() {
        return Vec::new();
    }
    if entry_params.len() > 1 && !entry_params.is_sorted_by_key(|&(place, _)| place) {
        entry_params.sort_unstable_by_key(|&(place, _)| place);
    }

    // Parallel table indexed by `(param_idx * 2 + word_slot)` where `word_slot` is 0 for offset 0 and 1 for offset 8.
    let mut candidates: Vec<Option<HoistCandidate>> = vec![None; entry_params.len() * 2];
    for (block_idx, block) in function.blocks.iter().enumerate() {
        let is_entry = block_idx == entry_idx;
        let is_loop = cfg.in_loop[block_idx];
        for inst in &block.instructions {
            if let SelectedInstructionKind::Load64 {
                byte_offset: offset @ (0 | 8),
            } = inst.kind
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty()
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Def
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[1].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && inst.operands[1].tied_to.is_none()
                && !inst.operands[0].early_clobber
                && !inst.operands[1].early_clobber
            {
                let base = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                if !is_entry_fixed(function, dst)
                    && usage.is_ssa_value(dst)
                    && !usage.has_tied_use(dst)
                    && !usage.has_fixed_operand(dst)
                    && usage.uses_of(dst) > 0
                    && let Some((place, None)) = base_view.get(base.0 as usize).copied().flatten()
                    && let Ok(param_idx) = entry_params.binary_search_by_key(&place, |&(p, _)| p)
                    && is_any_view_descriptor_read(
                        &function.memory_accesses,
                        inst_accesses.of(inst.id),
                        view_places,
                        offset,
                    )
                    && let Some(dst_vreg) = function.virtual_registers.get(dst.0 as usize)
                {
                    let word_slot = usize::from(offset == 8);
                    let slot_idx = param_idx * 2 + word_slot;
                    let entry = candidates[slot_idx].get_or_insert_with(|| HoistCandidate {
                        already_in_entry: false,
                        distinct_blocks: 0,
                        last_block_idx: None,
                        in_loop: false,
                        constraint: inst.constraint,
                        dst_vreg: dst_vreg.clone(),
                    });
                    if is_entry {
                        entry.already_in_entry = true;
                    }
                    if entry.last_block_idx != Some(block_idx) {
                        entry.distinct_blocks += 1;
                        entry.last_block_idx = Some(block_idx);
                    }
                    entry.in_loop |= is_loop;
                }
            }
        }
    }

    let mut to_hoist: Vec<(PlaceId, u32, VirtualRegisterId, HoistCandidate)> = Vec::new();
    for (param_idx, &(place, param_reg)) in entry_params.iter().enumerate() {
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
        .map(|inst| inst.id.0)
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
        let param_class = param_vreg.class;
        let Ok(vreg_idx) = u32::try_from(contracts.virtual_registers.len()) else {
            break;
        };
        let inst_id = SelectedInstructionId(next_inst_id);
        let Some(next_id) = next_inst_id.checked_add(1) else {
            break;
        };
        next_inst_id = next_id;

        let hoisted_reg = VirtualRegisterId(vreg_idx);
        contracts.virtual_registers.push(VirtualRegister {
            id: hoisted_reg,
            scalar_type: candidate.dst_vreg.scalar_type,
            class: candidate.dst_vreg.class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: inst_id,
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        hoisted_insts.push(SelectedInstruction {
            id: inst_id,
            kind: SelectedInstructionKind::Load64 {
                byte_offset: offset,
            },
            constraint: candidate.constraint,
            operands: (vec![
                SelectedOperand {
                    operand: 0,
                    virtual_register: param_reg,
                    class: param_class,
                    access: RegisterOperandAccess::Use,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                SelectedOperand {
                    operand: 1,
                    virtual_register: hoisted_reg,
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
            instruction: inst_id,
            origin: SelectedMemoryAccessOrigin::Block(entry_source_block),
            place,
            byte_offset: offset,
            byte_count: 8,
            role: SelectedMemoryAccessRole::ReadPlace,
        });
        hoisted_vregs.push(hoisted_reg);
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

#[allow(clippy::too_many_arguments)]
pub(super) fn reuse_in_dom_tree(
    block_idx: usize,
    function: &SelectedFunction,
    inst_accesses: &InstructionAccessIndex,
    usage: &RegisterUsage,
    base_view: &[Option<(PlaceId, Option<LocalStorageSlotId>)>],
    view_places: &[PlaceId],
    cfg: &CfgDominators,
    mutability: &DescriptorMutability,
    foreign_call_ops: &[semantic_vocabulary::OperationId],
    is_hoisted_vreg: &[bool],
    exact_arithmetic_operands: &[bool],
    available_words: &mut Vec<(DescriptorWordKey, VirtualRegisterId)>,
    dom_pool: &mut Vec<(DescriptorWordKey, VirtualRegisterId)>,
    visited: &mut [bool],
    substitutions: &mut Vec<Option<VirtualRegisterId>>,
    any_substituted: &mut bool,
) {
    visited[block_idx] = true;
    reuse_in_block(
        block_idx,
        function,
        inst_accesses,
        usage,
        base_view,
        view_places,
        mutability,
        foreign_call_ops,
        is_hoisted_vreg,
        exact_arithmetic_operands,
        available_words,
        substitutions,
        any_substituted,
    );

    let children = cfg.dom_children(block_idx);
    if children.is_empty() {
        return;
    }

    // Only function-wide immutable descriptor words survive across arbitrary
    // CFG paths between a dominator and its dominated children.
    available_words
        .retain(|&((place, slot_opt, _), _)| mutability.is_function_immutable(place, slot_opt));

    if children.len() == 1 {
        reuse_in_dom_tree(
            children[0] as usize,
            function,
            inst_accesses,
            usage,
            base_view,
            view_places,
            cfg,
            mutability,
            foreign_call_ops,
            is_hoisted_vreg,
            exact_arithmetic_operands,
            available_words,
            dom_pool,
            visited,
            substitutions,
            any_substituted,
        );
        return;
    }

    let pool_base = dom_pool.len();
    dom_pool.extend_from_slice(available_words);
    let pool_end = dom_pool.len();
    for &child_idx in children {
        available_words.clear();
        available_words.extend_from_slice(&dom_pool[pool_base..pool_end]);
        reuse_in_dom_tree(
            child_idx as usize,
            function,
            inst_accesses,
            usage,
            base_view,
            view_places,
            cfg,
            mutability,
            foreign_call_ops,
            is_hoisted_vreg,
            exact_arithmetic_operands,
            available_words,
            dom_pool,
            visited,
            substitutions,
            any_substituted,
        );
    }
    dom_pool.truncate(pool_base);
}

pub(super) fn reuse_in_block(
    block_idx: usize,
    function: &SelectedFunction,
    inst_accesses: &InstructionAccessIndex,
    usage: &RegisterUsage,
    base_view: &[Option<(PlaceId, Option<LocalStorageSlotId>)>],
    view_places: &[PlaceId],
    mutability: &DescriptorMutability,
    foreign_call_ops: &[semantic_vocabulary::OperationId],
    is_hoisted_vreg: &[bool],
    exact_arithmetic_operands: &[bool],
    available_words: &mut Vec<(DescriptorWordKey, VirtualRegisterId)>,
    substitutions: &mut Vec<Option<VirtualRegisterId>>,
    any_substituted: &mut bool,
) {
    let block = &function.blocks[block_idx];
    for inst in &block.instructions {
        if let SelectedInstructionKind::Load64 {
            byte_offset: offset @ (0 | 8),
        } = inst.kind
            && inst.clobbers.is_empty()
            && inst.implicit_defs.is_empty()
            && inst.implicit_uses.is_empty()
            && inst.operands.len() == 2
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Def
            && inst.operands[0].fixed_view.is_none()
            && inst.operands[1].fixed_view.is_none()
            && inst.operands[0].tied_to.is_none()
            && inst.operands[1].tied_to.is_none()
            && !inst.operands[0].early_clobber
            && !inst.operands[1].early_clobber
        {
            let base = inst.operands[0].virtual_register;
            let dst = inst.operands[1].virtual_register;
            let hoisted = is_hoisted_vreg
                .get(dst.0 as usize)
                .copied()
                .unwrap_or(false);
            if !is_entry_fixed(function, dst)
                && usage.is_ssa_value(dst)
                && !usage.has_tied_use(dst)
                && !usage.has_fixed_operand(dst)
                && (usage.uses_of(dst) > 0 || hoisted)
                && let Some((place, slot_opt)) = base_view.get(base.0 as usize).copied().flatten()
                && is_any_view_descriptor_read(
                    &function.memory_accesses,
                    inst_accesses.of(inst.id),
                    view_places,
                    offset,
                )
            {
                let key = (place, slot_opt, offset);
                if let Some(word_pos) = available_words.iter().position(|&(k, _)| k == key) {
                    let existing = available_words[word_pos].1;
                    let inst_reads_parameter_place = {
                        let accesses = inst_accesses.of(inst.id);
                        !accesses.is_empty()
                            && accesses
                                .iter()
                                .all(|&idx| function.memory_accesses[idx as usize].place == place)
                    };
                    let entry_parameter_length_ok = slot_opt.is_none()
                        && offset == 8
                        && inst_reads_parameter_place
                        && mutability.is_function_immutable(place, None)
                        && is_entry_parameter_length_load(
                            function,
                            inst_accesses,
                            base_view,
                            place,
                            existing,
                            is_hoisted_vreg,
                        );
                    if same_register_class(function, existing, dst)
                        && !inst_in_sorted_foreign_call_ops(foreign_call_ops, inst)
                        && (preserves_exact_arithmetic_provenance(
                            function,
                            exact_arithmetic_operands,
                            dst,
                            existing,
                        ) || entry_parameter_length_ok)
                    {
                        if substitutions.is_empty() {
                            substitutions.resize(function.virtual_registers.len(), None);
                        }
                        substitutions[dst.0 as usize] = Some(existing);
                        *any_substituted = true;
                    } else {
                        available_words[word_pos].1 = dst;
                    }
                } else {
                    available_words.push((key, dst));
                }
            }
            continue;
        }

        if !available_words.is_empty() {
            invalidate_available_for_instruction(
                inst,
                &function.memory_accesses,
                inst_accesses.of(inst.id),
                mutability,
                available_words,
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
    inst_accesses: &InstructionAccessIndex,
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
        let accesses = inst_accesses.of(inst.id);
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
