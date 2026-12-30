//! Pre-conflict widened dominator-preorder tree-scan register allocator.
//!
//! Runs BEFORE `PreparedConflicts`, `PreparedAffinities`, `PreparedConsecutiveTuples`,
//! and `compute_loop_depths_into` directly over `AllocationDomain`s and
//! `SelectedFunction::blocks` (zero `SelSlab` copy, zero bidirectional CSR build).
//!
//! Handles entry parameters (`entry_fixed_view`), operand `fixed_view` constraints,
//! `UseDef`, `tied_pairs`, and `BlockParameter`/`edge_transfers` by precoloring all
//! singleton candidate domains first, masking their exact physical footprint overlaps
//! via `CachedPhysicalConflicts`, propagating one-way forward interference edges in
//! dominator preorder, and applying `PreservationPreference` + copy-affinity hints.
//! Falls back cleanly to `mrv_allocator` + runtime spill recovery strictly when
//! register pressure, non-chordal overflow, early clobbers, or consecutive tuples
//! require the full conflict graph.

use super::super::prepared_conflicts::CachedPhysicalConflicts;
use super::*;

#[derive(Default)]
pub(crate) struct TreeScan {
    nodes: Vec<Node>,
    predecessors: Vec<(usize, usize)>,
    stack: Vec<(usize, bool)>,
    order: Vec<usize>,
    uncolored_keys: Vec<(usize, u32, u32)>,
    rank_of: Vec<u32>,
    viable: Vec<RegisterMask>,
    hint_mask: Vec<RegisterMask>,
    entry_masks: Vec<RegisterMask>,
    stolen_mask: Vec<RegisterMask>,
    entry_pending: Vec<usize>,
    fwd_copy_head: Vec<u32>,
    fwd_copy_edges: Vec<(u32, u32)>,
    edge_offsets: Vec<u32>,
    edge_cursors: Vec<u32>,
    edge_targets: Vec<u32>,
    copy_head: Vec<u32>,
    copy_edges: Vec<(u32, u32)>,
    domain_homes: Vec<Option<RegisterViewId>>,
    vreg_homes: Vec<Option<RegisterViewId>>,
}

#[derive(Default, Clone, Copy)]
struct Node {
    seen: bool,
    rank: usize,
    parent: Option<usize>,
    child: Option<usize>,
    sibling: Option<usize>,
    enter: usize,
    exit: usize,
}

impl TreeScan {
    pub(crate) fn clear(&mut self) {
        self.nodes.clear();
        self.order.clear();
        self.stack.clear();
        self.predecessors.clear();
        self.uncolored_keys.clear();
        self.rank_of.clear();
        self.viable.clear();
        self.hint_mask.clear();
        self.entry_masks.clear();
        self.stolen_mask.clear();
        self.entry_pending.clear();
        self.fwd_copy_head.clear();
        self.fwd_copy_edges.clear();
        self.edge_offsets.clear();
        self.edge_cursors.clear();
        self.edge_targets.clear();
        self.copy_head.clear();
        self.copy_edges.clear();
        self.domain_homes.clear();
        self.vreg_homes.clear();
    }

    #[cfg(test)]
    #[inline]
    pub(super) fn entry_view(&self, domain: usize) -> Option<RegisterViewId> {
        let mask = *self.entry_masks.get(domain)?;
        mask.is_power_of_two()
            .then(|| RegisterViewId(mask.trailing_zeros() as u16))
    }

    pub(crate) fn retained_bytes(&self) -> usize {
        self.nodes.capacity() * size_of::<Node>()
            + (self.order.capacity()
                + 2 * self.predecessors.capacity()
                + self.entry_pending.capacity())
                * size_of::<usize>()
            + self.stack.capacity() * size_of::<(usize, bool)>()
            + self.uncolored_keys.capacity() * size_of::<(usize, u32, u32)>()
            + (self.rank_of.capacity()
                + self.edge_offsets.capacity()
                + self.edge_cursors.capacity()
                + self.edge_targets.capacity()
                + self.copy_head.capacity()
                + self.fwd_copy_head.capacity())
                * size_of::<u32>()
            + (self.copy_edges.capacity() + self.fwd_copy_edges.capacity())
                * size_of::<(u32, u32)>()
            + (self.viable.capacity()
                + self.hint_mask.capacity()
                + self.entry_masks.capacity()
                + self.stolen_mask.capacity())
                * size_of::<RegisterMask>()
            + (self.domain_homes.capacity() + self.vreg_homes.capacity())
                * size_of::<Option<RegisterViewId>>()
    }

    fn dominators(&mut self, selected: &SelectedFunction, entry: usize) -> Option<()> {
        let count = selected.blocks.len();
        if count == 0 || entry >= count {
            return None;
        }
        self.nodes.clear();
        self.nodes.resize(count, Node::default());
        self.predecessors.clear();
        self.stack.clear();
        self.order.clear();
        self.stack.push((entry, false));
        while let Some((block, done)) = self.stack.pop() {
            if done {
                self.order.push(block);
                continue;
            }
            let node = self.nodes.get_mut(block)?;
            if node.seen {
                continue;
            }
            node.seen = true;
            self.stack.push((block, true));
            let row = selected.blocks.get(block)?;
            if row.id.0 as usize != block {
                return None;
            }
            for edge in &*selected_instructions::terminator_successors(&row.terminator) {
                let target = edge.block.0 as usize;
                if target >= count {
                    return None;
                }
                self.predecessors.push((target, block));
                self.stack.push((target, false));
            }
        }
        if self.order.len() != count {
            return None;
        }
        self.order.reverse();
        self.predecessors.sort_unstable();
        for (rank, &block) in self.order.iter().enumerate() {
            self.nodes[block].rank = rank;
        }
        self.nodes[entry].parent = Some(entry);
        // Cooper-Harvey-Kennedy intersection climbs strictly decreasing RPO ranks.
        loop {
            let mut changed = false;
            for &block in &self.order[1..] {
                let first = self.predecessors.partition_point(|row| row.0 < block);
                let mut parent: Option<usize> = None;
                for &(target, mut right) in &self.predecessors[first..] {
                    if target != block {
                        break;
                    }
                    if self.nodes[right].parent.is_none() {
                        continue;
                    }
                    if let Some(mut left) = parent {
                        while left != right {
                            if self.nodes[left].rank > self.nodes[right].rank {
                                left = self.nodes[left].parent?;
                            } else {
                                right = self.nodes[right].parent?;
                            }
                        }
                    }
                    parent = Some(right);
                }
                parent?;
                if self.nodes[block].parent != parent {
                    self.nodes[block].parent = parent;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for &block in self.order[1..].iter().rev() {
            let parent = self.nodes[block].parent?;
            self.nodes[block].sibling = self.nodes[parent].child;
            self.nodes[parent].child = Some(block);
        }
        self.stack.push((entry, false));
        let mut clock = 0;
        while let Some((block, done)) = self.stack.pop() {
            let node = &mut self.nodes[block];
            if done {
                node.exit = clock;
                continue;
            }
            node.enter = clock;
            clock += 1;
            if let Some(sibling) = node.sibling {
                self.stack.push((sibling, false));
            }
            self.stack.push((block, true));
            if let Some(child) = node.child {
                self.stack.push((child, false));
            }
        }
        Some(())
    }

    pub(super) fn allocate(
        &mut self,
        inputs: PlacementInputs<'_>,
        domains: &[AllocationDomain],
        domain_of: &[u32],
    ) -> Option<FunctionRegisterHomes> {
        let selected = inputs.selected?;
        let ranges = inputs.ranges;
        let domain_count = domains.len();
        if domain_count == 0
            || !ranges.early_clobbers.is_empty()
            || !ranges.consecutive_tuples.is_empty()
        {
            return None;
        }
        let cached_conflicts = CachedPhysicalConflicts::for_model(inputs.physical)?;

        // Every domain's candidates must fit in the 256-bit inline `RegisterMask`.
        for domain in domains {
            if !domain.candidates.is_empty() || domain.candidates_mask == RegisterMask::EMPTY {
                return None;
            }
        }

        // Verify fixed constraints agree with `domain.candidates_mask` (always true
        // for real `FunctionAllocationLegality`; guards synthetic unit fixtures).
        if !ranges.virtual_fixed_constraints.is_empty() {
            for vrange in &ranges.virtual_registers {
                let fixed = ranges.fixed_constraints(vrange);
                if fixed.is_empty() {
                    continue;
                }
                let dom_idx = domain_of
                    .get(vrange.virtual_register.0 as usize)
                    .copied()
                    .unwrap_or(u32::MAX);
                if dom_idx == u32::MAX {
                    continue;
                }
                let mask = domains[dom_idx as usize].candidates_mask;
                for fc in fixed {
                    let view_idx = usize::from(fc.view.0);
                    if view_idx >= RegisterMask::CAPACITY || mask != RegisterMask::bit(view_idx) {
                        return None;
                    }
                }
            }
        }

        let preference = PreservationPreference::for_convention(
            inputs.physical,
            inputs.callee_saved,
            inputs.avoid_mask,
            inputs.avoid_views,
        );

        let block_count = selected.blocks.len();
        let has_multi_block_dom = block_count > 1
            && ranges.block_domains.len() == block_count
            && ranges
                .block_domains
                .iter()
                .zip(selected.blocks.iter())
                .enumerate()
                .all(|(index, (domain, block))| {
                    domain.block.0 as usize == index
                        && block.id.0 as usize == index
                        && domain.start < domain.end
                });
        let use_dominators = has_multi_block_dom
            && self
                .dominators(selected, selected.entry_block.0 as usize)
                .is_some();

        // Step 1: Precolor all singleton-candidate domains (entry parameters with
        // `entry_fixed_view`, operand `fixed_view` constraints, single-view spans)
        // and collect remaining uncolored domains in dominator preorder.
        self.viable.clear();
        self.viable.reserve(domain_count);
        self.domain_homes.clear();
        self.domain_homes.resize(domain_count, None);
        self.rank_of.clear();
        self.rank_of.resize(domain_count, 0);
        self.uncolored_keys.clear();

        let mut precolored_count = 0u32;
        let mut used_preserved_mask = RegisterMask::EMPTY;
        for (domain_index, domain) in domains.iter().enumerate() {
            let mask = domain.candidates_mask;
            self.viable.push(mask);
            if mask.is_power_of_two() {
                let view = RegisterViewId(mask.trailing_zeros() as u16);
                self.domain_homes[domain_index] = Some(view);
                self.rank_of[domain_index] = precolored_count;
                precolored_count += 1;
                used_preserved_mask |= preference.aliases_of(view);
            } else {
                let dom_enter = if use_dominators {
                    let block = ranges
                        .block_domains
                        .partition_point(|row| row.end <= domain.first_point);
                    self.nodes.get(block).map_or(usize::MAX, |node| node.enter)
                } else {
                    0
                };
                self.uncolored_keys
                    .push((dom_enter, domain.first_point.0, domain_index as u32));
            }
        }

        if self.uncolored_keys.len() > 1 && !self.uncolored_keys.is_sorted() {
            self.uncolored_keys.sort_unstable();
        }
        for (position, &(_, _, domain_index)) in self.uncolored_keys.iter().enumerate() {
            self.rank_of[domain_index as usize] = precolored_count + position as u32;
        }

        // Step 2: Scan `ranges.interference` directly (no `PreparedConflicts` CSR):
        //   - Precolored vs precolored: check disjoint physical footprints.
        //   - Precolored vs uncolored: immediately mask out overlapping views.
        //   - Uncolored vs uncolored: record ONE forward edge `earlier_rank -> later_rank`
        //     (duplicates are idempotent under bitmask AND, so zero sort/dedup needed).
        let has_uncolored = !self.uncolored_keys.is_empty();
        self.edge_offsets.clear();
        let mut total_forward_edges = 0u32;
        if has_uncolored {
            self.edge_offsets.resize(domain_count + 1, 0);
        }
        for (lower, higher_ids) in ranges.interference.runs() {
            let left = domain_of.get(lower.0 as usize).copied().unwrap_or(u32::MAX);
            if left == u32::MAX {
                continue;
            }
            let left_idx = left as usize;
            let left_home = self.domain_homes[left_idx];
            let left_conflict = left_home.map(|view| cached_conflicts.interference_mask(view));
            let left_rank = self.rank_of[left_idx];
            for &higher in higher_ids {
                let right = domain_of
                    .get(higher.0 as usize)
                    .copied()
                    .unwrap_or(u32::MAX);
                if right == u32::MAX || right == left {
                    continue;
                }
                let right_idx = right as usize;
                let right_home = self.domain_homes[right_idx];
                match (left_conflict, right_home) {
                    (Some(conflict), Some(rv)) => {
                        if conflict.contains(usize::from(rv.0)) {
                            return None;
                        }
                    }
                    (Some(conflict), None) => {
                        let remaining = self.viable[right_idx] & !conflict;
                        if remaining == RegisterMask::EMPTY {
                            return None;
                        }
                        self.viable[right_idx] = remaining;
                    }
                    (None, Some(rv)) => {
                        let remaining =
                            self.viable[left_idx] & !cached_conflicts.interference_mask(rv);
                        if remaining == RegisterMask::EMPTY {
                            return None;
                        }
                        self.viable[left_idx] = remaining;
                    }
                    (None, None) => {
                        let earlier = if left_rank < self.rank_of[right_idx] {
                            left_idx
                        } else {
                            right_idx
                        };
                        self.edge_offsets[earlier + 1] += 1;
                        total_forward_edges += 1;
                    }
                }
            }
        }

        if total_forward_edges > 0 {
            for index in 0..domain_count {
                self.edge_offsets[index + 1] += self.edge_offsets[index];
            }
            self.edge_cursors.clear();
            self.edge_cursors
                .extend_from_slice(&self.edge_offsets[..domain_count]);
            self.edge_targets.clear();
            self.edge_targets.resize(total_forward_edges as usize, 0);
            for (lower, higher_ids) in ranges.interference.runs() {
                let left = domain_of.get(lower.0 as usize).copied().unwrap_or(u32::MAX);
                if left == u32::MAX || self.domain_homes[left as usize].is_some() {
                    continue;
                }
                let left_idx = left as usize;
                let left_rank = self.rank_of[left_idx];
                for &higher in higher_ids {
                    let right = domain_of
                        .get(higher.0 as usize)
                        .copied()
                        .unwrap_or(u32::MAX);
                    if right == u32::MAX
                        || right == left
                        || self.domain_homes[right as usize].is_some()
                    {
                        continue;
                    }
                    let right_idx = right as usize;
                    let (earlier, later) = if left_rank < self.rank_of[right_idx] {
                        (left_idx, right)
                    } else {
                        (right_idx, left)
                    };
                    let slot = self.edge_cursors[earlier] as usize;
                    self.edge_targets[slot] = later;
                    self.edge_cursors[earlier] = (slot + 1) as u32;
                }
            }
        }

        // Step 3: Lightweight copy-affinity hints + incoming entry-argument
        // propagation (matching `PreparedAffinities::prefer_entry_arguments`
        // without building `PreparedConflicts` or `PreparedAffinities` CSR).
        self.hint_mask.clear();
        self.entry_masks.clear();
        self.stolen_mask.clear();
        self.entry_pending.clear();
        self.fwd_copy_head.clear();
        self.fwd_copy_edges.clear();
        self.copy_head.clear();
        self.copy_edges.clear();
        let has_entry_fixed = has_uncolored
            && !ranges.copy_affinities.is_empty()
            && selected
                .virtual_registers
                .iter()
                .any(|register| register.entry_fixed_view.is_some());
        if has_uncolored && !ranges.copy_affinities.is_empty() {
            self.hint_mask.resize(domain_count, RegisterMask::EMPTY);
            self.copy_head.resize(domain_count, u32::MAX);
            if has_entry_fixed {
                self.fwd_copy_head.resize(domain_count, u32::MAX);
            }
            for copy in &ranges.copy_affinities {
                let src = domain_of
                    .get(copy.source.0 as usize)
                    .copied()
                    .unwrap_or(u32::MAX);
                let dst = domain_of
                    .get(copy.destination.0 as usize)
                    .copied()
                    .unwrap_or(u32::MAX);
                if src == u32::MAX || dst == u32::MAX || src == dst {
                    continue;
                }
                let src_idx = src as usize;
                let dst_idx = dst as usize;
                if has_entry_fixed {
                    let fwd_idx = self.fwd_copy_edges.len() as u32;
                    self.fwd_copy_edges.push((dst, self.fwd_copy_head[src_idx]));
                    self.fwd_copy_head[src_idx] = fwd_idx;
                }
                match (self.domain_homes[src_idx], self.domain_homes[dst_idx]) {
                    (Some(sv), None) => {
                        let bit = usize::from(sv.0);
                        if !inputs.avoid_mask.contains(bit) {
                            self.hint_mask[dst_idx].set(bit);
                        }
                    }
                    (None, Some(dv)) => {
                        let bit = usize::from(dv.0);
                        if !inputs.avoid_mask.contains(bit) {
                            self.hint_mask[src_idx].set(bit);
                        }
                    }
                    (None, None) => {
                        let (earlier, later) = if self.rank_of[src_idx] < self.rank_of[dst_idx] {
                            (src_idx, dst)
                        } else {
                            (dst_idx, src)
                        };
                        let edge_idx = self.copy_edges.len() as u32;
                        self.copy_edges.push((later, self.copy_head[earlier]));
                        self.copy_head[earlier] = edge_idx;
                    }
                    (Some(_), Some(_)) => {}
                }
            }

            if has_entry_fixed {
                for register in &selected.virtual_registers {
                    let Some(view) = register.entry_fixed_view else {
                        continue;
                    };
                    let Some(&source_raw) = domain_of.get(register.id.0 as usize) else {
                        continue;
                    };
                    let source = source_raw as usize;
                    let view_index = usize::from(view.0);
                    if source >= domain_count
                        || view_index >= RegisterMask::CAPACITY
                        || inputs.avoid_mask.contains(view_index)
                        || !domains[source].candidates_mask.contains(view_index)
                    {
                        continue;
                    }
                    let bit = RegisterMask::bit(view_index);
                    if self.entry_masks.is_empty() {
                        self.entry_masks.resize(domain_count, RegisterMask::EMPTY);
                    }
                    if self.entry_masks[source] & bit != RegisterMask::EMPTY {
                        continue;
                    }
                    self.entry_masks[source] |= bit;
                    if self.fwd_copy_head[source] == u32::MAX {
                        continue;
                    }
                    self.entry_pending.push(source);
                    while let Some(current) = self.entry_pending.pop() {
                        let mut edge = self.fwd_copy_head[current];
                        while edge != u32::MAX {
                            let (next_u32, next_edge) = self.fwd_copy_edges[edge as usize];
                            edge = next_edge;
                            let next = next_u32 as usize;
                            if self.entry_masks[next] & bit != RegisterMask::EMPTY
                                || domains[next].candidates_mask & bit == RegisterMask::EMPTY
                            {
                                continue;
                            }
                            let blocked_by_interference =
                                match (self.domain_homes[current], self.domain_homes[next]) {
                                    (Some(_), None) => {
                                        self.viable[next] & bit == RegisterMask::EMPTY
                                    }
                                    (None, Some(_)) => {
                                        self.viable[current] & bit == RegisterMask::EMPTY
                                    }
                                    (Some(_), Some(_)) => false,
                                    (None, None) => {
                                        if total_forward_edges == 0 {
                                            false
                                        } else {
                                            let (earlier, later) =
                                                if self.rank_of[current] < self.rank_of[next] {
                                                    (current, next_u32)
                                                } else {
                                                    (next, current as u32)
                                                };
                                            let start = self.edge_offsets[earlier] as usize;
                                            let end = self.edge_offsets[earlier + 1] as usize;
                                            self.edge_targets[start..end].contains(&later)
                                        }
                                    }
                                };
                            if !blocked_by_interference {
                                self.entry_masks[next] |= bit;
                                self.entry_pending.push(next);
                            }
                        }
                    }
                }
                if !self.entry_masks.is_empty() && total_forward_edges > 0 {
                    self.stolen_mask.resize(domain_count, RegisterMask::EMPTY);
                    for earlier in 0..domain_count {
                        let start = self.edge_offsets[earlier] as usize;
                        let end = self.edge_offsets[earlier + 1] as usize;
                        if start == end {
                            continue;
                        }
                        let earlier_entry = self.entry_masks[earlier];
                        let earlier_conflict = earlier_entry.is_power_of_two().then(|| {
                            cached_conflicts.interference_mask(RegisterViewId(
                                earlier_entry.trailing_zeros() as u16,
                            ))
                        });
                        for &later_u32 in &self.edge_targets[start..end] {
                            let later = later_u32 as usize;
                            if let Some(conflict) = earlier_conflict {
                                self.stolen_mask[later] |= conflict;
                            }
                            let later_entry = self.entry_masks[later];
                            if later_entry.is_power_of_two() {
                                let conflict = cached_conflicts.interference_mask(RegisterViewId(
                                    later_entry.trailing_zeros() as u16,
                                ));
                                self.stolen_mask[earlier] |= conflict;
                            }
                        }
                    }
                }
            }
        }

        // Step 4: Color uncolored domains in dominator preorder, propagating
        // exact physical conflicts and copy-affinity hints forward while
        // respecting incoming entry-argument hints and avoiding stealing them.
        let has_hints = !self.hint_mask.is_empty();
        let has_entry_hints = !self.entry_masks.is_empty();
        let has_stolen_masks = !self.stolen_mask.is_empty();
        for &(_, _, domain_raw) in &self.uncolored_keys {
            let domain_index = domain_raw as usize;
            let available = self.viable[domain_index];
            if available == RegisterMask::EMPTY {
                return None;
            }
            let pool = if has_entry_hints {
                let entry_mask = self.entry_masks[domain_index];
                let entry_pref = if entry_mask.is_power_of_two() {
                    available & entry_mask
                } else {
                    RegisterMask::EMPTY
                };
                if entry_pref != RegisterMask::EMPTY {
                    entry_pref
                } else {
                    let non_stealing = if has_stolen_masks {
                        available & !self.stolen_mask[domain_index]
                    } else {
                        available
                    };
                    let base = if non_stealing != RegisterMask::EMPTY {
                        non_stealing
                    } else {
                        available
                    };
                    let hinted = base & self.hint_mask[domain_index];
                    if hinted != RegisterMask::EMPTY {
                        hinted
                    } else {
                        base
                    }
                }
            } else if has_hints {
                let hinted = available & self.hint_mask[domain_index];
                if hinted != RegisterMask::EMPTY {
                    hinted
                } else {
                    available
                }
            } else {
                available
            };
            let view = preference.pick(pool, used_preserved_mask);
            self.domain_homes[domain_index] = Some(view);
            used_preserved_mask |= preference.aliases_of(view);

            if total_forward_edges > 0 {
                let conflict = cached_conflicts.interference_mask(view);
                let start = self.edge_offsets[domain_index] as usize;
                let end = self.edge_offsets[domain_index + 1] as usize;
                for &later in &self.edge_targets[start..end] {
                    let remaining = self.viable[later as usize] & !conflict;
                    if remaining == RegisterMask::EMPTY {
                        return None;
                    }
                    self.viable[later as usize] = remaining;
                }
            }
            if has_hints {
                let mut edge = self.copy_head[domain_index];
                if edge != u32::MAX {
                    let view_bit = RegisterMask::bit(usize::from(view.0));
                    while edge != u32::MAX {
                        let (partner, next) = self.copy_edges[edge as usize];
                        self.hint_mask[partner as usize] |= view_bit;
                        edge = next;
                    }
                }
            }
        }

        // Step 5: Emit homes for all leaders and tied/edge-transfer members.
        self.vreg_homes.clear();
        self.vreg_homes.resize(domain_of.len(), None);
        for (domain_index, domain) in domains.iter().enumerate() {
            let view = self.domain_homes[domain_index]?;
            self.vreg_homes[domain.leader().0 as usize] = Some(view);
            for &member in &domain.extra_members {
                self.vreg_homes[member.0 as usize] = Some(view);
            }
        }
        Some(assemble_homes(inputs.legality, &self.vreg_homes))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::{
        SelectedBlockId, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
    };

    #[test]
    fn dominance_handles_a_diamond_with_backedge_and_rejects_unreachable_blocks() {
        let mut function = super::super::tests::synthetic_selected_function(Vec::new());
        let template = &function.blocks[0];
        let mut blocks = vec![template.clone(); 5];
        let successor = |target| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: semantic_vocabulary::EdgeId::new(1),
            block: SelectedBlockId(target),
            source_target: template.source_block(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };
        for (index, block) in blocks.iter_mut().enumerate() {
            block.id = SelectedBlockId(index as u32);
        }
        let instruction = selected_instructions::terminator_instruction(&template.terminator);
        blocks[0].terminator = SelectedTerminator::ConditionalBranch {
            instruction: instruction.clone(),
            when_nonzero: successor(1),
            when_zero: successor(2),
        };
        for block in &mut blocks[1..3] {
            block.terminator = SelectedTerminator::Jump {
                instruction: instruction.clone(),
                successor: successor(3),
            };
        }
        blocks[3].terminator = SelectedTerminator::ConditionalBranch {
            instruction: instruction.clone(),
            when_nonzero: successor(1),
            when_zero: successor(4),
        };
        function.blocks = blocks.clone().into();
        let mut tree = TreeScan::default();
        tree.dominators(&function, 0).unwrap();
        assert_eq!(
            tree.nodes
                .iter()
                .map(|node| node.parent)
                .collect::<Vec<_>>(),
            [Some(0), Some(0), Some(0), Some(0), Some(3)]
        );
        blocks[3].terminator = blocks[4].terminator.clone();
        function.blocks = blocks.into();
        assert!(tree.dominators(&function, 0).is_none());
    }
}
