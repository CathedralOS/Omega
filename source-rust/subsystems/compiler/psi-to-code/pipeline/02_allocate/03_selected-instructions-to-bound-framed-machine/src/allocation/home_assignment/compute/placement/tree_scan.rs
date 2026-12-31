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
//! register pressure, non-chordal overflow, or consecutive tuples
//! require the full conflict graph.

use super::super::prepared_conflicts::CachedPhysicalConflicts;
use super::*;

const NONE_U32: u32 = u32::MAX;
const SMALL_DOMAIN_LIMIT: usize = 64;

#[derive(Default)]
pub(crate) struct TreeScan {
    nodes: Vec<Node>,
    pred_counts: Vec<u32>,
    pred_offsets: Vec<u32>,
    pred_entries: Vec<u32>,
    stack: Vec<(u32, bool)>,
    order: Vec<u32>,
    uncolored_keys: Vec<(u32, u32, u32)>,
    rank_of: Vec<u32>,
    row_to_domain: Vec<u32>,
    viable: Vec<RegisterMask>,
    hint_mask: Vec<RegisterMask>,
    entry_masks: Vec<RegisterMask>,
    entry_singleton_bits: Vec<u64>,
    stolen_mask: Vec<RegisterMask>,
    entry_pending: Vec<usize>,
    fwd_copy_head: Vec<u32>,
    fwd_copy_edges: Vec<(u32, u32)>,
    edge_heads: Vec<u32>,
    edge_words: Vec<ForwardWord>,
    copy_head: Vec<u32>,
    copy_edges: Vec<(u32, u32)>,
    domain_homes: Vec<Option<RegisterViewId>>,
    vreg_homes: Vec<Option<RegisterViewId>>,
}

// Targets arrive in register order for ordinary singleton domains. Fold
// consecutive targets in the same word without sorting tied domains.
// Revisiting a word is harmless because conflict propagation is idempotent.
struct ForwardWord {
    base: u32,
    next: u32,
    bits: u64,
}

#[inline]
fn forward_contains(words: &[ForwardWord], mut head: u32, target: u32) -> bool {
    let target_base = target & !63;
    let target_bit = 1u64 << (target & 63);
    while head != NONE_U32 {
        let word = &words[head as usize];
        if word.base == target_base && (word.bits & target_bit) != 0 {
            return true;
        }
        head = word.next;
    }
    false
}

fn forward_targets(words: &[ForwardWord], mut head: u32) -> impl Iterator<Item = usize> + '_ {
    std::iter::from_fn(move || {
        let word = words.get(head as usize)?;
        head = word.next;
        Some(word)
    })
    .flat_map(|word| {
        let mut bits = word.bits;
        std::iter::from_fn(move || {
            if bits == 0 {
                return None;
            }
            let target = word.base + bits.trailing_zeros();
            bits &= bits - 1;
            Some(target as usize)
        })
    })
}

#[derive(Clone, Copy)]
struct Node {
    rank: u32,
    parent: u32,
    child: u32,
    sibling: u32,
    enter: u32,
    exit: u32,
}

impl Default for Node {
    fn default() -> Self {
        Self {
            rank: NONE_U32,
            parent: NONE_U32,
            child: NONE_U32,
            sibling: NONE_U32,
            enter: 0,
            exit: 0,
        }
    }
}

impl TreeScan {
    pub(crate) fn clear(&mut self) {
        self.nodes.clear();
        self.pred_counts.clear();
        self.pred_offsets.clear();
        self.pred_entries.clear();
        self.order.clear();
        self.stack.clear();
        self.uncolored_keys.clear();
        self.rank_of.clear();
        self.row_to_domain.clear();
        self.viable.clear();
        self.hint_mask.clear();
        self.entry_masks.clear();
        self.entry_singleton_bits.clear();
        self.stolen_mask.clear();
        self.entry_pending.clear();
        self.fwd_copy_head.clear();
        self.fwd_copy_edges.clear();
        self.edge_heads.clear();
        self.edge_words.clear();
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
            + self.entry_pending.capacity() * size_of::<usize>()
            + self.entry_singleton_bits.capacity() * size_of::<u64>()
            + self.edge_words.capacity() * size_of::<ForwardWord>()
            + self.stack.capacity() * size_of::<(u32, bool)>()
            + self.uncolored_keys.capacity() * size_of::<(u32, u32, u32)>()
            + (self.order.capacity()
                + self.pred_counts.capacity()
                + self.pred_offsets.capacity()
                + self.pred_entries.capacity()
                + self.rank_of.capacity()
                + self.row_to_domain.capacity()
                + self.edge_heads.capacity()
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
        if count == 0 || entry >= count || count >= NONE_U32 as usize {
            return None;
        }
        self.nodes.clear();
        self.nodes.resize(count, Node::default());
        self.pred_counts.clear();
        self.pred_counts.resize(count, 0u32);
        self.stack.clear();
        self.order.clear();
        self.order.reserve(count);
        let mut total_edges = 0usize;
        self.stack.push((entry as u32, false));
        while let Some((block_raw, done)) = self.stack.pop() {
            let block = block_raw as usize;
            if done {
                self.order.push(block_raw);
                continue;
            }
            let node = self.nodes.get_mut(block)?;
            if node.rank != NONE_U32 {
                continue;
            }
            node.rank = 0;
            self.stack.push((block_raw, true));
            let row = selected.blocks.get(block)?;
            if row.id.0 as usize != block {
                return None;
            }
            for edge in &*selected_instructions::terminator_successors(&row.terminator) {
                let target = edge.block.0 as usize;
                if target >= count {
                    return None;
                }
                self.pred_counts[target] += 1;
                total_edges += 1;
                self.stack.push((target as u32, false));
            }
        }
        if self.order.len() != count {
            return None;
        }
        self.order.reverse();
        for (rank, &block_raw) in self.order.iter().enumerate() {
            self.nodes[block_raw as usize].rank = rank as u32;
        }
        self.pred_offsets.clear();
        self.pred_offsets.reserve(count + 1);
        let mut offset = 0u32;
        let mut is_tree_cfg = true;
        self.pred_offsets.push(0);
        for (block_index, &in_degree) in self.pred_counts.iter().enumerate() {
            if block_index != entry && in_degree != 1 {
                is_tree_cfg = false;
            }
            offset += in_degree;
            self.pred_offsets.push(offset);
        }
        self.pred_entries.clear();
        self.pred_entries.resize(total_edges, 0u32);
        self.pred_counts
            .copy_from_slice(&self.pred_offsets[..count]);
        for (block_index, block) in selected.blocks.iter().enumerate() {
            let source_raw = block_index as u32;
            for edge in &*selected_instructions::terminator_successors(&block.terminator) {
                let target = edge.block.0 as usize;
                let write_slot = self.pred_counts[target] as usize;
                self.pred_entries[write_slot] = source_raw;
                self.pred_counts[target] = (write_slot + 1) as u32;
            }
        }
        self.nodes[entry].parent = entry as u32;
        if is_tree_cfg {
            for &block_raw in &self.order[1..] {
                let block = block_raw as usize;
                self.nodes[block].parent = self.pred_entries[self.pred_offsets[block] as usize];
            }
        } else {
            // Cooper-Harvey-Kennedy intersection climbs strictly decreasing RPO ranks.
            loop {
                let mut changed = false;
                for &block_raw in &self.order[1..] {
                    let block = block_raw as usize;
                    let start = self.pred_offsets[block] as usize;
                    let end = self.pred_offsets[block + 1] as usize;
                    let mut parent = NONE_U32;
                    for &pred_raw in &self.pred_entries[start..end] {
                        let mut right = pred_raw;
                        if self.nodes[right as usize].parent == NONE_U32 {
                            continue;
                        }
                        if parent != NONE_U32 {
                            let mut left = parent;
                            while left != right {
                                if self.nodes[left as usize].rank > self.nodes[right as usize].rank
                                {
                                    left = self.nodes[left as usize].parent;
                                    if left == NONE_U32 {
                                        return None;
                                    }
                                } else {
                                    right = self.nodes[right as usize].parent;
                                    if right == NONE_U32 {
                                        return None;
                                    }
                                }
                            }
                        }
                        parent = right;
                    }
                    if parent == NONE_U32 {
                        return None;
                    }
                    if self.nodes[block].parent != parent {
                        self.nodes[block].parent = parent;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        for &block_raw in self.order[1..].iter().rev() {
            let block = block_raw as usize;
            let parent = self.nodes[block].parent;
            if parent == NONE_U32 {
                return None;
            }
            let parent_idx = parent as usize;
            self.nodes[block].sibling = self.nodes[parent_idx].child;
            self.nodes[parent_idx].child = block_raw;
        }
        self.stack.push((entry as u32, false));
        let mut clock = 0u32;
        while let Some((block_raw, done)) = self.stack.pop() {
            let node = &mut self.nodes[block_raw as usize];
            if done {
                node.exit = clock;
                continue;
            }
            node.enter = clock;
            clock += 1;
            if node.sibling != NONE_U32 {
                self.stack.push((node.sibling, false));
            }
            self.stack.push((block_raw, true));
            if node.child != NONE_U32 {
                self.stack.push((node.child, false));
            }
        }
        Some(())
    }

    pub(super) fn allocate(
        &mut self,
        inputs: PlacementInputs<'_>,
        interference: InterferenceView<'_>,
        domains: &[AllocationDomain],
        domain_of: &[u32],
        preference: &PreservationPreference,
    ) -> Option<FunctionRegisterHomes> {
        let selected = inputs.selected?;
        let ranges = inputs.ranges;
        let domain_count = domains.len();
        if domain_count == 0 || !ranges.consecutive_tuples.is_empty() {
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
                    .unwrap_or(NONE_U32);
                if dom_idx == NONE_U32 {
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
        let mut block_cursor = 0usize;
        let block_domains = &ranges.block_domains;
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
                    let point = domain.first_point;
                    let block = if block_cursor < block_count
                        && block_domains[block_cursor].start <= point
                        && point < block_domains[block_cursor].end
                    {
                        block_cursor
                    } else if block_cursor + 1 < block_count
                        && block_domains[block_cursor + 1].start <= point
                        && point < block_domains[block_cursor + 1].end
                    {
                        block_cursor += 1;
                        block_cursor
                    } else {
                        let located = block_domains.partition_point(|row| row.end <= point);
                        if located < block_count {
                            block_cursor = located;
                        }
                        located
                    };
                    self.nodes.get(block).map_or(NONE_U32, |node| node.enter)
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

        // Step 2: Scan interference words directly (no `PreparedConflicts` CSR):
        //   - Precolored vs precolored: check disjoint physical footprints.
        //   - Precolored vs uncolored: immediately mask out overlapping views.
        //   - Uncolored vs uncolored: record ONE forward edge `earlier_rank -> later_rank`
        //     (duplicates are idempotent under bitmask AND, so zero sort/dedup needed).
        let has_uncolored = !self.uncolored_keys.is_empty();
        let use_small_edges = has_uncolored && domain_count <= SMALL_DOMAIN_LIMIT;
        let mut small_edges = [0u64; SMALL_DOMAIN_LIMIT];
        let mut has_small_edges = false;
        self.edge_heads.clear();
        self.edge_words.clear();
        if has_uncolored && !use_small_edges {
            self.edge_heads.resize(domain_count, NONE_U32);
        }
        let mut record_uncolored_edge = |earlier: u32, later: u32| -> Option<()> {
            if use_small_edges {
                small_edges[earlier as usize] |= 1u64 << later;
                has_small_edges = true;
                return Some(());
            }
            let head = &mut self.edge_heads[earlier as usize];
            let base = later & !63;
            let bit = 1u64 << (later & 63);
            if let Some(word) = self.edge_words.get_mut(*head as usize)
                && word.base == base
            {
                word.bits |= bit;
            } else {
                let index = u32::try_from(self.edge_words.len()).ok()?;
                if index == NONE_U32 {
                    return None;
                }
                self.edge_words.push(ForwardWord {
                    base,
                    next: *head,
                    bits: bit,
                });
                *head = index;
            }
            Some(())
        };

        let streamed_result = {
            let rows = interference.rows();
            let mut domains_identity = !rows.is_empty() && rows.len() == domain_count;
            if domains_identity {
                for (row_index, row) in rows.iter().enumerate() {
                    let register_id = row.virtual_register.0 as usize;
                    if register_id >= domain_of.len()
                        || domain_of[register_id] as usize != row_index
                    {
                        domains_identity = false;
                        break;
                    }
                }
            }
            if !domains_identity && !rows.is_empty() {
                self.row_to_domain.clear();
                self.row_to_domain.reserve(rows.len());
                for row in rows {
                    let dom = domain_of
                        .get(row.virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(NONE_U32);
                    self.row_to_domain.push(dom);
                }
            }
            let row_to_domain = &self.row_to_domain;
            let domain_homes = &self.domain_homes;
            let rank_of = &self.rank_of;
            let viable = &mut self.viable;
            let mut cached_left_row = NONE_U32;
            let mut cached_left_dom = NONE_U32;
            let mut cached_left_conflict = None::<RegisterMask>;
            let mut cached_left_rank = 0u32;
            interference.try_for_each_word(|row_raw, base, mut bits| -> Result<(), ()> {
                if row_raw != cached_left_row {
                    cached_left_row = row_raw;
                    cached_left_dom = if domains_identity {
                        row_raw
                    } else {
                        row_to_domain[row_raw as usize]
                    };
                    if cached_left_dom != NONE_U32 {
                        let left_index = cached_left_dom as usize;
                        cached_left_conflict = domain_homes[left_index]
                            .map(|view| cached_conflicts.interference_mask(view));
                        cached_left_rank = rank_of[left_index];
                    }
                }
                let left = cached_left_dom;
                if left == NONE_U32 {
                    return Ok(());
                }
                if let Some(conflict) = cached_left_conflict {
                    while bits != 0 {
                        let right_row = base + bits.trailing_zeros();
                        bits &= bits - 1;
                        let right = if domains_identity {
                            right_row
                        } else {
                            row_to_domain[right_row as usize]
                        };
                        if right == NONE_U32 || right == left {
                            continue;
                        }
                        let right_index = right as usize;
                        if let Some(other_view) = domain_homes[right_index] {
                            if conflict.contains(usize::from(other_view.0)) {
                                return Err(());
                            }
                        } else {
                            let remaining = viable[right_index] & !conflict;
                            viable[right_index] = remaining;
                            if remaining == RegisterMask::EMPTY {
                                return Err(());
                            }
                        }
                    }
                } else {
                    let left_index = left as usize;
                    let left_rank = cached_left_rank;
                    while bits != 0 {
                        let right_row = base + bits.trailing_zeros();
                        bits &= bits - 1;
                        let right = if domains_identity {
                            right_row
                        } else {
                            row_to_domain[right_row as usize]
                        };
                        if right == NONE_U32 || right == left {
                            continue;
                        }
                        let right_index = right as usize;
                        if let Some(other_view) = domain_homes[right_index] {
                            let remaining = viable[left_index]
                                & !cached_conflicts.interference_mask(other_view);
                            viable[left_index] = remaining;
                            if remaining == RegisterMask::EMPTY {
                                return Err(());
                            }
                        } else {
                            let (earlier, later) = if left_rank < rank_of[right_index] {
                                (left, right)
                            } else {
                                (right, left)
                            };
                            record_uncolored_edge(earlier, later).ok_or(())?;
                        }
                    }
                }
                Ok(())
            })
        };

        let domain = |register: VirtualRegisterId| {
            domain_of
                .get(register.0 as usize)
                .copied()
                .filter(|&index| index != NONE_U32)
        };
        if let Some(result) = streamed_result {
            result.ok()?;
        } else {
            for (lower, higher_ids) in interference.runs() {
                let Some(left) = domain(lower) else { continue };
                let left_index = left as usize;
                if let Some(view) = self.domain_homes[left_index] {
                    let conflict = cached_conflicts.interference_mask(view);
                    for higher in higher_ids {
                        let Some(right) = domain(higher) else {
                            continue;
                        };
                        if right == left {
                            continue;
                        }
                        let right_index = right as usize;
                        if let Some(other_view) = self.domain_homes[right_index] {
                            if conflict.contains(usize::from(other_view.0)) {
                                return None;
                            }
                        } else {
                            let remaining = self.viable[right_index] & !conflict;
                            self.viable[right_index] = remaining;
                            if remaining == RegisterMask::EMPTY {
                                return None;
                            }
                        }
                    }
                } else {
                    let left_rank = self.rank_of[left_index];
                    for higher in higher_ids {
                        let Some(right) = domain(higher) else {
                            continue;
                        };
                        if right == left {
                            continue;
                        }
                        let right_index = right as usize;
                        if let Some(other_view) = self.domain_homes[right_index] {
                            let remaining = self.viable[left_index]
                                & !cached_conflicts.interference_mask(other_view);
                            self.viable[left_index] = remaining;
                            if remaining == RegisterMask::EMPTY {
                                return None;
                            }
                        } else {
                            let (earlier, later) = if left_rank < self.rank_of[right_index] {
                                (left, right)
                            } else {
                                (right, left)
                            };
                            record_uncolored_edge(earlier, later)?;
                        }
                    }
                }
            }
        }

        // Full footprint exclusion conservatively covers directional write/read
        // overlap even when the input dies before the ordinary definition point.
        for early in &ranges.early_clobbers {
            let definition = domain(early.def_virtual_register)?;
            let def_index = definition as usize;
            for used in &early.uses {
                let input = domain(used.virtual_register)?;
                if definition == input {
                    return None;
                }
                let input_index = input as usize;
                match (self.domain_homes[def_index], self.domain_homes[input_index]) {
                    (Some(view), Some(other)) => {
                        if cached_conflicts
                            .interference_mask(view)
                            .contains(usize::from(other.0))
                        {
                            return None;
                        }
                    }
                    (Some(view), None) => {
                        let remaining =
                            self.viable[input_index] & !cached_conflicts.interference_mask(view);
                        self.viable[input_index] = remaining;
                        if remaining == RegisterMask::EMPTY {
                            return None;
                        }
                    }
                    (None, Some(view)) => {
                        let remaining =
                            self.viable[def_index] & !cached_conflicts.interference_mask(view);
                        self.viable[def_index] = remaining;
                        if remaining == RegisterMask::EMPTY {
                            return None;
                        }
                    }
                    (None, None) => {
                        let (earlier, later) =
                            if self.rank_of[def_index] < self.rank_of[input_index] {
                                (definition, input)
                            } else {
                                (input, definition)
                            };
                        record_uncolored_edge(earlier, later)?;
                    }
                }
            }
        }
        let has_forward_edges = if use_small_edges {
            has_small_edges
        } else {
            !self.edge_words.is_empty()
        };

        // Step 3: Lightweight copy-affinity hints + incoming entry-argument
        // propagation (matching `PreparedAffinities::prefer_entry_arguments`
        // without building `PreparedConflicts` or `PreparedAffinities` CSR).
        self.hint_mask.clear();
        self.entry_masks.clear();
        self.entry_singleton_bits.clear();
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
            self.copy_head.resize(domain_count, NONE_U32);
            if has_entry_fixed {
                self.fwd_copy_head.resize(domain_count, NONE_U32);
            }
            for copy in &ranges.copy_affinities {
                let src = domain_of
                    .get(copy.source.0 as usize)
                    .copied()
                    .unwrap_or(NONE_U32);
                let dst = domain_of
                    .get(copy.destination.0 as usize)
                    .copied()
                    .unwrap_or(NONE_U32);
                if src == NONE_U32 || dst == NONE_U32 || src == dst {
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
                    (Some(view), None) => {
                        self.hint_mask[dst_idx] |= RegisterMask::bit(usize::from(view.0));
                    }
                    (None, Some(view)) => {
                        self.hint_mask[src_idx] |= RegisterMask::bit(usize::from(view.0));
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
                    if self.fwd_copy_head[source] == NONE_U32 {
                        continue;
                    }
                    self.entry_pending.push(source);
                    while let Some(current) = self.entry_pending.pop() {
                        let mut edge = self.fwd_copy_head[current];
                        while edge != NONE_U32 {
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
                                        if !has_forward_edges {
                                            false
                                        } else {
                                            let (earlier, later) =
                                                if self.rank_of[current] < self.rank_of[next] {
                                                    (current, next_u32)
                                                } else {
                                                    (next, current as u32)
                                                };
                                            if use_small_edges {
                                                (small_edges[earlier] & (1u64 << later)) != 0
                                            } else {
                                                forward_contains(
                                                    &self.edge_words,
                                                    self.edge_heads[earlier],
                                                    later,
                                                )
                                            }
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
                if !self.entry_masks.is_empty() && has_forward_edges {
                    let word_count = domain_count.div_ceil(64);
                    self.entry_singleton_bits.resize(word_count, 0u64);
                    let mut singleton_count = 0usize;
                    for (domain_index, &mask) in self.entry_masks.iter().enumerate() {
                        if mask.is_power_of_two() {
                            self.entry_singleton_bits[domain_index >> 6] |=
                                1u64 << (domain_index & 63);
                            singleton_count += 1;
                        }
                    }
                    if singleton_count > 0 {
                        self.stolen_mask.resize(domain_count, RegisterMask::EMPTY);
                        if use_small_edges {
                            let singleton_u64 = self.entry_singleton_bits[0];
                            for earlier in 0..domain_count {
                                let neighbors = small_edges[earlier];
                                if neighbors == 0 {
                                    continue;
                                }
                                let earlier_entry = self.entry_masks[earlier];
                                if earlier_entry.is_power_of_two() {
                                    let conflict = cached_conflicts.interference_mask(
                                        RegisterViewId(earlier_entry.trailing_zeros() as u16),
                                    );
                                    let mut bits = neighbors;
                                    while bits != 0 {
                                        let later = bits.trailing_zeros() as usize;
                                        bits &= bits - 1;
                                        self.stolen_mask[later] |= conflict;
                                    }
                                }
                                let mut entry_neighbors = neighbors & singleton_u64;
                                while entry_neighbors != 0 {
                                    let later = entry_neighbors.trailing_zeros() as usize;
                                    entry_neighbors &= entry_neighbors - 1;
                                    let later_entry = self.entry_masks[later];
                                    self.stolen_mask[earlier] |= cached_conflicts
                                        .interference_mask(RegisterViewId(
                                            later_entry.trailing_zeros() as u16,
                                        ));
                                }
                            }
                        } else {
                            for earlier in 0..domain_count {
                                let mut head = self.edge_heads[earlier];
                                if head == NONE_U32 {
                                    continue;
                                }
                                let earlier_entry = self.entry_masks[earlier];
                                let earlier_conflict = earlier_entry.is_power_of_two().then(|| {
                                    cached_conflicts.interference_mask(RegisterViewId(
                                        earlier_entry.trailing_zeros() as u16,
                                    ))
                                });
                                while head != NONE_U32 {
                                    let word = &self.edge_words[head as usize];
                                    head = word.next;
                                    if let Some(conflict) = earlier_conflict {
                                        let mut bits = word.bits;
                                        while bits != 0 {
                                            let later =
                                                (word.base + bits.trailing_zeros()) as usize;
                                            bits &= bits - 1;
                                            self.stolen_mask[later] |= conflict;
                                        }
                                    }
                                    let mut entry_bits = word.bits
                                        & self.entry_singleton_bits[(word.base >> 6) as usize];
                                    while entry_bits != 0 {
                                        let later =
                                            (word.base + entry_bits.trailing_zeros()) as usize;
                                        entry_bits &= entry_bits - 1;
                                        let later_entry = self.entry_masks[later];
                                        self.stolen_mask[earlier] |= cached_conflicts
                                            .interference_mask(RegisterViewId(
                                                later_entry.trailing_zeros() as u16,
                                            ));
                                    }
                                }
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

            if has_forward_edges {
                let conflict = cached_conflicts.interference_mask(view);
                if use_small_edges {
                    let mut bits = small_edges[domain_index];
                    while bits != 0 {
                        let later = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        let remaining = self.viable[later] & !conflict;
                        if remaining == RegisterMask::EMPTY {
                            return None;
                        }
                        self.viable[later] = remaining;
                    }
                } else {
                    for later in forward_targets(&self.edge_words, self.edge_heads[domain_index]) {
                        let remaining = self.viable[later] & !conflict;
                        if remaining == RegisterMask::EMPTY {
                            return None;
                        }
                        self.viable[later] = remaining;
                    }
                }
            }
            if has_hints {
                let mut edge = self.copy_head[domain_index];
                if edge != NONE_U32 {
                    let view_bit = RegisterMask::bit(usize::from(view.0));
                    while edge != NONE_U32 {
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
    fn forward_words_preserve_sparse_targets_across_word_boundaries() {
        let words = [
            ForwardWord {
                base: 0,
                next: NONE_U32,
                bits: 1 | (1 << 63),
            },
            ForwardWord {
                base: 64,
                next: 0,
                bits: 1 | (1 << 62),
            },
            ForwardWord {
                base: 1024,
                next: 1,
                bits: 1 << 63,
            },
        ];
        assert_eq!(
            forward_targets(&words, 2).collect::<Vec<_>>(),
            [1087, 64, 126, 0, 63]
        );
        assert_eq!(forward_targets(&words, NONE_U32).next(), None);
        assert!(forward_contains(&words, 2, 1087));
        assert!(forward_contains(&words, 2, 63));
        assert!(!forward_contains(&words, 2, 62));
    }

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
            [0, 0, 0, 0, 3]
        );
        blocks[3].terminator = blocks[4].terminator.clone();
        function.blocks = blocks.into();
        assert!(tree.dominators(&function, 0).is_none());
    }

    #[test]
    fn dominance_fast_path_handles_tree_shaped_cfg() {
        let mut function = super::super::tests::synthetic_selected_function(Vec::new());
        let template = &function.blocks[0];
        let mut blocks = vec![template.clone(); 4];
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
        blocks[1].terminator = SelectedTerminator::Jump {
            instruction: instruction.clone(),
            successor: successor(3),
        };
        function.blocks = blocks.into();
        let mut tree = TreeScan::default();
        tree.dominators(&function, 0).unwrap();
        assert_eq!(
            tree.nodes
                .iter()
                .map(|node| node.parent)
                .collect::<Vec<_>>(),
            [0, 0, 0, 1]
        );
        assert!(tree.nodes[0].enter < tree.nodes[1].enter);
        assert!(tree.nodes[1].enter < tree.nodes[3].enter);
    }
}
