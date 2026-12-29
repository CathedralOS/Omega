//! Dominance preorder is a reverse perfect elimination order for SSA live
//! subtrees. Commit only after checking the actual interference relation.
use super::*;
use register_model::{RegisterClassId, RegisterOperandAccess};
use selected_instructions::SelSlab;

#[derive(Default)]
pub(super) struct TreeScan {
    slab: SelSlab,
    nodes: Vec<Node>,
    predecessors: Vec<(usize, usize)>,
    stack: Vec<(usize, bool)>,
    order: Vec<usize>,
    definitions: Vec<(usize, u32, usize)>,
    pools: Vec<(RegisterClassId, u64)>,
    calls: Vec<u32>,
    homes: register_homes::HomeTable,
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

fn uniform_pool(
    pools: &mut Vec<(RegisterClassId, u64)>,
    class: RegisterClassId,
    mask: u64,
) -> bool {
    if mask == 0 {
        return false;
    }
    if let Some(&(_, prior)) = pools.iter().find(|row| row.0 == class) {
        return prior == mask;
    }
    pools.push((class, mask));
    true
}

fn independent(fixed: bool, tied: bool, directional: bool, edge: bool) -> bool {
    !fixed && !tied && !directional && !edge
}

impl TreeScan {
    pub(super) fn clear(&mut self) {
        self.slab.clear_retain_capacity();
        self.nodes.clear();
        self.order.clear();
        self.definitions.clear();
        self.stack.clear();
        self.predecessors.clear();
        self.calls.clear();
        self.pools.clear();
        self.homes.reset(0);
    }
    pub(super) fn retained_bytes(&self) -> usize {
        self.homes.retained_bytes()
            + self.nodes.capacity() * size_of::<Node>()
            + (self.order.capacity() + 2 * self.predecessors.capacity()) * size_of::<usize>()
            + self.stack.capacity() * size_of::<(usize, bool)>()
            + self.definitions.capacity() * size_of::<(usize, u32, usize)>()
            + self.calls.capacity() * 4
            + self.pools.capacity() * size_of::<(RegisterClassId, u64)>()
            + self.slab.blocks.capacity() * size_of::<selected_instructions::SelBlock>()
            + self.slab.instructions.capacity() * size_of::<selected_instructions::SelInst>()
            + self.slab.successors.capacity() * size_of::<selected_instructions::SelSucc>()
            + self.slab.operands.capacity() * size_of::<selected_instructions::SelOperand>()
    }

    fn dominators(&mut self, entry: usize) -> Option<()> {
        let count = self.slab.blocks.len();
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
            let row = self.slab.blocks.get(block)?;
            if row.id as usize != block {
                return None;
            }
            let start = row.succ_start as usize;
            for edge in self
                .slab
                .successors
                .get(start..start + usize::from(row.succ_len))?
            {
                let target = edge.target_block as usize;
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
        conflicts: &PreparedConflicts,
        register_count: usize,
    ) -> Option<FunctionRegisterHomes> {
        let selected = inputs.selected?;
        let ranges = inputs.ranges;
        if !conflicts.uses_bitmasks()
            || !ranges.early_clobbers.is_empty()
            || !ranges.consecutive_tuples.is_empty()
            || !independent(
                !ranges.virtual_fixed_constraints.is_empty()
                    || selected
                        .virtual_registers
                        .iter()
                        .any(|reg| reg.entry_fixed_view.is_some()),
                !ranges.tied_pairs.is_empty(),
                false,
                !ranges.edge_transfers.is_empty(),
            )
        {
            return None;
        }
        self.pools.clear();
        let mut all = 0u64;
        let mut saved = 0u64;
        for (index, domain) in domains.iter().enumerate() {
            if !domain.extra_members.is_empty() || !domain.candidates.is_empty() {
                return None;
            }
            let mut mask = 0u64;
            for view in domain.candidates_mask.iter_ones() {
                let bit = 1u64.checked_shl(u32::from(view))?;
                mask |= bit;
                if all & bit == 0 {
                    let row = inputs.physical.model().view(RegisterViewId(view))?;
                    if row.class != domain.class {
                        return None;
                    }
                    if let Some(units) = inputs.callee_saved
                        && row.write_units.iter().any(|unit| units.contains(unit))
                    {
                        saved |= bit;
                    }
                    let mut prior = all;
                    while prior != 0 {
                        let other = inputs
                            .physical
                            .model()
                            .view(RegisterViewId(prior.trailing_zeros() as u16))?;
                        if row.footprints_overlap(other) {
                            return None;
                        }
                        prior &= prior - 1;
                    }
                    all |= bit;
                }
            }
            if !uniform_pool(&mut self.pools, domain.class, mask) {
                return None;
            }
            for (_, pair) in conflicts.get_constrained_neighbors_with_pair(index) {
                if !pair.interferes || pair.left_defines || pair.right_defines {
                    return None;
                }
            }
        }
        self.slab.fill(selected);
        self.dominators(selected.entry_block.0 as usize)?;
        if ranges.block_domains.len() != self.nodes.len() {
            return None;
        }
        self.calls.clear();
        for (position, instruction) in self.slab.instructions.iter().enumerate() {
            if selected
                .calls
                .iter()
                .any(|call| call.instruction.0 == instruction.id)
                || selected
                    .normalized_foreign_calls
                    .iter()
                    .any(|call| call.instruction.0 == instruction.id)
            {
                self.calls.push(
                    u32::try_from(position)
                        .ok()?
                        .checked_mul(2)?
                        .checked_add(1)?,
                );
            }
            for &encoded in self.slab.operands_of(instruction) {
                let operand = self.slab.operand(encoded);
                if operand.fixed_view.is_some()
                    || operand.tied_to.is_some()
                    || operand.early_clobber
                {
                    return None;
                }
            }
        }
        self.definitions.clear();
        for (index, domain) in domains.iter().enumerate() {
            let range = ranges.virtual_registers.get(domain.leader.0 as usize)?;
            if range.virtual_register != domain.leader {
                return None;
            }
            let occurrences = ranges.occurrences(range);
            let mut defs = occurrences
                .iter()
                .filter(|row| row.access == RegisterOperandAccess::Def);
            let point = defs.next()?.point;
            if defs.next().is_some() {
                return None;
            }
            let block = ranges.block_domains.partition_point(|row| row.end <= point);
            let node = self.nodes.get(block)?;
            for occurrence in occurrences {
                let used = ranges
                    .block_domains
                    .partition_point(|row| row.end <= occurrence.point);
                let use_node = self.nodes.get(used)?;
                if occurrence.access == RegisterOperandAccess::UseDef
                    || use_node.enter < node.enter
                    || use_node.enter >= node.exit
                    || (used == block && occurrence.point < point)
                {
                    return None;
                }
            }
            self.definitions.push((node.enter, point.0, index));
        }
        self.definitions.sort_unstable();
        self.homes.reset(register_count);
        for &(_, _, index) in &self.definitions {
            let domain = &domains[index];
            let mut free = self.pools.iter().find(|row| row.0 == domain.class)?.1;
            let mut pressure = 1;
            let capacity = free.count_ones();
            for neighbor in conflicts.get_constrained_neighbors(index) {
                let other = &domains[neighbor];
                if other.class == domain.class
                    && let Some(view) = self.homes.assigned(other.leader)
                {
                    pressure += 1;
                    free &= !(1u64 << view.0);
                }
            }
            if pressure > capacity || free == 0 {
                return None;
            }
            let range = &ranges.virtual_registers[domain.leader.0 as usize];
            let live_across_call = ranges.fragments(range).iter().any(|fragment| {
                let first = self
                    .calls
                    .partition_point(|&point| point <= fragment.start.0);
                self.calls
                    .get(first)
                    .is_some_and(|&point| point < fragment.end.0)
            });
            let preferred = free & if live_across_call { saved } else { !saved };
            let choices = if preferred == 0 { free } else { preferred };
            self.homes.assign(
                domain.leader,
                RegisterViewId(choices.trailing_zeros() as u16),
            );
        }
        let mut assignments = Vec::with_capacity(domains.len());
        for domain in domains {
            assignments.push(VirtualRegisterHome {
                virtual_register: domain.leader,
                class: domain.class,
                view: self.homes.assigned(domain.leader)?,
            });
        }
        Some(FunctionRegisterHomes {
            machine: inputs.legality.machine,
            assignments,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn candidate_subset_requires_mrv() {
        let mut pools = Vec::new();
        assert!(uniform_pool(&mut pools, RegisterClassId(0), 3));
        assert!(!uniform_pool(&mut pools, RegisterClassId(0), 1));
    }
    #[test]
    fn fixed_tied_directional_or_edge_requires_mrv() {
        assert!(independent(false, false, false, false));
        assert!(!independent(true, false, false, false));
        assert!(!independent(false, true, false, false));
        assert!(!independent(false, false, true, false));
        assert!(!independent(false, false, false, true));
    }
}
