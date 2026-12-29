//! Dominance preorder is a reverse perfect elimination order for SSA live
//! subtrees. Commit only after checking the actual interference relation.
use super::*;
use register_model::{RegisterClassId, RegisterOperandAccess};
use selected_instructions::SelSlab;

#[derive(Default)]
pub(crate) struct TreeScan {
    nodes: Vec<Node>,
    predecessors: Vec<(usize, usize)>,
    stack: Vec<(usize, bool)>,
    order: Vec<usize>,
    definitions: Vec<(usize, u32, usize)>,
    pools: Vec<(RegisterClassId, u64)>,
    calls: Vec<u32>,
    call_ids: Vec<u32>,
    def_bits: Vec<u64>,
    pressure_events: Vec<(u16, u32, bool)>,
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

impl TreeScan {
    pub(crate) fn clear(&mut self) {
        self.nodes.clear();
        self.order.clear();
        self.definitions.clear();
        self.stack.clear();
        self.predecessors.clear();
        self.pressure_events.clear();
        self.calls.clear();
        self.call_ids.clear();
        self.pools.clear();
        self.def_bits.clear();
        self.homes.reset(0);
    }
    pub(crate) fn retained_bytes(&self) -> usize {
        self.homes.retained_bytes()
            + self.nodes.capacity() * size_of::<Node>()
            + (self.order.capacity() + 2 * self.predecessors.capacity()) * size_of::<usize>()
            + self.stack.capacity() * size_of::<(usize, bool)>()
            + self.definitions.capacity() * size_of::<(usize, u32, usize)>()
            + (self.calls.capacity() + self.call_ids.capacity()) * size_of::<u32>()
            + self.def_bits.capacity() * size_of::<u64>()
            + self.pressure_events.capacity() * size_of::<(u16, u32, bool)>()
            + self.pools.capacity() * size_of::<(RegisterClassId, u64)>()
    }

    fn dominators(&mut self, selected: &SelectedFunction, entry: usize) -> Option<()> {
        let count = selected.blocks.len();
        if count == 0 {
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
        slab: &mut SelSlab,
    ) -> Option<FunctionRegisterHomes> {
        let selected = inputs.selected?;
        let ranges = inputs.ranges;
        if !conflicts.uses_bitmasks()
            || !ranges.early_clobbers.is_empty()
            || !ranges.consecutive_tuples.is_empty()
            || !ranges.virtual_fixed_constraints.is_empty()
            || selected.virtual_registers.iter().any(|reg| {
                reg.entry_fixed_view.is_some()
                    || selected.is_entry_register(reg)
                    || matches!(
                        reg.origin,
                        selected_instructions::VirtualRegisterOrigin::BlockParameter { .. }
                    )
            })
            || !ranges.tied_pairs.is_empty()
            || !ranges.edge_transfers.is_empty()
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
                let row = inputs.physical.model().view(RegisterViewId(view))?;
                if !row.allocatable || row.class != domain.class {
                    return None;
                }
                if all & bit == 0 {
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
        self.dominators(selected, selected.entry_block.0 as usize)?;
        // The CFG already owns the successor lists. Only pack the instruction
        // columns here so the mat retains no cold block or edge metadata.
        slab.clear_retain_capacity();
        for instruction in selected.instructions_and_terminators() {
            slab.push_instruction(instruction);
        }
        if ranges.block_domains.len() != self.nodes.len()
            || ranges
                .block_domains
                .iter()
                .enumerate()
                .any(|(index, row)| row.block.0 as usize != index || row.start >= row.end)
        {
            return None;
        }
        self.pressure_events.clear();
        self.calls.clear();
        self.call_ids.clear();
        self.def_bits.clear();
        self.def_bits.resize(register_count.div_ceil(64), 0);
        self.call_ids
            .extend(selected.calls.iter().map(|call| call.instruction.0));
        self.call_ids.extend(
            selected
                .normalized_foreign_calls
                .iter()
                .map(|call| call.instruction.0),
        );
        self.call_ids.sort_unstable();
        let mut multi_def_bits = 0u64;
        for (position, instruction) in slab.instructions.iter().enumerate() {
            if self.call_ids.binary_search(&instruction.id).is_ok() {
                self.calls.push(
                    u32::try_from(position)
                        .ok()?
                        .checked_mul(2)?
                        .checked_add(1)?,
                );
            }
            for &encoded in slab.operands_of(instruction) {
                let operand = slab.operand(encoded);
                let register = operand.virtual_register.0 as usize;
                match operand.access {
                    RegisterOperandAccess::Def => {
                        let word = self.def_bits.get_mut(register / 64)?;
                        let bit = 1u64 << (register % 64);
                        multi_def_bits |= *word & bit;
                        *word |= bit;
                    }
                    RegisterOperandAccess::Use => {
                        if register >= register_count {
                            return None;
                        }
                    }
                    RegisterOperandAccess::UseDef => return None,
                }
                if operand.fixed_view.is_some()
                    || operand.tied_to.is_some()
                    || operand.early_clobber
                {
                    return None;
                }
            }
        }
        if multi_def_bits != 0 {
            return None;
        }
        self.definitions.clear();
        for (index, domain) in domains.iter().enumerate() {
            let range = ranges.virtual_registers.get(domain.leader.0 as usize)?;
            let register = domain.leader.0 as usize;
            if self.def_bits.get(register / 64)? & (1u64 << (register % 64)) == 0
                || range.virtual_register != domain.leader
            {
                return None;
            }
            if ranges.fragments(range).is_empty() {
                return None;
            }
            for fragment in ranges.fragments(range) {
                if fragment.start >= fragment.end {
                    return None;
                }
                self.pressure_events
                    .push((domain.class.0, fragment.start.0, true));
                self.pressure_events
                    .push((domain.class.0, fragment.end.0, false));
            }
            let legality = inputs
                .legality
                .virtual_registers
                .get(domain.leader.0 as usize)?;
            if legality.virtual_register != domain.leader
                || !legality.early_clobber_points.is_empty()
            {
                return None;
            }
            for span in inputs.legality.spans(legality) {
                let candidates = inputs.legality.span_candidates(span);
                if candidates.len() != domain.candidates_mask.count_ones() as usize
                    || candidates.iter().any(|view| {
                        usize::from(view.0) >= RegisterMask::CAPACITY
                            || !domain.candidates_mask.contains(usize::from(view.0))
                    })
                {
                    return None;
                }
            }
            let occurrences = ranges.occurrences(range);
            let mut defs = occurrences
                .iter()
                .filter(|row| row.access == RegisterOperandAccess::Def);
            let definition = defs.next()?;
            let point = definition.point;
            let instruction = slab.instructions.get(definition.position.0 as usize)?;
            if instruction.id != definition.instruction.0
                || !slab.operands_of(instruction).iter().any(|&encoded| {
                    let operand = slab.operand(encoded);
                    operand.virtual_register == domain.leader
                        && operand.access == RegisterOperandAccess::Def
                })
            {
                return None;
            }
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
        // Half-open fragments close before new definitions at the same point.
        // Count live values even when copy equivalence removed a graph edge.
        self.pressure_events.sort_unstable();
        for group in self
            .pressure_events
            .chunk_by(|left, right| left.0 == right.0)
        {
            let capacity = self
                .pools
                .iter()
                .find(|row| row.0.0 == group[0].0)?
                .1
                .count_ones();
            let mut live = 0u32;
            for &(_, _, opening) in group {
                live = if opening {
                    live.checked_add(1)?
                } else {
                    live.checked_sub(1)?
                };
                if live > capacity {
                    return None;
                }
            }
            if live != 0 {
                return None;
            }
        }
        self.definitions.sort_unstable();
        self.homes.reset(register_count);
        for &(_, _, index) in &self.definitions {
            let domain = &domains[index];
            let mut free = self.pools.iter().find(|row| row.0 == domain.class)?.1;

            for neighbor in conflicts.get_constrained_neighbors(index) {
                let other = &domains[neighbor];
                if other.class == domain.class
                    && let Some(view) = self.homes.assigned(other.leader)
                {
                    free &= !(1u64 << view.0);
                }
            }
            if free == 0 {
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
