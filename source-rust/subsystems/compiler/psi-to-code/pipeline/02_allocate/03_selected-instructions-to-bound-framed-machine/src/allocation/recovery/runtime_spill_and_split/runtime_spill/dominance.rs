// Computes per-function dominator trees with O(1) preorder interval queries for runtime spill, split, and rematerialization rewrites.

use super::{RuntimeSpillError, control};
use selected_instructions::SelectedFunction;

#[derive(Clone, Copy)]
struct DominanceNode {
    enter: u32,
    exit: u32,
    immediate: u32,
    depth: u32,
}

/// Which blocks of one function dominate which. The recovery loop builds one
/// per selected program and passes it to every spill, split and
/// rematerialization it tries there, so each attempt answers its dominance
/// question by lookup instead of walking the whole graph twice. Those
/// rewrites change instructions inside blocks, never blocks or edges.
pub(crate) struct BlockDominance {
    function: usize, // Function index this dominator tree was built for; checked on every query.
    // Dominator tree preorder interval, immediate dominator, and tree depth per block.
    // `enter == UNREACHED` marks a block the entry cannot reach.
    nodes: Box<[DominanceNode]>,
}

impl BlockDominance {
    const UNREACHED: u32 = u32::MAX;

    /// Builds the dominator tree (Cooper, Harvey and Kennedy's iterative
    /// algorithm over reverse postorder) and numbers it once for O(1) queries.
    pub(crate) fn of_function(
        function_index: usize,
        function: &SelectedFunction,
    ) -> Result<Self, RuntimeSpillError> {
        let block_count = function.blocks.len();
        let position = |id: selected_instructions::SelectedBlockId| {
            if function
                .blocks
                .get(id.0 as usize)
                .is_some_and(|block| block.id == id)
            {
                Ok(id.0 as usize)
            } else {
                function
                    .block_index(id)
                    .ok_or(RuntimeSpillError::SourceMismatch)
            }
        };
        let entry = position(function.entry_block)?;
        if block_count == 1 {
            for successor in control(&function.blocks[entry].terminator)
                .1
                .into_iter()
                .flatten()
            {
                position(successor.block)?;
            }
            return Ok(Self {
                function: function_index,
                nodes: Box::from([DominanceNode {
                    enter: 0,
                    exit: 1,
                    immediate: entry as u32,
                    depth: 0,
                }]),
            });
        }
        const NO_BLOCK: u32 = u32::MAX;
        // Every SelectedTerminator has at most 2 successors (`[Option<&SelectedSuccessor>; 2]`),
        // so successors fit in one flat array instead of `block_count` heap Vecs.
        let mut successors = vec![[NO_BLOCK; 2]; block_count];
        let mut pred_offsets = vec![0u32; block_count + 1];
        let resolve = |block: usize,
                       successors: &mut [[u32; 2]],
                       pred_offsets: &mut [u32]|
         -> Result<(), RuntimeSpillError> {
            for (slot, successor) in control(&function.blocks[block].terminator)
                .1
                .into_iter()
                .flatten()
                .enumerate()
            {
                let target = position(successor.block)?;
                successors[block][slot] = target as u32;
                pred_offsets[target + 1] += 1;
            }
            Ok(())
        };
        // `rank[b] == NO_BLOCK` means unvisited; set to `0` on discovery and then
        // overwritten with reverse postorder rank after DFS finishes.
        let mut rank = vec![NO_BLOCK; block_count];
        let mut postorder = Vec::with_capacity(block_count);
        let mut walk: Vec<(u32, u32)> = Vec::with_capacity(block_count.min(64));
        rank[entry] = 0;
        resolve(entry, &mut successors, &mut pred_offsets)?;
        walk.push((entry as u32, 0));
        while let Some(&(block, next)) = walk.last() {
            let block_index = block as usize;
            let next_index = next as usize;
            let succ = if next_index < 2 {
                successors[block_index][next_index]
            } else {
                NO_BLOCK
            };
            if succ != NO_BLOCK {
                if let Some(top) = walk.last_mut() {
                    top.1 += 1;
                }
                let succ_index = succ as usize;
                if rank[succ_index] == NO_BLOCK {
                    rank[succ_index] = 0;
                    resolve(succ_index, &mut successors, &mut pred_offsets)?;
                    walk.push((succ, 0));
                }
            } else {
                postorder.push(block);
                walk.pop();
            }
        }
        for (order, &block) in postorder.iter().rev().enumerate() {
            rank[block as usize] = order as u32;
        }
        for block_index in 0..block_count {
            pred_offsets[block_index + 1] += pred_offsets[block_index];
        }
        let mut pred_edges = vec![0u32; pred_offsets[block_count] as usize];
        for &block in &postorder {
            for &succ in &successors[block as usize] {
                if succ == NO_BLOCK {
                    break;
                }
                let succ_index = succ as usize;
                let write_pos = pred_offsets[succ_index] as usize;
                pred_edges[write_pos] = block;
                pred_offsets[succ_index] += 1;
            }
        }
        pred_offsets.copy_within(0..block_count, 1);
        pred_offsets[0] = 0;
        let mut immediate = vec![NO_BLOCK; block_count];
        immediate[entry] = entry as u32;
        let intersect = |immediate: &[u32], mut left: u32, mut right: u32| {
            while left != right {
                while rank[left as usize] > rank[right as usize] {
                    left = immediate[left as usize];
                }
                while rank[right as usize] > rank[left as usize] {
                    right = immediate[right as usize];
                }
            }
            left
        };
        let mut changed = true;
        while changed {
            changed = false;
            for &block in postorder.iter().rev() {
                let block_index = block as usize;
                if block_index == entry {
                    continue;
                }
                let start = pred_offsets[block_index] as usize;
                let end = pred_offsets[block_index + 1] as usize;
                let mut chosen = NO_BLOCK;
                for &predecessor in &pred_edges[start..end] {
                    if immediate[predecessor as usize] == NO_BLOCK {
                        continue;
                    }
                    chosen = if chosen == NO_BLOCK {
                        predecessor
                    } else {
                        intersect(&immediate, predecessor, chosen)
                    };
                }
                if chosen != immediate[block_index] {
                    immediate[block_index] = chosen;
                    changed = true;
                }
            }
        }
        // Intrusive linked-list dominator children (`first_child` / `next_sibling`)
        // avoids `block_count` child Vec allocations.
        let mut first_child = vec![NO_BLOCK; block_count];
        let mut next_sibling = vec![NO_BLOCK; block_count];
        for &block in &postorder {
            let block_index = block as usize;
            if block_index != entry {
                let parent = immediate[block_index] as usize;
                next_sibling[block_index] = first_child[parent];
                first_child[parent] = block;
            }
        }
        let mut nodes = vec![
            DominanceNode {
                enter: Self::UNREACHED,
                exit: Self::UNREACHED,
                immediate: NO_BLOCK,
                depth: 0,
            };
            block_count
        ];
        let mut counter = 0u32;
        walk.clear();
        nodes[entry] = DominanceNode {
            enter: counter,
            exit: Self::UNREACHED,
            immediate: entry as u32,
            depth: 0,
        };
        walk.push((entry as u32, first_child[entry]));
        while let Some(&(block, next_child)) = walk.last() {
            if next_child != NO_BLOCK {
                if let Some(top) = walk.last_mut() {
                    top.1 = next_sibling[next_child as usize];
                }
                counter += 1;
                let child_index = next_child as usize;
                nodes[child_index] = DominanceNode {
                    enter: counter,
                    exit: Self::UNREACHED,
                    immediate: immediate[child_index],
                    depth: nodes[block as usize].depth + 1,
                };
                walk.push((next_child, first_child[child_index]));
            } else {
                counter += 1;
                nodes[block as usize].exit = counter;
                walk.pop();
            }
        }
        Ok(Self {
            function: function_index,
            nodes: nodes.into_boxed_slice(),
        })
    }

    pub(crate) fn function(&self) -> usize {
        self.function
    }

    /// Whether `block` is reachable from the function's entry block.
    pub(crate) fn is_reachable(&self, block: usize) -> bool {
        self.nodes
            .get(block)
            .is_some_and(|node| node.enter != Self::UNREACHED)
    }

    /// Whether every path from the entry to `block` passes through `anchor`.
    /// A block the entry cannot reach is dominated by nothing.
    pub(crate) fn dominates(&self, anchor: usize, block: usize) -> bool {
        let (Some(anchor_node), Some(block_node)) = (self.nodes.get(anchor), self.nodes.get(block))
        else {
            return false;
        };
        anchor_node.enter != Self::UNREACHED
            && block_node.enter != Self::UNREACHED
            && anchor_node.enter <= block_node.enter
            && block_node.exit <= anchor_node.exit
    }

    /// Returns the lowest common dominator of all blocks in `blocks`, or `None`
    /// if `blocks` is empty or any block is out of range or unreachable.
    pub(crate) fn lowest_common_dominator(&self, blocks: &[usize]) -> Option<usize> {
        let (&first, rest) = blocks.split_first()?;
        if !self.is_reachable(first) {
            return None;
        }
        let mut common = first as u32;
        for &next_block in rest {
            if !self.is_reachable(next_block) {
                return None;
            }
            let mut candidate = next_block as u32;
            while common != candidate {
                let common_node = self.nodes[common as usize];
                let candidate_node = self.nodes[candidate as usize];
                if common_node.depth > candidate_node.depth {
                    common = common_node.immediate;
                } else if candidate_node.depth > common_node.depth {
                    candidate = candidate_node.immediate;
                } else {
                    common = common_node.immediate;
                    candidate = candidate_node.immediate;
                }
            }
        }
        Some(common as usize)
    }
}

/// Refuse a rewrite unless every reachable block in `use_blocks` is dominated
/// by `anchor`. Unreachable blocks have no path from the entry, so uses there
/// never execute at runtime and remain spillable/rematerializable when
/// allocation still assigns homes to unreachable blocks.
pub(crate) fn require_dominated_uses(
    dominance: &BlockDominance,
    function_index: usize,
    function: &SelectedFunction,
    anchor: usize,
    use_blocks: &[usize],
) -> Result<(), RuntimeSpillError> {
    if dominance.function != function_index || dominance.nodes.len() != function.blocks.len() {
        return Err(RuntimeSpillError::SourceMismatch);
    }
    if anchor >= function.blocks.len()
        || use_blocks.iter().any(|&block| {
            block >= function.blocks.len()
                || (dominance.is_reachable(block) && !dominance.dominates(anchor, block))
        })
    {
        return Err(RuntimeSpillError::UnsupportedUse);
    }
    Ok(())
}

/// Borrowed definitions and use sites checked by [`require_defined_uses`].
pub(crate) struct DefinedUseSet<'a> {
    pub(crate) definitions: &'a [super::StorageDefinition],
    pub(crate) use_blocks: &'a [usize],
    pub(crate) use_positions: &'a [super::slot::BlockUsePositions],
    pub(crate) retained_uses: &'a [(selected_instructions::SelectedInstructionId, u16)],
    pub(crate) structural_uses: &'a [super::StructuralArgumentUse],
}

/// Refuse a multi-definition runtime spill unless every path from the function
/// entry to any reachable use passes through at least one storage definition
/// before that use executes.
///
/// For a single-definition register whose origin dominates all uses,
/// [`require_dominated_uses`] suffices. Multi-definition registers (such as
/// loop-carried scalar registers initialized in a preheader and updated in a
/// loop body) can legitimately use the value in the origin block before the
/// origin instruction executes, or in sibling blocks dominated by another
/// definition rather than the origin block.
pub(crate) fn require_defined_uses(
    dominance: &BlockDominance,
    function_index: usize,
    function: &SelectedFunction,
    uses: DefinedUseSet<'_>,
) -> Result<(), RuntimeSpillError> {
    let DefinedUseSet {
        definitions,
        use_blocks,
        use_positions,
        retained_uses,
        structural_uses,
    } = uses;
    if dominance.function != function_index || dominance.nodes.len() != function.blocks.len() {
        return Err(RuntimeSpillError::SourceMismatch);
    }
    let block_count = function.blocks.len();
    let entry_index = function
        .block_index(function.entry_block)
        .ok_or(RuntimeSpillError::SourceMismatch)?;

    // Earliest instruction index in each block strictly after which the
    // spilled register is defined (0 for BlockStart, instruction_index + 1 for
    // AfterInstruction / AfterUseDef).
    let mut earliest_definition_position: Vec<Option<usize>> = vec![None; block_count];
    for definition in definitions {
        if definition.block_index >= block_count {
            return Err(RuntimeSpillError::UnsupportedUse);
        }
        let position = match definition.position {
            super::StoragePosition::BlockStart => 0,
            super::StoragePosition::AfterInstruction(instruction_id)
            | super::StoragePosition::AfterUseDef {
                instruction: instruction_id,
                ..
            } => {
                let instruction_index = function
                    .blocks
                    .instruction_index_in_block(definition.block_index, instruction_id)
                    .ok_or(RuntimeSpillError::UnsupportedUse)?;
                instruction_index
                    .checked_add(1)
                    .ok_or(RuntimeSpillError::IdentityOverflow)?
            }
        };
        let slot = &mut earliest_definition_position[definition.block_index];
        *slot = Some(slot.map_or(position, |existing| existing.min(position)));
    }

    let mut requires_live_in = vec![false; block_count];
    for &block_index in use_blocks {
        if block_index >= block_count {
            return Err(RuntimeSpillError::UnsupportedUse);
        }
        let positions = &use_positions[block_index];
        match earliest_definition_position[block_index] {
            None => {
                requires_live_in[block_index] = true;
            }
            Some(def_position) => {
                let has_use_before_def = positions
                    .unpinned
                    .iter()
                    .chain(&positions.pinned)
                    .chain(&positions.dedicated)
                    .any(|&use_index| use_index < def_position);
                if has_use_before_def {
                    requires_live_in[block_index] = true;
                }
            }
        }
    }
    for &(instruction_id, _) in retained_uses {
        let block_index = function
            .blocks
            .instruction_block(instruction_id)
            .ok_or(RuntimeSpillError::UnsupportedUse)?;
        let instruction_index = function
            .blocks
            .instruction_index_in_block(block_index, instruction_id)
            .ok_or(RuntimeSpillError::UnsupportedUse)?;
        if earliest_definition_position[block_index]
            .is_none_or(|def_position| instruction_index < def_position)
        {
            requires_live_in[block_index] = true;
        }
    }
    for pending in structural_uses {
        if pending.block >= block_count {
            return Err(RuntimeSpillError::UnsupportedUse);
        }
        if earliest_definition_position[pending.block] != Some(0) {
            requires_live_in[pending.block] = true;
        }
    }

    // Traverse every block reachable from entry without crossing any block
    // that defines the register. If any such block requires the register live
    // on entry, a path exists from entry to that use without a definition.
    let mut visited_without_definition = vec![false; block_count];
    let mut worklist = Vec::with_capacity(block_count.min(64));
    visited_without_definition[entry_index] = true;
    worklist.push(entry_index);
    while let Some(block_index) = worklist.pop() {
        if requires_live_in[block_index] {
            return Err(RuntimeSpillError::UnsupportedUse);
        }
        if earliest_definition_position[block_index].is_some() {
            continue;
        }
        for successor in super::control(&function.blocks[block_index].terminator)
            .1
            .into_iter()
            .flatten()
        {
            let successor_index = function
                .block_index(successor.block)
                .ok_or(RuntimeSpillError::UnsupportedControlFlow)?;
            if !visited_without_definition[successor_index] {
                visited_without_definition[successor_index] = true;
                worklist.push(successor_index);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts,
        SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance, SelectedSuccessor, SelectedSuccessorRole,
        SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId};
    use std::sync::Arc;

    fn term_inst(id: u32, kind: SelectedInstructionKind) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: register_model::RegisterConstraintKey::instruction(0),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn succ(target: u32) -> SelectedSuccessor {
        SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(1).unwrap()),
            source_target: BlockId::new(u64::from(target + 1)).unwrap(),
            block: SelectedBlockId(target),
            work: vec![],
            bindings: vec![],
            structural_bindings: vec![],
            structural_case: None,
        }
    }

    fn mk_fn(blocks: Vec<SelectedBlock>) -> SelectedFunction {
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: vec![],
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                virtual_registers: vec![],
                boundary_settlements: vec![],
            }),
            entry_block: SelectedBlockId(0),
            blocks: blocks.into(),
        }
    }

    fn mk_block(id: u32, terminator: SelectedTerminator) -> SelectedBlock {
        SelectedBlock {
            id: SelectedBlockId(id),
            origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(id + 1)).unwrap()),
            instructions: vec![],
            terminator,
        }
    }

    #[test]
    fn flat_dominance_handles_single_block_diamond_loop_and_unreachable() {
        // Single-block fast path (return).
        let single = mk_fn(vec![mk_block(
            0,
            SelectedTerminator::Return {
                psi_return_edge: EdgeId::new(1).unwrap(),
                instruction: term_inst(0, SelectedInstructionKind::ReturnUnit),
            },
        )]);
        let dom1 = BlockDominance::of_function(0, &single).unwrap();
        assert!(dom1.is_reachable(0));
        assert!(dom1.dominates(0, 0));
        assert_eq!(dom1.lowest_common_dominator(&[0]), Some(0));
        assert_eq!(dom1.lowest_common_dominator(&[]), None);

        // Diamond + loop back-edge + unreachable block 4:
        // b0 -> {b1, b2}, b1 -> b3, b2 -> b3, b3 -> {b0, b3}, b4 unreachable.
        let function = mk_fn(vec![
            mk_block(
                0,
                SelectedTerminator::ConditionalBranch {
                    instruction: term_inst(10, SelectedInstructionKind::Jump),
                    when_nonzero: succ(1),
                    when_zero: succ(2),
                },
            ),
            mk_block(
                1,
                SelectedTerminator::Jump {
                    instruction: term_inst(11, SelectedInstructionKind::Jump),
                    successor: succ(3),
                },
            ),
            mk_block(
                2,
                SelectedTerminator::Jump {
                    instruction: term_inst(12, SelectedInstructionKind::Jump),
                    successor: succ(3),
                },
            ),
            mk_block(
                3,
                SelectedTerminator::ConditionalBranch {
                    instruction: term_inst(13, SelectedInstructionKind::Jump),
                    when_nonzero: succ(0),
                    when_zero: succ(3),
                },
            ),
            mk_block(
                4,
                SelectedTerminator::Return {
                    psi_return_edge: EdgeId::new(1).unwrap(),
                    instruction: term_inst(14, SelectedInstructionKind::ReturnUnit),
                },
            ),
        ]);
        let dom = BlockDominance::of_function(2, &function).unwrap();
        assert_eq!(dom.function(), 2);
        assert!(dom.dominates(0, 1));
        assert!(dom.dominates(0, 2));
        assert!(dom.dominates(0, 3));
        assert!(!dom.dominates(1, 3));
        assert!(!dom.dominates(2, 3));
        assert!(!dom.is_reachable(4));
        assert!(!dom.dominates(0, 4));
        // Unreachable block 4 is admitted by require_dominated_uses, while b1 does not dominate b3.
        assert!(require_dominated_uses(&dom, 2, &function, 0, &[1, 3, 4]).is_ok());
        assert!(require_dominated_uses(&dom, 2, &function, 1, &[3]).is_err());
        assert_eq!(dom.lowest_common_dominator(&[1, 2]), Some(0));
        assert_eq!(dom.lowest_common_dominator(&[1, 3]), Some(0));
        assert_eq!(dom.lowest_common_dominator(&[3, 3]), Some(3));
        assert_eq!(dom.lowest_common_dominator(&[1, 4]), None);
    }
}
