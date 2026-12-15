//! Block dominance tree and dominated-use verification for runtime spill rewrites.

use super::{RuntimeSpillError, control};
use selected_instructions::SelectedFunction;

/// Which blocks of one function dominate which. The recovery loop builds one
/// per selected program and passes it to every spill, split and
/// rematerialization it tries there, so each attempt answers its dominance
/// question by lookup instead of walking the whole graph twice. Those
/// rewrites change instructions inside blocks, never blocks or edges.
pub(crate) struct BlockDominance {
    function: usize,
    // Preorder entry and exit counters of each block in the dominator tree.
    // `UNREACHED` marks a block the entry cannot reach.
    enter: Vec<u32>,
    exit: Vec<u32>,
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
                enter: vec![0],
                exit: vec![1],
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
            let b = block as usize;
            let next_idx = next as usize;
            let succ = if next_idx < 2 {
                successors[b][next_idx]
            } else {
                NO_BLOCK
            };
            if succ != NO_BLOCK {
                if let Some(top) = walk.last_mut() {
                    top.1 += 1;
                }
                let s = succ as usize;
                if rank[s] == NO_BLOCK {
                    rank[s] = 0;
                    resolve(s, &mut successors, &mut pred_offsets)?;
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
                let b = block as usize;
                if b == entry {
                    continue;
                }
                let start = pred_offsets[b] as usize;
                let end = pred_offsets[b + 1] as usize;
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
                if chosen != immediate[b] {
                    immediate[b] = chosen;
                    changed = true;
                }
            }
        }
        // Intrusive linked-list dominator children (`first_child` / `next_sibling`)
        // avoids `block_count` child Vec allocations.
        let mut first_child = vec![NO_BLOCK; block_count];
        let mut next_sibling = vec![NO_BLOCK; block_count];
        for &block in &postorder {
            let b = block as usize;
            if b != entry {
                let parent = immediate[b] as usize;
                next_sibling[b] = first_child[parent];
                first_child[parent] = block;
            }
        }
        let mut enter = vec![Self::UNREACHED; block_count];
        let mut exit = vec![Self::UNREACHED; block_count];
        let mut counter = 0u32;
        walk.clear();
        enter[entry] = counter;
        walk.push((entry as u32, first_child[entry]));
        while let Some(&(block, next_child)) = walk.last() {
            if next_child != NO_BLOCK {
                if let Some(top) = walk.last_mut() {
                    top.1 = next_sibling[next_child as usize];
                }
                counter += 1;
                enter[next_child as usize] = counter;
                walk.push((next_child, first_child[next_child as usize]));
            } else {
                counter += 1;
                exit[block as usize] = counter;
                walk.pop();
            }
        }
        Ok(Self {
            function: function_index,
            enter,
            exit,
        })
    }

    pub(crate) fn function(&self) -> usize {
        self.function
    }

    /// Whether `block` is reachable from the function's entry block.
    pub(crate) fn is_reachable(&self, block: usize) -> bool {
        self.enter
            .get(block)
            .is_some_and(|&enter| enter != Self::UNREACHED)
    }

    /// Whether every path from the entry to `block` passes through `anchor`.
    /// A block the entry cannot reach is dominated by nothing.
    pub(crate) fn dominates(&self, anchor: usize, block: usize) -> bool {
        let (Some(&anchor_enter), Some(&block_enter)) =
            (self.enter.get(anchor), self.enter.get(block))
        else {
            return false;
        };
        anchor_enter != Self::UNREACHED
            && block_enter != Self::UNREACHED
            && anchor_enter <= block_enter
            && self.exit[block] <= self.exit[anchor]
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
    if dominance.function != function_index || dominance.enter.len() != function.blocks.len() {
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
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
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

        // Diamond + loop back-edge + unreachable block 4:
        // b0 -> {b1, b2}, b1 -> b3, b2 -> b3, b3 -> {b0, b3}, b4 unreachable.
        let cfg = mk_fn(vec![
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
        let dom = BlockDominance::of_function(2, &cfg).unwrap();
        assert_eq!(dom.function(), 2);
        assert!(dom.dominates(0, 1));
        assert!(dom.dominates(0, 2));
        assert!(dom.dominates(0, 3));
        assert!(!dom.dominates(1, 3));
        assert!(!dom.dominates(2, 3));
        assert!(!dom.is_reachable(4));
        assert!(!dom.dominates(0, 4));
        // Unreachable block 4 is admitted by require_dominated_uses, while b1 does not dominate b3.
        assert!(require_dominated_uses(&dom, 2, &cfg, 0, &[1, 3, 4]).is_ok());
        assert!(require_dominated_uses(&dom, 2, &cfg, 1, &[3]).is_err());
    }
}
