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
        // Successors are resolved only for blocks the entry reaches.
        let mut successors: Vec<Vec<usize>> = vec![Vec::new(); block_count];
        let resolve =
            |block: usize, successors: &mut Vec<Vec<usize>>| -> Result<(), RuntimeSpillError> {
                for successor in control(&function.blocks[block].terminator)
                    .1
                    .into_iter()
                    .flatten()
                {
                    successors[block].push(position(successor.block)?);
                }
                Ok(())
            };
        let mut visited = vec![false; block_count];
        let mut postorder = Vec::with_capacity(block_count);
        let mut walk: Vec<(usize, usize)> = vec![(entry, 0)];
        visited[entry] = true;
        resolve(entry, &mut successors)?;
        while let Some(&(block, next)) = walk.last() {
            if let Some(&successor) = successors[block].get(next) {
                if let Some(top) = walk.last_mut() {
                    top.1 += 1;
                }
                if !visited[successor] {
                    visited[successor] = true;
                    resolve(successor, &mut successors)?;
                    walk.push((successor, 0));
                }
            } else {
                postorder.push(block);
                walk.pop();
            }
        }
        let mut rank = vec![u32::MAX; block_count];
        for (order, &block) in postorder.iter().rev().enumerate() {
            rank[block] = order as u32;
        }
        let mut predecessors: Vec<Vec<usize>> = vec![Vec::new(); block_count];
        for &block in &postorder {
            for &successor in &successors[block] {
                predecessors[successor].push(block);
            }
        }
        let mut immediate = vec![usize::MAX; block_count];
        immediate[entry] = entry;
        let intersect = |immediate: &[usize], mut left: usize, mut right: usize| {
            while left != right {
                while rank[left] > rank[right] {
                    left = immediate[left];
                }
                while rank[right] > rank[left] {
                    right = immediate[right];
                }
            }
            left
        };
        let mut changed = true;
        while changed {
            changed = false;
            for &block in postorder.iter().rev() {
                if block == entry {
                    continue;
                }
                let mut chosen = usize::MAX;
                for &predecessor in &predecessors[block] {
                    if immediate[predecessor] == usize::MAX {
                        continue;
                    }
                    chosen = if chosen == usize::MAX {
                        predecessor
                    } else {
                        intersect(&immediate, predecessor, chosen)
                    };
                }
                if chosen != immediate[block] {
                    immediate[block] = chosen;
                    changed = true;
                }
            }
        }
        let mut children: Vec<Vec<usize>> = vec![Vec::new(); block_count];
        for &block in &postorder {
            if block != entry {
                children[immediate[block]].push(block);
            }
        }
        let mut enter = vec![Self::UNREACHED; block_count];
        let mut exit = vec![Self::UNREACHED; block_count];
        let mut counter = 0u32;
        let mut walk: Vec<(usize, usize)> = vec![(entry, 0)];
        enter[entry] = counter;
        while let Some(&(block, next)) = walk.last() {
            if let Some(&child) = children[block].get(next) {
                if let Some(top) = walk.last_mut() {
                    top.1 += 1;
                }
                counter += 1;
                enter[child] = counter;
                walk.push((child, 0));
            } else {
                counter += 1;
                exit[block] = counter;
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
