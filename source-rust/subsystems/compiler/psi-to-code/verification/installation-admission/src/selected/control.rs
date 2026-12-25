// Support module for installation-admission::selected: builds a flat CSR CFG
// and Cooper-Harvey-Kennedy Euler-tour dominator table for O(1) dominance and
// instruction-precedence queries.

use super::Error;
use selected_instructions::{SelectedBlockId, SelectedFunction, SelectedInstructionId};

pub struct Graph {
    positions: Vec<(SelectedInstructionId, (usize, usize))>, // Sorted by `SelectedInstructionId`; maps ID -> (block_index, position_in_block).
    dom_tin: Vec<u32>, // 1-based Euler-tour entry timestamp per block; 0 means unreachable from entry.
    dom_tout: Vec<u32>, // 1-based Euler-tour exit timestamp; `a` dominates `b` iff tin[a] <= tin[b] && tout[b] <= tout[a].
}

fn compute_euler_dominators(
    count: usize,
    entry: usize,
    rpo: &[usize],
    pred_offsets: &[usize],
    pred_edges: &[usize],
) -> (Vec<u32>, Vec<u32>) {
    if count == 0 || entry >= count {
        return (vec![0u32; count], vec![0u32; count]);
    }
    if rpo.len() <= 1 {
        let mut dom_tin = vec![0u32; count];
        let mut dom_tout = vec![0u32; count];
        dom_tin[entry] = 1;
        dom_tout[entry] = 1;
        return (dom_tin, dom_tout);
    }

    let mut rpo_num = vec![usize::MAX; count];
    for (order, &block) in rpo.iter().enumerate() {
        rpo_num[block] = order;
    }

    // Cooper-Harvey-Kennedy iterative immediate dominators in O(B) space.
    let mut idom = vec![usize::MAX; count];
    idom[entry] = entry;
    let intersect = |mut left: usize, mut right: usize, idom: &[usize]| -> usize {
        while left != right {
            while rpo_num[left] > rpo_num[right] {
                left = idom[left];
            }
            while rpo_num[right] > rpo_num[left] {
                right = idom[right];
            }
        }
        left
    };
    let mut changed = true;
    while changed {
        changed = false;
        for &block in rpo.iter().skip(1) {
            let mut new_idom = usize::MAX;
            for &predecessor in &pred_edges[pred_offsets[block]..pred_offsets[block + 1]] {
                if idom[predecessor] != usize::MAX {
                    new_idom = if new_idom == usize::MAX {
                        predecessor
                    } else {
                        intersect(predecessor, new_idom, &idom)
                    };
                }
            }
            if new_idom != usize::MAX && idom[block] != new_idom {
                idom[block] = new_idom;
                changed = true;
            }
        }
    }

    // Flat CSR dominator-tree children + iterative Euler tour for O(1) dominance queries.
    let mut child_counts = vec![0u32; count];
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry && dom != usize::MAX {
            child_counts[dom] += 1;
        }
    }
    let mut child_offsets = vec![0u32; count + 1];
    for block_index in 0..count {
        child_offsets[block_index + 1] = child_offsets[block_index] + child_counts[block_index];
    }
    child_counts.copy_from_slice(&child_offsets[..count]);
    let mut child_targets = vec![0usize; child_offsets[count] as usize];
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry && dom != usize::MAX {
            let write_pos = child_counts[dom] as usize;
            child_targets[write_pos] = block_index;
            child_counts[dom] += 1;
        }
    }

    let mut dom_tin = vec![0u32; count];
    let mut dom_tout = vec![0u32; count];
    let mut timer = 0u32;
    let mut stack: Vec<(usize, usize)> = Vec::with_capacity(count.min(64));
    stack.push((entry, 0));
    while let Some((node, next_child)) = stack.pop() {
        if next_child == 0 {
            timer += 1;
            dom_tin[node] = timer;
        }
        let child_start = child_offsets[node] as usize;
        let child_end = child_offsets[node + 1] as usize;
        if child_start + next_child < child_end {
            stack.push((node, next_child + 1));
            stack.push((child_targets[child_start + next_child], 0));
        } else {
            dom_tout[node] = timer;
        }
    }
    (dom_tin, dom_tout)
}

impl Graph {
    pub fn new(function: &SelectedFunction) -> Result<Self, Error> {
        let count = function.blocks.len();
        let total_positions: usize = function
            .blocks
            .iter()
            .map(|block| block.instructions.len() + 1)
            .sum();
        let mut positions = Vec::with_capacity(total_positions);
        for (index, block) in function.blocks.iter().enumerate() {
            if block.id.0 as usize != index {
                return Err(Error::Mismatch(
                    "installation replay requires the selected block arena",
                ));
            }
            for (position, row) in block
                .instructions
                .iter()
                .chain(std::iter::once(
                    selected_instructions::terminator_instruction(&block.terminator),
                ))
                .enumerate()
            {
                positions.push((row.id, (index, position)));
            }
            for edge in selected_instructions::terminator_successors(&block.terminator) {
                if edge.block.0 as usize >= count {
                    return Err(Error::Mismatch("installation branch leaves its function"));
                }
            }
        }
        if positions.len() > 1 {
            if !positions.is_sorted_by_key(|row| row.0) {
                positions.sort_unstable_by_key(|row| row.0);
            }
            if positions.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(Error::Mismatch(
                    "installation has duplicated selected instruction IDs",
                ));
            }
        }
        let entry = function.entry_block.0 as usize;
        if entry >= count {
            return Err(Error::Mismatch("installation function has no entry"));
        }
        // Iterative DFS from entry builds both reachability and reverse postorder in O(B + E).
        let mut reachable = vec![false; count];
        let mut postorder = Vec::with_capacity(count);
        let mut dfs_stack: Vec<(usize, bool)> = Vec::with_capacity(count.min(64));
        dfs_stack.push((entry, false));
        while let Some((block, expanded)) = dfs_stack.pop() {
            if expanded {
                postorder.push(block);
                continue;
            }
            if reachable[block] {
                continue;
            }
            reachable[block] = true;
            dfs_stack.push((block, true));
            for edge in
                selected_instructions::terminator_successors(&function.blocks[block].terminator)
            {
                let next = edge.block.0 as usize;
                if !reachable[next] {
                    dfs_stack.push((next, false));
                }
            }
        }
        postorder.reverse();
        let rpo = postorder;

        // Flat CSR predecessor adjacency over reachable edges only.
        let mut pred_offsets = vec![0usize; count + 1];
        for &from in &rpo {
            for edge in
                selected_instructions::terminator_successors(&function.blocks[from].terminator)
            {
                pred_offsets[edge.block.0 as usize + 1] += 1;
            }
        }
        for block_index in 0..count {
            pred_offsets[block_index + 1] += pred_offsets[block_index];
        }
        let mut pred_edges = vec![0usize; pred_offsets[count]];
        let mut write_cursor = pred_offsets[..count].to_vec();
        for &from in &rpo {
            for edge in
                selected_instructions::terminator_successors(&function.blocks[from].terminator)
            {
                let to = edge.block.0 as usize;
                pred_edges[write_cursor[to]] = from;
                write_cursor[to] += 1;
            }
        }

        let (dom_tin, dom_tout) =
            compute_euler_dominators(count, entry, &rpo, &pred_offsets, &pred_edges);
        Ok(Self {
            positions,
            dom_tin,
            dom_tout,
        })
    }

    #[inline]
    fn is_reachable(&self, block: usize) -> bool {
        self.dom_tin.get(block).copied().unwrap_or(0) != 0
    }

    #[inline]
    fn dominates(&self, dominator: usize, block: usize) -> bool {
        if dominator >= self.dom_tin.len() || block >= self.dom_tin.len() {
            return false;
        }
        let dom_in = self.dom_tin[dominator];
        let block_in = self.dom_tin[block];
        dom_in != 0
            && block_in != 0
            && dom_in <= block_in
            && self.dom_tout[block] <= self.dom_tout[dominator]
    }

    pub fn position(&self, id: SelectedInstructionId) -> Result<(usize, usize), Error> {
        self.positions
            .binary_search_by_key(&id, |row| row.0)
            .ok()
            .map(|index| self.positions[index].1)
            .ok_or(Error::Mismatch(
                "installation instruction is outside its CFG",
            ))
    }
    pub fn precedes(
        &self,
        first: SelectedInstructionId,
        last: SelectedInstructionId,
    ) -> Result<bool, Error> {
        let (first_block, ai) = self.position(first)?;
        let (last_block, bi) = self.position(last)?;
        if !self.is_reachable(first_block) || !self.is_reachable(last_block) {
            return Ok(false);
        }
        Ok(if first_block == last_block {
            ai < bi
        } else {
            self.dominates(first_block, last_block)
        })
    }

    pub fn block_dominates(
        &self,
        block: SelectedBlockId,
        instruction: SelectedInstructionId,
    ) -> Result<bool, Error> {
        let source = block.0 as usize;
        let (destination, _) = self.position(instruction)?;
        Ok(self.is_reachable(source)
            && self.is_reachable(destination)
            && self.dominates(source, destination))
    }
}

#[cfg(test)]
mod tests {
    use super::compute_euler_dominators;

    #[test]
    fn euler_dominators_match_diamond_loop_and_unreachable_cfg() {
        // Diamond + loop: 0 -> {1, 2}, 1 -> 3, 2 -> 3, 3 -> {4, 5}, 4 -> 3; block 6 unreachable.
        let rpo = [0usize, 1, 2, 3, 4, 5];
        let pred_offsets = [0usize, 0, 1, 2, 5, 6, 7, 7];
        let pred_edges = [0usize, 0, 1, 2, 4, 3, 3];
        let (dom_tin, dom_tout) = compute_euler_dominators(7, 0, &rpo, &pred_offsets, &pred_edges);
        let dominates = |a: usize, b: usize| {
            dom_tin[a] != 0
                && dom_tin[b] != 0
                && dom_tin[a] <= dom_tin[b]
                && dom_tout[b] <= dom_tout[a]
        };
        for target in 0..6 {
            assert!(dominates(0, target));
        }
        assert!(dominates(3, 4));
        assert!(dominates(3, 5));
        assert!(!dominates(1, 3));
        assert!(!dominates(2, 3));
        assert!(!dominates(4, 5));
        assert!(!dominates(3, 0));
        assert!(!dominates(0, 6));
        assert!(!dominates(6, 6));
    }
}
