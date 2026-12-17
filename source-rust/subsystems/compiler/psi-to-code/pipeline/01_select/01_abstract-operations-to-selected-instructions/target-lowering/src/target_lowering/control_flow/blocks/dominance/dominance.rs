#[cfg(test)]
use std::collections::VecDeque;
use terminal_semantics::control_graph::immediate_dominators;

pub(crate) const NO_DOMINATOR: u32 = u32::MAX;

/// Dominator tree with each node's children ordered by reverse postorder.
///
/// In any acyclic CFG, preorder DFS of this tree visits every predecessor of a
/// block before that block while keeping dominating definitions active on a
/// single scoped stack instead of cloning per-block exit tables.
pub(crate) struct DominatorTree {
    pub(crate) entry: u32,
    child_offsets: Vec<u32>,
    child_targets: Vec<u32>,
    pub(crate) reachable_count: u32,
    pub(crate) has_backedge: bool,
    pub(crate) preorder: Vec<(u32, u32)>,
}

impl DominatorTree {
    pub(crate) fn compute(
        incoming: &[Vec<usize>],
        outgoing: &[Vec<usize>],
        entry: usize,
    ) -> Option<Self> {
        let block_count = incoming.len();
        if block_count >= NO_DOMINATOR as usize {
            return None;
        }
        let entry_u32 = u32::try_from(entry).ok()?;
        let rpo = reverse_postorder(outgoing, entry)?;
        let mut roots = vec![false; block_count];
        *roots.get_mut(entry)? = true;
        let parents = immediate_dominators(incoming, &rpo, &roots)?;

        let mut rpo_rank = vec![NO_DOMINATOR; block_count];
        for (rank, &block) in rpo.iter().enumerate() {
            rpo_rank[block] = rank as u32;
        }
        let has_backedge = rpo.iter().any(|&from| {
            let from_rank = rpo_rank[from];
            outgoing[from]
                .iter()
                .any(|&target| rpo_rank[target] <= from_rank)
        });

        let mut child_counts = vec![0u32; block_count];
        let mut total_children = 0usize;
        for &block in &rpo {
            if let Some(parent) = parents[block] {
                child_counts[parent] += 1;
                total_children += 1;
            }
        }
        let mut child_offsets = Vec::with_capacity(block_count + 1);
        let mut child_cursors = Vec::with_capacity(block_count);
        let mut running = 0u32;
        child_offsets.push(0);
        for &count in &child_counts {
            child_cursors.push(running);
            running = running.checked_add(count)?;
            child_offsets.push(running);
        }
        let mut child_targets = vec![0u32; total_children];
        // Appending in ascending RPO order guarantees each parent's children
        // are sorted by ascending RPO rank without an extra sort pass.
        for &block in &rpo {
            if let Some(parent) = parents[block] {
                let slot = child_cursors[parent] as usize;
                child_targets[slot] = block as u32;
                child_cursors[parent] += 1;
            }
        }

        let mut preorder = Vec::with_capacity(rpo.len());
        let mut stack = Vec::with_capacity(rpo.len());
        stack.push(entry_u32);
        while let Some(block) = stack.pop() {
            let block_idx = block as usize;
            let dom = parents[block_idx].map_or(NO_DOMINATOR, |parent| parent as u32);
            preorder.push((block, dom));
            let children = &child_targets
                [child_offsets[block_idx] as usize..child_offsets[block_idx + 1] as usize];
            for &child in children.iter().rev() {
                stack.push(child);
            }
        }

        Some(Self {
            entry: entry_u32,
            child_offsets,
            child_targets,
            reachable_count: rpo.len() as u32,
            has_backedge,
            preorder,
        })
    }

    #[inline]
    pub(crate) fn children(&self, block: usize) -> &[u32] {
        &self.child_targets
            [self.child_offsets[block] as usize..self.child_offsets[block + 1] as usize]
    }
}

#[cfg(test)]
pub(crate) fn schedule(
    incoming: &[Vec<usize>],
    outgoing: &[Vec<usize>],
    entry: usize,
) -> Option<Vec<(usize, Option<usize>)>> {
    let solver_order = reverse_postorder(outgoing, entry)?;
    let mut roots = vec![false; incoming.len()];
    *roots.get_mut(entry)? = true;
    let parents = immediate_dominators(incoming, &solver_order, &roots)?;

    let mut order = Vec::with_capacity(incoming.len());
    let mut visited = roots;
    let mut pending = VecDeque::from([entry]);
    while let Some(position) = pending.pop_front() {
        order.push((position, parents[position]));
        for &target in &outgoing[position] {
            if !std::mem::replace(&mut visited[target], true) {
                pending.push_back(target);
            }
        }
    }
    Some(order)
}

// Block numbers can run opposite to control flow. Use graph order for
// convergence while keeping the returned lowering schedule breadth-first.
fn reverse_postorder(outgoing: &[Vec<usize>], entry: usize) -> Option<Vec<usize>> {
    if outgoing.len() >= NO_DOMINATOR as usize {
        return None;
    }
    let entry_u32 = u32::try_from(entry).ok()?;
    let mut reached = vec![false; outgoing.len()];
    let mut pending = vec![(entry_u32, false)];
    let mut postorder = Vec::with_capacity(outgoing.len());
    while let Some((position, finished)) = pending.pop() {
        let pos = position as usize;
        if finished {
            postorder.push(pos);
        } else if !std::mem::replace(reached.get_mut(pos)?, true) {
            let successors = outgoing.get(pos)?;
            pending.push((position, true));
            for &target in successors.iter().rev() {
                pending.push((u32::try_from(target).ok()?, false));
            }
        }
    }
    postorder.reverse();
    Some(postorder)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
#[test]
fn dominator_tree_orders_children_by_rpo_for_asymmetric_dag_joins() {
    // entry(0) -> branch_a(1) -> deep(2) -> join(3), and entry(0) -> join(3).
    // Even though join(3) is at BFS depth 1 and deep(2) is at BFS depth 2,
    // RPO-ordered dominator children visit branch_a(1) (and its child deep(2))
    // before join(3).
    let outgoing = vec![vec![1, 3], vec![2], vec![3], vec![]];
    let incoming = vec![vec![], vec![0], vec![1], vec![0, 2]];
    let tree = DominatorTree::compute(&incoming, &outgoing, 0).unwrap();
    assert!(!tree.has_backedge);
    assert_eq!(tree.children(0), &[1u32, 3u32]);
    assert_eq!(tree.preorder[0], (0u32, NO_DOMINATOR));
    let visit_positions: Vec<u32> = tree.preorder.iter().map(|&(block, _)| block).collect();
    let deep_pos = visit_positions.iter().position(|&b| b == 2).unwrap();
    let join_pos = visit_positions.iter().position(|&b| b == 3).unwrap();
    assert!(deep_pos < join_pos);
}
