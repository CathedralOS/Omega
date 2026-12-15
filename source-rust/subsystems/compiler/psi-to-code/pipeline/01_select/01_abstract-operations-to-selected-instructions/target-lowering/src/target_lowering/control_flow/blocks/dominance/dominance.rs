#[cfg(test)]
use std::collections::VecDeque;
use terminal_semantics::control_graph::immediate_dominators;

/// Dominator tree with each node's children ordered by reverse postorder.
///
/// In any acyclic CFG, preorder DFS of this tree visits every predecessor of a
/// block before that block while keeping dominating definitions active on a
/// single scoped stack instead of cloning per-block exit tables.
pub(crate) struct DominatorTree {
    pub(crate) entry: usize,
    child_offsets: Vec<usize>,
    child_targets: Vec<usize>,
    pub(crate) reachable_count: usize,
    pub(crate) has_backedge: bool,
    pub(crate) preorder: Vec<(usize, Option<usize>)>,
}

impl DominatorTree {
    pub(crate) fn compute(
        incoming: &[Vec<usize>],
        outgoing: &[Vec<usize>],
        entry: usize,
    ) -> Option<Self> {
        let block_count = incoming.len();
        let rpo = reverse_postorder(outgoing, entry)?;
        let mut roots = vec![false; block_count];
        *roots.get_mut(entry)? = true;
        let parents = immediate_dominators(incoming, &rpo, &roots)?;

        let mut rpo_rank = vec![usize::MAX; block_count];
        for (rank, &block) in rpo.iter().enumerate() {
            rpo_rank[block] = rank;
        }
        let has_backedge = rpo.iter().any(|&from| {
            let from_rank = rpo_rank[from];
            outgoing[from]
                .iter()
                .any(|&target| rpo_rank[target] <= from_rank)
        });

        let mut child_counts = vec![0usize; block_count];
        let mut total_children = 0usize;
        for &block in &rpo {
            if let Some(parent) = parents[block] {
                child_counts[parent] += 1;
                total_children += 1;
            }
        }
        let mut child_offsets = Vec::with_capacity(block_count + 1);
        let mut child_cursors = Vec::with_capacity(block_count);
        let mut running = 0usize;
        child_offsets.push(0);
        for &count in &child_counts {
            child_cursors.push(running);
            running += count;
            child_offsets.push(running);
        }
        let mut child_targets = vec![0usize; total_children];
        // Appending in ascending RPO order guarantees each parent's children
        // are sorted by ascending RPO rank without an extra sort pass.
        for &block in &rpo {
            if let Some(parent) = parents[block] {
                let slot = child_cursors[parent];
                child_targets[slot] = block;
                child_cursors[parent] = slot + 1;
            }
        }

        let mut preorder = Vec::with_capacity(rpo.len());
        let mut stack = Vec::with_capacity(rpo.len());
        stack.push(entry);
        while let Some(block) = stack.pop() {
            preorder.push((block, parents[block]));
            let children = &child_targets[child_offsets[block]..child_offsets[block + 1]];
            for &child in children.iter().rev() {
                stack.push(child);
            }
        }

        Some(Self {
            entry,
            child_offsets,
            child_targets,
            reachable_count: rpo.len(),
            has_backedge,
            preorder,
        })
    }

    #[inline]
    pub(crate) fn children(&self, block: usize) -> &[usize] {
        &self.child_targets[self.child_offsets[block]..self.child_offsets[block + 1]]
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
    let mut reached = vec![false; outgoing.len()];
    let mut pending = vec![(entry, false)];
    let mut postorder = Vec::with_capacity(outgoing.len());
    while let Some((position, finished)) = pending.pop() {
        if finished {
            postorder.push(position);
        } else if !std::mem::replace(reached.get_mut(position)?, true) {
            let successors = outgoing.get(position)?;
            pending.push((position, true));
            pending.extend(successors.iter().rev().map(|target| (*target, false)));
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
    assert_eq!(tree.children(0), &[1, 3]);
    let visit_positions: Vec<usize> = tree.preorder.iter().map(|&(block, _)| block).collect();
    let deep_pos = visit_positions.iter().position(|&b| b == 2).unwrap();
    let join_pos = visit_positions.iter().position(|&b| b == 3).unwrap();
    assert!(deep_pos < join_pos);
}
