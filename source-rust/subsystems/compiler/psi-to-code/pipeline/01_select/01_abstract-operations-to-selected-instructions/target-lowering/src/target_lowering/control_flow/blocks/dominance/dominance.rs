// Computes a CSR dominator tree (`DominatorTree`) over a function's control-flow graph
// with each parent's children ordered by ascending reverse postorder (RPO) rank.
//
// In any acyclic CFG, preorder DFS of this tree visits every predecessor of a block
// before that block while keeping dominating definitions active on a single scoped
// stack instead of cloning per-block exit tables. `DominatorTree::compute` computes
// RPO via iterative DFS, delegates immediate dominators to `dominance_forest_csr`,
// detects backedges (`rpo_rank[target] <= rpo_rank[from]`), appends children in
// ascending RPO order (avoiding a separate sort pass), and records Euler-tour
// `(tin, tout)` timestamps so `dominates` and `strictly_dominates` run in O(1).
//
// Provenance: differential tests comparing `schedule` against a reference iterative
// bitset solver live in `tests.rs`, alongside the inline asymmetric-DAG test below.

#[cfg(test)]
use std::collections::VecDeque;
use terminal_semantics::control_graph::dominance_forest_csr;

pub(crate) const NO_DOMINATOR: u32 = u32::MAX;

/// Dominator tree with each node's children ordered by reverse postorder.
///
/// In any acyclic CFG, preorder DFS of this tree visits every predecessor of a
/// block before that block while keeping dominating definitions active on a
/// single scoped stack instead of cloning per-block exit tables.
pub(crate) struct DominatorTree {
    pub(crate) entry: u32,
    child_offsets: Vec<u32>, // CSR offsets into `child_targets` (length `block_count + 1`).
    child_targets: Vec<u32>, // Dominator-tree children per block, sorted by ascending RPO rank.
    tin: Vec<u32>,           // Euler-tour entry timestamp; `NO_DOMINATOR` marks unreachable blocks.
    tout: Vec<u32>, // Euler-tour exit timestamp; `a` dominates `b` iff `tin[a] <= tin[b]` and `tout[b] <= tout[a]`.
    pub(crate) reachable_count: u32,
    pub(crate) has_backedge: bool, // True iff any reachable edge targets a block with `rpo_rank <= source_rank`.
    pub(crate) preorder: Vec<(u32, u32)>, // `(block, immediate_dominator)` pairs in dominator-tree preorder (`NO_DOMINATOR` for `entry`).
}

impl DominatorTree {
    #[inline]
    pub(crate) fn single_block() -> Self {
        Self {
            entry: 0,
            child_offsets: vec![0, 0],
            child_targets: Vec::new(),
            tin: vec![0],
            tout: vec![1],
            reachable_count: 1,
            has_backedge: false,
            preorder: vec![(0, NO_DOMINATOR)],
        }
    }

    pub(crate) fn compute(
        incoming_offsets: &[usize],
        incoming_targets: &[usize],
        outgoing_offsets: &[u32],
        outgoing_targets: &[u32],
        entry: usize,
    ) -> Option<Self> {
        let block_count = incoming_offsets.len().checked_sub(1)?;
        if block_count >= NO_DOMINATOR as usize
            || outgoing_offsets.len() != block_count + 1
            || outgoing_offsets.first().copied() != Some(0)
            || outgoing_offsets
                .last()
                .copied()
                .map(|offset| offset as usize)
                != Some(outgoing_targets.len())
        {
            return None;
        }
        let entry_u32 = u32::try_from(entry).ok()?;
        let rpo = reverse_postorder(block_count, outgoing_offsets, outgoing_targets, entry)?;
        let mut roots = vec![false; block_count];
        *roots.get_mut(entry)? = true;
        let forest = dominance_forest_csr(incoming_offsets, incoming_targets, &rpo, &roots)?;

        let mut rpo_rank = vec![NO_DOMINATOR; block_count];
        for (rank, &block) in rpo.iter().enumerate() {
            rpo_rank[block] = rank as u32;
        }
        let has_backedge = rpo.iter().any(|&from| {
            let from_rank = rpo_rank[from];
            let start = outgoing_offsets[from] as usize;
            let end = outgoing_offsets[from + 1] as usize;
            outgoing_targets[start..end]
                .iter()
                .any(|&target| rpo_rank[target as usize] <= from_rank)
        });

        let mut child_counts = vec![0u32; block_count];
        let mut total_children = 0usize;
        for &block in &rpo {
            if let Some(parent) = forest[block].immediate_dominator() {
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
            if let Some(parent) = forest[block].immediate_dominator() {
                let slot = child_cursors[parent] as usize;
                child_targets[slot] = block as u32;
                child_cursors[parent] += 1;
            }
        }

        let mut preorder = Vec::with_capacity(rpo.len());
        let mut tin = vec![NO_DOMINATOR; block_count];
        let mut tout = vec![NO_DOMINATOR; block_count];
        let mut timer = 0u32;
        let mut stack = Vec::with_capacity(rpo.len().saturating_mul(2));
        stack.push((entry_u32, false));
        while let Some((block, exiting)) = stack.pop() {
            let block_idx = block as usize;
            if exiting {
                tout[block_idx] = timer;
                continue;
            }
            tin[block_idx] = timer;
            timer += 1;
            let dom = forest[block_idx]
                .immediate_dominator()
                .map_or(NO_DOMINATOR, |parent| parent as u32);
            preorder.push((block, dom));
            stack.push((block, true));
            let children = &child_targets
                [child_offsets[block_idx] as usize..child_offsets[block_idx + 1] as usize];
            for &child in children.iter().rev() {
                stack.push((child, false));
            }
        }

        Some(Self {
            entry: entry_u32,
            child_offsets,
            child_targets,
            tin,
            tout,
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

    #[inline]
    pub(crate) fn is_reachable(&self, block: usize) -> bool {
        self.tin
            .get(block)
            .is_some_and(|&entry_time| entry_time != NO_DOMINATOR)
    }

    /// Returns `true` iff `dominator` dominates `target` (both reachable).
    #[inline]
    pub(crate) fn dominates(&self, dominator: usize, target: usize) -> bool {
        let (Some(&tin_d), Some(&tout_d)) = (self.tin.get(dominator), self.tout.get(dominator))
        else {
            return false;
        };
        let (Some(&tin_t), Some(&tout_t)) = (self.tin.get(target), self.tout.get(target)) else {
            return false;
        };
        tin_d != NO_DOMINATOR && tin_t != NO_DOMINATOR && tin_d <= tin_t && tout_t <= tout_d
    }

    /// Returns `true` iff `dominator` strictly dominates `target`.
    #[inline]
    pub(crate) fn strictly_dominates(&self, dominator: usize, target: usize) -> bool {
        dominator != target && self.dominates(dominator, target)
    }
}

#[cfg(test)]
pub(crate) fn schedule(
    incoming: &[Vec<usize>],
    outgoing: &[Vec<usize>],
    entry: usize,
) -> Option<Vec<(usize, Option<usize>)>> {
    let mut in_offsets = Vec::with_capacity(incoming.len() + 1);
    let mut in_targets = Vec::new();
    in_offsets.push(0usize);
    for preds in incoming {
        in_targets.extend_from_slice(preds);
        in_offsets.push(in_targets.len());
    }
    let mut out_offsets = Vec::with_capacity(outgoing.len() + 1);
    let mut out_targets = Vec::new();
    out_offsets.push(0u32);
    for succs in outgoing {
        for &target in succs {
            out_targets.push(u32::try_from(target).ok()?);
        }
        out_offsets.push(u32::try_from(out_targets.len()).ok()?);
    }
    let solver_order = reverse_postorder(outgoing.len(), &out_offsets, &out_targets, entry)?;
    let mut roots = vec![false; incoming.len()];
    *roots.get_mut(entry)? = true;
    let forest = dominance_forest_csr(&in_offsets, &in_targets, &solver_order, &roots)?;

    let mut order = Vec::with_capacity(incoming.len());
    let mut visited = roots;
    let mut pending = VecDeque::from([entry]);
    while let Some(position) = pending.pop_front() {
        order.push((position, forest[position].immediate_dominator()));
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
fn reverse_postorder(
    block_count: usize,
    outgoing_offsets: &[u32],
    outgoing_targets: &[u32],
    entry: usize,
) -> Option<Vec<usize>> {
    if block_count >= NO_DOMINATOR as usize {
        return None;
    }
    let entry_u32 = u32::try_from(entry).ok()?;
    let mut reached = vec![false; block_count];
    let mut pending = vec![(entry_u32, false)];
    let mut postorder = Vec::with_capacity(block_count);
    while let Some((position, finished)) = pending.pop() {
        let rpo_index = position as usize;
        if finished {
            postorder.push(rpo_index);
        } else if !std::mem::replace(reached.get_mut(rpo_index)?, true) {
            let start = *outgoing_offsets.get(rpo_index)? as usize;
            let end = *outgoing_offsets.get(rpo_index + 1)? as usize;
            let successors = outgoing_targets.get(start..end)?;
            pending.push((position, true));
            for &target in successors.iter().rev() {
                if target as usize >= block_count {
                    return None;
                }
                pending.push((target, false));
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
    let out_offsets = [0u32, 2, 3, 4, 4];
    let out_targets = [1u32, 3, 2, 3];
    let in_offsets = [0usize, 0, 1, 2, 4];
    let in_targets = [0usize, 1, 0, 2];
    let tree =
        DominatorTree::compute(&in_offsets, &in_targets, &out_offsets, &out_targets, 0).unwrap();
    assert!(!tree.has_backedge);
    assert_eq!(tree.children(0), &[1u32, 3u32]);
    assert_eq!(tree.preorder[0], (0u32, NO_DOMINATOR));
    let visit_positions: Vec<u32> = tree.preorder.iter().map(|&(block, _)| block).collect();
    let deep_pos = visit_positions
        .iter()
        .position(|&block_id| block_id == 2)
        .unwrap();
    let join_pos = visit_positions
        .iter()
        .position(|&block_id| block_id == 3)
        .unwrap();
    assert!(deep_pos < join_pos);
    // Euler dominance queries: 0 dominates all, 1 dominates 2 only, 2 does not dominate 3.
    assert!(tree.dominates(0, 0) && !tree.strictly_dominates(0, 0));
    assert!(
        tree.strictly_dominates(0, 1)
            && tree.strictly_dominates(0, 2)
            && tree.strictly_dominates(0, 3)
    );
    assert!(tree.dominates(1, 2) && tree.strictly_dominates(1, 2));
    assert!(!tree.dominates(1, 3) && !tree.dominates(2, 3) && !tree.dominates(3, 2));
    assert!(!tree.is_reachable(4) && !tree.dominates(0, 4) && !tree.dominates(4, 0));
}
