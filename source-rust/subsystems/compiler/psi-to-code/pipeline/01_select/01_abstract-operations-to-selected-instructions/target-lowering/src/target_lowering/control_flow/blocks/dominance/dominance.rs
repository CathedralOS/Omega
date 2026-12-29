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

use crate::graph_scratch::Slab;
#[cfg(test)]
use std::collections::VecDeque;
use terminal_semantics::control_graph::dominance_forest_csr;

pub(crate) const NO_DOMINATOR: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct DomNode {
    child_start: u32,
    child_end: u32,
    tin: u32,  // Euler-tour entry timestamp; `NO_DOMINATOR` marks unreachable blocks.
    tout: u32, // Euler-tour exit timestamp; `a` dominates `b` iff `tin[a] <= tin[b]` and `tout[b] <= tout[a]`.
}

impl Default for DomNode {
    fn default() -> Self {
        Self {
            child_start: 0,
            child_end: 0,
            tin: NO_DOMINATOR,
            tout: NO_DOMINATOR,
        }
    }
}

/// Dominator tree with each node's children ordered by reverse postorder.
///
/// In any acyclic CFG, preorder DFS of this tree visits every predecessor of a
/// block before that block while keeping dominating definitions active on a
/// single scoped stack instead of cloning per-block exit tables.
#[derive(Default)]
pub(crate) struct DominatorScratch {
    rpo: Slab<usize>,
    flags: Slab<bool>,
    rpo_rank: Slab<u32>,
    stack: Slab<(u32, bool)>,
}

impl DominatorScratch {
    pub(crate) fn reset(&mut self) {
        self.rpo.reset();
        self.flags.reset();
        self.rpo_rank.reset();
        self.stack.reset();
        let bytes =
            self.rpo.bytes() + self.flags.bytes() + self.rpo_rank.bytes() + self.stack.bytes();
        if bytes > crate::graph_scratch::SCRATCH_BYTES {
            *self = Self::default();
        }
    }
}

#[derive(Default)]
pub(crate) struct DominatorTree {
    pub(crate) entry: u32,
    nodes: Vec<DomNode>,     // Per-block CSR child range and Euler timestamps.
    child_targets: Vec<u32>, // Dominator-tree children per block, sorted by ascending RPO rank.
    pub(crate) reachable_count: u32,
    pub(crate) has_backedge: bool, // True iff any reachable edge targets a block with `rpo_rank <= source_rank`.
    pub(crate) preorder: Vec<(u32, u32)>, // `(block, immediate_dominator)` pairs in dominator-tree preorder (`NO_DOMINATOR` for `entry`).
}

impl DominatorTree {
    pub(crate) fn reset(&mut self) {
        self.nodes.clear();
        self.child_targets.clear();
        self.preorder.clear();
        let bytes = self.nodes.capacity() * size_of::<DomNode>()
            + self.child_targets.capacity() * size_of::<u32>()
            + self.preorder.capacity() * size_of::<(u32, u32)>();
        if bytes > crate::graph_scratch::SCRATCH_BYTES {
            *self = Self::default();
        }
    }

    #[inline]
    pub(crate) fn set_single_block(&mut self) {
        self.entry = 0;
        self.nodes.clear();
        self.nodes.push(DomNode {
            child_start: 0,
            child_end: 0,
            tin: 0,
            tout: 1,
        });
        self.child_targets.clear();
        self.reachable_count = 1;
        self.has_backedge = false;
        self.preorder.clear();
        self.preorder.push((0, NO_DOMINATOR));
    }

    #[cfg(test)]
    pub(crate) fn compute(
        incoming_offsets: &[usize],
        incoming_targets: &[usize],
        outgoing_offsets: &[u32],
        outgoing_targets: &[u32],
        entry: usize,
    ) -> Option<Self> {
        let mut tree = Self::default();
        let mut scratch = DominatorScratch::default();
        tree.compute_into(
            &mut scratch,
            incoming_offsets,
            incoming_targets,
            outgoing_offsets,
            outgoing_targets,
            entry,
        )?;
        Some(tree)
    }

    pub(crate) fn compute_into(
        &mut self,
        scratch: &mut DominatorScratch,
        incoming_offsets: &[usize],
        incoming_targets: &[usize],
        outgoing_offsets: &[u32],
        outgoing_targets: &[u32],
        entry: usize,
    ) -> Option<()> {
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
        reverse_postorder_into(
            block_count,
            outgoing_offsets,
            outgoing_targets,
            entry,
            &mut scratch.flags,
            &mut scratch.stack,
            &mut scratch.rpo,
        )?;
        let rpo: &[usize] = &scratch.rpo;
        let roots = scratch.flags.zeroed(block_count);
        *roots.get_mut(entry)? = true;
        let forest = dominance_forest_csr(incoming_offsets, incoming_targets, rpo, roots)?;

        scratch.rpo_rank.reset();
        scratch.rpo_rank.resize(block_count, NO_DOMINATOR);
        let rpo_rank: &mut [u32] = &mut scratch.rpo_rank;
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

        self.nodes.clear();
        self.nodes.resize(block_count, DomNode::default());
        for &block in rpo {
            if let Some(parent) = forest[block].immediate_dominator() {
                self.nodes[parent].child_end += 1;
            }
        }
        let mut running = 0u32;
        for node in &mut self.nodes {
            let count = node.child_end;
            node.child_start = running;
            node.child_end = running;
            running = running.checked_add(count)?;
        }
        self.child_targets.clear();
        self.child_targets.resize(running as usize, 0u32);
        // Appending in ascending RPO order guarantees each parent's children
        // are sorted by ascending RPO rank without an extra sort pass.
        for &block in rpo {
            if let Some(parent) = forest[block].immediate_dominator() {
                let node = &mut self.nodes[parent];
                let slot = node.child_end as usize;
                self.child_targets[slot] = block as u32;
                node.child_end += 1;
            }
        }

        self.preorder.clear();
        let mut timer = 0u32;
        scratch.stack.reset();
        scratch.stack.push((entry_u32, false));
        while let Some((block, exiting)) = scratch.stack.pop() {
            let block_index = block as usize;
            if exiting {
                self.nodes[block_index].tout = timer;
                continue;
            }
            self.nodes[block_index].tin = timer;
            timer += 1;
            let dom = forest[block_index]
                .immediate_dominator()
                .map_or(NO_DOMINATOR, |parent| parent as u32);
            self.preorder.push((block, dom));
            scratch.stack.push((block, true));
            let node = self.nodes[block_index];
            let children = &self.child_targets[node.child_start as usize..node.child_end as usize];
            for &child in children.iter().rev() {
                scratch.stack.push((child, false));
            }
        }

        self.entry = entry_u32;
        self.reachable_count = rpo.len() as u32;
        self.has_backedge = has_backedge;
        Some(())
    }

    #[inline]
    pub(crate) fn children(&self, block: usize) -> &[u32] {
        let node = self.nodes[block];
        &self.child_targets[node.child_start as usize..node.child_end as usize]
    }

    #[inline]
    pub(crate) fn is_reachable(&self, block: usize) -> bool {
        self.nodes
            .get(block)
            .is_some_and(|node| node.tin != NO_DOMINATOR)
    }

    /// Returns `true` iff `dominator` dominates `target` (both reachable).
    #[inline]
    pub(crate) fn dominates(&self, dominator: usize, target: usize) -> bool {
        let (Some(dom_node), Some(target_node)) =
            (self.nodes.get(dominator), self.nodes.get(target))
        else {
            return false;
        };
        dom_node.tin != NO_DOMINATOR
            && target_node.tin != NO_DOMINATOR
            && dom_node.tin <= target_node.tin
            && target_node.tout <= dom_node.tout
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
    let mut incoming_offsets = Vec::with_capacity(incoming.len() + 1);
    let mut incoming_targets = Vec::new();
    incoming_offsets.push(0usize);
    for predecessors in incoming {
        incoming_targets.extend_from_slice(predecessors);
        incoming_offsets.push(incoming_targets.len());
    }
    let mut outgoing_offsets = Vec::with_capacity(outgoing.len() + 1);
    let mut outgoing_targets = Vec::new();
    outgoing_offsets.push(0u32);
    for successors in outgoing {
        for &target in successors {
            outgoing_targets.push(u32::try_from(target).ok()?);
        }
        outgoing_offsets.push(u32::try_from(outgoing_targets.len()).ok()?);
    }
    let solver_order =
        reverse_postorder(outgoing.len(), &outgoing_offsets, &outgoing_targets, entry)?;
    let mut roots = vec![false; incoming.len()];
    *roots.get_mut(entry)? = true;
    let forest = dominance_forest_csr(&incoming_offsets, &incoming_targets, &solver_order, &roots)?;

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
fn reverse_postorder_into(
    block_count: usize,
    outgoing_offsets: &[u32],
    outgoing_targets: &[u32],
    entry: usize,
    flags: &mut Slab<bool>,
    pending: &mut Slab<(u32, bool)>,
    postorder: &mut Slab<usize>,
) -> Option<()> {
    if block_count >= NO_DOMINATOR as usize {
        return None;
    }
    let entry_u32 = u32::try_from(entry).ok()?;
    let reached = flags.zeroed(block_count);
    pending.reset();
    pending.push((entry_u32, false));
    postorder.reset();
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
    Some(())
}

#[cfg(test)]
fn reverse_postorder(
    block_count: usize,
    outgoing_offsets: &[u32],
    outgoing_targets: &[u32],
    entry: usize,
) -> Option<Vec<usize>> {
    let mut flags = Slab::default();
    let mut pending = Slab::default();
    let mut postorder = Slab::default();
    reverse_postorder_into(
        block_count,
        outgoing_offsets,
        outgoing_targets,
        entry,
        &mut flags,
        &mut pending,
        &mut postorder,
    )?;
    Some(postorder.to_vec())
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
    let outgoing_offsets = [0u32, 2, 3, 4, 4];
    let outgoing_targets = [1u32, 3, 2, 3];
    let incoming_offsets = [0usize, 0, 1, 2, 4];
    let incoming_targets = [0usize, 1, 0, 2];
    let tree = DominatorTree::compute(
        &incoming_offsets,
        &incoming_targets,
        &outgoing_offsets,
        &outgoing_targets,
        0,
    )
    .unwrap();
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
