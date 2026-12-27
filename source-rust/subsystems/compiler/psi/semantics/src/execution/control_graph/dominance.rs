// Cooper-Harvey-Kennedy immediate dominators and O(1) DFS traversal-interval
// trees over local integer-indexed graphs, including multi-root virtual entries.

const UNSET: u32 = u32::MAX;

/// A node's interval in the immediate-dominator forest. The graph adapter owns
/// the association between these local slots and its validated block identities.
pub struct DominanceInterval {
    parent: Option<std::num::NonZeroU32>, // Stored as `local_slot + 1`; `None` means the virtual entry.
    traversal_start: u32,                 // Inclusive DFS pre-order timestamp.
    traversal_end: u32,                   // Exclusive DFS post-order timestamp.
    depth: u32, // Tree depth below the virtual entry (roots have depth 1).
}

impl DominanceInterval {
    /// The original local slot of the parent. Each virtual entry has no parent.
    pub fn immediate_dominator(&self) -> Option<usize> {
        self.parent.map(|slot| (slot.get() - 1) as usize)
    }

    pub fn dominates(&self, used: &Self) -> bool {
        self.traversal_start <= used.traversal_start && used.traversal_start < self.traversal_end
    }

    pub fn traversal_start(&self) -> usize {
        self.traversal_start as usize
    }

    pub fn depth(&self) -> usize {
        self.depth as usize
    }
}

/// Return each local slot's immediate dominator as a local slot. A parent of
/// `None` denotes the virtual entry shared by the roots.
///
/// Every root has an independent virtual entry, even if real edges enter it.
/// `ordered` must contain each local slot once in reverse postorder. Missing
/// roots, foreign slots, and nodes unreachable from the roots return `None`.
pub fn immediate_dominators(
    predecessors: &[Vec<usize>],
    ordered: &[usize],
    roots: &[bool],
) -> Option<Vec<Option<usize>>> {
    let mut scratch = crate::machine_arena::MachineSemanticArena::acquire_dominance();
    let scratch_ref = &mut *scratch;
    fill_ranked_immediate_dominators(
        predecessors.len(),
        |block| predecessors[block].as_slice(),
        ordered,
        roots,
        &mut scratch_ref.positions,
        &mut scratch_ref.immediate,
    )?;
    let mut parents = vec![None; ordered.len()];
    for (&block, &parent) in ordered.iter().zip(&scratch_ref.immediate[1..]) {
        if parent != 0 {
            parents[block] = Some(ordered[(parent - 1) as usize]);
        }
    }
    Some(parents)
}

/// Cooper, Harvey and Kennedy's iterative algorithm uses linear space.
/// Parents are reverse-postorder ranks, with rank zero for the virtual entry.
/// https://hipersoft.cs.rice.edu/grads/publications/dom14.pdf
fn fill_ranked_immediate_dominators<'a>(
    count: usize,
    predecessors_of: impl Fn(usize) -> &'a [usize],
    ordered: &[usize],
    roots: &[bool],
    positions: &mut Vec<u32>,
    immediate: &mut Vec<u32>,
) -> Option<()> {
    if ordered.len() != count || roots.len() != count || count >= (UNSET - 1) as usize {
        return None;
    }
    positions.clear();
    positions.resize(count, UNSET);
    for (position, &block) in ordered.iter().enumerate() {
        let slot = positions.get_mut(block)?;
        if *slot != UNSET {
            return None;
        }
        *slot = (position + 1) as u32;
    }
    for block in 0..count {
        if predecessors_of(block).iter().any(|&pred| pred >= count) {
            return None;
        }
    }
    // Position zero is the virtual entry. Actual nodes are ranked from one,
    // so all roots meet there without inventing a dominating executable block.
    immediate.clear();
    immediate.resize(count + 1, UNSET);
    immediate[0] = 0;
    for (block, &is_root) in roots.iter().enumerate() {
        if is_root {
            immediate[positions[block] as usize] = 0;
        }
    }
    loop {
        let mut changed = false;
        for (offset, &block) in ordered.iter().enumerate() {
            if roots[block] {
                continue;
            }
            let position = (offset + 1) as u32;
            let mut common = UNSET;
            for &predecessor in predecessors_of(block) {
                let predecessor = positions[predecessor];
                if immediate[predecessor as usize] == UNSET {
                    continue;
                }
                common = if common == UNSET {
                    predecessor
                } else {
                    intersect(common, predecessor, immediate)
                };
            }
            // In a valid reverse postorder, every dominating ancestor has a
            // strictly smaller rank than `position`; seeing `common >= position`
            // means the input numbering is not a valid RPO for the reachable graph.
            if common != UNSET && common >= position {
                return None;
            }
            if immediate[position as usize] != common {
                immediate[position as usize] = common;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    if immediate.contains(&UNSET) {
        return None;
    }
    Some(())
}

fn dominance_forest_from_immediate(
    immediate: &[u32],
    ordered: &[usize],
    first_child: &mut Vec<u32>,
    next_sibling: &mut Vec<u32>,
    pending: &mut Vec<(u32, u32)>,
) -> Vec<DominanceInterval> {
    let count = ordered.len();
    // The tree is construction scratch, represented by links rather than one
    // small allocation per block. Only the interval rows survive publication.
    first_child.clear();
    first_child.resize(count + 1, UNSET);
    next_sibling.clear();
    next_sibling.resize(count + 1, UNSET);
    for position in 1..=count {
        let parent = immediate[position] as usize;
        next_sibling[position] = first_child[parent];
        first_child[parent] = position as u32;
    }
    let mut nodes: Vec<_> = (0..count)
        .map(|_| DominanceInterval {
            parent: None,
            traversal_start: 0,
            traversal_end: 0,
            depth: 0,
        })
        .collect();
    let mut clock = 0u32;
    pending.clear();
    pending.push((0u32, first_child[0]));
    while let Some((parent, child)) = pending.last_mut() {
        if *child == UNSET {
            if *parent != 0 {
                nodes[ordered[(*parent - 1) as usize]].traversal_end = clock;
            }
            pending.pop();
            continue;
        }
        let position = *child;
        *child = next_sibling[position as usize];
        let depth = if *parent == 0 {
            1
        } else {
            nodes[ordered[(*parent - 1) as usize]].depth + 1
        };
        let node = &mut nodes[ordered[(position - 1) as usize]];
        node.parent = parent
            .checked_sub(1)
            .and_then(|rank| std::num::NonZeroU32::new(ordered[rank as usize] as u32 + 1));
        node.traversal_start = clock;
        node.depth = depth;
        clock += 1;
        pending.push((position, first_child[position as usize]));
    }
    nodes
}

fn dominance_forest_from_immediate_identity(
    immediate: &[u32],
    first_child: &mut Vec<u32>,
    next_sibling: &mut Vec<u32>,
    pending: &mut Vec<(u32, u32)>,
) -> Vec<DominanceInterval> {
    let count = immediate.len().saturating_sub(1);
    first_child.clear();
    first_child.resize(count + 1, UNSET);
    next_sibling.clear();
    next_sibling.resize(count + 1, UNSET);
    for position in 1..=count {
        let parent = immediate[position] as usize;
        next_sibling[position] = first_child[parent];
        first_child[parent] = position as u32;
    }
    let mut nodes: Vec<_> = (0..count)
        .map(|_| DominanceInterval {
            parent: None,
            traversal_start: 0,
            traversal_end: 0,
            depth: 0,
        })
        .collect();
    let mut clock = 0u32;
    pending.clear();
    pending.push((0u32, first_child[0]));
    while let Some((parent, child)) = pending.last_mut() {
        if *child == UNSET {
            if *parent != 0 {
                nodes[(*parent - 1) as usize].traversal_end = clock;
            }
            pending.pop();
            continue;
        }
        let position = *child;
        *child = next_sibling[position as usize];
        let depth = if *parent == 0 {
            1
        } else {
            nodes[(*parent - 1) as usize].depth + 1
        };
        let node = &mut nodes[(position - 1) as usize];
        node.parent = parent
            .checked_sub(1)
            .and_then(|rank| std::num::NonZeroU32::new(rank + 1));
        node.traversal_start = clock;
        node.depth = depth;
        clock += 1;
        pending.push((position, first_child[position as usize]));
    }
    nodes
}

/// Compute traversal intervals for a graph already numbered in reverse
/// postorder (`0..count`) with unique root `0` and flat `u32` CSR predecessors.
/// Avoids per-block `Vec`s, `positions`, `slots`, and `roots` allocations.
pub(super) fn dominance_forest_rpo_u32_csr(
    predecessor_offsets: &[u32],
    predecessors: &[u32],
    count: usize,
) -> Option<Vec<DominanceInterval>> {
    if count >= (UNSET - 1) as usize
        || predecessor_offsets.len() != count + 1
        || predecessor_offsets.first().copied() != Some(0)
        || predecessor_offsets
            .last()
            .copied()
            .map(|offset| offset as usize)
            != Some(predecessors.len())
        || predecessor_offsets.windows(2).any(|pair| pair[0] > pair[1])
    {
        return None;
    }
    if count == 0 {
        return Some(Vec::new());
    }
    let count_u32 = count as u32;
    if predecessors.iter().any(|&pred| pred >= count_u32) {
        return None;
    }
    let mut scratch = crate::machine_arena::MachineSemanticArena::acquire_dominance();
    let scratch_ref = &mut *scratch;
    // Position zero is the virtual entry; RPO block `b` has rank `b + 1`.
    scratch_ref.immediate.clear();
    scratch_ref.immediate.resize(count + 1, UNSET);
    scratch_ref.immediate[0] = 0;
    scratch_ref.immediate[1] = 0;
    loop {
        let mut changed = false;
        for block in 1..count {
            let position = (block + 1) as u32;
            let start = predecessor_offsets[block] as usize;
            let end = predecessor_offsets[block + 1] as usize;
            let mut common = UNSET;
            for &pred in &predecessors[start..end] {
                let pred_rank = pred + 1;
                if scratch_ref.immediate[pred_rank as usize] == UNSET {
                    continue;
                }
                common = if common == UNSET {
                    pred_rank
                } else {
                    intersect(common, pred_rank, &scratch_ref.immediate)
                };
            }
            // In a valid reverse postorder, every dominating ancestor has a
            // strictly smaller rank than `position`; seeing `common >= position`
            // means the input numbering is not a valid RPO for the reachable graph.
            if common != UNSET && common >= position {
                return None;
            }
            if scratch_ref.immediate[position as usize] != common {
                scratch_ref.immediate[position as usize] = common;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    if scratch_ref.immediate.contains(&UNSET) {
        return None;
    }
    Some(dominance_forest_from_immediate_identity(
        &scratch_ref.immediate,
        &mut scratch_ref.first_child,
        &mut scratch_ref.next_sibling,
        &mut scratch_ref.pending,
    ))
}

/// Compute traversal intervals for the same prepared graph as [`immediate_dominators`].
pub fn dominance_forest(
    predecessors: &[Vec<usize>],
    ordered: &[usize],
    roots: &[bool],
) -> Option<Vec<DominanceInterval>> {
    let mut scratch = crate::machine_arena::MachineSemanticArena::acquire_dominance();
    let scratch_ref = &mut *scratch;
    fill_ranked_immediate_dominators(
        predecessors.len(),
        |block| predecessors[block].as_slice(),
        ordered,
        roots,
        &mut scratch_ref.positions,
        &mut scratch_ref.immediate,
    )?;
    Some(dominance_forest_from_immediate(
        &scratch_ref.immediate,
        ordered,
        &mut scratch_ref.first_child,
        &mut scratch_ref.next_sibling,
        &mut scratch_ref.pending,
    ))
}

/// Compute traversal intervals from a flat CSR predecessor table without
/// allocating one `Vec<usize>` per block.
pub fn dominance_forest_csr(
    predecessor_offsets: &[usize],
    predecessors: &[usize],
    ordered: &[usize],
    roots: &[bool],
) -> Option<Vec<DominanceInterval>> {
    let count = ordered.len();
    if predecessor_offsets.len() != count + 1
        || predecessor_offsets.first().copied() != Some(0)
        || predecessor_offsets.last().copied() != Some(predecessors.len())
        || predecessor_offsets.windows(2).any(|pair| pair[0] > pair[1])
    {
        return None;
    }
    let mut scratch = crate::machine_arena::MachineSemanticArena::acquire_dominance();
    let scratch_ref = &mut *scratch;
    fill_ranked_immediate_dominators(
        count,
        |block| &predecessors[predecessor_offsets[block]..predecessor_offsets[block + 1]],
        ordered,
        roots,
        &mut scratch_ref.positions,
        &mut scratch_ref.immediate,
    )?;
    Some(dominance_forest_from_immediate(
        &scratch_ref.immediate,
        ordered,
        &mut scratch_ref.first_child,
        &mut scratch_ref.next_sibling,
        &mut scratch_ref.pending,
    ))
}

fn intersect(mut first: u32, mut second: u32, immediate: &[u32]) -> u32 {
    while first != second {
        if first > second {
            first = immediate[first as usize];
        } else {
            second = immediate[second as usize];
        }
    }
    first
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diamond_and_multiple_entries_keep_exact_dominators() {
        assert_eq!(std::mem::size_of::<DominanceInterval>(), 16);
        let predecessors = vec![vec![], vec![0], vec![0], vec![1, 2]];
        let offsets = [0usize, 0, 1, 2, 4];
        let flat = [0usize, 0, 1, 2];
        let nodes =
            dominance_forest(&predecessors, &[0, 2, 1, 3], &[true, false, false, false]).unwrap();
        let csr_nodes =
            dominance_forest_csr(&offsets, &flat, &[0, 2, 1, 3], &[true, false, false, false])
                .unwrap();
        assert!(nodes[0].dominates(&nodes[3]));
        assert!(!nodes[1].dominates(&nodes[3]));
        assert_eq!(nodes[3].depth(), 2);
        for (a, b) in nodes.iter().zip(&csr_nodes) {
            assert_eq!(a.immediate_dominator(), b.immediate_dominator());
            assert_eq!(a.traversal_start(), b.traversal_start());
            assert_eq!(a.depth(), b.depth());
        }
        let nodes =
            dominance_forest(&predecessors, &[0, 2, 1, 3], &[true, false, true, false]).unwrap();
        let csr_nodes =
            dominance_forest_csr(&offsets, &flat, &[0, 2, 1, 3], &[true, false, true, false])
                .unwrap();
        assert!(!nodes[0].dominates(&nodes[3]));
        assert_eq!(nodes[3].depth(), 1);
        for (a, b) in nodes.iter().zip(&csr_nodes) {
            assert_eq!(a.immediate_dominator(), b.immediate_dominator());
            assert_eq!(a.traversal_start(), b.traversal_start());
            assert_eq!(a.depth(), b.depth());
        }
    }

    #[test]
    fn incomplete_or_foreign_topology_has_no_tree() {
        assert!(dominance_forest(&[], &[], &[]).unwrap().is_empty());
        assert!(
            dominance_forest_csr(&[0], &[], &[], &[])
                .unwrap()
                .is_empty()
        );
        assert!(dominance_forest_csr(&[], &[], &[], &[]).is_none());
        assert!(dominance_forest_csr(&[0, 2, 1], &[0, 0], &[0, 1], &[true, false]).is_none());
        assert!(dominance_forest_csr(&[0, 1], &[], &[0], &[true]).is_none());
        assert!(dominance_forest(&[vec![]], &[], &[true]).is_none());
        assert!(dominance_forest(&[vec![]], &[1], &[true]).is_none());
        assert!(dominance_forest(&[vec![]], &[0], &[]).is_none());
        assert!(dominance_forest(&[vec![1]], &[0], &[true]).is_none());
        assert!(dominance_forest(&[vec![]], &[0], &[false]).is_none());
        assert!(dominance_forest(&[vec![0]], &[0], &[false]).is_none());
        assert!(dominance_forest(&[vec![], vec![0]], &[0, 0], &[true, false]).is_none());
        assert!(dominance_forest(&[vec![], vec![0]], &[1, 0], &[true, false]).is_none());
        assert!(dominance_forest_rpo_u32_csr(&[], &[], 0).is_none());
        assert!(
            dominance_forest_rpo_u32_csr(&[0], &[], 0)
                .unwrap()
                .is_empty()
        );
        assert!(dominance_forest_rpo_u32_csr(&[0, 2, 1], &[0, 0], 2).is_none());
        assert!(dominance_forest_rpo_u32_csr(&[0, 0, 1], &[2], 2).is_none());
        assert!(dominance_forest_rpo_u32_csr(&[0, 0, 1], &[1], 2).is_none());
        assert!(dominance_forest_rpo_u32_csr(&[0, 0, 0], &[], 2).is_none());
    }

    #[test]
    fn rpo_u32_csr_matches_dominance_forest_past_64_blocks() {
        // 72-block chain with diamond branches and loop back-edges, already in RPO 0..72.
        let count = 72usize;
        let mut pred_vecs = vec![Vec::new(); count];
        for (block, preds) in pred_vecs.iter_mut().enumerate().skip(1) {
            if block == 71 {
                preds.push(69);
                preds.push(70);
            } else if block == 70 {
                preds.push(68);
            } else {
                preds.push(block - 1);
            }
            if block % 10 == 0 && block + 3 < 70 {
                // Loop back-edge from block + 3 -> block (higher RPO -> lower RPO).
                preds.push(block + 3);
            }
        }
        let mut offsets = Vec::with_capacity(count + 1);
        let mut flat = Vec::new();
        offsets.push(0u32);
        for preds in &pred_vecs {
            flat.extend(preds.iter().map(|&p| p as u32));
            offsets.push(flat.len() as u32);
        }
        let ordered: Vec<usize> = (0..count).collect();
        let mut roots = vec![false; count];
        roots[0] = true;
        let reference = dominance_forest(&pred_vecs, &ordered, &roots).unwrap();
        let fast = dominance_forest_rpo_u32_csr(&offsets, &flat, count).unwrap();
        assert_eq!(reference.len(), fast.len());
        for (a, b) in reference.iter().zip(&fast) {
            assert_eq!(a.immediate_dominator(), b.immediate_dominator());
            assert_eq!(a.traversal_start(), b.traversal_start());
            assert_eq!(a.depth(), b.depth());
        }
        assert_eq!(fast[71].immediate_dominator(), Some(68));
        assert!(fast[68].dominates(&fast[71]));
        assert!(!fast[69].dominates(&fast[71]));
    }
}
