//! Dominance over an explicitly prepared local graph, including virtual entries.

const UNSET: u32 = u32::MAX;

/// A node's interval in the immediate-dominator forest. The graph adapter owns
/// the association between these local slots and its validated block identities.
pub struct DominanceInterval {
    parent: Option<std::num::NonZeroU32>,
    traversal_start: u32,
    traversal_end: u32,
    depth: u32,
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
    let ranked = ranked_immediate_dominators_with(
        predecessors.len(),
        |block| predecessors[block].as_slice(),
        ordered,
        roots,
    )?;
    let mut parents = vec![None; ordered.len()];
    for (&block, &parent) in ordered.iter().zip(&ranked[1..]) {
        if parent != 0 {
            parents[block] = Some(ordered[(parent - 1) as usize]);
        }
    }
    Some(parents)
}

/// Cooper, Harvey and Kennedy's iterative algorithm uses linear space.
/// Parents are reverse-postorder ranks, with rank zero for the virtual entry.
/// https://hipersoft.cs.rice.edu/grads/publications/dom14.pdf
fn ranked_immediate_dominators_with<'a>(
    count: usize,
    predecessors_of: impl Fn(usize) -> &'a [usize],
    ordered: &[usize],
    roots: &[bool],
) -> Option<Vec<u32>> {
    if ordered.len() != count || roots.len() != count || count >= (UNSET - 1) as usize {
        return None;
    }
    let mut positions = vec![UNSET; count];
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
    let mut immediate = vec![UNSET; count + 1];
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
                    intersect(common, predecessor, &immediate)
                };
            }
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
    Some(immediate)
}

fn dominance_forest_from_immediate(immediate: &[u32], ordered: &[usize]) -> Vec<DominanceInterval> {
    let count = ordered.len();
    // The tree is construction scratch, represented by links rather than one
    // small allocation per block. Only the interval rows survive publication.
    let mut first_child = vec![UNSET; count + 1];
    let mut next_sibling = vec![UNSET; count + 1];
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
    let mut pending = vec![(0u32, first_child[0])];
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

/// Compute traversal intervals for the same prepared graph as [`immediate_dominators`].
pub fn dominance_forest(
    predecessors: &[Vec<usize>],
    ordered: &[usize],
    roots: &[bool],
) -> Option<Vec<DominanceInterval>> {
    let immediate = ranked_immediate_dominators_with(
        predecessors.len(),
        |block| predecessors[block].as_slice(),
        ordered,
        roots,
    )?;
    Some(dominance_forest_from_immediate(&immediate, ordered))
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
    let immediate = ranked_immediate_dominators_with(
        count,
        |block| &predecessors[predecessor_offsets[block]..predecessor_offsets[block + 1]],
        ordered,
        roots,
    )?;
    Some(dominance_forest_from_immediate(&immediate, ordered))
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
    }
}
