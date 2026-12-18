// Computes conservative virtual entry roots for entry-unreachable source SCCs so disconnected cycles cannot invent dominance.
use super::{BlockId, index};
use crate::storage::places::InlineBitset;

pub(super) fn virtual_entries(
    entry: BlockId,
    pred_offsets: &[usize],
    pred_blocks: &[BlockId],
    succ_offsets: &[usize],
    succ_targets: &[BlockId],
    ordered: &[BlockId],
) -> (Vec<bool>, bool) {
    let count = pred_offsets.len().saturating_sub(1);
    let mut reachable = InlineBitset::new();
    let mut pending = vec![entry];
    while let Some(block) = pending.pop() {
        let slot = index(block.get());
        if !reachable.insert(slot) {
            continue;
        }
        pending.extend(
            succ_targets[succ_offsets[slot]..succ_offsets[slot + 1]]
                .iter()
                .copied(),
        );
    }
    // Ordinary lowered bodies have one entry-reachable component.
    if reachable.all_set(count) {
        let mut roots = vec![false; count];
        roots[index(entry.get())] = true;
        return (roots, false);
    }
    // Kosaraju's reverse walk in decreasing forward finish order identifies
    // SCCs without recursion. Only the entry-unreachable subgraph participates.
    let mut components = vec![usize::MAX; count];
    let mut component_count = 0;
    for &root in ordered {
        let slot = index(root.get());
        if reachable.contains(slot) || components[slot] != usize::MAX {
            continue;
        }
        pending.push(root);
        while let Some(block) = pending.pop() {
            let slot = index(block.get());
            if reachable.contains(slot) || components[slot] != usize::MAX {
                continue;
            }
            components[slot] = component_count;
            pending.extend(
                pred_blocks[pred_offsets[slot]..pred_offsets[slot + 1]]
                    .iter()
                    .copied(),
            );
        }
        component_count += 1;
    }
    let mut source_components = InlineBitset::all_ones(component_count);
    for block in 0..count {
        if reachable.contains(block) {
            continue;
        }
        for source in &pred_blocks[pred_offsets[block]..pred_offsets[block + 1]] {
            let source = index(source.get());
            if !reachable.contains(source) && components[source] != components[block] {
                source_components.remove(components[block]);
            }
        }
    }
    let mut roots = vec![false; count];
    roots[index(entry.get())] = true;
    let mut has_disconnected_roots = false;
    for block in 0..count {
        // Root every member of a disconnected source cycle: no arbitrary
        // cycle member or unrelated reachable block may supply its premises.
        // Blocks downstream of that component still keep their dominators.
        if !reachable.contains(block) && source_components.contains(components[block]) {
            roots[block] = true;
            has_disconnected_roots = true;
        }
    }
    (roots, has_disconnected_roots)
}
