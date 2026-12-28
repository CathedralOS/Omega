// Computes conservative virtual entry roots for entry-unreachable source SCCs so disconnected cycles cannot invent dominance.
use super::{BlockId, index};
use crate::storage::places::InlineBitset;

pub(super) fn virtual_entries(
    entry: BlockId,
    pred_offsets: &[usize],
    pred_blocks: &[BlockId],
    succ_offsets: &[usize],
    succ_targets: &[BlockId],
) -> Vec<bool> {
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
    let mut roots = vec![false; count];
    roots[index(entry.get())] = true;
    // Ordinary lowered bodies have one entry-reachable component.
    if reachable.all_set(count) {
        return roots;
    }
    // Kosaraju's two-pass SCC decomposition over only the entry-unreachable
    // subgraph finds every disconnected source SCC without recursion.
    let mut visited = InlineBitset::new();
    let mut unreachable_postorder = Vec::new();
    let mut dfs_stack: Vec<(usize, usize)> = Vec::new();
    for start in 0..count {
        if reachable.contains(start) || !visited.insert(start) {
            continue;
        }
        dfs_stack.push((start, succ_offsets[start]));
        while let Some((slot, cursor)) = dfs_stack.last_mut() {
            let current = *slot;
            if *cursor < succ_offsets[current + 1] {
                let target = index(succ_targets[*cursor].get());
                *cursor += 1;
                if !reachable.contains(target) && visited.insert(target) {
                    dfs_stack.push((target, succ_offsets[target]));
                }
            } else {
                unreachable_postorder.push(current);
                dfs_stack.pop();
            }
        }
    }
    let mut components = vec![usize::MAX; count];
    let mut component_count = 0;
    let mut reverse_pending = Vec::new();
    for root_slot in unreachable_postorder.into_iter().rev() {
        if components[root_slot] != usize::MAX {
            continue;
        }
        reverse_pending.push(root_slot);
        while let Some(slot) = reverse_pending.pop() {
            if reachable.contains(slot) || components[slot] != usize::MAX {
                continue;
            }
            components[slot] = component_count;
            for pred in &pred_blocks[pred_offsets[slot]..pred_offsets[slot + 1]] {
                reverse_pending.push(index(pred.get()));
            }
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
    for block in 0..count {
        // Root every member of a disconnected source cycle: no arbitrary
        // cycle member or unrelated reachable block may supply its premises.
        // Blocks downstream of that component still keep their dominators.
        if !reachable.contains(block) && source_components.contains(components[block]) {
            roots[block] = true;
        }
    }
    roots
}
