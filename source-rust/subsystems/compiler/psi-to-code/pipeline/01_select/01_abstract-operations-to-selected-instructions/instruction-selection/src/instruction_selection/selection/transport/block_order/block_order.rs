// Derives a deterministic topological-with-cycle-fallback block order for
// instruction selection over a function's structural CFG.
//
// We flatten each block's structural successors into CSR arrays (`out_offsets`,
// `out_targets`), run an iterative DFS from `entry` to build reverse postorder
// (rejecting graphs with unreachable blocks), and then greedily select the
// lowest-index block whose remaining incoming edge count has hit zero via a
// min-heap. When a cycle leaves no zero-in-degree block ready, we break the
// cycle by taking the first unselected block in reverse postorder.

// Exhaustive equivalence tests against the quadratic reference ordering live in
// `block_order/tests.rs`.

use super::super::SelectedInstructionError;

use crate::graph_scratch::Slab;

#[derive(Default)]
pub(crate) struct BlockScratch {
    words: Slab<u32>,
    traversal: Traversal,
}

#[derive(Default)]
struct Traversal {
    pending: Slab<(u32, bool)>,
    ready: std::collections::BinaryHeap<std::cmp::Reverse<u32>>,
    order: Slab<usize>,
    positions: Slab<usize>,
}

impl BlockScratch {
    pub(crate) fn reset(&mut self) -> usize {
        self.words.reset();
        let traversal = &mut self.traversal;
        traversal.pending.reset();
        traversal.ready.clear();
        traversal.order.reset();
        let bytes = self.words.bytes()
            + traversal.pending.bytes()
            + traversal.ready.capacity() * size_of::<std::cmp::Reverse<u32>>()
            + traversal.order.bytes()
            + traversal.positions.bytes();
        if bytes > crate::graph_scratch::SCRATCH_BYTES {
            *self = Self::default();
            return 0;
        }
        bytes
    }
}

pub(crate) fn derive<'scratch>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    scratch: &'scratch mut BlockScratch,
) -> Result<(&'scratch [usize], &'scratch [usize]), SelectedInstructionError> {
    let block_count = source.blocks.len();
    if block_count >= u32::MAX as usize {
        return Err(SelectedInstructionError::custody());
    }
    let entry = source
        .block_index(source.entry_block)
        .ok_or(SelectedInstructionError::custody())?;
    let words = &mut scratch.words;
    words.resize(block_count + 1, 0);
    let edge_start = words.len();
    for (index, block) in source.blocks.iter().enumerate() {
        for (target, _) in super::super::structural_successors(&block.terminator) {
            let target_index = source
                .block_index(target)
                .ok_or_else(SelectedInstructionError::custody)?;
            words.push(target_index as u32);
        }
        words[index + 1] = u32::try_from(words.len() - edge_start)
            .map_err(|_| SelectedInstructionError::custody())?;
    }
    let graph_end = words.len();
    words.resize(graph_end + 3 * block_count, 0);
    let (graph, workspace) = words.split_at_mut(graph_end);
    let (offsets, targets) = graph.split_at(edge_start);
    let traversal = &mut scratch.traversal;
    order_in(block_count, offsets, targets, entry, workspace, traversal)
        .ok_or_else(SelectedInstructionError::custody)?;
    Ok((&traversal.order, &traversal.positions))
}

#[cfg(test)]
fn ordered_blocks_csr(
    block_count: usize,
    offsets: &[u32],
    targets: &[u32],
    entry: usize,
) -> Option<Vec<usize>> {
    let mut traversal = Traversal::default();
    order_in(
        block_count,
        offsets,
        targets,
        entry,
        &mut vec![0; 3 * block_count],
        &mut traversal,
    )?;
    Some(traversal.order.to_vec())
}

// Keep the existing preference for the lowest ready block. Cycles still use
// the first unselected block in the authored depth-first fallback order.
fn order_in(
    block_count: usize,
    out_offsets: &[u32],
    out_targets: &[u32],
    entry: usize,
    workspace: &mut [u32],
    traversal: &mut Traversal,
) -> Option<()> {
    if block_count == 0
        || block_count >= u32::MAX as usize
        || entry >= block_count
        || out_offsets.len() != block_count + 1
        || out_offsets[block_count] as usize != out_targets.len()
    {
        return None;
    }
    let (remaining, rest) = workspace.split_at_mut(block_count);
    let (visited, postorder) = rest.split_at_mut(block_count);
    for &target_u32 in out_targets {
        let slot = remaining.get_mut(target_u32 as usize)?;
        *slot = slot.checked_add(1)?;
    }

    let pending = &mut traversal.pending;
    pending.push((entry as u32, false));
    let mut finished = 0;
    while let Some((block_u32, expanded)) = pending.pop() {
        let block = block_u32 as usize;
        if expanded {
            postorder[finished] = block_u32;
            finished += 1;
            continue;
        }
        if *visited.get(block)? != 0 {
            continue;
        }
        visited[block] = 1;
        pending.push((block_u32, true));
        let start = out_offsets[block] as usize;
        let end = out_offsets[block + 1] as usize;
        if start > end || end > out_targets.len() {
            return None;
        }
        for &target in out_targets[start..end].iter().rev() {
            pending.push((target, false));
        }
    }
    if finished != block_count {
        return None;
    }
    postorder.reverse();
    let ready = &mut traversal.ready;
    ready.extend(
        remaining
            .iter()
            .enumerate()
            .filter_map(|(block, &count)| (count == 0).then_some(std::cmp::Reverse(block as u32))),
    );
    let selected = visited;
    selected.fill(0);
    let order = &mut traversal.order;
    let positions = traversal.positions.zeroed(block_count);
    let mut fallback_position = 0usize;
    let mut next = entry;
    loop {
        selected[next] = 1;
        positions[next] = order.len();
        order.push(next);
        // Count and retire parallel edges together. A predecessor is done
        // only after all of its outgoing edges have been accounted for.
        let start = out_offsets[next] as usize;
        let end = out_offsets[next + 1] as usize;
        for &target_u32 in &out_targets[start..end] {
            let target = target_u32 as usize;
            remaining[target] -= 1;
            if remaining[target] == 0 && selected[target] == 0 {
                ready.push(std::cmp::Reverse(target_u32));
            }
        }
        if order.len() == block_count {
            return Some(());
        }
        let mut next_ready = None;
        while let Some(std::cmp::Reverse(block_u32)) = ready.pop() {
            let block = block_u32 as usize;
            if selected[block] == 0 {
                next_ready = Some(block);
                break;
            }
        }
        next = if let Some(block) = next_ready {
            block
        } else {
            while selected[*postorder.get(fallback_position)? as usize] != 0 {
                fallback_position += 1;
            }
            postorder[fallback_position] as usize
        };
    }
}

#[cfg(test)]
fn ordered_blocks(outgoing: &[Vec<usize>], entry: usize) -> Option<Vec<usize>> {
    let block_count = outgoing.len();
    let mut out_offsets: Vec<u32> = Vec::with_capacity(block_count + 1);
    let mut out_targets: Vec<u32> = Vec::new();
    for targets in outgoing {
        out_offsets.push(u32::try_from(out_targets.len()).ok()?);
        for &target in targets {
            out_targets.push(u32::try_from(target).ok()?);
        }
    }
    out_offsets.push(u32::try_from(out_targets.len()).ok()?);
    ordered_blocks_csr(block_count, &out_offsets, &out_targets, entry)
}

#[cfg(test)]
mod tests;
