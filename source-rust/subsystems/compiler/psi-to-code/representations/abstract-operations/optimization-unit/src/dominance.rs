// We compute exact dominator sets for a function's block graph using packed
// 64-bit bitsets over a sorted block roster (`blocks`). The solver builds an
// outgoing CSR adjacency table from incoming edges, orders blocks in iterative
// reverse postorder (starting from `entry_position` when present, then any
// disconnected roots), and runs a dirty-worklist greatest fixed point. When
// `block_count <= 64` (`word_count == 1`), a specialized scalar `u64` loop
// avoids scratch-buffer allocations and slice copies on every node update.

// Scope boundary: every declared block participates, including unreachable
// blocks and graphs whose entry is absent, matching the original greatest-
// fixed-point equations without imposing reachability or inventing a root.

// Exhaustive small-graph equivalence checks and 63/64/65/192/8192-block
// word-boundary tests live in `dominance/tests.rs`.

use semantic_vocabulary::BlockId;

pub struct DominatorSets {
    blocks: Vec<BlockId>, // Sorted strictly ascending; bit position `p` corresponds to `blocks[p]`.
    word_count: usize, // `blocks.len().div_ceil(64)`; stride of each block's bitset row in `rows`.
    rows: Vec<u64>, // Flat `blocks.len() * word_count` bit matrix; unused high bits in the tail word are masked to 0.
}

fn find_block_position(blocks: &[BlockId], block: BlockId) -> Option<usize> {
    if let Some(position) = (block.get() as usize).checked_sub(1)
        && blocks.get(position).copied() == Some(block)
    {
        return Some(position);
    }
    blocks.binary_search(&block).ok()
}

impl DominatorSets {
    pub fn get(&self, block: &BlockId) -> Option<DominatorSet<'_>> {
        let position = find_block_position(&self.blocks, *block)?;
        let start = position * self.word_count;
        Some(DominatorSet {
            blocks: &self.blocks,
            words: &self.rows[start..start + self.word_count],
        })
    }
}

pub struct DominatorSet<'graph> {
    blocks: &'graph [BlockId],
    words: &'graph [u64],
}

impl DominatorSet<'_> {
    pub fn contains(&self, block: &BlockId) -> bool {
        find_block_position(self.blocks, *block)
            .is_some_and(|position| self.words[position / 64] & (1 << (position % 64)) != 0)
    }
}

impl std::fmt::Debug for DominatorSet<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_set()
            .entries(
                self.blocks
                    .iter()
                    .enumerate()
                    .filter_map(|(position, block)| {
                        (self.words[position / 64] & (1 << (position % 64)) != 0).then_some(block)
                    }),
            )
            .finish()
    }
}

struct AdjacencyCsr {
    offsets: Vec<u32>, // Length `block_count + 1`; node `n`'s successors live in `targets[offsets[n]..offsets[n + 1]]`.
    targets: Vec<u32>,
}

impl AdjacencyCsr {
    fn neighbors(&self, node: usize) -> &[u32] {
        &self.targets[self.offsets[node] as usize..self.offsets[node + 1] as usize]
    }

    fn from_incoming(block_count: usize, inc_offsets: &[u32], inc_sources: &[u32]) -> Self {
        let mut offsets = vec![0u32; block_count + 1];
        for &predecessor in inc_sources {
            offsets[predecessor as usize + 1] += 1;
        }
        let mut total = 0u32;
        for slot in offsets.iter_mut().skip(1) {
            total += *slot;
            *slot = total;
        }
        let mut cursor = offsets[..block_count].to_vec();
        let mut targets = vec![0u32; total as usize];
        for target in 0..block_count {
            let start = inc_offsets[target] as usize;
            let end = inc_offsets[target + 1] as usize;
            let target_u32 = target as u32;
            for &predecessor in &inc_sources[start..end] {
                let pred = predecessor as usize;
                let target_position = cursor[pred] as usize;
                targets[target_position] = target_u32;
                cursor[pred] = (target_position + 1) as u32;
            }
        }
        Self { offsets, targets }
    }
}

// The public entry resolves every predecessor against this same sorted roster.
// Only its in-range ordinals enter the solver.
pub(super) fn solve(
    blocks: Vec<BlockId>,
    entry_position: Option<usize>,
    inc_offsets: &[u32],
    inc_sources: &[u32],
) -> DominatorSets {
    let block_count = blocks.len();
    let word_count = block_count.div_ceil(64);
    if block_count == 0 {
        return DominatorSets {
            blocks,
            word_count: 0,
            rows: Vec::new(),
        };
    }
    let outgoing = AdjacencyCsr::from_incoming(block_count, inc_offsets, inc_sources);
    let order = reverse_postorder(&outgoing, block_count, entry_position);
    let mut rows = vec![u64::MAX; block_count * word_count];
    // Clear unused high bits in the final word so unused bit positions never
    // appear set when inspecting raw rows or comparing word slices.
    if !block_count.is_multiple_of(64) {
        let last_mask = (1u64 << (block_count % 64)) - 1;
        for position in 0..block_count {
            rows[position * word_count + (word_count - 1)] = last_mask;
        }
    }
    let mut dirty = vec![true; block_count];
    if let Some(position) = entry_position {
        let start = position * word_count;
        rows[start..start + word_count].fill(0);
        rows[start + position / 64] |= 1 << (position % 64);
        dirty[position] = false;
    }
    let mut pending = block_count - usize::from(entry_position.is_some());
    if word_count == 1 {
        while pending != 0 {
            for &position_u32 in &order {
                let position = position_u32 as usize;
                if !dirty[position] {
                    continue;
                }
                dirty[position] = false;
                pending -= 1;
                let p_start = inc_offsets[position] as usize;
                let p_end = inc_offsets[position + 1] as usize;
                let predecessors = &inc_sources[p_start..p_end];
                let mut dominators = if let Some(&first) = predecessors.first() {
                    let mut bits = rows[first as usize];
                    for &predecessor in &predecessors[1..] {
                        bits &= rows[predecessor as usize];
                    }
                    bits
                } else {
                    0u64
                };
                dominators |= 1u64 << position;
                if rows[position] != dominators {
                    rows[position] = dominators;
                    for &successor in outgoing.neighbors(position) {
                        let succ = successor as usize;
                        if !dirty[succ] {
                            dirty[succ] = true;
                            pending += 1;
                        }
                    }
                }
            }
        }
    } else {
        let mut next = vec![0u64; word_count];
        while pending != 0 {
            for &position_u32 in &order {
                let position = position_u32 as usize;
                if !dirty[position] {
                    continue;
                }
                dirty[position] = false;
                pending -= 1;
                let p_start = inc_offsets[position] as usize;
                let p_end = inc_offsets[position + 1] as usize;
                let predecessors = &inc_sources[p_start..p_end];
                if let Some(&first) = predecessors.first() {
                    let fstart = first as usize * word_count;
                    next.copy_from_slice(&rows[fstart..fstart + word_count]);
                } else {
                    next.fill(0);
                }
                for &predecessor in predecessors.iter().skip(1) {
                    let pstart = predecessor as usize * word_count;
                    for (word, &predecessor_word) in
                        next.iter_mut().zip(&rows[pstart..pstart + word_count])
                    {
                        *word &= predecessor_word;
                    }
                }
                next[position / 64] |= 1 << (position % 64);
                let start = position * word_count;
                let row = &mut rows[start..start + word_count];
                if row != next.as_slice() {
                    row.copy_from_slice(&next);
                    for &successor in outgoing.neighbors(position) {
                        let succ = successor as usize;
                        if !dirty[succ] {
                            dirty[succ] = true;
                            pending += 1;
                        }
                    }
                }
            }
        }
    }
    DominatorSets {
        blocks,
        word_count,
        rows,
    }
}

fn reverse_postorder(
    outgoing: &AdjacencyCsr,
    block_count: usize,
    entry: Option<usize>,
) -> Vec<u32> {
    let mut seen = vec![false; block_count];
    let mut finished = Vec::with_capacity(block_count);
    let mut pending: Vec<(u32, u32)> = Vec::new();
    for root in entry.into_iter().chain(0..block_count) {
        if seen[root] {
            continue;
        }
        seen[root] = true;
        pending.push((root as u32, 0u32));
        while let Some((position, next)) = pending.last_mut() {
            let neighbors = outgoing.neighbors(*position as usize);
            let edge_index = *next as usize;
            if let Some(&successor) = neighbors.get(edge_index) {
                *next += 1;
                let succ = successor as usize;
                if !seen[succ] {
                    seen[succ] = true;
                    pending.push((successor, 0));
                }
            } else {
                finished.push(*position);
                pending.pop();
            }
        }
    }
    finished.reverse();
    finished
}

#[cfg(test)]
mod tests;
