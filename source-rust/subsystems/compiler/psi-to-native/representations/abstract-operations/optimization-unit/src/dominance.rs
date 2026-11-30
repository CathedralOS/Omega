//! Keep exact dominator membership without copying a tree of block IDs for
//! every block. Every declared block participates, including unreachable ones;
//! the equations retain the original greatest fixed point.

use semantic_vocabulary::BlockId;

pub struct DominatorSets {
    blocks: Vec<BlockId>,
    rows: Vec<Vec<u64>>,
}

impl DominatorSets {
    pub fn get(&self, block: &BlockId) -> Option<DominatorSet<'_>> {
        let position = self.blocks.binary_search(block).ok()?;
        Some(DominatorSet {
            blocks: &self.blocks,
            words: &self.rows[position],
        })
    }
}

pub struct DominatorSet<'graph> {
    blocks: &'graph [BlockId],
    words: &'graph [u64],
}

impl DominatorSet<'_> {
    pub fn contains(&self, block: &BlockId) -> bool {
        self.blocks
            .binary_search(block)
            .is_ok_and(|position| self.words[position / 64] & (1 << (position % 64)) != 0)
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

// The public entry resolves every predecessor against this same sorted roster.
// Only its in-range ordinals enter the solver.
pub(super) fn solve(
    blocks: Vec<BlockId>,
    entry_position: Option<usize>,
    incoming: Vec<Vec<usize>>,
) -> DominatorSets {
    let mut outgoing = vec![Vec::new(); blocks.len()];
    for (target, predecessors) in incoming.iter().enumerate() {
        for predecessor in predecessors {
            outgoing[*predecessor].push(target);
        }
    }
    let order = reverse_postorder(&outgoing, entry_position);
    let word_count = blocks.len().div_ceil(64);
    let mut universe = vec![u64::MAX; word_count];
    if !blocks.len().is_multiple_of(64)
        && let Some(last) = universe.last_mut()
    {
        *last = (1 << (blocks.len() % 64)) - 1;
    }
    let mut rows = vec![universe; blocks.len()];
    let mut dirty = vec![true; blocks.len()];
    if let Some(position) = entry_position {
        rows[position].fill(0);
        rows[position][position / 64] |= 1 << (position % 64);
        dirty[position] = false;
    }
    let mut pending = blocks.len() - usize::from(entry_position.is_some());
    let mut next = vec![0; word_count];
    while pending != 0 {
        for &position in &order {
            if !dirty[position] {
                continue;
            }
            dirty[position] = false;
            pending -= 1;
            if let Some(first) = incoming[position].first() {
                next.copy_from_slice(&rows[*first]);
            } else {
                next.fill(0);
            }
            for predecessor in incoming[position].iter().skip(1) {
                for (word, predecessor_word) in next.iter_mut().zip(&rows[*predecessor]) {
                    *word &= predecessor_word;
                }
            }
            next[position / 64] |= 1 << (position % 64);
            if rows[position] != next {
                rows[position].copy_from_slice(&next);
                for &successor in &outgoing[position] {
                    if !dirty[successor] {
                        dirty[successor] = true;
                        pending += 1;
                    }
                }
            }
        }
    }
    DominatorSets { blocks, rows }
}

fn reverse_postorder(outgoing: &[Vec<usize>], entry: Option<usize>) -> Vec<usize> {
    let mut seen = vec![false; outgoing.len()];
    let mut finished = Vec::with_capacity(outgoing.len());
    let mut pending = Vec::new();
    for root in entry.into_iter().chain(0..outgoing.len()) {
        if seen[root] {
            continue;
        }
        seen[root] = true;
        pending.push((root, 0));
        while let Some((position, next)) = pending.last_mut() {
            if let Some(&successor) = outgoing[*position].get(*next) {
                *next += 1;
                if !seen[successor] {
                    seen[successor] = true;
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
