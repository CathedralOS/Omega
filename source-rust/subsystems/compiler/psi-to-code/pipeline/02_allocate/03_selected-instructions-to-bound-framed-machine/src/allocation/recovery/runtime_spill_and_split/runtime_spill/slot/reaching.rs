// Computes reaching spill-definition bitsets at every block entry for `slot::assign` window partitioning.

use std::collections::VecDeque;

pub(crate) const NO_LAST_DEFINITION: u32 = u32::MAX;

pub(crate) struct DefinitionEntries {
    words: usize,      // `u64` words per block (`count.div_ceil(64)`).
    entries: Vec<u64>, // Flat `[block * words .. (block + 1) * words]` reaching-definition bitsets.
}
impl DefinitionEntries {
    #[cfg(test)]
    pub(crate) fn compute(count: usize, last: &[Option<usize>], successors: &[Vec<usize>]) -> Self {
        let packed_last: Vec<u32> = last
            .iter()
            .map(|&entry| {
                entry
                    .map(|def| {
                        u32::try_from(def)
                            .ok()
                            .filter(|&id| id != NO_LAST_DEFINITION)
                            .expect("definition index fits in u32")
                    })
                    .unwrap_or(NO_LAST_DEFINITION)
            })
            .collect();
        Self::compute_with(count, &packed_last, |block| {
            successors[block].iter().copied()
        })
    }

    pub(crate) fn compute_with<I: IntoIterator<Item = usize>>(
        count: usize,
        last: &[u32],
        mut successors_of: impl FnMut(usize) -> I,
    ) -> Self {
        let words = count.div_ceil(64);
        if words == 0 || last.is_empty() {
            return Self {
                words,
                entries: vec![0; words * last.len()],
            };
        }
        let mut result = Self {
            words,
            entries: vec![0; words * last.len()],
        };
        let mut pending: VecDeque<u32> = VecDeque::with_capacity(last.len().min(64));
        let mut queued = vec![false; last.len()];
        for (block, &value) in last.iter().enumerate() {
            if value != NO_LAST_DEFINITION {
                queued[block] = true;
                pending.push_back(block as u32);
            }
        }
        // Fast path for <= 64 definitions: keep each block's bitset in a single
        // scalar `u64` with no scratch slice or inner word loop.
        if words == 1 {
            while let Some(block_u32) = pending.pop_front() {
                let block = block_u32 as usize;
                queued[block] = false;
                let last_def = last[block];
                let outgoing = if last_def != NO_LAST_DEFINITION {
                    1u64 << last_def
                } else {
                    result.entries[block]
                };
                if outgoing == 0 {
                    continue;
                }
                for destination in successors_of(block) {
                    let before = result.entries[destination];
                    let merged = before | outgoing;
                    if merged != before {
                        result.entries[destination] = merged;
                        if last[destination] == NO_LAST_DEFINITION && !queued[destination] {
                            queued[destination] = true;
                            pending.push_back(destination as u32);
                        }
                    }
                }
            }
            return result;
        }
        let mut state = result.scratch();
        while let Some(block_u32) = pending.pop_front() {
            let block = block_u32 as usize;
            queued[block] = false;
            let last_def = last[block];
            if last_def != NO_LAST_DEFINITION {
                replace(&mut state, last_def as usize);
            } else {
                result.copy_into(block, &mut state);
            }
            for destination in successors_of(block) {
                let row = &mut result.entries[destination * words..(destination + 1) * words];
                let mut changed = false;
                for (word, incoming) in row.iter_mut().zip(&state) {
                    let merged = *word | *incoming;
                    changed |= merged != *word;
                    *word = merged;
                }
                if changed && last[destination] == NO_LAST_DEFINITION && !queued[destination] {
                    queued[destination] = true;
                    pending.push_back(destination as u32);
                }
            }
        }
        result
    }
    pub(crate) fn scratch(&self) -> Vec<u64> {
        vec![0; self.words]
    }
    pub(crate) fn copy_into(&self, block: usize, state: &mut [u64]) {
        state.copy_from_slice(&self.entries[block * self.words..(block + 1) * self.words]);
    }
}
pub(crate) fn replace(state: &mut [u64], definition: usize) {
    state.fill(0);
    state[definition / 64] = 1u64 << (definition % 64);
}
pub(crate) fn members(state: &[u64]) -> impl Iterator<Item = usize> + '_ {
    state
        .iter()
        .copied()
        .enumerate()
        .flat_map(|(word, mut bits)| {
            std::iter::from_fn(move || {
                if bits == 0 {
                    return None;
                }
                let bit = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                Some(word * 64 + bit)
            })
        })
}
#[cfg(test)]
mod tests;

#[cfg(test)]
mod fast_path_tests {
    use super::{DefinitionEntries, members};

    #[test]
    fn zero_single_and_multi_word_reaching_agree_across_diamonds_and_loops() {
        let empty = DefinitionEntries::compute(0, &[None, None], &[vec![1], vec![]]);
        assert!(empty.scratch().is_empty());

        // Single-word boundary (definition 63 in block 1, definition 0 in block 0, joined at block 2).
        let single = DefinitionEntries::compute(
            64,
            &[Some(0), Some(63), None, None],
            &[vec![2], vec![2], vec![3], vec![2]],
        );
        let mut state = single.scratch();
        single.copy_into(3, &mut state);
        assert_eq!(members(&state).collect::<Vec<_>>(), vec![0, 63]);

        // Multi-word boundary (definition 64 in second word).
        let multi = DefinitionEntries::compute(
            65,
            &[Some(0), Some(64), None, None],
            &[vec![2], vec![2], vec![3], vec![2]],
        );
        let mut multi_state = multi.scratch();
        multi.copy_into(3, &mut multi_state);
        assert_eq!(members(&multi_state).collect::<Vec<_>>(), vec![0, 64]);
    }
}
