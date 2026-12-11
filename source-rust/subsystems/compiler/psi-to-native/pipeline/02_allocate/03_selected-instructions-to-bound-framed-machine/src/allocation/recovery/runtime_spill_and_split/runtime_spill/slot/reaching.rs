use std::collections::VecDeque;

pub(crate) struct DefinitionEntries {
    words: usize,
    entries: Vec<u64>,
}
impl DefinitionEntries {
    #[cfg(test)]
    pub(crate) fn compute(count: usize, last: &[Option<usize>], successors: &[Vec<usize>]) -> Self {
        Self::compute_with(count, last, |block| successors[block].iter().copied())
    }

    pub(crate) fn compute_with<I: IntoIterator<Item = usize>>(
        count: usize,
        last: &[Option<usize>],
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
        let mut pending = VecDeque::with_capacity(last.len().min(64));
        let mut queued = vec![false; last.len()];
        for (block, value) in last.iter().enumerate() {
            if value.is_some() {
                queued[block] = true;
                pending.push_back(block);
            }
        }
        if words == 1 {
            while let Some(block) = pending.pop_front() {
                queued[block] = false;
                let outgoing = if let Some(definition) = last[block] {
                    1u64 << definition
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
                        if last[destination].is_none() && !queued[destination] {
                            queued[destination] = true;
                            pending.push_back(destination);
                        }
                    }
                }
            }
            return result;
        }
        let mut state = result.scratch();
        while let Some(block) = pending.pop_front() {
            queued[block] = false;
            if let Some(definition) = last[block] {
                replace(&mut state, definition);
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
                if changed && last[destination].is_none() && !queued[destination] {
                    queued[destination] = true;
                    pending.push_back(destination);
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
