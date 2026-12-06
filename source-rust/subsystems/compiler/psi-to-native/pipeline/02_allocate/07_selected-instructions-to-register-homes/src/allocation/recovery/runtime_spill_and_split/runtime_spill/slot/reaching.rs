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
        let mut result = Self {
            words,
            entries: vec![0; words * last.len()],
        };
        let mut pending: VecDeque<_> = last
            .iter()
            .enumerate()
            .filter_map(|(block, value)| value.map(|_| block))
            .collect();
        let mut queued: Vec<_> = last.iter().map(Option::is_some).collect();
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
