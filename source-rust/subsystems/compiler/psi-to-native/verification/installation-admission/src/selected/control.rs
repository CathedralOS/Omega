use super::Error;
use selected_instructions::{SelectedBlockId, SelectedFunction, SelectedInstructionId};

pub struct Graph {
    positions: Vec<(SelectedInstructionId, (usize, usize))>,
    words_per_block: usize,
    dominators: Vec<u64>,
    reachable: Vec<bool>,
}
impl Graph {
    pub fn new(function: &SelectedFunction) -> Result<Self, Error> {
        let count = function.blocks.len();
        let total_positions: usize = function
            .blocks
            .iter()
            .map(|block| block.instructions.len() + 1)
            .sum();
        let mut positions = Vec::with_capacity(total_positions);
        for (index, block) in function.blocks.iter().enumerate() {
            if block.id.0 as usize != index {
                return Err(Error::Mismatch(
                    "installation replay requires the selected block arena",
                ));
            }
            for (position, row) in block
                .instructions
                .iter()
                .chain(std::iter::once(
                    selected_instructions::terminator_instruction(&block.terminator),
                ))
                .enumerate()
            {
                positions.push((row.id, (index, position)));
            }
            for edge in selected_instructions::terminator_successors(&block.terminator) {
                if edge.block.0 as usize >= count {
                    return Err(Error::Mismatch("installation branch leaves its function"));
                }
            }
        }
        if positions.len() > 1 {
            if !positions.is_sorted_by_key(|row| row.0) {
                positions.sort_unstable_by_key(|row| row.0);
            }
            if positions.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(Error::Mismatch(
                    "installation has duplicated selected instruction IDs",
                ));
            }
        }
        let entry = function.entry_block.0 as usize;
        if entry >= count {
            return Err(Error::Mismatch("installation function has no entry"));
        }
        let mut reachable = vec![false; count];
        let mut pending = vec![entry];
        while let Some(block) = pending.pop() {
            if reachable[block] {
                continue;
            }
            reachable[block] = true;
            for edge in
                selected_instructions::terminator_successors(&function.blocks[block].terminator)
            {
                let next = edge.block.0 as usize;
                if !reachable[next] {
                    pending.push(next);
                }
            }
        }
        // Flat CSR predecessor adjacency over reachable edges only.
        let mut pred_offsets = vec![0usize; count + 1];
        for (from, block) in function.blocks.iter().enumerate() {
            if !reachable[from] {
                continue;
            }
            for edge in selected_instructions::terminator_successors(&block.terminator) {
                pred_offsets[edge.block.0 as usize + 1] += 1;
            }
        }
        for i in 0..count {
            pred_offsets[i + 1] += pred_offsets[i];
        }
        let mut pred_edges = vec![0usize; pred_offsets[count]];
        let mut write_cursor = pred_offsets[..count].to_vec();
        for (from, block) in function.blocks.iter().enumerate() {
            if !reachable[from] {
                continue;
            }
            for edge in selected_instructions::terminator_successors(&block.terminator) {
                let to = edge.block.0 as usize;
                pred_edges[write_cursor[to]] = from;
                write_cursor[to] += 1;
            }
        }
        let words_per_block = count.div_ceil(64);
        let mut reachable_bits = vec![0u64; words_per_block];
        for (block, &is_reachable) in reachable.iter().enumerate() {
            if is_reachable {
                reachable_bits[block / 64] |= 1u64 << (block % 64);
            }
        }
        let mut dominators = vec![0u64; count * words_per_block];
        for block in 0..count {
            let row = &mut dominators[block * words_per_block..(block + 1) * words_per_block];
            if block == entry {
                row[entry / 64] = 1u64 << (entry % 64);
            } else {
                row.copy_from_slice(&reachable_bits);
            }
        }
        let mut next = vec![0u64; words_per_block];
        loop {
            let mut changed = false;
            for block in 0..count {
                if block == entry || !reachable[block] {
                    continue;
                }
                next.copy_from_slice(&reachable_bits);
                for &predecessor in &pred_edges[pred_offsets[block]..pred_offsets[block + 1]] {
                    let pred_row = &dominators
                        [predecessor * words_per_block..(predecessor + 1) * words_per_block];
                    for (value, &previous) in next.iter_mut().zip(pred_row) {
                        *value &= previous;
                    }
                }
                next[block / 64] |= 1u64 << (block % 64);
                let row = &mut dominators[block * words_per_block..(block + 1) * words_per_block];
                if row != next.as_slice() {
                    row.copy_from_slice(&next);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        Ok(Self {
            positions,
            words_per_block,
            dominators,
            reachable,
        })
    }

    #[inline]
    fn dominates(&self, dominator: usize, block: usize) -> bool {
        let word = self.dominators[block * self.words_per_block + dominator / 64];
        (word & (1u64 << (dominator % 64))) != 0
    }

    pub fn position(&self, id: SelectedInstructionId) -> Result<(usize, usize), Error> {
        self.positions
            .binary_search_by_key(&id, |row| row.0)
            .ok()
            .map(|index| self.positions[index].1)
            .ok_or(Error::Mismatch(
                "installation instruction is outside its CFG",
            ))
    }
    pub fn precedes(
        &self,
        first: SelectedInstructionId,
        last: SelectedInstructionId,
    ) -> Result<bool, Error> {
        let (a, ai) = self.position(first)?;
        let (b, bi) = self.position(last)?;
        if !self.reachable[a] || !self.reachable[b] {
            return Ok(false);
        }
        Ok(if a == b {
            ai < bi
        } else {
            self.dominates(a, b)
        })
    }

    pub fn block_dominates(
        &self,
        block: SelectedBlockId,
        instruction: SelectedInstructionId,
    ) -> Result<bool, Error> {
        let source = block.0 as usize;
        let (destination, _) = self.position(instruction)?;
        Ok(self.reachable.get(source).copied().unwrap_or(false)
            && self.reachable[destination]
            && self.dominates(source, destination))
    }
}
