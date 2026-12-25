// We index a function's selected body instructions and block terminators by
// `SelectedInstructionId` so frame planning and entry planning can resolve rows
// without rescanning every block.
//
// `SelectedInstructionRoster::new` flattens all blocks once, detects whether IDs
// are already sorted and unique, and stably sorts only when out of order so
// duplicate IDs preserve front-to-back block order. Lookups then take the fastest
// valid tier: O(1) direct indexing when IDs are contiguous (`dense_base`), binary
// search when IDs are unique (`unique_ids`), or `partition_point` plus a linear
// run scan when IDs repeat.

// Why a sorted roster instead of scanning blocks on demand: frame planning and
// entry planning match every allocated row, call record, and foreign call back to
// its selected instruction. Rescanning every block per lookup made those checks
// quadratic in function size; building the flat roster once makes each lookup
// O(1) or O(log N) while matching the first-hit order of
// `instructions_and_terminators()`.

// Provenance: unit tests for dense, sparse, and duplicate-ID lookups live in
// `tests.rs`.

use selected_instructions::{
    SelectedBlock, SelectedInstruction, SelectedInstructionId, terminator_instruction,
};

#[derive(Clone, Copy)]
struct RosterRow<'function> {
    block: &'function SelectedBlock, // Owning block for `instruction`.
    instruction: &'function SelectedInstruction, // Body instruction or block terminator.
    position: Option<u32>,           // Terminators have no position in the block body.
}

#[derive(Default)]
pub struct SelectedInstructionRoster<'function> {
    rows: Vec<RosterRow<'function>>, // Stably sorted by `instruction.id`; duplicates keep block order.
    /// When `Some(base)`, `rows` is strictly increasing by 1 starting at `base`,
    /// enabling O(1) direct lookup with zero binary searches.
    dense_base: Option<u32>,
    /// True when every row in `rows` has a distinct `SelectedInstructionId`.
    unique_ids: bool,
}

impl<'function> SelectedInstructionRoster<'function> {
    pub fn new(blocks: impl IntoIterator<Item = &'function SelectedBlock>) -> Self {
        let mut rows = Vec::new();
        let mut sorted = true;
        let mut unique_ids = true;
        let mut prev_id: Option<SelectedInstructionId> = None;
        for block in blocks {
            rows.reserve(block.instructions.len() + 1);
            for (position, instruction) in block.instructions.iter().enumerate() {
                if let Some(prev) = prev_id {
                    if instruction.id < prev {
                        sorted = false;
                        unique_ids = false;
                    } else if instruction.id == prev {
                        unique_ids = false;
                    }
                }
                prev_id = Some(instruction.id);
                rows.push(RosterRow {
                    block,
                    instruction,
                    position: u32::try_from(position).ok(),
                });
            }
            let term = terminator_instruction(&block.terminator);
            if let Some(prev) = prev_id {
                if term.id < prev {
                    sorted = false;
                    unique_ids = false;
                } else if term.id == prev {
                    unique_ids = false;
                }
            }
            prev_id = Some(term.id);
            rows.push(RosterRow {
                block,
                instruction: term,
                position: None,
            });
        }
        if !sorted {
            // `sort_by_key` is stable: rows with one id stay in block order.
            rows.sort_by_key(|row| row.instruction.id);
            unique_ids = rows
                .windows(2)
                .all(|pair| pair[0].instruction.id != pair[1].instruction.id);
        }
        let dense_base = if unique_ids && !rows.is_empty() {
            let first = rows[0].instruction.id.0;
            let last = rows[rows.len() - 1].instruction.id.0;
            (u64::from(last) - u64::from(first) + 1 == rows.len() as u64).then_some(first)
        } else {
            None
        };
        Self {
            rows,
            dense_base,
            unique_ids,
        }
    }

    fn rows(&self, id: SelectedInstructionId) -> &[RosterRow<'function>] {
        if let Some(base) = self.dense_base {
            if let Some(offset) = id.0.checked_sub(base)
                && let Some(row_index) = usize::try_from(offset).ok()
                && row_index < self.rows.len()
            {
                return &self.rows[row_index..row_index + 1];
            }
            return &[];
        }
        if self.unique_ids {
            return match self
                .rows
                .binary_search_by_key(&id, |row| row.instruction.id)
            {
                Ok(row_index) => &self.rows[row_index..row_index + 1],
                Err(_) => &[],
            };
        }
        let start = self.rows.partition_point(|row| row.instruction.id < id);
        let length = self.rows[start..]
            .iter()
            .take_while(|row| row.instruction.id == id)
            .count();
        &self.rows[start..start + length]
    }

    /// The first body instruction or terminator with this id.
    pub fn instruction_or_terminator(
        &self,
        id: SelectedInstructionId,
    ) -> Option<&'function SelectedInstruction> {
        self.rows(id).first().map(|row| row.instruction)
    }

    /// The first body instruction with this id; terminators do not match.
    pub fn body_instruction(
        &self,
        id: SelectedInstructionId,
    ) -> Option<&'function SelectedInstruction> {
        self.rows(id)
            .iter()
            .find(|row| row.position.is_some())
            .map(|row| row.instruction)
    }

    /// The only body instruction or terminator with this id and its block.
    /// An absent or repeated id has no unique owner and returns `None`.
    pub fn unique(
        &self,
        id: SelectedInstructionId,
    ) -> Option<(&'function SelectedBlock, &'function SelectedInstruction)> {
        match self.rows(id) {
            [row] => Some((row.block, row.instruction)),
            _ => None,
        }
    }

    /// The only body instruction with this id and its block; terminators are
    /// ignored. An absent or repeated id returns `None`.
    pub fn unique_body_instruction(
        &self,
        id: SelectedInstructionId,
    ) -> Option<(&'function SelectedBlock, &'function SelectedInstruction)> {
        let mut body = self.rows(id).iter().filter(|row| row.position.is_some());
        match (body.next(), body.next()) {
            (Some(row), None) => Some((row.block, row.instruction)),
            _ => None,
        }
    }

    pub(crate) fn position_in(
        &self,
        block: &SelectedBlock,
        id: SelectedInstructionId,
    ) -> Option<usize> {
        let [row] = self.rows(id) else {
            return None;
        };
        std::ptr::eq(block, row.block).then_some(row.position? as usize)
    }

    pub fn contains(&self, id: SelectedInstructionId) -> bool {
        !self.rows(id).is_empty()
    }
}

#[cfg(test)]
mod tests;
