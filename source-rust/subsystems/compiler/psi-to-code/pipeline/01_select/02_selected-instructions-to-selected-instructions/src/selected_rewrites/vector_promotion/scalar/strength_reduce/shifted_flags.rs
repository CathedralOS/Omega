// Backward NZCV flag-observation analysis for `strength_reduce`, tracking
// whether signed, unsigned, or unknown consumers can observe flag changes after
// a folded shifted test or compare.

use super::*;
use selected_instructions::SelectedBlock;

const SIGNED: u8 = 1;
const UNSIGNED: u8 = 2;
const UNKNOWN: u8 = 4;

fn observations<'a>(
    instructions: impl Iterator<Item = &'a SelectedInstruction>,
    flags: &[RegisterUnitId],
) -> (u8, bool) {
    let mut readers = 0;
    for instruction in instructions {
        if inst_reads_flags(instruction, flags) {
            let cond = if let SelectedInstructionKind::SelectI64 { condition } = instruction.kind {
                Some(condition)
            } else {
                SelectI64Condition::from_materialize_boolean(instruction.kind)
                    .or_else(|| SelectI64Condition::from_conditional_branch(instruction.kind))
            };
            use SelectI64Condition as C;
            readers |= match cond {
                Some(C::Equal | C::NotEqual) => 0,
                Some(
                    C::I64LessThan | C::I64GreaterOrEqual | C::I64LessOrEqual | C::I64GreaterThan,
                ) => SIGNED,
                Some(
                    C::U64LessThan | C::U64GreaterOrEqual | C::U64LessOrEqual | C::U64GreaterThan,
                ) => UNSIGNED,
                None => UNKNOWN,
            };
        }
        if inst_writes_flags(instruction, flags) {
            return (readers, false);
        }
    }
    (readers, true)
}
pub(super) struct FlagUsers {
    entries: Vec<u8>, // per-block bitmask of `SIGNED | UNSIGNED | UNKNOWN` readers reachable from block entry
}
impl FlagUsers {
    pub fn new(blocks: &SelectedBlocks, flags: &[RegisterUnitId]) -> Self {
        let block_count = blocks.len();
        // Out-of-order or sparse block IDs cannot index this table safely.
        if blocks
            .iter()
            .enumerate()
            .any(|(block_index, block)| block_index != block.id.0 as usize)
        {
            return Self {
                entries: vec![UNKNOWN; block_count],
            };
        }
        let mut entries = vec![0u8; block_count];
        let mut passes_flags = vec![false; block_count];
        let mut pending: Vec<u32> = Vec::new();
        let mut total_pass_edges = 0usize;
        for (block_index, block) in blocks.iter().enumerate() {
            let (readers, passes) = observations(
                block
                    .instructions
                    .iter()
                    .chain(std::iter::once(terminator_instruction(&block.terminator))),
                flags,
            );
            entries[block_index] = readers;
            if passes {
                passes_flags[block_index] = true;
                for edge in terminator_successors(&block.terminator) {
                    let target = edge.block.0 as usize;
                    if target < block_count {
                        total_pass_edges += 1;
                    } else {
                        entries[block_index] |= UNKNOWN;
                    }
                }
            }
            if entries[block_index] != 0 {
                pending.push(block_index as u32);
            }
        }
        if total_pass_edges > 0 && !pending.is_empty() {
            let mut pred_counts = vec![0u32; block_count];
            for (block_index, block) in blocks.iter().enumerate() {
                if !passes_flags[block_index] {
                    continue;
                }
                for edge in terminator_successors(&block.terminator) {
                    let target = edge.block.0 as usize;
                    if target < block_count {
                        pred_counts[target] += 1;
                    }
                }
            }
            let mut pred_offsets = Vec::with_capacity(block_count + 1);
            let mut running = 0u32;
            for &count in &pred_counts {
                pred_offsets.push(running);
                running += count;
            }
            pred_offsets.push(running);
            let mut pred_data = vec![0u32; total_pass_edges];
            pred_counts.copy_from_slice(&pred_offsets[..block_count]);
            for (block_index, block) in blocks.iter().enumerate() {
                if !passes_flags[block_index] {
                    continue;
                }
                for edge in terminator_successors(&block.terminator) {
                    let target = edge.block.0 as usize;
                    if target < block_count {
                        let write_pos = pred_counts[target] as usize;
                        pred_data[write_pos] = block_index as u32;
                        pred_counts[target] += 1;
                    }
                }
            }
            while let Some(idx_u32) = pending.pop() {
                let block_index = idx_u32 as usize;
                let bits = entries[block_index];
                let start = pred_offsets[block_index] as usize;
                let end = pred_offsets[block_index + 1] as usize;
                for &pred_u32 in &pred_data[start..end] {
                    let pred = pred_u32 as usize;
                    let next = entries[pred] | bits;
                    if next != entries[pred] {
                        entries[pred] = next;
                        pending.push(pred_u32);
                    }
                }
            }
        }
        Self { entries }
    }
    fn after(
        &self,
        block: &SelectedBlock,
        instruction_index: usize,
        flags: &[RegisterUnitId],
    ) -> u8 {
        let (mut bits, passes) = observations(
            block.instructions[instruction_index + 1..]
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator))),
            flags,
        );
        if passes {
            for edge in terminator_successors(&block.terminator) {
                bits |= self
                    .entries
                    .get(edge.block.0 as usize)
                    .copied()
                    .unwrap_or(UNKNOWN);
            }
        }
        bits
    }
    pub fn allows_test(
        &self,
        block: &SelectedBlock,
        instruction_index: usize,
        flags: &[RegisterUnitId],
        narrow: bool,
    ) -> bool {
        // CMP against zero sets carry. A W-register TST can also change N.
        self.after(block, instruction_index, flags)
            & (UNSIGNED | UNKNOWN | if narrow { SIGNED } else { 0 })
            == 0
    }
    pub fn allows_compare(
        &self,
        block: &SelectedBlock,
        instruction_index: usize,
        flags: &[RegisterUnitId],
        signed: bool,
    ) -> bool {
        // Comparing sign-extended operands preserves signed and unsigned order.
        // On zero-extended operands a signed X comparison uses unsigned W order.
        self.after(block, instruction_index, flags) & (UNKNOWN | if signed { 0 } else { SIGNED })
            == 0
    }
}
