//! Which comparisons can observe a change in NZCV before the next flag setter?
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
    for inst in instructions {
        if inst_reads_flags(inst, flags) {
            let cond = if let SelectedInstructionKind::SelectI64 { condition } = inst.kind {
                Some(condition)
            } else {
                SelectI64Condition::from_materialize_boolean(inst.kind)
                    .or_else(|| SelectI64Condition::from_conditional_branch(inst.kind))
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
        if inst_writes_flags(inst, flags) {
            return (readers, false);
        }
    }
    (readers, true)
}
pub(super) struct FlagUsers {
    entries: Vec<u8>,
}
impl FlagUsers {
    pub fn new(blocks: &SelectedBlocks, flags: &[RegisterUnitId]) -> Self {
        let block_count = blocks.len();
        // Out-of-order or sparse block IDs cannot index this table safely.
        if blocks
            .iter()
            .enumerate()
            .any(|(idx, b)| idx != b.id.0 as usize)
        {
            return Self {
                entries: vec![UNKNOWN; block_count],
            };
        }
        let mut entries = vec![0u8; block_count];
        let mut passes_flags = vec![false; block_count];
        let mut pending = Vec::new();
        let mut total_pass_edges = 0usize;
        for (idx, block) in blocks.iter().enumerate() {
            let (readers, passes) = observations(
                block
                    .instructions
                    .iter()
                    .chain(std::iter::once(terminator_instruction(&block.terminator))),
                flags,
            );
            entries[idx] = readers;
            if passes {
                passes_flags[idx] = true;
                for edge in terminator_successors(&block.terminator) {
                    let target = edge.block.0 as usize;
                    if target < block_count {
                        total_pass_edges += 1;
                    } else {
                        entries[idx] |= UNKNOWN;
                    }
                }
            }
            if entries[idx] != 0 {
                pending.push(idx);
            }
        }
        if total_pass_edges > 0 && !pending.is_empty() {
            let mut pred_counts = vec![0usize; block_count];
            for (idx, block) in blocks.iter().enumerate() {
                if !passes_flags[idx] {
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
            let mut running = 0usize;
            for &count in &pred_counts {
                pred_offsets.push(running);
                running += count;
            }
            pred_offsets.push(running);
            let mut pred_data = vec![0usize; total_pass_edges];
            pred_counts.copy_from_slice(&pred_offsets[..block_count]);
            for (idx, block) in blocks.iter().enumerate() {
                if !passes_flags[idx] {
                    continue;
                }
                for edge in terminator_successors(&block.terminator) {
                    let target = edge.block.0 as usize;
                    if target < block_count {
                        let write_pos = pred_counts[target];
                        pred_data[write_pos] = idx;
                        pred_counts[target] = write_pos + 1;
                    }
                }
            }
            while let Some(idx) = pending.pop() {
                let bits = entries[idx];
                for &pred in &pred_data[pred_offsets[idx]..pred_offsets[idx + 1]] {
                    let next = entries[pred] | bits;
                    if next != entries[pred] {
                        entries[pred] = next;
                        pending.push(pred);
                    }
                }
            }
        }
        Self { entries }
    }
    fn after(&self, block: &SelectedBlock, k: usize, flags: &[RegisterUnitId]) -> u8 {
        let (mut bits, passes) = observations(
            block.instructions[k + 1..]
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
        k: usize,
        flags: &[RegisterUnitId],
        narrow: bool,
    ) -> bool {
        // CMP against zero sets carry. A W-register TST can also change N.
        self.after(block, k, flags) & (UNSIGNED | UNKNOWN | if narrow { SIGNED } else { 0 }) == 0
    }
    pub fn allows_compare(
        &self,
        block: &SelectedBlock,
        k: usize,
        flags: &[RegisterUnitId],
        signed: bool,
    ) -> bool {
        // Comparing sign-extended operands preserves signed and unsigned order.
        // On zero-extended operands a signed X comparison uses unsigned W order.
        self.after(block, k, flags) & (UNKNOWN | if signed { 0 } else { SIGNED }) == 0
    }
}
