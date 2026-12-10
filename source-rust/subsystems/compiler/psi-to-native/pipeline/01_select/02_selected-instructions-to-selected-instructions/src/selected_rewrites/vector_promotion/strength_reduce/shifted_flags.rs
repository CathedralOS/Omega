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
        let mut entries = vec![0; blocks.len()];
        let mut predecessors = vec![Vec::new(); blocks.len()];
        let mut pending = Vec::new();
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
                for edge in terminator_successors(&block.terminator) {
                    let target = edge.block.0 as usize;
                    if blocks.get(target).is_some_and(|b| b.id == edge.block) {
                        predecessors[target].push(idx);
                    } else {
                        entries[idx] |= UNKNOWN;
                    }
                }
            }
            if entries[idx] != 0 {
                pending.push(idx);
            }
        }
        while let Some(idx) = pending.pop() {
            for &pred in &predecessors[idx] {
                if entries[pred] | entries[idx] != entries[pred] {
                    entries[pred] |= entries[idx];
                    pending.push(pred);
                }
            }
        }
        // Out-of-order or sparse block IDs cannot index this table safely.
        if blocks
            .iter()
            .enumerate()
            .any(|(idx, b)| idx != b.id.0 as usize)
        {
            entries.fill(UNKNOWN);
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
