// Fuse consecutive single-use constant rewrites without changing victim order.
use super::{RuntimeRematerializationReceipt, ValidatedRuntimeRematerialization, admission};
use crate::allocation::ValidatedSelectedAnalysis;
use crate::allocation::rewrites::runtime_spill::BlockDominance;
use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;

use selected_instructions::{RematTier, SelectedInstruction, VirtualRegister, VirtualRegisterId};

struct Insertion {
    block: usize,
    position: usize,
    operand: usize,
    fresh: VirtualRegisterId,
    instruction: SelectedInstruction,
}

#[derive(Default)]
pub(crate) struct ConstantBatch {
    registers: Vec<VirtualRegister>,
    insertions: Vec<Insertion>,
}

impl ConstantBatch {
    pub(crate) fn clear_for_next_function(&mut self) {
        self.registers.clear();
        self.insertions.clear();
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.insertions.is_empty()
    }

    /// A pure constant introduces no input, unit access or clobber. Replacing
    /// its only use cannot change another constant's admission or use sites.
    /// Decline other shapes so recovery first publishes the pending prefix.
    pub(crate) fn try_push(
        &mut self,
        source: &impl ValidatedSelectedAnalysis,
        function_index: usize,
        register: VirtualRegisterId,
        environment: &ValidatedTargetRegisterEnvironment,
        budget: OptimizationWorkBudget,
        dominance: &BlockDominance,
    ) -> Option<()> {
        let admitted = admission::admit(
            source,
            function_index,
            register,
            environment,
            budget,
            dominance,
            self.insertions.len(),
        )
        .ok()?;
        // A broadcast can be constant-valued but still needs its scalar input.
        if admitted.operands.len() != 1
            || admitted.kind.algebraic_properties().remat_tier != RematTier::ZeroCostConstant
            || admitted.uses != 1
        {
            return None;
        }
        let [block] = admitted.use_blocks.as_slice() else {
            return None;
        };
        let function = admitted.function;
        let body = &function.blocks[*block];
        if function
            .boundary_settlements
            .iter()
            .any(|settlement| settlement.block == body.id)
        {
            return None;
        }
        let (position, operand) = admitted.body_use?;
        let added = u32::try_from(self.insertions.len()).ok()?;
        let mut next_instruction = admitted.first_instruction.checked_add(added)?;
        let mut next_register = admitted.first_register.checked_add(added)?;
        let copy = admission::materialization(&admitted, &mut next_instruction, &mut next_register)
            .ok()?;
        self.insertions.push(Insertion {
            block: *block,
            position,
            operand,
            fresh: copy.register.id,
            instruction: copy.instruction,
        });
        self.registers.push(copy.register);
        Some(())
    }

    pub(crate) fn finish(
        &mut self,
        source: &impl ValidatedSelectedAnalysis,
        function_index: usize,
    ) -> ValidatedRuntimeRematerialization {
        // Registers stay in victim order. Stable sorting preserves insertion
        // order when several victims feed the same original instruction.
        self.insertions
            .sort_by_key(|edit| (edit.block, edit.position));
        let mut transformed = source.selected_plan().clone();
        transformed
            .functions
            .function_parts_mut(function_index, |_, registers, _, blocks| {
                registers.append(&mut self.registers);
                let mut edits = self.insertions.drain(..).peekable();
                while let Some(first) = edits.peek() {
                    let block_index = first.block;
                    let original = &blocks[block_index];
                    let mut instructions = Vec::with_capacity(
                        original.instructions.len() + edits.len().min(original.instructions.len()),
                    );
                    let mut cursor = 0;
                    while let Some(edit) = edits.peek().filter(|edit| edit.block == block_index) {
                        let position = edit.position;
                        instructions.extend_from_slice(&original.instructions[cursor..position]);
                        let mut rewritten = original.instructions[position].clone();
                        while let Some(edit) = edits
                            .next_if(|edit| edit.block == block_index && edit.position == position)
                        {
                            rewritten.operands[edit.operand].virtual_register = edit.fresh;
                            instructions.push(edit.instruction);
                        }
                        instructions.push(rewritten);
                        cursor = position + 1;
                    }
                    instructions.extend_from_slice(&original.instructions[cursor..]);
                    blocks.replace_block_contents(
                        block_index,
                        instructions,
                        original.terminator.clone(),
                    );
                }
            });
        sealed!(
            ValidatedRuntimeRematerialization,
            RuntimeRematerializationReceipt,
            source,
            transformed
        )
    }
}
