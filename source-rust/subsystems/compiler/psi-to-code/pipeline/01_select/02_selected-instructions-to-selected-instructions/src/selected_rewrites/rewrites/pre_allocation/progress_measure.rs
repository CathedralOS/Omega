//! The strictly decreasing measure shared by the pre-allocation passes.

// Computes and incrementally caches the strictly decreasing `ProgressMeasure` that proves
// termination across all pre-allocation rewrite families.

use super::{
    OptimizedPreAllocationCustodyError, SelectedFunction, SelectedInstructionPlan,
    is_boolean_reader, is_branch_reader, is_call_consumer, is_compare_publisher,
    is_extension_candidate, is_fold_consumer, is_narrow_load, last_definition_before,
    terminator_instruction,
};
use register_model::RegisterOperandAccess;
use selected_instructions::SelectedFunctions;

#[derive(Default)]
pub(super) struct ProgressMeasure {
    previous: SelectedFunctions, // Compared by storage identity to skip recomputing unchanged functions.
    contributions: Vec<usize>,   // Cached per-function measure terms indexed by function position.
    last_definitions: Vec<(u64, usize)>, // Stamp-keyed `(block_stamp, position + 1)` table avoiding per-block clears.
    stamp: u64, // Monotonic block generation; wraps to 1 after clearing `last_definitions`.
}

impl ProgressMeasure {
    pub(super) fn count(
        &mut self,
        plan: &SelectedInstructionPlan,
        virtual_registers: usize,
    ) -> Result<usize, OptimizedPreAllocationCustodyError> {
        self.contributions.resize(plan.functions.len(), 0);
        let mut total = virtual_registers;
        for (index, function) in plan.functions.iter().enumerate() {
            if !self
                .previous
                .shares_function_storage(&plan.functions, index)
            {
                self.contributions[index] =
                    function_contribution(function, &mut self.last_definitions, &mut self.stamp)?;
            }
            total = total
                .checked_add(self.contributions[index])
                .ok_or(OptimizedPreAllocationCustodyError::WorkOverflow)?;
        }
        self.previous = plan.functions.clone();
        Ok(total)
    }
}

fn function_contribution(
    function: &SelectedFunction,
    last_definitions: &mut Vec<(u64, usize)>,
    stamp: &mut u64,
) -> Result<usize, OptimizedPreAllocationCustodyError> {
    let mut total = function.memory_accesses.len();
    let mut ranked_uses = 0usize;
    let mut add = |units| {
        total = total
            .checked_add(units)
            .ok_or(OptimizedPreAllocationCustodyError::WorkOverflow)?;
        Ok::<_, OptimizedPreAllocationCustodyError>(())
    };
    // A rank is one plus the position of the latest definition in this block.
    // A live-in ranks zero, including a register last defined in another block.
    let vreg_len = function.virtual_registers.len();
    if last_definitions.len() < vreg_len {
        last_definitions.resize(vreg_len, (0, 0));
    }
    let slots = &mut last_definitions[..vreg_len];
    for block in &function.blocks {
        *stamp = stamp.wrapping_add(1);
        if *stamp == 0 {
            slots.fill((0, 0));
            *stamp = 1;
        }
        let block_stamp = *stamp;
        for (position, instruction) in block.instructions.iter().enumerate() {
            // A forwarded narrow load replaces its implicit extension with an explicit one.
            if is_narrow_load(instruction.kind) || is_extension_candidate(instruction.kind) {
                add(1)?;
            }
            let ranked = if is_call_consumer(instruction.kind) {
                instruction.operands.as_slice()
            } else if is_fold_consumer(instruction.kind) {
                instruction.operands.get(..1).unwrap_or_default()
            } else {
                &[]
            };
            for operand in ranked {
                if operand.access == RegisterOperandAccess::Use {
                    ranked_uses += 1;
                    let rank = match slots.get(operand.virtual_register.0 as usize) {
                        Some(&(owner, rank)) if owner == block_stamp => rank,
                        Some(_) => 0,
                        None => last_definition_before(
                            &block.instructions,
                            position,
                            operand.virtual_register,
                        )
                        .map_or(0, |definition| definition + 1),
                    };
                    add(rank)?;
                }
            }
            // Read before writing so a consumer never ranks its own definition.
            for operand in &instruction.operands {
                if operand.access != RegisterOperandAccess::Use
                    && let Some(slot) = slots.get_mut(operand.virtual_register.0 as usize)
                {
                    *slot = (block_stamp, position + 1);
                }
            }
            if is_boolean_reader(instruction.kind) {
                add(instruction.implicit_uses.len())?;
            }
            if is_compare_publisher(instruction.kind) {
                add(1)?;
            }
        }
        let terminator = terminator_instruction(&block.terminator);
        if is_branch_reader(terminator.kind) {
            add(terminator.implicit_uses.len())?;
        }
    }
    // Removing a local read may introduce a prefix of register operations.
    // Each extra position adds at most one register, one extension and one
    // rank per existing consumer. No rewrite introduces ranked consumers.
    // Reserve that potential per access so the original strict bound holds.
    if !function.local_storage_slots.is_empty() {
        let prefix = crate::selected_rewrites::rewrites::load_forwarding::MAX_PREFIX;
        let reserve = (ranked_uses + 2)
            .checked_mul(prefix)
            .and_then(|units| units.checked_mul(function.memory_accesses.len()))
            .ok_or(OptimizedPreAllocationCustodyError::WorkOverflow)?;
        add(reserve)?;
    }
    Ok(total)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::selected_rewrites::test_support::caller_and_callee;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::VirtualRegisterId;

    #[test]
    fn ranks_reset_at_block_entry_and_follow_each_function_revision() {
        let env = baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        for register in [VirtualRegisterId(0), VirtualRegisterId(u32::MAX)] {
            let mut caller = caller_and_callee(&env).caller;
            caller.memory_accesses.clear();
            // Every call uses the old value and defines the next one.
            let mut call = caller.blocks[0].instructions[0].clone();
            for operand in &mut call.operands {
                operand.virtual_register = register;
            }
            caller.blocks[0].instructions = vec![call.clone(); 3];
            caller.blocks[1].instructions = vec![call; 2];
            let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
            plan.functions = vec![caller.clone(), caller].into();
            let mut measure = ProgressMeasure::default();
            // Each function contributes (0 + 1 + 2) + (0 + 1).
            assert_eq!(measure.count(&plan, 3).unwrap(), 11);

            let mut rewritten = plan.clone();
            rewritten.functions[1].blocks[1].instructions.pop();
            assert_eq!(measure.count(&rewritten, 3).unwrap(), 10);
            assert_eq!(measure.count(&rewritten, 5).unwrap(), 12);
            assert_eq!(measure.count(&plan, 3).unwrap(), 11);
        }
    }
}
