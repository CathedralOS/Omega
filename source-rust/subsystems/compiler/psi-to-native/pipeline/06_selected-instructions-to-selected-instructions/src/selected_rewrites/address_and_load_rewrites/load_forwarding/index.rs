use std::collections::HashMap;

use super::StoredLoadForwardingError;
use super::work::ForwardingWork;
use crate::selected_rewrites::rewrites::block_edges::{block_instructions, terminator_successors};
use crate::selected_rewrites::rewrites::condition_state::materialized_literal;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedBlockId, SelectedCasePayloadTransport, SelectedFunction, SelectedInstructionId,
    SelectedMemoryAccessRole, SelectedValueTransport, VirtualRegisterOrigin,
};
use semantic_vocabulary::ValueId;

/// Facts about one unchanged selected function. Row positions always refer to
/// that revision's access table, including duplicate and out-of-order records.
#[derive(Default)]
pub(crate) struct ForwardingIndex {
    pub(super) rows_by_instruction: HashMap<SelectedInstructionId, Vec<usize>>,
    pub(super) predecessors: HashMap<SelectedBlockId, Vec<usize>>,
    constants: HashMap<ValueId, Option<u64>>,
}

impl ForwardingIndex {
    pub(super) fn constant(&self, value: ValueId) -> Option<u64> {
        self.constants.get(&value).copied().flatten()
    }

    pub(super) fn build(
        function: &SelectedFunction,
        work: &mut ForwardingWork,
    ) -> Result<Self, StoredLoadForwardingError> {
        let mut index = Self::default();
        work.scan(function.memory_accesses.len())?;
        let mut indexed = false;
        for (position, access) in function.memory_accesses.iter().enumerate() {
            index
                .rows_by_instruction
                .entry(access.instruction)
                .or_default()
                .push(position);
            indexed |= matches!(
                access.role,
                SelectedMemoryAccessRole::ReadByteSequence { .. }
                    | SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            );
        }

        // A constant index must have one instruction-result carrier, one
        // literal producer and no incoming transport defining that register.
        let mut definitions = HashMap::new();
        work.scan(function.blocks.len())?;
        for (block_index, block) in function.blocks.iter().enumerate() {
            if indexed {
                work.scan(block.instructions.len())?;
                work.scan(1)?;
                for instruction in block_instructions(block) {
                    work.scan(instruction.operands.len())?;
                    for operand in &instruction.operands {
                        if operand.access != RegisterOperandAccess::Use {
                            let register = operand.virtual_register;
                            definitions
                                .entry(register)
                                .and_modify(|v| *v = None)
                                .or_insert_with(|| {
                                    materialized_literal(instruction, register).ok()
                                });
                        }
                    }
                }
            }
            let successors = terminator_successors(&block.terminator);
            work.scan(successors.len())?;
            for edge in successors {
                let incoming = index.predecessors.entry(edge.block).or_default();
                if incoming.last() != Some(&block_index) {
                    incoming.push(block_index);
                }
                if indexed {
                    work.scan(edge.bindings.len())?;
                    for binding in &edge.bindings {
                        if let SelectedValueTransport::Registers { parameter, .. } =
                            binding.transport
                        {
                            definitions.insert(parameter, None);
                        }
                    }
                    if let Some(case) = &edge.structural_case {
                        work.scan(case.payloads.len())?;
                        for payload in &case.payloads {
                            if let SelectedCasePayloadTransport::Unmaterialized { parameter }
                            | SelectedCasePayloadTransport::Registers { parameter, .. } =
                                payload.transport
                            {
                                definitions.insert(parameter, None);
                            }
                        }
                    }
                }
            }
        }
        if indexed {
            work.scan(function.virtual_registers.len())?;
            for register in &function.virtual_registers {
                if let VirtualRegisterOrigin::InstructionResult { source_value, .. } =
                    register.origin
                {
                    index
                        .constants
                        .entry(source_value)
                        .and_modify(|bits| *bits = None)
                        .or_insert_with(|| definitions.get(&register.id).copied().flatten());
                }
            }
        }
        Ok(index)
    }
}

#[cfg(test)]
mod tests;
