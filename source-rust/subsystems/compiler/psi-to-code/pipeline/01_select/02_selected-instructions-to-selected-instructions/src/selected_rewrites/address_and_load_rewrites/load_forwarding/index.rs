// Support module for `load_forwarding`: builds a read-only per-function index
// of memory-access rows, CSR predecessor lists, and single-def literal subscripts.
use super::StoredLoadForwardingError;
use super::work::ForwardingWork;
use crate::selected_rewrites::rewrites::block_edges::block_instructions;
use crate::selected_rewrites::rewrites::condition_state::materialized_literal;
use crate::selected_rewrites::successors::terminator_successors;
use crate::selected_rewrites::vector_promotion::ScratchArena;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    InlinedCalleeRecord, SelectedCasePayloadTransport, SelectedFunction, SelectedInstructionId,
    SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, SelectedValueTransport,
    SpecializedCalleeRecord, VirtualRegisterOrigin,
};
use semantic_vocabulary::{OperationId, ValueId};

/// Facts about one unchanged selected function. Row positions always refer to
/// that revision's access table, including duplicate and out-of-order records.
#[derive(Default)]
pub(crate) struct ForwardingIndex {
    definitions: ScratchArena<Option<Option<u64>>>,
    predecessor_cursor: ScratchArena<usize>,
    edges: ScratchArena<(usize, usize)>,
    pub(super) frames: super::frame::FrameIndex,
    rows_by_instruction: Vec<(SelectedInstructionId, usize)>, // Sorted `(instruction_id, memory_access_index)` pairs.
    predecessor_offsets: Vec<usize>, // CSR row pointers (`block_count + 1` entries) into `predecessor_blocks`.
    predecessor_blocks: Vec<usize>, // Deduplicated predecessor block indices packed by target block.
    constants: Vec<(ValueId, Option<u64>)>, // Sorted `(source_value, literal)` pairs; duplicates kept so `constant()` rejects ambiguity.
    inlined_call_operations: Vec<OperationId>, // Sorted call-site operations whose cloned callee rows live outside this machine's PlaceId/ValueId namespace.
}

impl ForwardingIndex {
    pub(super) fn predecessors_of(&self, block_index: usize) -> &[usize] {
        if block_index + 1 >= self.predecessor_offsets.len() {
            return &[];
        }
        &self.predecessor_blocks
            [self.predecessor_offsets[block_index]..self.predecessor_offsets[block_index + 1]]
    }
    pub(super) fn rows_for(
        &self,
        instruction: SelectedInstructionId,
    ) -> &[(SelectedInstructionId, usize)] {
        let start = self
            .rows_by_instruction
            .partition_point(|(id, _)| *id < instruction);
        let end =
            start + self.rows_by_instruction[start..].partition_point(|(id, _)| *id == instruction);
        &self.rows_by_instruction[start..end]
    }

    pub(super) fn constant(&self, value: ValueId) -> Option<u64> {
        let first = self.constants.partition_point(|(id, _)| *id < value);
        let (id, literal) = self.constants.get(first)?;
        if *id != value
            || self
                .constants
                .get(first + 1)
                .is_some_and(|(next, _)| *next == value)
        {
            return None;
        }
        *literal
    }

    pub(super) fn constant_lookup_steps(&self) -> usize {
        // One binary search followed by checking the first row and its neighbor.
        (usize::BITS - self.constants.len().leading_zeros()) as usize + 2
    }

    pub(super) fn is_inlined_origin(&self, origin: SelectedMemoryAccessOrigin) -> bool {
        matches!(
            origin,
            SelectedMemoryAccessOrigin::Operation(operation)
                if self.inlined_call_operations.binary_search(&operation).is_ok()
        )
    }

    #[cfg(test)]
    pub(super) fn build(
        function: &SelectedFunction,
        inlined_callees: &[InlinedCalleeRecord],
        specialized_clones: &[SpecializedCalleeRecord],
        work: &mut ForwardingWork,
    ) -> Result<Self, StoredLoadForwardingError> {
        let mut index = Self::default();
        index.rebuild(function, inlined_callees, specialized_clones, work)?;
        Ok(index)
    }

    pub(super) fn rebuild(
        &mut self,
        function: &SelectedFunction,
        inlined_callees: &[InlinedCalleeRecord],
        specialized_clones: &[SpecializedCalleeRecord],
        work: &mut ForwardingWork,
    ) -> Result<(), StoredLoadForwardingError> {
        let index = self;
        index.rows_by_instruction.clear();
        index.constants.clear();
        index.inlined_call_operations.clear();
        index.predecessor_offsets.clear();
        index.predecessor_blocks.clear();
        if !inlined_callees.is_empty() {
            work.scan(specialized_clones.len())?;
            let origin_machine = specialized_clones
                .iter()
                .find(|record| record.clone == function.machine)
                .map_or(function.machine, |record| record.original);
            work.scan(inlined_callees.len())?;
            for record in inlined_callees {
                if record.caller == function.machine || record.caller == origin_machine {
                    index.inlined_call_operations.push(record.call_operation);
                }
            }
            if index.inlined_call_operations.len() > 1 {
                index.inlined_call_operations.sort_unstable();
                index.inlined_call_operations.dedup();
            }
        }
        let has_inlined = !index.inlined_call_operations.is_empty();
        work.scan(function.memory_accesses.len())?;
        index
            .rows_by_instruction
            .reserve(function.memory_accesses.len());
        let mut indexed = false;
        for (position, access) in function.memory_accesses.iter().enumerate() {
            index
                .rows_by_instruction
                .push((access.instruction, position));
            indexed |= matches!(
                access.role,
                SelectedMemoryAccessRole::ReadByteSequence { .. }
                    | SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            );
        }
        if !index
            .rows_by_instruction
            .is_sorted_by_key(|&(id, row_position)| (id, row_position))
        {
            index
                .rows_by_instruction
                .sort_unstable_by_key(|&(id, row_position)| (id, row_position));
        }

        // Inlined callees retain their own machine-local `ValueId` namespace on
        // cloned `InstructionResult` virtual registers, so fail closed on constant
        // subscript folding whenever this function contains inlined callees.
        let indexed = indexed && !has_inlined;

        // A constant index must have one instruction-result carrier, one
        // literal producer and no incoming transport defining that register.
        let definitions = if indexed {
            work.scan(function.virtual_registers.len())?;
            index
                .definitions
                .filled(function.virtual_registers.len(), None)
        } else {
            &mut [][..]
        };
        let block_count = function.blocks.len();
        work.scan(block_count)?;
        let last_predecessor = index.predecessor_cursor.filled(block_count, usize::MAX);
        let predecessor_offsets = &mut index.predecessor_offsets;
        predecessor_offsets.resize(block_count + 1, 0);
        let dedup_edges = index.edges.reset();
        for (block_index, block) in function.blocks.iter().enumerate() {
            if indexed {
                work.scan(block.instructions.len())?;
                work.scan(1)?;
                for instruction in block_instructions(block) {
                    work.scan(instruction.operands.len())?;
                    for operand in &instruction.operands {
                        if operand.access != RegisterOperandAccess::Use {
                            let register = operand.virtual_register;
                            let slot = definitions
                                .get_mut(register.0 as usize)
                                .ok_or(StoredLoadForwardingError::SourceMismatch)?;
                            *slot = Some(if slot.is_none() {
                                materialized_literal(instruction, register).ok()
                            } else {
                                None
                            });
                        }
                    }
                }
            }
            let successors = terminator_successors(&block.terminator);
            work.scan(successors.len())?;
            for edge in successors {
                let target = function
                    .block_index(edge.block)
                    .ok_or(StoredLoadForwardingError::SourceMismatch)?;
                if last_predecessor[target] != block_index {
                    last_predecessor[target] = block_index;
                    predecessor_offsets[target + 1] += 1;
                    dedup_edges.push((target, block_index));
                }
                if indexed {
                    work.scan(edge.bindings.len())?;
                    for binding in &edge.bindings {
                        if let SelectedValueTransport::Registers { parameter, .. } =
                            binding.transport
                        {
                            *definitions
                                .get_mut(parameter.0 as usize)
                                .ok_or(StoredLoadForwardingError::SourceMismatch)? = Some(None);
                        }
                    }
                    if let Some(case) = &edge.structural_case {
                        work.scan(case.payloads.len())?;
                        for payload in &case.payloads {
                            if let SelectedCasePayloadTransport::Unmaterialized { parameter }
                            | SelectedCasePayloadTransport::Registers { parameter, .. } =
                                payload.transport
                            {
                                *definitions
                                    .get_mut(parameter.0 as usize)
                                    .ok_or(StoredLoadForwardingError::SourceMismatch)? = Some(None);
                            }
                        }
                    }
                }
            }
        }
        if !dedup_edges.is_empty() {
            for target_index in 0..block_count {
                predecessor_offsets[target_index + 1] += predecessor_offsets[target_index];
            }
            let predecessor_blocks = &mut index.predecessor_blocks;
            predecessor_blocks.resize(dedup_edges.len(), 0);
            let predecessor_write = last_predecessor;
            predecessor_write.copy_from_slice(&predecessor_offsets[..block_count]);
            for &(target, source_block) in dedup_edges.iter() {
                let slot = predecessor_write[target];
                predecessor_blocks[slot] = source_block;
                predecessor_write[target] = slot + 1;
            }
        }
        if indexed {
            work.scan(function.virtual_registers.len())?;
            for register in &function.virtual_registers {
                match register.origin {
                    VirtualRegisterOrigin::InstructionResult { source_value, .. } => {
                        let literal = if register.entry_fixed_view.is_some() {
                            None
                        } else {
                            definitions
                                .get(register.id.0 as usize)
                                .ok_or(StoredLoadForwardingError::SourceMismatch)?
                                .flatten()
                        };
                        index.constants.push((source_value, literal));
                    }
                    VirtualRegisterOrigin::EntryParameter { source_value, .. }
                    | VirtualRegisterOrigin::BlockParameter { source_value, .. }
                    | VirtualRegisterOrigin::ScalarAbiAddress { source_value, .. } => {
                        index.constants.push((source_value, None));
                    }
                    VirtualRegisterOrigin::ActivationOwner
                    | VirtualRegisterOrigin::StructuralParameter { .. }
                    | VirtualRegisterOrigin::InstructionScratch { .. }
                    | VirtualRegisterOrigin::StructuralObservation { .. }
                    | VirtualRegisterOrigin::SpillAddress { .. }
                    | VirtualRegisterOrigin::AbiTransport { .. } => {}
                }
            }
            // Selected functions can carry sparse source value IDs after inlining.
            // Sort only their actual carriers; keep duplicates to reject ambiguity.
            let mut comparisons = 0usize;
            index
                .constants
                .sort_unstable_by(|(left_value, _), (right_value, _)| {
                    comparisons = comparisons.saturating_add(1);
                    left_value.cmp(right_value)
                });
            work.scan(comparisons)?;
        }
        let frames = std::mem::take(&mut index.frames);
        index.frames = super::frame::FrameIndex::build(frames, function, index, work)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests;
