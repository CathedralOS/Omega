// Verifies that a case-dispatch payload load addresses the exact variant field offset of a local slot or borrowed pointer.

use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{SelectedFunction, SelectedInstructionKind};
use semantic_vocabulary::EdgeId;

pub(crate) fn case_payload_address_corresponds(
    function: &SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    block_index: usize,
    load: &selected_instructions::SelectedInstruction,
    source: selected_instructions::SelectedCaseDispatchSource,
    edge: EdgeId,
    field_byte_offset: u32,
    byte_count: u32,
    displacement: u32,
) -> bool {
    use crate::allocation::rewrites::operand_probes::last_definition_before;
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        FrameStorageSlotId, SelectedCaseDispatchSource, SelectedMemoryAccessOrigin,
        SelectedMemoryAccessRole,
    };
    let Some(place) = source.place() else {
        return false;
    };
    let byte_bound = match source {
        SelectedCaseDispatchSource::Local { slot } => {
            let Some(slot) = function
                .local_storage_slots
                .iter()
                .find(|row| row.id == slot)
            else {
                return false;
            };
            slot.byte_size
        }
        SelectedCaseDispatchSource::Borrowed { byte_size, .. } => byte_size,
    };
    if field_byte_offset
        .checked_add(byte_count)
        .is_none_or(|end| end > byte_bound)
        || !field_byte_offset.is_multiple_of(byte_count.next_power_of_two())
    {
        return false;
    }
    let mut accesses = function
        .memory_accesses
        .iter()
        .filter(|row| row.instruction == load.id);
    let Some(access) = accesses.next() else {
        return false;
    };
    if accesses.next().is_some()
        || access.origin != SelectedMemoryAccessOrigin::Edge(edge)
        || access.role != SelectedMemoryAccessRole::ReadPlace
        || access.place != place
        || access.byte_offset != field_byte_offset
        || access.byte_count != byte_count
    {
        return false;
    }
    let clean_edge_instruction = |instruction: &selected_instructions::SelectedInstruction| {
        instruction.provenance.edges_slice() == [edge]
            && instruction.implicit_uses.is_empty()
            && instruction.implicit_defs.is_empty()
            && instruction.clobbers.is_empty()
    };
    let [pointer_operand, result_operand, rest @ ..] = load.operands.as_slice() else {
        return false;
    };
    if let SelectedInstructionKind::LoadPacked { width, .. } = load.kind {
        let Some(constraint) = environment
            .selected_keys_ref()
            .load_packed
            .and_then(|key| environment.constraint(key))
        else {
            return false;
        };
        let [scratch] = rest else {
            return false;
        };
        if u32::from(width.byte_size()) != byte_count
            || load.provenance.edges_slice() != [edge]
            || load.constraint != constraint.key
            || load.implicit_uses != constraint.implicit_uses
            || load.implicit_defs != constraint.implicit_defs
            || load.clobbers != constraint.clobbers
            || scratch.virtual_register == pointer_operand.virtual_register
            || scratch.virtual_register == result_operand.virtual_register
            || scratch.operand != 2
            || scratch.access != RegisterOperandAccess::Def
            || !function
                .virtual_register(scratch.virtual_register)
                .is_some_and(|register| {
                    register.origin
                        == selected_instructions::VirtualRegisterOrigin::InstructionScratch {
                            instruction: load.id,
                            operand: 2,
                        }
                })
        {
            return false;
        }
    } else if !rest.is_empty() || !clean_edge_instruction(load) {
        return false;
    }
    if pointer_operand.operand != 0
        || pointer_operand.access != RegisterOperandAccess::Use
        || result_operand.operand != 1
        || result_operand.access != RegisterOperandAccess::Def
    {
        return false;
    }
    let instructions = &function.blocks[block_index].instructions;
    let Some(mut position) = instructions.iter().position(|row| row.id == load.id) else {
        return false;
    };
    let mut pointer = pointer_operand.virtual_register;
    let mut offset = displacement;
    // Walk backwards through `AddressOffset` chains to the root `FrameAddress`
    // or `Borrowed` pointer, summing displacements to confirm the load hits
    // `field_byte_offset` with no unrelated redefinitions in between.
    loop {
        let definition = last_definition_before(instructions, position, pointer);
        if let SelectedCaseDispatchSource::Borrowed { pointer: root, .. } = source
            && pointer == root
        {
            return definition.is_none() && offset == field_byte_offset;
        }
        let Some(definition) = definition else {
            return false;
        };
        let producer = &instructions[definition];
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
        )]
        match producer.kind {
            SelectedInstructionKind::AddressOffset { byte_offset } => {
                if !clean_edge_instruction(producer) {
                    return false;
                }
                let [base, result] = producer.operands.as_slice() else {
                    return false;
                };
                if base.operand != 0
                    || base.access != RegisterOperandAccess::Use
                    || result.operand != 1
                    || result.access != RegisterOperandAccess::Def
                    || result.virtual_register != pointer
                    || base.virtual_register == pointer
                {
                    return false;
                }
                let Some(combined) = offset.checked_add(byte_offset) else {
                    return false;
                };
                offset = combined;
                pointer = base.virtual_register;
                position = definition;
            }
            SelectedInstructionKind::FrameAddress {
                slot,
                byte_offset: 0,
            } => {
                let SelectedCaseDispatchSource::Local { slot: root } = source else {
                    return false;
                };
                let Some(frame_address) = environment
                    .selected_keys_ref()
                    .frame_address
                    .and_then(|key| environment.constraint(key))
                else {
                    return false;
                };
                let [result] = producer.operands.as_slice() else {
                    return false;
                };
                // `FrameAddress` reads the target stack/frame pointer implicitly
                // (and clobbers condition flags on x86-64), so verify its unit
                // effects against the environment's `FrameAddress` constraint
                // rather than requiring empty `implicit_uses`/`clobbers`.
                return producer.provenance.edges_slice() == [edge]
                    && producer.constraint == frame_address.key
                    && producer.implicit_uses == frame_address.implicit_uses
                    && producer.implicit_defs == frame_address.implicit_defs
                    && producer.clobbers == frame_address.clobbers
                    && frame_address.implicit_defs.is_empty()
                    && slot == FrameStorageSlotId::Local(root).into()
                    && result.operand == 0
                    && result.access == RegisterOperandAccess::Def
                    && result.virtual_register == pointer
                    && offset == field_byte_offset;
            }
            _ => return false,
        }
    }
}
