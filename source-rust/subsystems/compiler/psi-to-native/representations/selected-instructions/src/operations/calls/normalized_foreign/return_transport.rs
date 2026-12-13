use crate::FrameStorageSlotId::Local;
#[cfg(test)]
use crate::SelectedFunction;
use crate::{
    LocalStorageSlotId, SelectedBlock, SelectedInstruction, SelectedInstructionKind,
    SelectedNormalizedForeignCall, VirtualRegisterId, VirtualRegisterOrigin,
};
use calling_conventions::ValueLocation::Indirect;
use register_model::RegisterOperandAccess;
use target_vocabulary::TargetBoundaryResult::Unit;

pub struct ReturnTransport {
    pub call_position: usize,
    pub restore_position: Option<usize>,
    pub normalization_position: usize,
    pub result_registers: Vec<VirtualRegisterId>,
}

pub fn resolve(
    function: &crate::SelectedFunctionContracts,
    block: &SelectedBlock,
    record: &SelectedNormalizedForeignCall,
) -> Option<ReturnTransport> {
    let mut calls = block
        .instructions
        .iter()
        .enumerate()
        .filter(|(_, instruction)| instruction.id == record.instruction);
    let (call_position, call) = calls.next()?;
    if calls.next().is_some() {
        return None;
    }
    if let semantic_vocabulary::InvocationSite::ExternalCompletion(edge) = record.invocation_site {
        if !matches!(record.call.result, Unit)
            || record.result_placement().is_some()
            || !record.call.callbacks.is_empty()
            || !matches!(&block.terminator,
                crate::SelectedTerminator::HostedExitProcess { instruction, completion_edge }
                    if *completion_edge == edge
                    && instruction.kind == SelectedInstructionKind::Crash
                    && instruction.provenance.edges.as_slice() == [edge]
                    && instruction.provenance.operations.is_empty()
                    && instruction.provenance.values.is_empty()
                    && instruction.provenance.obligations.is_empty()
                    && instruction.provenance.work.is_empty()
                    && instruction.operands.is_empty())
            || call_position.checked_add(1)? != block.instructions.len()
        {
            return None;
        }
        return Some(ReturnTransport {
            call_position,
            restore_position: None,
            normalization_position: call_position.checked_add(1)?,
            result_registers: Vec::new(),
        });
    }
    let operation = record.invocation_site.operation()?;
    let indirect_scalar = record.call.result.scalar_home().is_some()
        && record
            .result_placement()
            .is_some_and(|placement| matches!(placement.locations.as_slice(), [Indirect { .. }]));
    let mut result_registers = if indirect_scalar {
        validate_indirect_destination(function, block, record, call_position)?;
        Vec::new()
    } else if let Some(home) = record.call.result.scalar_home() {
        let output = call.operands.last()?;
        let value = function
            .virtual_registers
            .get(output.virtual_register.0 as usize)?;
        if output.access != RegisterOperandAccess::Def
            || value.scalar_type != home.scalar_type
            || value.origin
                != (VirtualRegisterOrigin::InstructionResult {
                    instruction: call.id,
                    source_value: home.source_value,
                })
        {
            return None;
        }
        vec![output.virtual_register]
    } else if let Some(home) = record.call.result.structural_home() {
        use calling_conventions::ValueLocation;
        let placement = record.result_placement()?;
        match placement.locations.as_slice() {
            [ValueLocation::Indirect { .. }] => Vec::new(),
            locations if !locations.is_empty() => {
                let outputs = call
                    .operands
                    .get(call.operands.len().checked_sub(locations.len())?..)?;
                let mut registers = Vec::with_capacity(locations.len());
                for (location, output) in locations.iter().zip(outputs) {
                    let ValueLocation::Register {
                        value_byte_offset, ..
                    } = location
                    else {
                        return None;
                    };
                    let value = function
                        .virtual_registers
                        .get(output.virtual_register.0 as usize)?;
                    if output.access != RegisterOperandAccess::Def
                        || value.origin
                            != (VirtualRegisterOrigin::AbiTransport {
                                instruction: call.id,
                                place: home.place(),
                                byte_offset: *value_byte_offset,
                            })
                        || registers.contains(&output.virtual_register)
                    {
                        return None;
                    }
                    registers.push(output.virtual_register);
                }
                registers
            }
            _ => return None,
        }
    } else {
        Vec::new()
    };
    let mut cursor = call_position.checked_add(1)?;
    follow_copies(
        function,
        &block.instructions,
        &mut cursor,
        &mut result_registers,
    )?;
    let restore_position = if record.call.binding.requires_floating_control_preservation() {
        let restore = block.instructions.get(cursor)?;
        if restore.kind
            != (SelectedInstructionKind::RestoreFloatingControl {
                slot: LocalStorageSlotId::Boundary { operation },
            })
            || restore.provenance.operations.as_slice() != [operation]
        {
            return None;
        }
        let position = cursor;
        cursor = cursor.checked_add(1)?;
        follow_copies(
            function,
            &block.instructions,
            &mut cursor,
            &mut result_registers,
        )?;
        Some(position)
    } else {
        None
    };
    if indirect_scalar {
        let home = record.call.result.scalar_home()?;
        let address = block.instructions.get(cursor)?;
        let pointer = result_buffer_address(function, address, operation, home.source_value)?;
        cursor = cursor.checked_add(1)?;
        let load = block.instructions.get(cursor)?;
        let expected = match home.shape.byte_size {
            1 => SelectedInstructionKind::Load8 { byte_offset: 0 },
            2 => SelectedInstructionKind::Load16 { byte_offset: 0 },
            4 => SelectedInstructionKind::Load32 { byte_offset: 0 },
            8 => SelectedInstructionKind::Load64 { byte_offset: 0 },
            _ => return None,
        };
        let [input, output] = load.operands.as_slice() else {
            return None;
        };
        let value = function.virtual_register(output.virtual_register)?;
        if load.kind != expected
            || input.virtual_register != pointer
            || input.access != RegisterOperandAccess::Use
            || output.access != RegisterOperandAccess::Def
            || load.provenance.operations.as_slice() != [operation]
            || load.provenance.values.as_slice() != [home.source_value]
            || value.scalar_type != home.scalar_type
            || value.origin
                != (VirtualRegisterOrigin::InstructionResult {
                    instruction: load.id,
                    source_value: home.source_value,
                })
        {
            return None;
        }
        result_registers.push(output.virtual_register);
        cursor = cursor.checked_add(1)?;
        follow_copies(
            function,
            &block.instructions,
            &mut cursor,
            &mut result_registers,
        )?;
    }
    Some(ReturnTransport {
        call_position,
        restore_position,
        normalization_position: cursor,
        result_registers,
    })
}

fn validate_indirect_destination(
    function: &crate::SelectedFunctionContracts,
    block: &SelectedBlock,
    record: &SelectedNormalizedForeignCall,
    call_position: usize,
) -> Option<()> {
    let home = record.call.result.scalar_home()?;
    let operation = record.invocation_site.operation()?;
    let placement = record.result_placement()?;
    if placement.shape != home.shape || !placement.is_complete_scalar_result() {
        return None;
    }
    let mut slots = function
        .local_storage_slots
        .iter()
        .filter(|slot| slot.id == LocalStorageSlotId::BoundaryResult { operation });
    let slot = slots.next()?;
    if slots.next().is_some()
        || slot.byte_size != home.shape.byte_size
        || slot.alignment != home.shape.alignment
    {
        return None;
    }
    let operand = block.instructions.get(call_position)?.operands.last()?;
    if operand.access != RegisterOperandAccess::Use {
        return None;
    }
    let mut pointer = operand.virtual_register;
    let mut before = call_position;
    loop {
        let (position, definition) =
            block.instructions[..before]
                .iter()
                .enumerate()
                .rev()
                .find(|(_, instruction)| {
                    instruction.operands.iter().any(|operand| {
                        operand.virtual_register == pointer
                            && operand.access == RegisterOperandAccess::Def
                    })
                })?;
        if result_buffer_address(function, definition, operation, home.source_value)
            == Some(pointer)
        {
            return Some(());
        }
        let [input, output] = definition.operands.as_slice() else {
            return None;
        };
        if definition.kind != SelectedInstructionKind::CopyI64
            || input.access != RegisterOperandAccess::Use
            || output.virtual_register != pointer
            || function
                .virtual_register(input.virtual_register)?
                .scalar_type
                != function.virtual_register(pointer)?.scalar_type
        {
            return None;
        }
        pointer = input.virtual_register;
        before = position;
    }
}

fn result_buffer_address(
    function: &crate::SelectedFunctionContracts,
    instruction: &SelectedInstruction,
    operation: semantic_vocabulary::OperationId,
    source_value: semantic_vocabulary::ValueId,
) -> Option<VirtualRegisterId> {
    let [output] = instruction.operands.as_slice() else {
        return None;
    };
    if instruction.kind
        != (SelectedInstructionKind::FrameAddress {
            slot: Local(LocalStorageSlotId::BoundaryResult { operation }),
            byte_offset: 0,
        })
        || output.access != RegisterOperandAccess::Def
        || instruction.provenance.operations.as_slice() != [operation]
        || instruction.provenance.values.as_slice() != [source_value]
        || function.virtual_register(output.virtual_register)?.origin
            != (VirtualRegisterOrigin::ScalarAbiAddress {
                instruction: instruction.id,
                source_value,
            })
    {
        return None;
    }
    Some(output.virtual_register)
}

fn follow_copies(
    function: &crate::SelectedFunctionContracts,
    instructions: &[SelectedInstruction],
    cursor: &mut usize,
    result_registers: &mut [VirtualRegisterId],
) -> Option<()> {
    while let Some(instruction) = instructions.get(*cursor) {
        let Some(input) = instruction.operands.first() else {
            break;
        };
        let Some(fragment) = result_registers
            .iter()
            .position(|register| *register == input.virtual_register)
        else {
            break;
        };
        let Some(next) = copy_result(function, instruction, result_registers[fragment]) else {
            break;
        };
        if result_registers.contains(&next) {
            return None;
        }
        result_registers[fragment] = next;
        *cursor = cursor.checked_add(1)?;
    }
    Some(())
}

fn copy_result(
    function: &crate::SelectedFunctionContracts,
    instruction: &SelectedInstruction,
    source: VirtualRegisterId,
) -> Option<VirtualRegisterId> {
    let [input, output] = instruction.operands.as_slice() else {
        return None;
    };
    if instruction.kind != SelectedInstructionKind::CopyI64
        || input.virtual_register != source
        || input.access != RegisterOperandAccess::Use
        || output.access != RegisterOperandAccess::Def
        || !instruction.implicit_uses.is_empty()
        || !instruction.implicit_defs.is_empty()
        || !instruction.clobbers.is_empty()
        || !instruction.provenance.operations.is_empty()
        || !instruction.provenance.edges.is_empty()
        || !instruction.provenance.obligations.is_empty()
        || !instruction.provenance.work.is_empty()
        || instruction.operands.iter().any(|operand| {
            operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber
        })
    {
        return None;
    }
    let input_value = function
        .virtual_registers
        .get(input.virtual_register.0 as usize)?;
    let output_value = function
        .virtual_registers
        .get(output.virtual_register.0 as usize)?;
    let expected_origin = match input_value.origin {
        VirtualRegisterOrigin::InstructionResult { source_value, .. } => {
            if instruction.provenance.values.as_slice() != [source_value] {
                return None;
            }
            VirtualRegisterOrigin::InstructionResult {
                instruction: instruction.id,
                source_value,
            }
        }
        VirtualRegisterOrigin::AbiTransport {
            place, byte_offset, ..
        } => {
            if !instruction.provenance.values.is_empty() {
                return None;
            }
            VirtualRegisterOrigin::AbiTransport {
                instruction: instruction.id,
                place,
                byte_offset,
            }
        }
        _ => return None,
    };
    if input_value.scalar_type != output_value.scalar_type
        || input_value.class != output_value.class
        || input_value.definition_site != output_value.definition_site
        || output_value.origin != expected_origin
    {
        return None;
    }
    Some(output.virtual_register)
}

pub fn save_position(
    function: &crate::SelectedFunctionContracts,
    block: &SelectedBlock,
    record: &SelectedNormalizedForeignCall,
    call_position: usize,
    load64_frame: Option<&register_model::RegisterInstructionConstraint>,
) -> Option<usize> {
    let operation = record.invocation_site.operation()?;
    let slot = LocalStorageSlotId::Boundary { operation };
    let mut saves = block
        .instructions
        .iter()
        .enumerate()
        .filter(|(_, instruction)| {
            instruction.kind == SelectedInstructionKind::SaveFloatingControl { slot }
        });
    let (position, save) = saves.next()?;
    if saves.next().is_some()
        || position >= call_position
        || save.provenance.operations.as_slice() != [operation]
        || !save.provenance.edges.is_empty()
        || !save.provenance.values.is_empty()
        || !save.provenance.obligations.is_empty()
        || !save.provenance.work.is_empty()
    {
        return None;
    }
    for (index, instruction) in block.instructions[position + 1..call_position]
        .iter()
        .enumerate()
    {
        if !instruction.provenance.operations.contains(&operation)
            && !private_transport(
                function,
                block,
                position + 1 + index,
                instruction,
                load64_frame,
            )
        {
            return None;
        }
    }
    Some(position)
}

fn private_transport(
    function: &crate::SelectedFunctionContracts,
    block: &SelectedBlock,
    position: usize,
    instruction: &SelectedInstruction,
    load64_frame: Option<&register_model::RegisterInstructionConstraint>,
) -> bool {
    let provenance = &instruction.provenance;
    if !provenance.operations.is_empty()
        || !provenance.edges.is_empty()
        || !provenance.obligations.is_empty()
        || !provenance.work.is_empty()
    {
        return false;
    }
    match instruction.kind {
        SelectedInstructionKind::CopyI64 => {
            let [input, output] = instruction.operands.as_slice() else {
                return false;
            };
            let (Some(input_value), Some(output_value)) = (
                function.virtual_register(input.virtual_register),
                function.virtual_register(output.virtual_register),
            ) else {
                return false;
            };
            input.access == RegisterOperandAccess::Use
                && output.access == RegisterOperandAccess::Def
                && input_value.scalar_type == output_value.scalar_type
                && input_value.class == output_value.class
                && instruction.implicit_uses.is_empty()
                && instruction.implicit_defs.is_empty()
                && instruction.clobbers.is_empty()
                && instruction.operands.iter().all(|operand| {
                    operand.fixed_view.is_none()
                        && operand.tied_to.is_none()
                        && !operand.early_clobber
                })
        }
        SelectedInstructionKind::Store64 {
            slot: Local(slot @ LocalStorageSlotId::Spill { .. }),
            byte_offset: 0,
        } => {
            let [input, scratch] = instruction.operands.as_slice() else {
                return false;
            };
            provenance.values.is_empty()
                && input.access == RegisterOperandAccess::Use
                && scratch.access == RegisterOperandAccess::Def
                && instruction.implicit_defs.is_empty()
                && word_spill(function, slot)
        }
        SelectedInstructionKind::FrameAddress {
            slot: Local(slot @ LocalStorageSlotId::Spill { .. }),
            byte_offset: 0,
        } => {
            let [output] = instruction.operands.as_slice() else {
                return false;
            };
            provenance.values.is_empty()
                && output.access == RegisterOperandAccess::Def
                && function
                    .virtual_register(output.virtual_register)
                    .is_some_and(|value| {
                        matches!(value.origin, VirtualRegisterOrigin::SpillAddress {
                            instruction: address_instruction, ..
                        } if address_instruction == instruction.id)
                    })
                && word_spill(function, slot)
        }
        SelectedInstructionKind::Load64Frame {
            slot: Local(slot @ LocalStorageSlotId::Spill { register }),
            byte_offset: 0,
        } => {
            let [output] = instruction.operands.as_slice() else {
                return false;
            };
            let Some(row) = load64_frame else {
                return false;
            };
            let [def] = row.operands.as_slice() else {
                return false;
            };
            let (Some(victim), Some(reloaded)) = (
                spill_source(function, block, position, register),
                function.virtual_register(output.virtual_register),
            ) else {
                return false;
            };
            // Frame loads can read the stack pointer and clobber flags.
            // Only the target's exact direct-load row authorizes those effects.
            provenance.values.is_empty()
                && instruction.constraint == row.key
                && instruction.implicit_uses == row.implicit_uses
                && instruction.implicit_defs.is_empty()
                && row.implicit_defs.is_empty()
                && instruction.clobbers == row.clobbers
                && def.operand == 0
                && def.access == RegisterOperandAccess::Def
                && def.fixed_view.is_none()
                && def.tied_to.is_none()
                && !def.early_clobber
                && output.class == def.class
                && output.operand == 0
                && output.access == RegisterOperandAccess::Def
                && output.fixed_view.is_none()
                && output.tied_to.is_none()
                && !output.early_clobber
                && output.class == reloaded.class
                && register != reloaded.id
                && victim.id != reloaded.id
                && victim.class == reloaded.class
                && victim.scalar_type == reloaded.scalar_type
                && victim.definition_site == reloaded.definition_site
                && reloaded.origin.origin_instruction() == Some(instruction.id)
                && restates_spill(victim.origin, reloaded.origin)
                && !function
                    .memory_accesses
                    .iter()
                    .any(|access| access.instruction == instruction.id)
                && word_spill(function, slot)
        }
        SelectedInstructionKind::Load64 { byte_offset: 0 } => {
            let [address, output] = instruction.operands.as_slice() else {
                return false;
            };
            let Some(value) = function.virtual_register(address.virtual_register) else {
                return false;
            };
            let VirtualRegisterOrigin::SpillAddress {
                instruction: address_instruction,
                ..
            } = value.origin
            else {
                return false;
            };
            let Some(address_position) = block.instruction_index(address_instruction) else {
                return false;
            };
            provenance.values.is_empty()
                && address.access == RegisterOperandAccess::Use
                && output.access == RegisterOperandAccess::Def
                && instruction.implicit_uses.is_empty()
                && instruction.implicit_defs.is_empty()
                && instruction.clobbers.is_empty()
                && address_position < position
                && block.instructions[address_position]
                    .operands
                    .first()
                    .is_some_and(|output| output.virtual_register == address.virtual_register)
                && private_transport(
                    function,
                    block,
                    address_position,
                    &block.instructions[address_position],
                    load64_frame,
                )
        }
        _ => false,
    }
}

// A spill slot keeps the identity of its first owner even when allocation
// reuses the storage. Only the last write before the load can supply its
// value. A different or malformed write must not expose an older store.
fn spill_source<'function>(
    function: &'function crate::SelectedFunctionContracts,
    block: &SelectedBlock,
    position: usize,
    register: VirtualRegisterId,
) -> Option<&'function crate::VirtualRegister> {
    let original = function.virtual_register(register)?;
    let slot = Local(LocalStorageSlotId::Spill { register });
    let Some((index, store)) = block.instructions[..position]
        .iter()
        .enumerate()
        .rev()
        .find(|(_, instruction)| instruction.kind.writes_frame_slot() == Some(slot))
    else {
        return Some(original);
    };
    if !matches!(store.kind, SelectedInstructionKind::Store64 { .. })
        || !private_transport(function, block, index, store, None)
        || function
            .memory_accesses
            .iter()
            .any(|access| access.instruction == store.id)
    {
        return None;
    }
    let input = store.operands.first()?;
    let source = function.virtual_register(input.virtual_register)?;
    (input.class == source.class).then_some(source)
}

fn word_spill(function: &crate::SelectedFunctionContracts, slot: LocalStorageSlotId) -> bool {
    function
        .local_storage_slots
        .iter()
        .any(|home| home.id == slot && home.byte_size == 8 && home.alignment == 8)
}

// Direct reloads have no separate SpillAddress instruction. The selected
// result must restate the value, place or scratch stored in this spill.
fn restates_spill(victim: VirtualRegisterOrigin, reload: VirtualRegisterOrigin) -> bool {
    use VirtualRegisterOrigin as Origin;
    match (victim, reload) {
        (
            Origin::EntryParameter { source_value, .. }
            | Origin::BlockParameter { source_value, .. }
            | Origin::InstructionResult { source_value, .. },
            Origin::InstructionResult {
                source_value: value,
                ..
            },
        ) => source_value == value,
        (
            Origin::StructuralObservation {
                place, byte_offset, ..
            }
            | Origin::AbiTransport {
                place, byte_offset, ..
            },
            Origin::StructuralObservation {
                place: observed,
                byte_offset: offset,
                ..
            },
        ) => place == observed && byte_offset == offset,
        (
            Origin::StructuralParameter { place, .. },
            Origin::StructuralObservation {
                place: observed,
                byte_offset: 0,
                ..
            },
        ) => place == observed,
        (Origin::InstructionScratch { .. }, Origin::InstructionScratch { operand: 0, .. }) => true,
        _ => false,
    }
}

#[cfg(test)]
mod tests;
