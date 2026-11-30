pub use selected_instructions::terminator_successors;

use selected_instructions::{
    LocalStorageSlotId, SelectedBlock, SelectedCasePayloadTransport, SelectedFunction,
    SelectedInstruction, SelectedInstructionId, SelectedStructuralTransport, SelectedSuccessor,
    SelectedValueTransport, VirtualRegisterId, terminator_instruction,
};

pub fn member_position(
    function: &SelectedFunction,
    member: SelectedInstructionId,
) -> Option<(usize, usize)> {
    function
        .blocks
        .iter()
        .enumerate()
        .find_map(|(block_index, block)| {
            block
                .instruction_index(member)
                .map(|member_index| (block_index, member_index))
        })
}

pub fn function_at<E>(
    plan: &selected_instructions::SelectedInstructionPlan,
    function_index: usize,
    miss: E,
) -> Result<&SelectedFunction, E> {
    plan.functions.get(function_index).ok_or(miss)
}

pub fn block_instructions(block: &SelectedBlock) -> impl Iterator<Item = &SelectedInstruction> {
    block
        .instructions
        .iter()
        .chain(std::iter::once(terminator_instruction(&block.terminator)))
}

pub fn block_instruction_ids(block: &SelectedBlock) -> impl Iterator<Item = u32> + '_ {
    block_instructions(block).map(|instruction| instruction.id.0)
}
pub fn edge_surface(successor: &SelectedSuccessor) -> usize {
    successor.bindings.len()
        + successor.structural_bindings.len()
        + successor
            .structural_case
            .as_ref()
            .map_or(0, |case| case.payloads.len())
}

pub fn local_slot_mentions(slot: LocalStorageSlotId, register: VirtualRegisterId) -> bool {
    matches!(slot, LocalStorageSlotId::Spill { register: subject } if subject == register)
}

pub fn successor_mentions(successor: &SelectedSuccessor, register: VirtualRegisterId) -> bool {
    let binding_mentions = successor
        .bindings
        .iter()
        .any(|binding| match binding.transport {
            SelectedValueTransport::Registers {
                argument,
                parameter,
            } => argument == register || parameter == register,
            SelectedValueTransport::Unused => false,
        });
    let structural_mentions =
        successor
            .structural_bindings
            .iter()
            .any(|binding| match binding.transport {
                SelectedStructuralTransport::WholeValue {
                    argument,
                    destination,
                    ..
                } => argument == register || local_slot_mentions(destination, register),
                SelectedStructuralTransport::ScalarReference {
                    base, destination, ..
                }
                | SelectedStructuralTransport::Address {
                    base, destination, ..
                } => {
                    local_slot_mentions(destination, register)
                        || match base {
                            selected_instructions::SelectedAddressBase::Register(argument) => {
                                argument == register
                            }
                            selected_instructions::SelectedAddressBase::Local(slot) => {
                                local_slot_mentions(slot, register)
                            }
                        }
                }
                SelectedStructuralTransport::Unused => false,
            });
    let case_mentions = successor.structural_case.as_ref().is_some_and(|case| {
        case.source
            .local_slot()
            .is_some_and(|slot| local_slot_mentions(slot, register))
            || case.payloads.iter().any(|payload| match payload.transport {
                SelectedCasePayloadTransport::Unmaterialized { parameter } => parameter == register,
                SelectedCasePayloadTransport::Registers {
                    argument,
                    parameter,
                } => argument == register || parameter == register,
                SelectedCasePayloadTransport::Unused => false,
            })
    });
    binding_mentions || structural_mentions || case_mentions
}
