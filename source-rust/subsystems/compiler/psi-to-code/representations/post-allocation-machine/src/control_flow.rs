// Support module defining post-allocation machine functions and basic blocks with their frame-local and outgoing argument slots.

use crate::PostAllocationMachineInstruction;
use selected_instructions::{SelectedBlockId, SelectedOutgoingArgumentSlot};
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PostAllocationMachineFunction {
    pub machine: MachineId,
    pub local_storage_slots: Vec<selected_instructions::SelectedLocalStorageSlot>,
    pub outgoing_arguments: Vec<SelectedOutgoingArgumentSlot>,
    pub blocks: Vec<PostAllocationMachineBlock>,
}

impl PostAllocationMachineFunction {
    pub fn instructions(&self) -> impl Iterator<Item = &PostAllocationMachineInstruction> + '_ {
        self.blocks.iter().flat_map(|block| &block.instructions)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PostAllocationMachineBlock {
    pub block: SelectedBlockId,
    pub instructions: Vec<PostAllocationMachineInstruction>, // Ordinary selected instructions followed by the selected terminator.
}
