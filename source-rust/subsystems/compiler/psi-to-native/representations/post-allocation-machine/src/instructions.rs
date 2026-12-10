// We define `PostAllocationMachineInstruction`, the `MachineAlternativeChoiceRule`
// legality rule, and symbolic `PhysicalAddressOperation` memory/frame addressing
// payloads resolved once a concrete frame layout is supplied.

use crate::PhysicalOperandFootprint;
use register_model::RegisterUnitList;
use selected_instructions::{MachineAlternative, SelectedInstructionId};
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineAlternativeChoiceRule {
    UniqueApplicableInCatalogOrderV1, // Target catalogs partition physical-home configurations so exactly one alternative applies.
}

#[derive(Debug, Clone, Eq)]
pub struct PostAllocationMachineInstruction {
    pub instruction: SelectedInstructionId,
    pub alternative: Arc<MachineAlternative>,
    pub operands: Box<[PhysicalOperandFootprint]>,
    pub address: Option<Box<PhysicalAddressOperation>>,
    pub implicit_unit_uses: RegisterUnitList,
    pub implicit_unit_defs: RegisterUnitList,
    pub implicit_unit_clobbers: RegisterUnitList,
    pub unit_uses: RegisterUnitList,
    pub unit_defs: RegisterUnitList,
    pub unit_clobbers: RegisterUnitList,
}

impl PartialEq for PostAllocationMachineInstruction {
    fn eq(&self, other: &Self) -> bool {
        self.instruction == other.instruction
            && self.operands.len() == other.operands.len()
            && self.implicit_unit_uses == other.implicit_unit_uses
            && self.implicit_unit_defs == other.implicit_unit_defs
            && self.implicit_unit_clobbers == other.implicit_unit_clobbers
            && self.unit_uses == other.unit_uses
            && self.unit_defs == other.unit_defs
            && self.unit_clobbers == other.unit_clobbers
            && self.address == other.address
            && (Arc::ptr_eq(&self.alternative, &other.alternative)
                || self.alternative == other.alternative)
            && self.operands == other.operands
    }
}

impl PostAllocationMachineInstruction {
    pub fn operand_footprint(&self, operand: u16) -> Option<&PhysicalOperandFootprint> {
        if let Some(row) = self.operands.get(usize::from(operand))
            && row.operand == operand
        {
            return Some(row);
        }
        self.operands.iter().find(|row| row.operand == operand)
    }

    #[inline]
    pub fn address(&self) -> Option<PhysicalAddressOperation> {
        self.address.as_deref().copied()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[rustfmt::skip]
pub enum PhysicalAddressOperation {
    AccessorScalarAccess {
        base_operand: u16,
        byte_offset: u32,
        form: selected_instructions::AccessorScalarForm,
        contract: [u8; 32],
    },
    SaveFloatingControl {
        slot: selected_instructions::LocalStorageSlotId,
    },
    RestoreFloatingControl {
        slot: selected_instructions::LocalStorageSlotId,
    },
    LoadPacked {
        base_operand: u16,
        byte_offset: u32,
        width: selected_instructions::PackedByteWidth,
    },
    StorePacked {
        base_operand: u16,
        byte_offset: u32,
        width: selected_instructions::PackedByteWidth,
    },
    HostedReadByte {
        slot: selected_instructions::LocalStorageSlotId,
    },
    HostedWriteByteI32 {
        slot: selected_instructions::LocalStorageSlotId,
    },
    Store {
        base_operand: u16,
        byte_offset: u32,
        byte_size: u8,
    },
    AddressOffset {
        base_operand: u16,
        byte_offset: u32,
    },
    LoadScaledIndex {
        base_operand: u16,
        index_operand: u16,
        element_bytes: u16,
    },
    Load8Indexed {
        base_operand: u16,
        index_operand: u16,
    },
    LoadIndexed {
        base_operand: u16,
        index_operand: u16,
        byte_offset: i32,
        byte_size: u8,
        scale: u8,
    },
    StoreIndexed {
        base_operand: u16,
        index_operand: u16,
        byte_offset: i32,
        byte_size: u8,
        scale: u8,
    },
    CompareMemI64 {
        base_operand: u16,
        byte_offset: i32,
        mem_on_left: bool,
    },
    CompareMemI64Immediate {
        base_operand: u16,
        byte_offset: i32,
        byte_size: u8,
    },
    AddMemI64 {
        base_operand: u16,
        byte_offset: i32,
    },
    Load64 {
        base_operand: u16,
        byte_offset: u32,
    },
    Load8 {
        base_operand: u16,
        byte_offset: u32,
    },
    Load16 {
        base_operand: u16,
        byte_offset: u32,
    },
    Load32 {
        base_operand: u16,
        byte_offset: u32,
    },
    Store64 {
        slot: selected_instructions::FrameStorageSlotId,
        byte_offset: u32,
    },
    LoadFrame {
        slot: selected_instructions::FrameStorageSlotId,
        byte_offset: u32,
        byte_size: u8,
    },
    StoreFrame {
        slot: selected_instructions::FrameStorageSlotId,
        byte_offset: u32,
        byte_size: u8,
    },
    FrameAddress {
        slot: selected_instructions::FrameStorageSlotId,
        byte_offset: u32,
    },
}
