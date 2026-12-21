// Support module defining post-allocation machine instructions, alternative choice rules, and symbolic physical address operations.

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
    pub address: Option<Box<PhysicalAddressOperation>>, // Boxed so non-memory instructions pay one pointer.
    // Implicit register-unit effects declared by the chosen `MachineAlternative` alone.
    pub implicit_unit_uses: RegisterUnitList,
    pub implicit_unit_defs: RegisterUnitList,
    pub implicit_unit_clobbers: RegisterUnitList,
    // Total register-unit effects combining explicit operand footprints with the implicit sets above.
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
        // Operands are normally stored in dense index order; probe directly before scanning.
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InvalidAddress;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AddressForm {
    Frame,
    Memory,
    HostedWrite,
}

impl PhysicalAddressOperation {
    /// Bind symbolic operands before layout. Only a selection without an
    /// address may yield Ok(None). Malformed operands must never take that route.
    pub fn resolve(
        kind: selected_instructions::SelectedInstructionKind,
    ) -> Result<Option<Self>, InvalidAddress> {
        use selected_instructions::{
            FrameSlotAccess, FrameSlotAccessKind, SelectedInstructionKind as Kind,
        };
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "Frame operations share the exhaustive selected slot query, other operations carry no symbolic address"
        )]
        let operation = match kind {
            Kind::AccessorScalarAccess {
                form,
                contract,
                byte_offset,
            } if form.ordinary_semantic().is_some() => Self::AccessorScalarAccess {
                base_operand: 0,
                byte_offset,
                form,
                contract,
            },
            Kind::Store { byte_size, .. } if !matches!(byte_size, 1 | 2 | 4 | 8) => {
                return Err(InvalidAddress);
            }
            Kind::CompareMemI64Immediate { byte_size, .. } if !matches!(byte_size, 1 | 8) => {
                return Err(InvalidAddress);
            }
            Kind::AccessorScalarAccess { .. } => return Err(InvalidAddress),
            Kind::Store {
                byte_offset,
                byte_size,
            } => Self::Store {
                base_operand: 0,
                byte_offset,
                byte_size,
            },
            Kind::AddressOffset { byte_offset } => Self::AddressOffset {
                base_operand: 0,
                byte_offset,
            },
            Kind::Load64 { byte_offset } => Self::Load64 {
                base_operand: 0,
                byte_offset,
            },
            Kind::LoadPacked { byte_offset, width } => Self::LoadPacked {
                base_operand: 0,
                byte_offset,
                width,
            },
            Kind::StorePacked { byte_offset, width } => Self::StorePacked {
                base_operand: 0,
                byte_offset,
                width,
            },
            Kind::Load8 { byte_offset } => Self::Load8 {
                base_operand: 0,
                byte_offset,
            },
            Kind::Load16 { byte_offset } => Self::Load16 {
                base_operand: 0,
                byte_offset,
            },
            Kind::Load32 { byte_offset } => Self::Load32 {
                base_operand: 0,
                byte_offset,
            },
            kind @ (Kind::Load8Indexed
            | Kind::Load16Indexed
            | Kind::Load32Indexed
            | Kind::Load64Indexed
            | Kind::LoadIndexed { .. }
            | Kind::StoreIndexed { .. }) => Self::indexed_memory(kind).ok_or(InvalidAddress)?,
            Kind::CompareMemI64 {
                byte_offset,
                mem_on_left,
            } => Self::CompareMemI64 {
                base_operand: 1,
                byte_offset,
                mem_on_left,
            },
            Kind::CompareMemI64Immediate {
                byte_offset,
                byte_size,
                ..
            } => Self::CompareMemI64Immediate {
                base_operand: 0,
                byte_offset,
                byte_size,
            },
            Kind::AddMemI64 { byte_offset } => Self::AddMemI64 {
                base_operand: 1,
                byte_offset,
            },
            Kind::HostedWriteByteI32 { slot } => Self::HostedWriteByteI32 { slot },
            Kind::SaveFloatingControl { slot } => Self::SaveFloatingControl { slot },
            Kind::RestoreFloatingControl { slot } => Self::RestoreFloatingControl { slot },
            Kind::Store64 { slot, byte_offset } => Self::Store64 { slot, byte_offset },
            _ => {
                let Some(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access,
                }) = kind.frame_slot_access()
                else {
                    return Ok(None);
                };
                match access {
                    FrameSlotAccessKind::Load { byte_width } => Self::LoadFrame {
                        slot,
                        byte_offset,
                        byte_size: byte_width,
                    },
                    FrameSlotAccessKind::Store { byte_width } => Self::StoreFrame {
                        slot,
                        byte_offset,
                        byte_size: byte_width,
                    },
                    FrameSlotAccessKind::Address => Self::FrameAddress { slot, byte_offset },
                }
            }
        };
        Ok(Some(operation))
    }

    pub fn form(self) -> AddressForm {
        match self {
            Self::HostedWriteByteI32 { .. } => AddressForm::HostedWrite,
            Self::FrameAddress { .. }
            | Self::Store64 { .. }
            | Self::LoadFrame { .. }
            | Self::StoreFrame { .. } => AddressForm::Frame,
            Self::AccessorScalarAccess { .. }
            | Self::SaveFloatingControl { .. }
            | Self::RestoreFloatingControl { .. }
            | Self::LoadPacked { .. }
            | Self::StorePacked { .. }
            | Self::Store { .. }
            | Self::AddressOffset { .. }
            | Self::LoadIndexed { .. }
            | Self::StoreIndexed { .. }
            | Self::CompareMemI64 { .. }
            | Self::CompareMemI64Immediate { .. }
            | Self::AddMemI64 { .. }
            | Self::Load64 { .. }
            | Self::Load8 { .. }
            | Self::Load16 { .. }
            | Self::Load32 { .. } => AddressForm::Memory,
        }
    }

    pub fn indexed_memory(kind: selected_instructions::SelectedInstructionKind) -> Option<Self> {
        let access = kind.indexed_memory()?;
        let selected_instructions::instructions::IndexedMemory {
            byte_offset,
            byte_size,
            scale,
            ..
        } = access;
        Some(if access.is_store() {
            Self::StoreIndexed {
                base_operand: 0,
                index_operand: 1,
                byte_offset,
                byte_size,
                scale,
            }
        } else {
            Self::LoadIndexed {
                base_operand: 0,
                index_operand: 1,
                byte_offset,
                byte_size,
                scale,
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::PhysicalAddressOperation as Address;
    use selected_instructions::SelectedInstructionKind as Kind;

    #[test]
    fn only_instructions_without_an_address_may_omit_it() {
        assert_eq!(Address::resolve(Kind::Jump), Ok(None));
        for kind in [
            Kind::Store {
                byte_offset: 7,
                byte_size: 3,
            },
            Kind::StoreIndexed {
                byte_offset: -7,
                byte_size: 4,
                scale: 3,
            },
            Kind::LoadIndexed {
                byte_offset: 0,
                byte_size: 8,
                scale: 1,
                signed: true,
            },
        ] {
            assert_eq!(Address::resolve(kind), Err(super::InvalidAddress));
        }
    }

    #[test]
    fn indexed_load_preserves_access_width_independently_of_scale() {
        let load = |byte_offset, byte_size, scale, signed| {
            Address::indexed_memory(Kind::LoadIndexed {
                byte_offset,
                byte_size,
                scale,
                signed,
            })
        };
        for (kind, size) in [
            (Kind::Load8Indexed, 1),
            (Kind::Load16Indexed, 2),
            (Kind::Load32Indexed, 4),
            (Kind::Load64Indexed, 8),
        ] {
            let expected = Some(Address::LoadIndexed {
                base_operand: 0,
                index_operand: 1,
                byte_offset: 0,
                byte_size: size,
                scale: size,
            });
            assert_eq!(Address::indexed_memory(kind), expected);
            assert_eq!(load(0, size, size, false), expected);
        }
        assert_eq!(
            load(-7, 2, 8, true),
            Some(Address::LoadIndexed {
                base_operand: 0,
                index_operand: 1,
                byte_offset: -7,
                byte_size: 2,
                scale: 8
            })
        );
        assert_eq!(load(0, 8, 1, true), None);
        assert_eq!(load(0, 3, 4, false), None);
        assert_eq!(load(0, 4, 3, false), None);
    }
}
