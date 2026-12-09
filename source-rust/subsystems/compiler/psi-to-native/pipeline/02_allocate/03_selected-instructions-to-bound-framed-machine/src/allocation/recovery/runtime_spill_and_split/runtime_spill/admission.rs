#![deny(clippy::wildcard_enum_match_arm)]

use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};

use super::{
    RuntimeSpillDerivation, RuntimeSpillError, SpillWidth, VictimLineage,
    derivation::SpillTransferKind,
};

/// The origin of a register a spill sequence defines at `instruction`,
/// operand `operand`: it restates the victim's Psi value or place, or, for
/// selection scratch, names only the instruction that defines it.
fn restated_origin(
    lineage: VictimLineage,
    instruction: SelectedInstructionId,
    operand: u16,
) -> VirtualRegisterOrigin {
    match lineage {
        VictimLineage::Scalar(source_value) => VirtualRegisterOrigin::InstructionResult {
            instruction,
            source_value,
        },
        VictimLineage::Structural { place, byte_offset } => {
            VirtualRegisterOrigin::StructuralObservation {
                instruction,
                place,
                byte_offset,
            }
        }
        VictimLineage::Scratch => VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
    }
}

pub(crate) fn fresh(next: &mut u32) -> Result<u32, RuntimeSpillError> {
    let result = *next;
    *next = next
        .checked_add(1)
        .ok_or(RuntimeSpillError::IdentityOverflow)?;
    Ok(result)
}

pub(crate) struct Reload {
    pub address_register: Option<VirtualRegister>,
    pub address_scratch: Option<VirtualRegister>,
    pub carrier_register: Option<VirtualRegister>,
    pub reload_register: VirtualRegister,
    pub address: Option<SelectedInstruction>,
    pub load: SelectedInstruction,
    pub convert: Option<SelectedInstruction>,
}

impl Reload {
    pub(crate) fn into_streams(self) -> (Vec<VirtualRegister>, Vec<SelectedInstruction>) {
        (
            [
                self.address_register,
                self.carrier_register,
                Some(self.reload_register),
                self.address_scratch,
            ]
            .into_iter()
            .flatten()
            .collect(),
            [self.address, Some(self.load), self.convert]
                .into_iter()
                .flatten()
                .collect(),
        )
    }
}

pub(crate) fn reload(
    admitted: &RuntimeSpillDerivation<'_>,
    slot: LocalStorageSlotId,
    register: VirtualRegisterId,
    next_instruction: &mut u32,
    next_register: &mut u32,
) -> Result<Reload, RuntimeSpillError> {
    let conversion = admitted.bits_conversion;
    let direct_frame_load = admitted.direct_frame_load;
    let address_instruction = if direct_frame_load {
        None
    } else {
        Some(SelectedInstructionId(fresh(next_instruction)?))
    };
    let load_instruction = SelectedInstructionId(fresh(next_instruction)?);
    let convert_instruction = if conversion.is_some() {
        Some(SelectedInstructionId(fresh(next_instruction)?))
    } else {
        None
    };
    let address_register = if direct_frame_load {
        None
    } else {
        Some(VirtualRegisterId(fresh(next_register)?))
    };
    let carrier_id = if conversion.is_some() {
        Some(VirtualRegisterId(fresh(next_register)?))
    } else {
        None
    };
    let reload_register = VirtualRegisterId(fresh(next_register)?);
    let address_scratch = if direct_frame_load
        && (admitted.width == SpillWidth::Packed128 || admitted.direct_float_frame)
    {
        admitted
            .load
            .operands
            .get(1)
            .map(|operand| {
                Ok::<_, RuntimeSpillError>(VirtualRegister {
                    id: VirtualRegisterId(fresh(next_register)?),
                    scalar_type: admitted.address_scalar_type,
                    class: operand.class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: load_instruction,
                        operand: operand.operand,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                })
            })
            .transpose()?
    } else {
        None
    };
    let loaded = carrier_id.unwrap_or(reload_register);
    let restating = convert_instruction.unwrap_or(load_instruction);
    let loaded_operand = if direct_frame_load {
        admitted.load.operands[0].operand
    } else {
        admitted.load.operands[1].operand
    };
    let restated_operand = conversion.map_or(loaded_operand, |conversion| {
        conversion.from_bits.operands[1].operand
    });
    let (load_kind, load_vregs): (SelectedInstructionKind, Vec<VirtualRegisterId>) =
        if direct_frame_load {
            match admitted.width {
                SpillWidth::Word if admitted.direct_float_frame => (
                    SelectedInstructionKind::LoadFloat64Frame {
                        slot: frame(slot),
                        byte_offset: 0,
                    },
                    std::iter::once(loaded)
                        .chain(address_scratch.as_ref().map(|register| register.id))
                        .collect(),
                ),
                SpillWidth::Word => (
                    SelectedInstructionKind::Load64Frame {
                        slot: frame(slot),
                        byte_offset: 0,
                    },
                    vec![loaded],
                ),
                SpillWidth::Packed128 => (
                    SelectedInstructionKind::PackedLoad128Frame {
                        slot: frame(slot),
                        byte_offset: 0,
                    },
                    std::iter::once(loaded)
                        .chain(address_scratch.as_ref().map(|register| register.id))
                        .collect(),
                ),
                SpillWidth::Packed256 => {
                    unreachable!("Packed256 does not use direct_frame_load")
                }
            }
        } else {
            let addr_reg = address_register.expect("non-direct reload allocates address register");
            (
                match admitted.width {
                    SpillWidth::Word => SelectedInstructionKind::Load64 { byte_offset: 0 },
                    SpillWidth::Packed128 => {
                        SelectedInstructionKind::PackedLoad128 { byte_offset: 0 }
                    }
                    SpillWidth::Packed256 => {
                        SelectedInstructionKind::PackedLoad256 { byte_offset: 0 }
                    }
                },
                vec![addr_reg, loaded],
            )
        };
    Ok(Reload {
        address_register: address_register.map(|id| VirtualRegister {
            id,
            scalar_type: admitted.address_scalar_type,
            class: admitted.carrier_class,
            origin: VirtualRegisterOrigin::SpillAddress {
                instruction: address_instruction
                    .expect("non-direct reload allocates address instruction"),
                register,
            },
            definition_site: None,
            entry_fixed_view: None,
        }),
        address_scratch,
        carrier_register: carrier_id.map(|id| VirtualRegister {
            id,
            scalar_type: admitted.address_scalar_type,
            class: admitted.carrier_class,
            origin: restated_origin(admitted.lineage, load_instruction, loaded_operand),
            definition_site: admitted.victim.definition_site,
            entry_fixed_view: None,
        }),
        reload_register: VirtualRegister {
            id: reload_register,
            scalar_type: admitted.victim.scalar_type,
            class: admitted.victim.class,
            origin: restated_origin(admitted.lineage, restating, restated_operand),
            definition_site: admitted.victim.definition_site,
            entry_fixed_view: None,
        },
        address: address_instruction.map(|inst_id| {
            crate::allocation::rewrites::instruction(
                inst_id,
                SelectedInstructionKind::FrameAddress {
                    slot: frame(slot),
                    byte_offset: 0,
                },
                admitted.address,
                &[address_register.expect("non-direct reload allocates address register")],
            )
        }),
        load: crate::allocation::rewrites::instruction(
            load_instruction,
            load_kind,
            admitted.load,
            &load_vregs,
        ),
        convert: conversion.map(|conversion| {
            crate::allocation::rewrites::instruction(
                convert_instruction.unwrap_or(restating),
                conversion.from_kind,
                conversion.from_bits,
                &[loaded, reload_register],
            )
        }),
    })
}

pub(crate) struct Store {
    pub carrier_register: Option<VirtualRegister>,
    address_scratch: Option<VirtualRegister>,
    /// A packed store writes through a pointer, so it first takes the
    /// slot's address; a word store names the slot itself.
    address_register: Option<VirtualRegister>,
    pub convert: Option<SelectedInstruction>,
    address: Option<SelectedInstruction>,
    pub store: SelectedInstruction,
}

impl Store {
    pub(crate) fn into_streams(self) -> (Vec<VirtualRegister>, Vec<SelectedInstruction>) {
        (
            self.carrier_register
                .into_iter()
                .chain(self.address_scratch)
                .chain(self.address_register)
                .collect(),
            [self.convert, self.address, Some(self.store)]
                .into_iter()
                .flatten()
                .collect(),
        )
    }
}

pub(crate) fn store(
    admitted: &RuntimeSpillDerivation<'_>,
    slot: LocalStorageSlotId,
    stored: VirtualRegisterId,
    next_instruction: &mut u32,
    next_register: &mut u32,
) -> Result<Store, RuntimeSpillError> {
    if admitted.width.is_packed() {
        if admitted.direct_frame_store {
            let store_instruction = SelectedInstructionId(fresh(next_instruction)?);
            let address_scratch = admitted
                .store
                .operands
                .get(1)
                .map(|operand| {
                    Ok::<_, RuntimeSpillError>(VirtualRegister {
                        id: VirtualRegisterId(fresh(next_register)?),
                        scalar_type: admitted.address_scalar_type,
                        class: operand.class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: store_instruction,
                            operand: operand.operand,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    })
                })
                .transpose()?;
            let store_registers = std::iter::once(stored)
                .chain(address_scratch.as_ref().map(|register| register.id))
                .collect::<Vec<_>>();
            return Ok(Store {
                carrier_register: None,
                address_scratch,
                address_register: None,
                convert: None,
                address: None,
                store: crate::allocation::rewrites::instruction(
                    store_instruction,
                    SelectedInstructionKind::PackedStore128Frame {
                        slot: frame(slot),
                        byte_offset: 0,
                    },
                    admitted.store,
                    &store_registers,
                ),
            });
        }
        let address_instruction = SelectedInstructionId(fresh(next_instruction)?);
        let store_instruction = SelectedInstructionId(fresh(next_instruction)?);
        let address_register = VirtualRegisterId(fresh(next_register)?);
        return Ok(Store {
            carrier_register: None,
            address_scratch: None,
            address_register: Some(VirtualRegister {
                id: address_register,
                scalar_type: admitted.address_scalar_type,
                class: admitted.carrier_class,
                origin: VirtualRegisterOrigin::SpillAddress {
                    instruction: address_instruction,
                    register: admitted.victim.id,
                },
                definition_site: None,
                entry_fixed_view: None,
            }),
            convert: None,
            address: Some(crate::allocation::rewrites::instruction(
                address_instruction,
                SelectedInstructionKind::FrameAddress {
                    slot: frame(slot),
                    byte_offset: 0,
                },
                admitted.address,
                &[address_register],
            )),
            store: crate::allocation::rewrites::instruction(
                store_instruction,
                match admitted.transfer_kind {
                    SpillTransferKind::Packed256Indirect => {
                        SelectedInstructionKind::PackedStore256 { byte_offset: 0 }
                    }
                    SpillTransferKind::Packed128Indirect
                    | SpillTransferKind::Packed128DirectFrame => {
                        SelectedInstructionKind::PackedStore128 { byte_offset: 0 }
                    }
                    SpillTransferKind::GprWordDirectFrame
                    | SpillTransferKind::GprWordIndirectLoad
                    | SpillTransferKind::FloatWordDirectFrame
                    | SpillTransferKind::FloatWordCarrierDirectFrame
                    | SpillTransferKind::FloatWordCarrierIndirectLoad => {
                        unreachable!("word spill does not take packed store branch")
                    }
                },
                admitted.store,
                &[address_register, stored],
            ),
        });
    }
    if admitted.direct_float_frame {
        let store_instruction = SelectedInstructionId(fresh(next_instruction)?);
        let address_scratch = admitted
            .store
            .operands
            .get(1)
            .map(|operand| {
                Ok::<_, RuntimeSpillError>(VirtualRegister {
                    id: VirtualRegisterId(fresh(next_register)?),
                    scalar_type: admitted.address_scalar_type,
                    class: operand.class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: store_instruction,
                        operand: operand.operand,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                })
            })
            .transpose()?;
        let store_registers = std::iter::once(stored)
            .chain(address_scratch.as_ref().map(|register| register.id))
            .collect::<Vec<_>>();
        return Ok(Store {
            carrier_register: None,
            address_scratch,
            address_register: None,
            convert: None,
            address: None,
            store: crate::allocation::rewrites::instruction(
                store_instruction,
                SelectedInstructionKind::StoreFloat64Frame {
                    slot: frame(slot),
                    byte_offset: 0,
                },
                admitted.store,
                &store_registers,
            ),
        });
    }
    let conversion = admitted.bits_conversion;
    let convert_instruction = if conversion.is_some() {
        Some(SelectedInstructionId(fresh(next_instruction)?))
    } else {
        None
    };
    let store_instruction = SelectedInstructionId(fresh(next_instruction)?);
    let carrier_id = if conversion.is_some() {
        Some(VirtualRegisterId(fresh(next_register)?))
    } else {
        None
    };
    let stored_register = carrier_id.unwrap_or(stored);
    let address_scratch = admitted
        .store
        .operands
        .get(1)
        .map(|operand| {
            Ok::<_, RuntimeSpillError>(VirtualRegister {
                id: VirtualRegisterId(fresh(next_register)?),
                scalar_type: admitted.address_scalar_type,
                class: operand.class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: store_instruction,
                    operand: operand.operand,
                },
                definition_site: None,
                entry_fixed_view: None,
            })
        })
        .transpose()?;
    let store_registers = std::iter::once(stored_register)
        .chain(address_scratch.as_ref().map(|register| register.id))
        .collect::<Vec<_>>();
    Ok(Store {
        carrier_register: carrier_id.map(|id| VirtualRegister {
            id,
            scalar_type: admitted.address_scalar_type,
            class: admitted.carrier_class,
            origin: restated_origin(
                admitted.lineage,
                convert_instruction.unwrap_or(store_instruction),
                conversion.map_or(0, |conversion| conversion.to_bits.operands[1].operand),
            ),
            definition_site: admitted.victim.definition_site,
            entry_fixed_view: None,
        }),
        address_scratch,
        address_register: None,
        address: None,
        convert: conversion.map(|conversion| {
            crate::allocation::rewrites::instruction(
                convert_instruction.unwrap_or(store_instruction),
                conversion.to_kind,
                conversion.to_bits,
                &[stored, stored_register],
            )
        }),
        store: crate::allocation::rewrites::instruction(
            store_instruction,
            SelectedInstructionKind::Store64 {
                slot: frame(slot),
                byte_offset: 0,
            },
            admitted.store,
            &store_registers,
        ),
    })
}

pub(crate) fn frame(slot: LocalStorageSlotId) -> FrameStorageSlotId {
    FrameStorageSlotId::Local(slot)
}
