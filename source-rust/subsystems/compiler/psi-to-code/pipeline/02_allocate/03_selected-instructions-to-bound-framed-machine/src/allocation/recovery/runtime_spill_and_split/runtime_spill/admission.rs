// Constructs the concrete `Reload` and `Store` instruction sequences and fresh virtual registers for a runtime spill.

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
    pub address_register: Option<VirtualRegister>, // Present for indirect loads (`FrameAddress` + `Load*`).
    pub address_scratch: Option<VirtualRegister>, // Optional 2nd operand scratch for direct frame loads (e.g. AArch64 large-frame offset).
    pub carrier_register: Option<VirtualRegister>, // GPR carrier when `bits_conversion` is active.
    pub reload_register: VirtualRegister,         // Final reloaded register in the victim's class.
    pub address: Option<SelectedInstruction>,
    pub load: SelectedInstruction,
    pub convert: Option<SelectedInstruction>,
}

impl Reload {
    pub(crate) fn into_streams(self) -> (Vec<VirtualRegister>, Vec<SelectedInstruction>) {
        let reg_cap = 1
            + usize::from(self.address_register.is_some())
            + usize::from(self.carrier_register.is_some())
            + usize::from(self.address_scratch.is_some());
        let mut regs = Vec::with_capacity(reg_cap);
        if let Some(reg) = self.address_register {
            regs.push(reg);
        }
        if let Some(reg) = self.carrier_register {
            regs.push(reg);
        }
        regs.push(self.reload_register);
        if let Some(reg) = self.address_scratch {
            regs.push(reg);
        }
        let inst_cap =
            1 + usize::from(self.address.is_some()) + usize::from(self.convert.is_some());
        let mut insts = Vec::with_capacity(inst_cap);
        if let Some(inst) = self.address {
            insts.push(inst);
        }
        insts.push(self.load);
        if let Some(inst) = self.convert {
            insts.push(inst);
        }
        (regs, insts)
    }
}

#[inline]
fn operand_pair(
    first: VirtualRegisterId,
    second: Option<VirtualRegisterId>,
) -> ([VirtualRegisterId; 2], usize) {
    match second {
        Some(second) => ([first, second], 2),
        None => ([first, first], 1),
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
    #[cfg(feature = "allocation-research")]
    trace_transfer(admitted, slot, load_instruction, "reload");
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
    let (load_kind, (load_vregs, load_vreg_len)): (
        SelectedInstructionKind,
        ([VirtualRegisterId; 2], usize),
    ) = if direct_frame_load {
        match admitted.width {
            SpillWidth::Word if admitted.direct_float_frame => (
                SelectedInstructionKind::LoadFloat64Frame {
                    slot: frame(slot),
                    byte_offset: 0,
                },
                operand_pair(loaded, address_scratch.as_ref().map(|register| register.id)),
            ),
            SpillWidth::Word => (
                SelectedInstructionKind::Load64Frame {
                    slot: frame(slot),
                    byte_offset: 0,
                },
                ([loaded, loaded], 1),
            ),
            SpillWidth::Packed128 => (
                SelectedInstructionKind::PackedLoad128Frame {
                    slot: frame(slot),
                    byte_offset: 0,
                },
                operand_pair(loaded, address_scratch.as_ref().map(|register| register.id)),
            ),
            SpillWidth::Packed256 | SpillWidth::Packed512 => {
                unreachable!("wide vectors require indirect loads")
            }
        }
    } else {
        let addr_reg = address_register.expect("non-direct reload allocates address register");
        (
            match admitted.width {
                SpillWidth::Word => SelectedInstructionKind::Load64 { byte_offset: 0 },
                SpillWidth::Packed128 => SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                SpillWidth::Packed256 => SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                SpillWidth::Packed512 => SelectedInstructionKind::PackedLoad512 { byte_offset: 0 },
            },
            ([addr_reg, loaded], 2),
        )
    };
    let mut reload = Reload {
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
            &load_vregs[..load_vreg_len],
        ),
        convert: conversion.map(|conversion| {
            crate::allocation::rewrites::instruction(
                convert_instruction.unwrap_or(restating),
                conversion.from_kind,
                conversion.from_bits,
                &[loaded, reload_register],
            )
        }),
    };
    reload.load.provenance = admitted.reload_provenance.clone();
    if let Some(convert) = &mut reload.convert {
        convert.provenance = admitted.reload_provenance.clone();
    }
    Ok(reload)
}

pub(crate) struct Store {
    pub carrier_register: Option<VirtualRegister>, // GPR carrier when `bits_conversion` is active.
    address_scratch: Option<VirtualRegister>, // Optional 2nd operand scratch for direct frame stores.
    /// A packed store writes through a pointer, so it first takes the
    /// slot's address; a word store names the slot itself.
    address_register: Option<VirtualRegister>,
    pub convert: Option<SelectedInstruction>,
    address: Option<SelectedInstruction>,
    pub store: SelectedInstruction,
}

impl Store {
    pub(crate) fn into_streams(self) -> (Vec<VirtualRegister>, Vec<SelectedInstruction>) {
        let reg_cap = usize::from(self.carrier_register.is_some())
            + usize::from(self.address_scratch.is_some())
            + usize::from(self.address_register.is_some());
        let mut regs = Vec::with_capacity(reg_cap);
        if let Some(reg) = self.carrier_register {
            regs.push(reg);
        }
        if let Some(reg) = self.address_scratch {
            regs.push(reg);
        }
        if let Some(reg) = self.address_register {
            regs.push(reg);
        }
        let inst_cap =
            1 + usize::from(self.convert.is_some()) + usize::from(self.address.is_some());
        let mut insts = Vec::with_capacity(inst_cap);
        if let Some(inst) = self.convert {
            insts.push(inst);
        }
        if let Some(inst) = self.address {
            insts.push(inst);
        }
        insts.push(self.store);
        (regs, insts)
    }
}

#[cfg(feature = "allocation-research")]
fn trace_transfer(
    admitted: &RuntimeSpillDerivation<'_>,
    slot: LocalStorageSlotId,
    instruction: SelectedInstructionId,
    operation: &str,
) {
    if std::env::var_os("OMEGA_RECOVERY_TRACE").is_some() {
        eprintln!(
            "recovery derive {operation} id={} private={:?} assigned={slot:?}",
            instruction.0, admitted.assignment.private
        );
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
            #[cfg(feature = "allocation-research")]
            trace_transfer(admitted, slot, store_instruction, "store");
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
            let (store_registers, store_reg_len) =
                operand_pair(stored, address_scratch.as_ref().map(|register| register.id));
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
                    &store_registers[..store_reg_len],
                ),
            });
        }
        let address_instruction = SelectedInstructionId(fresh(next_instruction)?);
        let store_instruction = SelectedInstructionId(fresh(next_instruction)?);
        #[cfg(feature = "allocation-research")]
        trace_transfer(admitted, slot, store_instruction, "store");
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
                    SpillTransferKind::Packed512Indirect => {
                        SelectedInstructionKind::PackedStore512 { byte_offset: 0 }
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
        #[cfg(feature = "allocation-research")]
        trace_transfer(admitted, slot, store_instruction, "store");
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
        let (store_registers, store_reg_len) =
            operand_pair(stored, address_scratch.as_ref().map(|register| register.id));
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
                &store_registers[..store_reg_len],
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
    #[cfg(feature = "allocation-research")]
    trace_transfer(admitted, slot, store_instruction, "store");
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
    let (store_registers, store_reg_len) = operand_pair(
        stored_register,
        address_scratch.as_ref().map(|register| register.id),
    );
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
            &store_registers[..store_reg_len],
        ),
    })
}

pub(crate) fn frame(slot: LocalStorageSlotId) -> FrameStorageSlotId {
    FrameStorageSlotId::Local(slot)
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterClassId, RegisterConstraintKey};
    use selected_instructions::SelectedInstructionProvenance;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

    fn mk_vreg(id: u32) -> VirtualRegister {
        VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
            class: RegisterClassId(0),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        }
    }

    fn mk_inst(id: u32) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::CopyI64,
            constraint: RegisterConstraintKey::instruction(0),
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    #[test]
    fn operand_pair_and_into_streams_preserve_exact_order_and_capacity() {
        let (pair1, len1) = operand_pair(VirtualRegisterId(3), None);
        assert_eq!(&pair1[..len1], &[VirtualRegisterId(3)]);
        let (pair2, len2) = operand_pair(VirtualRegisterId(3), Some(VirtualRegisterId(9)));
        assert_eq!(
            &pair2[..len2],
            &[VirtualRegisterId(3), VirtualRegisterId(9)]
        );

        let reload = Reload {
            address_register: Some(mk_vreg(1)),
            address_scratch: Some(mk_vreg(4)),
            carrier_register: Some(mk_vreg(2)),
            reload_register: mk_vreg(3),
            address: Some(mk_inst(10)),
            load: mk_inst(11),
            convert: Some(mk_inst(12)),
        };
        let (r_regs, r_insts) = reload.into_streams();
        assert_eq!(
            r_regs.iter().map(|r| r.id).collect::<Vec<_>>(),
            vec![
                VirtualRegisterId(1),
                VirtualRegisterId(2),
                VirtualRegisterId(3),
                VirtualRegisterId(4),
            ]
        );
        assert_eq!(r_regs.capacity(), 4);
        assert_eq!(
            r_insts.iter().map(|i| i.id).collect::<Vec<_>>(),
            vec![
                SelectedInstructionId(10),
                SelectedInstructionId(11),
                SelectedInstructionId(12),
            ]
        );
        assert_eq!(r_insts.capacity(), 3);

        let store = Store {
            carrier_register: Some(mk_vreg(5)),
            address_scratch: None,
            address_register: Some(mk_vreg(6)),
            convert: Some(mk_inst(20)),
            address: None,
            store: mk_inst(21),
        };
        let (s_regs, s_insts) = store.into_streams();
        assert_eq!(
            s_regs.iter().map(|r| r.id).collect::<Vec<_>>(),
            vec![VirtualRegisterId(5), VirtualRegisterId(6)]
        );
        assert_eq!(s_regs.capacity(), 2);
        assert_eq!(
            s_insts.iter().map(|i| i.id).collect::<Vec<_>>(),
            vec![SelectedInstructionId(20), SelectedInstructionId(21)]
        );
        assert_eq!(s_insts.capacity(), 2);
    }
}
