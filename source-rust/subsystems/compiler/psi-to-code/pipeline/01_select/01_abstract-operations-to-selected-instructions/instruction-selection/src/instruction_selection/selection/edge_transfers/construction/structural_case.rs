// Snapshots structural-case payload fields (including 128-bit wide-scalar slots)
// on a `StructuralCase` edge before edge cleanup runs.

use super::{
    PreparedRegisterConstraintCatalog, SelectedConstraintKeys, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_call_abi::load_transfer;
use selected_instructions::SelectedSuccessor;
use selected_instructions::{
    FrameStorageSlotId, SelectedCasePayloadTransport, SelectedLocalStorageSlot,
    SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

pub(crate) fn snapshot(
    function: usize,
    successor: &mut SelectedSuccessor,
    registers: &mut Vec<VirtualRegister>,
    memory: &mut Vec<SelectedMemoryAccess>,
    slots: &[SelectedLocalStorageSlot],
    next_instruction: &mut usize,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    instructions: &mut Vec<selected_instructions::SelectedInstruction>,
) -> Result<(), SelectedInstructionError> {
    let invalid = || super::super::invalid(function);
    let psi_edge = successor.psi_edge.ok_or_else(invalid)?;
    let case = successor.structural_case.as_mut().ok_or_else(invalid)?;
    if !successor.bindings.is_empty() {
        return Err(invalid());
    }
    let (place, byte_bound) = match case.source {
        selected_instructions::SelectedCaseDispatchSource::Local { slot } => {
            let slot = slots
                .iter()
                .find(|row| row.id == slot)
                .ok_or_else(invalid)?;
            (
                slot.id.structural_place().ok_or_else(invalid)?,
                slot.byte_size,
            )
        }
        selected_instructions::SelectedCaseDispatchSource::Borrowed {
            place, byte_size, ..
        } => (place, byte_size),
    };
    let source = case.source;
    let edge_provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            edges: vec![psi_edge],
            ..Default::default()
        },
    );
    let mut wide_slots: Option<Vec<selected_instructions::LocalStorageSlotId>> = None;
    for payload in &mut case.payloads {
        let parameter = match payload.transport {
            SelectedCasePayloadTransport::Unused => {
                // 128-bit integer payloads live in a `WideScalar` local slot
                // rather than a single virtual register, so their register
                // transport is `Unused` even when the slot must be copied here.
                let slot = selected_instructions::LocalStorageSlotId::WideScalar {
                    value: payload.semantic.parameter.value,
                };
                let wide_slot_list = wide_slots.get_or_insert_with(|| {
                    let mut list: Vec<_> = slots
                        .iter()
                        .filter_map(|storage| {
                            matches!(
                                storage.id,
                                selected_instructions::LocalStorageSlotId::WideScalar { .. }
                            )
                            .then_some(storage.id)
                        })
                        .collect();
                    if list.len() > 8 {
                        list.sort_unstable();
                    }
                    list
                });
                let has_wide_slot = if wide_slot_list.len() > 8 {
                    wide_slot_list.binary_search(&slot).is_ok()
                } else {
                    wide_slot_list.contains(&slot)
                };
                if has_wide_slot {
                    let semantic_vocabulary::ClosedScalarType::Integer(integer) =
                        payload.semantic.parameter.scalar_type
                    else {
                        return Err(invalid());
                    };
                    if integer.bits() != 128 || integer.is_address() {
                        return Err(invalid());
                    }
                    snapshot_wide(
                        function,
                        psi_edge,
                        source,
                        place,
                        byte_bound,
                        payload.semantic.field_byte_offset,
                        slot,
                        registers,
                        memory,
                        next_instruction,
                        constraints,
                        catalog,
                        instructions,
                    )?;
                }
                continue;
            }
            SelectedCasePayloadTransport::Unmaterialized { parameter } => parameter,
            SelectedCasePayloadTransport::Registers { .. } => return Err(invalid()),
        };
        let (destination_scalar_type, destination_definition_site, destination_class) = {
            let destination = registers.get(parameter.0 as usize).ok_or_else(invalid)?;
            (
                destination.scalar_type,
                destination.definition_site,
                destination.class,
            )
        };
        let shape = calling_conventions::terminal_layout::register_storage_shape(
            payload.semantic.parameter.scalar_type,
        )
        .ok_or_else(invalid)?;
        let byte_count = shape.byte_size;
        let field_offset = payload.semantic.field_byte_offset;
        let packed = selected_instructions::PackedByteWidth::from_byte_size(
            byte_count.try_into().map_err(|_| invalid())?,
        );
        let displacement = if packed.is_none()
            && environment.admits_pointer_displacement(field_offset, byte_count)
        {
            field_offset
        } else {
            0
        };
        let (load_kind, load_key) = if let Some(width) = packed {
            (
                SelectedInstructionKind::LoadPacked {
                    byte_offset: displacement,
                    width,
                },
                constraints.load_packed,
            )
        } else {
            load_transfer(constraints, byte_count, displacement).ok_or_else(invalid)?
        };
        if destination_scalar_type != payload.semantic.parameter.scalar_type.as_checking()
            || destination_definition_site != Some(payload.semantic.parameter.definition_site)
            || payload
                .semantic
                .field_byte_offset
                .checked_add(byte_count)
                .is_none_or(|end| end > byte_bound)
            || !field_offset.is_multiple_of(u32::from(shape.alignment))
        {
            return Err(invalid());
        }
        let pointer = match source {
            selected_instructions::SelectedCaseDispatchSource::Local { slot } => {
                let address_instruction =
                    SelectedInstructionId((*next_instruction).try_into().map_err(|_| invalid())?);
                *next_instruction += 1;
                let frame_address_key = constraints.frame_address.ok_or_else(invalid)?;
                let pointer_class = crate::instruction_selection::selection::constraints::row(
                    catalog,
                    frame_address_key,
                )?
                .operands
                .first()
                .ok_or_else(invalid)?
                .class;
                let pointer = VirtualRegisterId(registers.len().try_into().map_err(|_| invalid())?);
                registers.push(VirtualRegister {
                    id: pointer,
                    scalar_type: ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?,
                    ),
                    class: pointer_class,
                    origin: VirtualRegisterOrigin::AbiTransport {
                        instruction: address_instruction,
                        place,
                        byte_offset: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                instructions.push(
                    crate::instruction_selection::selection::constraints::instruction(
                        address_instruction,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot).into(),
                            byte_offset: 0,
                        },
                        constraints.frame_address.ok_or_else(invalid)?,
                        &[pointer],
                        edge_provenance.clone(),
                        catalog,
                    )?,
                );
                memory.push(SelectedMemoryAccess {
                    instruction: address_instruction,
                    origin: SelectedMemoryAccessOrigin::Edge(psi_edge),
                    place,
                    byte_offset: 0,
                    byte_count: byte_bound,
                    role: SelectedMemoryAccessRole::AddressLocal { slot },
                });
                pointer
            }
            selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. } => {
                if registers.get(pointer.0 as usize).is_none_or(|register| {
                    register.scalar_type
                        != ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 pointer type"),
                        )
                }) {
                    return Err(invalid());
                }
                pointer
            }
        };
        let pointer = if displacement == field_offset {
            pointer
        } else {
            let (input_scalar_type, input_class) = {
                let input = registers.get(pointer.0 as usize).ok_or_else(invalid)?;
                (input.scalar_type, input.class)
            };
            let address_instruction =
                SelectedInstructionId((*next_instruction).try_into().map_err(|_| invalid())?);
            *next_instruction += 1;
            let address = VirtualRegisterId(registers.len().try_into().map_err(|_| invalid())?);
            registers.push(VirtualRegister {
                id: address,
                scalar_type: input_scalar_type,
                class: input_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: address_instruction,
                    place,
                    byte_offset: payload.semantic.field_byte_offset,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            instructions.push(
                crate::instruction_selection::selection::constraints::instruction(
                    address_instruction,
                    SelectedInstructionKind::AddressOffset {
                        byte_offset: payload.semantic.field_byte_offset,
                    },
                    constraints.address_offset.ok_or_else(invalid)?,
                    &[pointer, address],
                    edge_provenance.clone(),
                    catalog,
                )?,
            );
            address
        };
        let load_key = load_key.ok_or_else(invalid)?;
        let load_output_class =
            crate::instruction_selection::selection::constraints::row(catalog, load_key)?
                .operands
                .get(1)
                .ok_or_else(invalid)?
                .class;
        let closed_scalar = payload.semantic.parameter.scalar_type;
        let needs_bits_to_float = destination_class != load_output_class
            && matches!(
                closed_scalar,
                semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
            );
        let load_instruction =
            SelectedInstructionId((*next_instruction).try_into().map_err(|_| invalid())?);
        *next_instruction += 1;
        let loaded = VirtualRegisterId(registers.len().try_into().map_err(|_| invalid())?);
        registers.push(VirtualRegister {
            id: loaded,
            scalar_type: destination_scalar_type,
            class: if needs_bits_to_float {
                load_output_class
            } else {
                destination_class
            },
            origin: VirtualRegisterOrigin::StructuralObservation {
                instruction: load_instruction,
                place,
                byte_offset: payload.semantic.field_byte_offset,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        let mut operands = vec![pointer, loaded];
        if packed.is_some() {
            operands.push(
                crate::instruction_selection::selection::construction::scalar_graph::push_scratch(
                    registers,
                    load_output_class,
                    IntegerSign::Unsigned,
                    load_instruction,
                    2,
                )
                .ok_or_else(invalid)?,
            );
        }
        instructions.push(
            crate::instruction_selection::selection::constraints::instruction(
                load_instruction,
                load_kind,
                load_key,
                &operands,
                edge_provenance.clone(),
                catalog,
            )?,
        );
        memory.push(SelectedMemoryAccess {
            instruction: load_instruction,
            origin: SelectedMemoryAccessOrigin::Edge(psi_edge),
            place,
            byte_offset: payload.semantic.field_byte_offset,
            byte_count,
            role: SelectedMemoryAccessRole::ReadPlace,
        });
        let loaded = if needs_bits_to_float {
            let (kind, key) = match closed_scalar {
                semantic_vocabulary::ClosedScalarType::IeeeFloat(
                    semantic_vocabulary::IeeeFloatFormat::Binary32,
                ) => (
                    SelectedInstructionKind::BitsToFloat32,
                    constraints.bits_to_float32.ok_or_else(invalid)?,
                ),
                semantic_vocabulary::ClosedScalarType::IeeeFloat(
                    semantic_vocabulary::IeeeFloatFormat::Binary64,
                ) => (
                    SelectedInstructionKind::BitsToFloat64,
                    constraints.bits_to_float64.ok_or_else(invalid)?,
                ),
                semantic_vocabulary::ClosedScalarType::UnsizedBoolean
                | semantic_vocabulary::ClosedScalarType::BooleanBits(_)
                | semantic_vocabulary::ClosedScalarType::Integer(_)
                | semantic_vocabulary::ClosedScalarType::Callable(_) => return Err(invalid()),
            };
            let conversion =
                SelectedInstructionId((*next_instruction).try_into().map_err(|_| invalid())?);
            *next_instruction += 1;
            let converted = VirtualRegisterId(registers.len().try_into().map_err(|_| invalid())?);
            registers.push(VirtualRegister {
                id: converted,
                scalar_type: destination_scalar_type,
                class: destination_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: conversion,
                    place,
                    byte_offset: payload.semantic.field_byte_offset,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            instructions.push(
                crate::instruction_selection::selection::constraints::instruction(
                    conversion,
                    kind,
                    key,
                    &[loaded, converted],
                    edge_provenance.clone(),
                    catalog,
                )?,
            );
            converted
        } else if let Some(kind) = SelectedInstructionKind::case_payload_extension(closed_scalar) {
            // Restore the semantic width after loading whole bytes. Padding
            // contributes to neither signed nor unsigned values.
            let normalization =
                SelectedInstructionId((*next_instruction).try_into().map_err(|_| invalid())?);
            *next_instruction += 1;
            let normalized = VirtualRegisterId(registers.len().try_into().map_err(|_| invalid())?);
            registers.push(VirtualRegister {
                id: normalized,
                scalar_type: destination_scalar_type,
                class: destination_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: normalization,
                    place,
                    byte_offset: payload.semantic.field_byte_offset,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            let key =
                crate::instruction_selection::selection::scalar_call_abi::normalization_constraint(
                    kind,
                    constraints,
                );
            instructions.push(
                crate::instruction_selection::selection::constraints::instruction(
                    normalization,
                    kind,
                    key,
                    &[loaded, normalized],
                    edge_provenance.clone(),
                    catalog,
                )?,
            );
            normalized
        } else {
            loaded
        };
        payload.transport = SelectedCasePayloadTransport::Registers {
            argument: loaded,
            parameter,
        };
    }
    Ok(())
}

fn snapshot_wide(
    function: usize,
    edge: semantic_vocabulary::EdgeId,
    source: selected_instructions::SelectedCaseDispatchSource,
    place: semantic_vocabulary::PlaceId,
    byte_bound: u32,
    field_offset: u32,
    destination: selected_instructions::LocalStorageSlotId,
    registers: &mut Vec<VirtualRegister>,
    memory: &mut Vec<SelectedMemoryAccess>,
    next_instruction: &mut usize,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    instructions: &mut Vec<selected_instructions::SelectedInstruction>,
) -> Result<(), SelectedInstructionError> {
    let invalid = || super::super::invalid(function);
    if !field_offset.is_multiple_of(16)
        || field_offset
            .checked_add(16)
            .is_none_or(|end| end > byte_bound)
    {
        return Err(invalid());
    }
    let address_key = constraints.frame_address.ok_or_else(invalid)?;
    let load_key = constraints.load64.ok_or_else(invalid)?;
    let store_key = constraints.store.ok_or_else(invalid)?;
    let register_class =
        crate::instruction_selection::selection::constraints::row(catalog, address_key)?
            .operands
            .first()
            .ok_or_else(invalid)?
            .class;
    let scalar_type =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?);
    let provenance = || {
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                edges: vec![edge],
                ..Default::default()
            },
        )
    };
    let mut allocate_register = |instruction, byte_offset, observation| {
        let register = VirtualRegisterId(registers.len().try_into().map_err(|_| invalid())?);
        registers.push(VirtualRegister {
            id: register,
            scalar_type,
            class: register_class,
            origin: if observation {
                VirtualRegisterOrigin::StructuralObservation {
                    instruction,
                    place,
                    byte_offset,
                }
            } else {
                VirtualRegisterOrigin::AbiTransport {
                    instruction,
                    place,
                    byte_offset,
                }
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        Ok::<_, SelectedInstructionError>(register)
    };
    let mut allocate_instruction = || {
        let instruction =
            SelectedInstructionId((*next_instruction).try_into().map_err(|_| invalid())?);
        *next_instruction += 1;
        Ok::<_, SelectedInstructionError>(instruction)
    };
    let pointer = match source {
        selected_instructions::SelectedCaseDispatchSource::Local { slot } => {
            let instruction = allocate_instruction()?;
            let register = allocate_register(instruction, 0, false)?;
            instructions.push(
                crate::instruction_selection::selection::constraints::instruction(
                    instruction,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot).into(),
                        byte_offset: 0,
                    },
                    address_key,
                    &[register],
                    provenance(),
                    catalog,
                )?,
            );
            memory.push(SelectedMemoryAccess {
                instruction,
                origin: SelectedMemoryAccessOrigin::Edge(edge),
                place,
                byte_offset: 0,
                byte_count: byte_bound,
                role: SelectedMemoryAccessRole::AddressLocal { slot },
            });
            register
        }
        selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. } => pointer,
    };
    let address_instruction = allocate_instruction()?;
    let payload_address = allocate_register(address_instruction, field_offset, false)?;
    instructions.push(
        crate::instruction_selection::selection::constraints::instruction(
            address_instruction,
            SelectedInstructionKind::AddressOffset {
                byte_offset: field_offset,
            },
            constraints.address_offset.ok_or_else(invalid)?,
            &[pointer, payload_address],
            provenance(),
            catalog,
        )?,
    );
    let destination_instruction = allocate_instruction()?;
    let destination_pointer = allocate_register(destination_instruction, 0, false)?;
    instructions.push(
        crate::instruction_selection::selection::constraints::instruction(
            destination_instruction,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(destination).into(),
                byte_offset: 0,
            },
            address_key,
            &[destination_pointer],
            provenance(),
            catalog,
        )?,
    );
    for limb_offset in [0, 8] {
        let load_instruction = allocate_instruction()?;
        let byte_offset = field_offset + limb_offset;
        let limb = allocate_register(load_instruction, byte_offset, true)?;
        instructions.push(
            crate::instruction_selection::selection::constraints::instruction(
                load_instruction,
                SelectedInstructionKind::Load64 {
                    byte_offset: limb_offset,
                },
                load_key,
                &[payload_address, limb],
                provenance(),
                catalog,
            )?,
        );
        memory.push(SelectedMemoryAccess {
            instruction: load_instruction,
            origin: SelectedMemoryAccessOrigin::Edge(edge),
            place,
            byte_offset,
            byte_count: 8,
            role: SelectedMemoryAccessRole::ReadPlace,
        });
        instructions.push(
            crate::instruction_selection::selection::constraints::instruction(
                allocate_instruction()?,
                SelectedInstructionKind::Store {
                    byte_offset: limb_offset,
                    byte_size: 8,
                },
                store_key,
                &[destination_pointer, limb],
                provenance(),
                catalog,
            )?,
        );
    }
    Ok(())
}
