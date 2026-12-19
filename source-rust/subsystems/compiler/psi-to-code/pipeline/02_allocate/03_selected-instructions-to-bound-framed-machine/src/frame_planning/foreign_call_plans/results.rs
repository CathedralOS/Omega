// Verifies scalar and structural foreign-call result capture (including
// indirect hidden-pointer copies, register-piece stores, and scalar-reference
// codec writes) and records the required instruction-span obligations.

use super::*;

fn structural_result_capture(
    geometry: Option<&calling_conventions::terminal_layout::NativeGeometry<'_>>,
    function: &selected_instructions::SelectedFunction,
    block: &selected_instructions::SelectedBlock,
    record: &selected_instructions::SelectedNormalizedForeignCall,
    instruction: &selected_instructions::SelectedInstruction,
    spans: &mut Vec<InstructionSpanObligation>,
) -> Option<()> {
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedInstructionKind as Kind,
        SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, VirtualRegisterOrigin,
    };
    let home = record.call.result.structural_home()?;
    let (operation, result) = home.operation_result()?;
    let geometry = geometry?;
    let shape = home
        .layout
        .checked_shape(result.structural_type, geometry)?;
    let placement = record
        .call
        .binding
        .boundary_entry_plan
        .call
        .result
        .as_ref()?;
    let contract = function.structural.as_ref()?;
    let declared_codec = target_vocabulary::TargetBoundaryResult::declared_reference_codec(
        result.structural_type,
        |id| geometry.declaration(id).ok(),
    );
    let codec = record.call.result.scalar_reference_codec();
    let layout_matches = if let Some(codec) = codec {
        let descriptor = runtime_abi::ScalarReferenceLayout::NATIVE;
        declared_codec == Some(codec)
            && shape
                == calling_conventions::ValueShape::integer(
                    descriptor.byte_size,
                    descriptor.alignment,
                )
            && placement.shape
                == calling_conventions::ValueShape::integer(
                    descriptor.address_byte_size,
                    descriptor.alignment,
                )
            && matches!(
                placement.locations.as_slice(),
                [ValueLocation::Register { .. }]
            )
            && placement.is_complete_scalar_result()
    } else {
        declared_codec.is_none()
            && placement.shape.byte_size == shape.byte_size
            && placement.shape.alignment == shape.alignment
    };
    if Some(operation) != record.invocation_site.operation()
        || !layout_matches
        || !contract.structural_places.iter().any(|place| {
            place.id == result.place
                && place.kind
                    == semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer: operation,
                        structural_type: result.structural_type,
                    }
        })
        || !contract
            .structural_types
            .iter()
            .any(|declared| declared.id == result.structural_type)
    {
        return None;
    }
    let slot = LocalStorageSlotId::Structural {
        operation,
        place: result.place,
    };
    let mut slots = function
        .local_storage_slots
        .iter()
        .filter(|candidate| candidate.id == slot);
    let storage = slots.next()?;
    if slots.next().is_some()
        || storage.byte_size != shape.byte_size
        || storage.alignment != shape.alignment
    {
        return None;
    }
    let result_operands = foreign_result_operand_count(record)?;
    let operands = instruction
        .operands
        .get(instruction.operands.len().checked_sub(result_operands)?..)?;
    let transport = selected_instructions::calls::normalized_foreign::return_transport::resolve(
        function, block, record,
    )?;
    let call_position = transport.call_position;
    let mut position = transport.normalization_position;
    let address = block.instructions.get(position)?;
    if address.kind
        != (Kind::FrameAddress {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset: 0,
        })
    {
        return None;
    }
    let [pointer] = address.operands.as_slice() else {
        return None;
    };
    let indirect = matches!(
        placement.locations.as_slice(),
        [ValueLocation::Indirect { .. }]
    );
    let origin = if indirect {
        SelectedMemoryAccessOrigin::Operation(operation)
    } else {
        SelectedMemoryAccessOrigin::Block(block.source_block())
    };
    let memory_matches =
        |selected: selected_instructions::SelectedInstructionId, offset, width, role| {
            let mut accesses = function
                .memory_accesses
                .iter()
                .filter(|access| access.instruction == selected);
            let Some(access) = accesses.next() else {
                return false;
            };
            accesses.next().is_none()
                && access.origin == origin
                && access.place == result.place
                && access.byte_offset == offset
                && access.byte_count == width
                && access.role == role
        };
    let transport_matches = |register: selected_instructions::VirtualRegisterId,
                             selected: selected_instructions::SelectedInstructionId,
                             offset| {
        function
            .virtual_registers
            .get(register.0 as usize)
            .is_some_and(|value| {
                value.origin
                    == VirtualRegisterOrigin::AbiTransport {
                        instruction: selected,
                        place: result.place,
                        byte_offset: offset,
                    }
            })
    };
    if !transport_matches(pointer.virtual_register, address.id, 0)
        || !memory_matches(
            address.id,
            0,
            shape.byte_size,
            SelectedMemoryAccessRole::AddressLocal { slot },
        )
    {
        return None;
    }
    spans.push(InstructionSpanObligation::NonEmpty(address.id));
    spans.push(InstructionSpanObligation::Before {
        first: instruction.id,
        second: address.id,
    });
    if indirect {
        let [argument] = operands else { return None };
        // Register homes may split the hidden pointer before its fixed argument
        // register: each split is a `CopyI64` whose output keeps this result
        // place's transport identity. Follow those copies back to the one
        // `FrameAddress` that names the result slot.
        let mut register = argument.virtual_register;
        let mut preparation = None;
        // Each copy reads a strictly earlier instruction, so a valid chain
        // visits at most the instructions that precede the call.
        for _ in 0..=call_position {
            let VirtualRegisterOrigin::AbiTransport {
                instruction: prepared,
                place,
                byte_offset: 0,
            } = function.virtual_registers.get(register.0 as usize)?.origin
            else {
                return None;
            };
            if place != result.place {
                return None;
            }
            let candidate = block
                .instruction_index(prepared)
                .filter(|&index| index < call_position)
                .map(|index| &block.instructions[index])?;
            match (candidate.kind, candidate.operands.as_slice()) {
                (Kind::CopyI64, [input, output])
                    if output.virtual_register == register
                        && function
                            .memory_accesses
                            .iter()
                            .all(|access| access.instruction != prepared) =>
                {
                    register = input.virtual_register;
                }
                (_, [output]) if output.virtual_register == register => {
                    preparation = Some(candidate);
                    break;
                }
                _ => return None,
            }
        }
        let preparation = preparation?;
        let prepared = preparation.id;
        (preparation.kind == address.kind
            && memory_matches(
                prepared,
                0,
                shape.byte_size,
                SelectedMemoryAccessRole::AddressLocal { slot },
            ))
        .then_some(())?;
        spans.push(InstructionSpanObligation::NonEmpty(prepared));
        spans.push(InstructionSpanObligation::Before {
            first: prepared,
            second: instruction.id,
        });
        return Some(());
    }
    let mut previous = address.id;
    position = position.checked_add(1)?;
    if transport.result_registers.len() != placement.locations.len() {
        return None;
    }
    for (location, register) in placement.locations.iter().zip(transport.result_registers) {
        let ValueLocation::Register {
            value_byte_offset,
            byte_size,
            ..
        } = *location
        else {
            return None;
        };
        if value_byte_offset.checked_add(byte_size)? > shape.byte_size {
            return None;
        }
        let mut value = register;
        let mut store = block.instructions.get(position)?;
        if matches!(store.kind, Kind::Float32ToBits | Kind::Float64ToBits) {
            let expected = match byte_size {
                4 => Kind::Float32ToBits,
                8 => Kind::Float64ToBits,
                _ => return None,
            };
            let [input, output] = store.operands.as_slice() else {
                return None;
            };
            if store.kind != expected
                || input.virtual_register != value
                || !transport_matches(output.virtual_register, store.id, value_byte_offset)
            {
                return None;
            }
            spans.push(InstructionSpanObligation::NonEmpty(store.id));
            spans.push(InstructionSpanObligation::Before {
                first: previous,
                second: store.id,
            });
            previous = store.id;
            value = output.virtual_register;
            position = position.checked_add(1)?;
            store = block.instructions.get(position)?;
        }
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
        )]
        let actual = match store.kind {
            Kind::Store {
                byte_offset,
                byte_size,
            } => (byte_offset, u32::from(byte_size)),
            Kind::StorePacked { byte_offset, width } => (byte_offset, u32::from(width.byte_size())),
            _ => return None,
        };
        if actual != (value_byte_offset, byte_size)
            || store.operands.first()?.virtual_register != pointer.virtual_register
            || store.operands.get(1)?.virtual_register != value
            || !memory_matches(
                store.id,
                value_byte_offset,
                byte_size,
                SelectedMemoryAccessRole::WritePlace,
            )
        {
            return None;
        }
        spans.push(InstructionSpanObligation::NonEmpty(store.id));
        spans.push(InstructionSpanObligation::Before {
            first: previous,
            second: store.id,
        });
        previous = store.id;
        position = position.checked_add(1)?;
    }
    // Scalar-reference results carry a trailing codec tag materialized and
    // stored at `ScalarReferenceLayout::NATIVE.codec_byte_offset`.
    if let Some(codec) = codec {
        let descriptor = runtime_abi::ScalarReferenceLayout::NATIVE;
        let materialize = block.instructions.get(position)?;
        let [value] = materialize.operands.as_slice() else {
            return None;
        };
        if materialize.kind
            != (Kind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(codec)),
            })
            || !transport_matches(
                value.virtual_register,
                materialize.id,
                descriptor.codec_byte_offset,
            )
            || !foreign_invocation_provenance_matches(
                &materialize.provenance,
                record.invocation_site,
            )
        {
            return None;
        }
        spans.push(InstructionSpanObligation::NonEmpty(materialize.id));
        spans.push(InstructionSpanObligation::Before {
            first: previous,
            second: materialize.id,
        });
        let store = block.instructions.get(position.checked_add(1)?)?;
        if store.kind
            != (Kind::Store {
                byte_offset: descriptor.codec_byte_offset,
                byte_size: u8::try_from(descriptor.codec_byte_size).ok()?,
            })
            || store.operands.len() != 2
            || store.operands[0].virtual_register != pointer.virtual_register
            || store.operands[1].virtual_register != value.virtual_register
            || !memory_matches(
                store.id,
                descriptor.codec_byte_offset,
                descriptor.codec_byte_size,
                SelectedMemoryAccessRole::WritePlace,
            )
        {
            return None;
        }
        spans.push(InstructionSpanObligation::NonEmpty(store.id));
        spans.push(InstructionSpanObligation::Before {
            first: materialize.id,
            second: store.id,
        });
    }
    Some(())
}

pub(super) fn foreign_scalar_result_custody(
    geometry: Option<&calling_conventions::terminal_layout::NativeGeometry<'_>>,
    function: &selected_instructions::SelectedFunction,
    block: &selected_instructions::SelectedBlock,
    record: &selected_instructions::SelectedNormalizedForeignCall,
    instruction: &selected_instructions::SelectedInstruction,
    home_offsets: &[(semantic_vocabulary::OperationId, u32)],
    caller: MachineId,
    owner: CallSiteOwner,
    spans: &mut Vec<InstructionSpanObligation>,
) -> Result<Option<ForeignScalarResultPlan>, ObjectError> {
    let invalid = |reason| ObjectError::InvalidForeignCallArgument {
        caller,
        owner,
        import: record
            .call
            .binding
            .import_locator()
            .map(|locator| format!("{locator:?}")),
        parameter: None,
        reason,
        transport: None,
    };
    let plan = &record.call.binding.boundary_entry_plan.call;
    if record.call.result.structural_home().is_some() {
        structural_result_capture(geometry, function, block, record, instruction, spans)
            .ok_or_else(|| invalid("structural result lost its exact storage capture"))?;
        return Ok(None);
    }
    let (Some(home), Some(placement)) = (record.call.result.scalar_home(), &plan.result) else {
        if matches!(
            record.call.result,
            target_vocabulary::TargetBoundaryResult::Unit
        ) && plan.result.is_none()
        {
            return Ok(None);
        }
        return Err(invalid(
            "scalar result home and placement disagree about Unit",
        ));
    };
    let shape = scalar_shape(home.scalar_type)
        .ok_or_else(|| invalid("result scalar type has no ABI shape"))?;
    if Some(home.defining_operation) != record.invocation_site.operation()
        || home.shape != shape
        || placement.shape != home.shape
        || !placement.is_complete_scalar_result()
    {
        return Err(invalid(
            "scalar result owner, shape or complete placement differs from evaluated plan",
        ));
    }
    let transport = selected_instructions::calls::normalized_foreign::return_transport::resolve(
        function, block, record,
    )
    .ok_or_else(|| invalid("scalar result has no exact selected return transport"))?;
    let normalization = block
        .instructions
        .get(transport.normalization_position)
        .ok_or_else(|| invalid("scalar result normalization instruction is missing"))?;
    let Some(kind) = scalar_result_normalization_kind(
        home.scalar_type,
        matches!(
            placement.locations.as_slice(),
            [ValueLocation::Indirect { .. }]
        ),
    ) else {
        return Err(invalid("scalar result has no supported normalization kind"));
    };
    let [input, output] = normalization.operands.as_slice() else {
        return Err(invalid(
            "scalar result normalization does not have input and output operands",
        ));
    };
    let output_origin = function
        .virtual_registers
        .get(output.virtual_register.0 as usize)
        .map(|register| register.origin);
    if normalization.kind != kind
        || transport.result_registers.as_slice() != [input.virtual_register]
        || normalization.provenance.operations.as_slice()
            != [record
                .invocation_site
                .operation()
                .ok_or_else(|| invalid("scalar result has no operation owner"))?]
        || normalization.provenance.values.as_slice() != [home.source_value]
        || output_origin
            != Some(
                selected_instructions::VirtualRegisterOrigin::InstructionResult {
                    instruction: normalization.id,
                    source_value: home.source_value,
                },
            )
    {
        return Err(invalid(
            "scalar result normalization lost its kind, value or source provenance",
        ));
    }
    spans.push(InstructionSpanObligation::Contiguous(
        InstructionSpanSequence(
            block.instructions[transport.call_position..=transport.normalization_position]
                .iter()
                .map(|instruction| instruction.id)
                .collect(),
        ),
    ));
    let Some(byte_offset) = home_offsets
        .iter()
        .find(|(operation, _)| *operation == home.defining_operation)
        .map(|(_, offset)| *offset)
    else {
        return Err(invalid("scalar result has no allocated durable offset"));
    };
    Ok(Some(ForeignScalarResultPlan {
        home: machine_code::UnitScalarHomeRecord {
            defining_operation: home.defining_operation,
            source_value: home.source_value,
            scalar_type: home.scalar_type,
            shape: home.shape,
            byte_offset,
        },
        source: placement.clone(),
        instruction: normalization.id,
    }))
}
