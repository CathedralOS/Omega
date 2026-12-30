// Verifies scalar argument placements, fixed ABI registers, outgoing stack
// stores, and instruction-span sequences for each normalized foreign call.

use super::*;
use selected_instructions::calls::normalized_foreign::return_transport::{
    SpillRows, reloads_argument,
};

fn scalar_argument_transport_context(
    function: &selected_instructions::SelectedFunction,
    block: &selected_instructions::SelectedBlock,
    record: &selected_instructions::SelectedNormalizedForeignCall,
    argument: &target_vocabulary::TargetUnitScalarCallArgument,
) -> String {
    use selected_instructions::{FrameStorageSlotId, SelectedInstructionKind};
    let outgoing = block.instructions.iter().position(|instruction| {
        matches!(
            instruction.kind,
            SelectedInstructionKind::FrameAddress {
                slot: packed, byte_offset: 0,
            } if matches!(packed.expand(),FrameStorageSlotId::Outgoing(slot) if slot.invocation_site == record.invocation_site
                && slot.argument_index == argument.parameter_index)
        )
    });
    let anchor = outgoing
        .or_else(|| {
            block.instructions.iter().position(|instruction| {
                instruction
                    .provenance
                    .values_slice()
                    .contains(&argument.source.source_value())
            })
        })
        .unwrap_or(0);
    let instructions =
        &block.instructions[anchor..anchor.saturating_add(6).min(block.instructions.len())];
    let mut registers = instructions
        .iter()
        .flat_map(|instruction| {
            instruction
                .operands
                .iter()
                .map(|operand| operand.virtual_register)
        })
        .collect::<Vec<_>>();
    registers.sort_by_key(|register| register.0);
    registers.dedup();
    format!(
        "argument={argument:?}; slot={:?}; found_outgoing={}; steps={:?}; origins={:?}",
        function
            .outgoing_arguments
            .iter()
            .filter(|slot| slot.id.invocation_site == record.invocation_site
                && slot.id.argument_index == argument.parameter_index)
            .collect::<Vec<_>>(),
        outgoing.is_some(),
        instructions
            .iter()
            .map(|instruction| (
                instruction.id,
                &instruction.kind,
                instruction
                    .operands
                    .iter()
                    .map(|operand| (operand.virtual_register, operand.access))
                    .collect::<Vec<_>>(),
                instruction.provenance.values_slice(),
                foreign_invocation_provenance_matches(
                    &instruction.provenance,
                    record.invocation_site
                ),
            ))
            .collect::<Vec<_>>(),
        registers
            .iter()
            .filter_map(|register| function
                .virtual_register(*register)
                .map(|value| (*register, value.origin)))
            .collect::<Vec<_>>()
    )
}

fn scalar_argument_span<F>(
    roster: &crate::SelectedInstructionRoster<'_>,
    transport: selected_instructions::calls::normalized_foreign::ScalarArgumentTransport,
    function: &selected_instructions::SelectedFunction,
    block: &selected_instructions::SelectedBlock,
    record: &selected_instructions::SelectedNormalizedForeignCall,
    instruction: &selected_instructions::SelectedInstruction,
    argument: &target_vocabulary::TargetUnitScalarCallArgument,
    rows: SpillRows<'_>,
    register_operand: usize,
    fixed_view: &F,
) -> Option<InstructionSpanSequence>
where
    F: Fn(&selected_instructions::SelectedOperand, target_vocabulary::MachineRegister) -> bool,
{
    use selected_instructions::calls::normalized_foreign::ScalarArgumentTransport;
    match argument.placement.locations.as_slice() {
        [
            ValueLocation::Register {
                register,
                value_byte_offset: 0,
                byte_size,
            },
        ] if *byte_size == argument.placement.shape.byte_size => {
            let ScalarArgumentTransport::Register(selected) = transport else {
                return None;
            };
            let operand = instruction.operands.get(register_operand)?;
            if usize::from(operand.operand) != register_operand || !fixed_view(operand, *register) {
                return None;
            }
            let register_value = function
                .virtual_registers
                .get(operand.virtual_register.0 as usize)?;
            let selected_instructions::VirtualRegisterOrigin::InstructionResult {
                instruction: materialization,
                source_value,
            } = register_value.origin
            else {
                return None;
            };
            if selected != materialization || source_value != argument.source.source_value() {
                return None;
            }
            Some(InstructionSpanSequence(vec![materialization]))
        }
        [
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset: 0,
                byte_size,
                alignment,
            },
        ] if *byte_size == argument.placement.shape.byte_size => {
            let slot = selected_instructions::OutgoingArgumentSlotId {
                invocation_site: record.invocation_site,
                argument_index: argument.parameter_index,
                role: selected_instructions::OutgoingArgumentSlotRole::Argument,
            };
            let mut outgoing = function
                .outgoing_arguments
                .iter()
                .filter(|outgoing| outgoing.id == slot);
            let (Some(outgoing), None) = (outgoing.next(), outgoing.next()) else {
                return None;
            };
            if outgoing.abi_stack_byte_offset != *stack_byte_offset
                || outgoing.byte_size != (*byte_size)
                || outgoing.alignment != *alignment
            {
                return None;
            }
            let source_value = argument.source.source_value();
            let stored = u8::try_from(*byte_size).ok()?;
            let ScalarArgumentTransport::Stack([address_id, store_id]) = transport else {
                return None;
            };
            let address_index = roster.position_in(block, address_id)?;
            let address = &block.instructions[address_index];
            // Between `FrameAddress` and `Store`, recovery may have inserted a
            // single immediate rematerialization or spill-slot reload for the
            // argument value; accept it if the store consumes that register.
            let mut store_index = address_index.checked_add(1)?;
            let next = block.instructions.get(store_index)?;
            let materialized = next.operands.first().and_then(|operand| {
                function
                    .virtual_register(operand.virtual_register)
                    .filter(|value| {
                        rematerializes_argument(next, value, argument.source)
                            || (matches!(
                                argument.source,
                                target_vocabulary::TargetUnitScalarArgumentSource::Home(_)
                            ) && reloads_argument(
                                function,
                                block,
                                store_index,
                                rows,
                                source_value,
                                argument.source.scalar_type(),
                            ))
                    })
                    .map(|value| value.id)
            });
            if materialized.is_some() {
                store_index = store_index.checked_add(1)?;
            }
            let store = block.instructions.get(store_index)?;
            if store.id != store_id {
                return None;
            }
            let selected_instructions::SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: stored_bytes,
            } = store.kind
            else {
                return None;
            };
            if stored_bytes != stored
                || !foreign_invocation_provenance_matches(&store.provenance, record.invocation_site)
                || store.provenance.values_slice() != [source_value]
            {
                return None;
            }
            let address_operand = store.operands.first()?;
            let address_value = function
                .virtual_registers
                .get(address_operand.virtual_register.0 as usize)?;
            if address_value.origin
                != (selected_instructions::VirtualRegisterOrigin::ScalarAbiAddress {
                    instruction: address.id,
                    source_value,
                })
            {
                return None;
            }
            if materialized.is_some_and(|value| {
                !store.operands.get(1).is_some_and(|operand| {
                    operand.access == register_model::RegisterOperandAccess::Use
                        && operand.virtual_register == value
                })
            }) {
                return None;
            }
            Some(InstructionSpanSequence(
                block.instructions[address_index..=store_index]
                    .iter()
                    .map(|instruction| instruction.id)
                    .collect(),
            ))
        }
        _ => None,
    }
}

pub(super) fn foreign_scalar_argument_custody<F>(
    roster: &crate::SelectedInstructionRoster<'_>,
    function: &selected_instructions::SelectedFunction,
    block: &selected_instructions::SelectedBlock,
    record: &selected_instructions::SelectedNormalizedForeignCall,
    instruction: &selected_instructions::SelectedInstruction,
    home_offsets: &[(semantic_vocabulary::OperationId, u32)],
    rows: SpillRows<'_>,
    caller: MachineId,
    owner: CallSiteOwner,
    fixed_view: F,
) -> Result<Vec<ForeignScalarArgumentPlan>, ObjectError>
where
    F: Fn(&selected_instructions::SelectedOperand, target_vocabulary::MachineRegister) -> bool,
{
    let invalid_argument =
        |reason, argument: Option<&target_vocabulary::TargetUnitScalarCallArgument>| {
            ObjectError::InvalidForeignCallArgument {
                caller,
                owner,
                import: record
                    .call
                    .binding
                    .import_locator()
                    .map(|locator| std::sync::Arc::from(format!("{locator:?}"))),
                parameter: argument.map(|argument| argument.parameter_index),
                reason,
                transport: argument.map(|argument| {
                    std::sync::Arc::from(scalar_argument_transport_context(
                        function, block, record, argument,
                    ))
                }),
            }
        };
    let invalid = |reason| invalid_argument(reason, None);
    let plan = &record.call.binding.boundary_entry_plan.call;
    let placements = record.call.binding.operand_placements();
    let parameter_slot_materializations = plan
        .callback_materializations
        .iter()
        .filter(|row| {
            matches!(
                row.destination,
                calling_conventions::NativePlace::Parameter(_)
            )
        })
        .count();
    if placements.len()
        != record.call.scalar_arguments.len()
            + record.call.structural_arguments.len()
            + parameter_slot_materializations
    {
        return Err(invalid(
            "argument roster does not match evaluated operand placements",
        ));
    }
    let register_positions =
        selected_instructions::calls::constraints::foreign_argument_registers(&record.call);
    let register_arguments = register_positions.len();
    if instruction.operands.len()
        != register_arguments
            + foreign_result_operand_count(record)
                .ok_or_else(|| invalid("argument roster has no valid result operand count"))?
    {
        return Err(invalid(
            "selected call operand count does not match argument and result roster",
        ));
    }
    if record.call.result.structural_home().is_some() {
        let placement = plan
            .result
            .as_ref()
            .ok_or_else(|| invalid("structural result placement is missing"))?;
        for (location, operand) in placement
            .locations
            .iter()
            .zip(&instruction.operands[register_arguments..])
        {
            let register = location
                .direct_register()
                .ok_or_else(|| invalid("structural result location has no direct register"))?;
            if !fixed_view(operand, register) {
                return Err(invalid(
                    "structural result operand lost its fixed ABI register",
                ));
            }
        }
    }
    let mut scalar_arguments = Vec::new();
    for (scalar_ordinal, argument) in record.call.scalar_arguments.iter().enumerate() {
        let invalid = |reason| invalid_argument(reason, Some(argument));
        let native_position = usize::try_from(argument.parameter_index)
            .map_err(|_| invalid("parameter index is not addressable"))?;
        let shape = scalar_shape(argument.source.scalar_type())
            .ok_or_else(|| invalid("argument scalar type has no ABI shape"))?;
        if scalar_ordinal.checked_sub(1).is_some_and(|previous| {
            record.call.scalar_arguments[previous].parameter_index >= argument.parameter_index
        }) || placements.get(native_position) != Some(&argument.placement)
            || argument.placement.shape != shape
        {
            return Err(invalid(
                "argument order, placement or scalar shape differs from evaluated plan",
            ));
        }
        let register_operand = register_positions
            .iter()
            .position(|(position, _)| *position == native_position)
            .unwrap_or(register_arguments);
        let transport = *record
            .transport
            .scalar_arguments
            .get(scalar_ordinal)
            .ok_or_else(|| invalid("missing selected scalar argument transport"))?;
        let (source, span) = match argument.source {
            source @ (target_vocabulary::TargetUnitScalarArgumentSource::Parameter { .. }
            | target_vocabulary::TargetUnitScalarArgumentSource::BlockParameter(_)
            | target_vocabulary::TargetUnitScalarArgumentSource::BooleanImmediate {
                ..
            }
            | target_vocabulary::TargetUnitScalarArgumentSource::IeeeFloatImmediate {
                ..
            }) => (
                machine_code::InternalUnitScalarArgumentSourceRecord::SelectedCall {
                    source_value: source.source_value(),
                    scalar_type: source.scalar_type(),
                    instruction: record.instruction,
                },
                InstructionSpanSequence(vec![record.instruction]),
            ),
            target_vocabulary::TargetUnitScalarArgumentSource::IntegerImmediate {
                defining_operation,
                source_value,
                scalar_type,
                value,
            } => {
                if semantic_vocabulary::ScalarTerm::integer(scalar_type, value).is_err() {
                    return Err(invalid(
                        "integer immediate is outside its declared scalar type",
                    ));
                }
                let span = scalar_argument_span(
                    roster,
                    transport,
                    function,
                    block,
                    record,
                    instruction,
                    argument,
                    rows,
                    register_operand,
                    &fixed_view,
                )
                .ok_or_else(|| {
                    invalid("integer immediate lost its exact emitted argument transport")
                })?;
                (
                    machine_code::InternalUnitScalarArgumentSourceRecord::IntegerImmediate {
                        defining_operation,
                        source_value,
                        scalar_type,
                        value,
                    },
                    span,
                )
            }
            target_vocabulary::TargetUnitScalarArgumentSource::Home(home) => {
                if home.shape != argument.placement.shape
                    || !scalar_call_result_producer(function, &home)
                {
                    return Err(invalid(
                        "scalar home shape or exact producer does not match",
                    ));
                }
                let byte_offset = home_offsets
                    .iter()
                    .find(|(operation, _)| *operation == home.defining_operation)
                    .map(|(_, offset)| *offset)
                    .ok_or_else(|| invalid("scalar home has no allocated durable offset"))?;
                let span = scalar_argument_span(
                    roster,
                    transport,
                    function,
                    block,
                    record,
                    instruction,
                    argument,
                    rows,
                    register_operand,
                    &fixed_view,
                )
                .ok_or_else(|| invalid("scalar home lost its exact emitted argument transport"))?;
                (
                    machine_code::InternalUnitScalarArgumentSourceRecord::Home(
                        machine_code::UnitScalarHomeRecord {
                            defining_operation: home.defining_operation,
                            source_value: home.source_value,
                            scalar_type: home.scalar_type,
                            shape: home.shape,
                            byte_offset,
                        },
                    ),
                    span,
                )
            }
        };
        scalar_arguments.push(ForeignScalarArgumentPlan {
            parameter_index: argument.parameter_index,
            source,
            placement: argument.placement.clone(),
            span,
        });
    }
    Ok(scalar_arguments)
}
