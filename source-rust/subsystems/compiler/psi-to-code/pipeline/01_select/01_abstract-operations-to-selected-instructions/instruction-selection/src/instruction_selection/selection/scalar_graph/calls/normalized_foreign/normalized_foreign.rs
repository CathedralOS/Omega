// Lowering for `NormalizedForeignCall` operations and foreign `ExternalCompletion` edges.
//
// A normalized foreign invocation crosses a target ABI boundary with pre-validated
// calling-convention placements. In `emit_invocation` we:
// 1. Validate the call constraint key and emit any descriptor-length trap guard via
//    `descriptor_input::emit`.
// 2. Reserve outgoing argument slots for stack-passed callbacks and marshal scalar and
//    structural arguments into ABI-ordered virtual registers (integer operands before
//    float operands, matching the constraint operand layout).
// 3. Allocate any indirect scalar result buffer (`scalar_result_buffer::prepare`) or
//    hidden aggregate result pointer, plus an 8-byte boundary slot to save/restore
//    floating-point control state when `requires_floating_control_preservation()` holds.
// 4. Emit `SelectedInstructionKind::NormalizedForeignCall` with its `SelectedNormalizedForeignCall`
//    transport record, restore floating-point control state, capture aggregate or indirect
//    scalar results, and normalize the returned scalar into its 64-bit register carrier.

// Scope boundary: this module handles normalized foreign boundary calls only. Direct
// internal and native authored calls are lowered by `scalar_call`, `unit_call`, and
// `cleanup_call`.

use super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::row;
use crate::instruction_selection::selection::construction::scalar_graph::structural;
use crate::instruction_selection::selection::scalar_call_abi::{
    incoming_float_transfer, outgoing_float_transfer, scalar_shape,
};
use calling_conventions::ValueLocation;
use legalized_operations::LegalizedScalarInstruction;
use selected_instructions::{
    LocalStorageSlotId, SelectedLocalStorageSlot, SelectedNormalizedForeignCall,
};
use semantic_vocabulary::InvocationSite;

pub(crate) mod descriptor_input;
pub(crate) mod scalar_result_buffer;

pub(crate) enum Invocation<'source> {
    Operation(&'source LegalizedScalarInstruction),
    ExternalCompletion {
        edge: semantic_vocabulary::EdgeId,
        effect: operation_evidence::provenance::EffectLink,
        ownership: &'source [operation_evidence::provenance::OwnershipEvent],
        work: &'source [operation_evidence::provenance::WorkSettlement],
    },
}

pub(crate) fn emit(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &LegalizedScalarInstruction,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::NormalizedForeignCall(call) = &operation.kind else {
        return Err(SelectedInstructionError::custody());
    };
    if operation.result.is_some() != call.result.scalar_home().is_some() {
        return Err(SelectedInstructionError::custody());
    }
    emit_invocation(
        function,
        source,
        call,
        Invocation::Operation(operation),
        environment,
        builder,
    )
}

pub(crate) fn emit_invocation(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    call: &legalized_operations::LegalizedNormalizedForeignCall,
    invocation: Invocation<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (invocation_site, operation, effect, ownership, work) = match invocation {
        Invocation::Operation(operation) => (
            operation.operation.into(),
            Some(operation),
            operation.effect,
            operation.ownership.as_ref(),
            operation.work.as_ref(),
        ),
        Invocation::ExternalCompletion {
            edge,
            effect,
            ownership,
            work,
        } => (
            InvocationSite::ExternalCompletion(edge),
            None,
            effect,
            ownership,
            work,
        ),
    };
    let result = operation.and_then(|operation| operation.result);
    let constraint = crate::instruction_selection::selection::scalar_call_abi::normalized_foreign::call_constraint(
        call,
        environment,
    )
    .ok_or_else(|| SelectedInstructionError::custody())?;
    let key = constraint.key;
    if !builder.constraints.call_normalized_foreign.contains(&key) {
        return Err(SelectedInstructionError::custody());
    }
    crate::instruction_selection::selection::scalar_call_abi::normalized_foreign::validate(
        function,
        source,
        builder.backings,
        call,
        invocation_site,
        result,
        key,
        &constraint,
        environment,
    )?;
    // The invocation can carry preceding elided operations. Its private
    // argument moves, descriptor guard and control save cannot: they must
    // identify only this site, regardless of which one emits first.
    let call_provenance = builder.settle_provenance(SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: invocation_site.operation().into_iter().collect(),
            edges: completion_edges(invocation_site),
            values: call
                .scalar_arguments
                .iter()
                .map(|argument| argument.source.source_value())
                .chain(result.map(|result| result.value))
                .collect(),
            work: work.to_vec(),
            ..Default::default()
        },
    ));
    let descriptor_guard = match operation {
        Some(operation) => descriptor_input::emit(call, operation.operation, builder)?,
        None => None,
    };
    for callback in call.callbacks.iter() {
        if matches!(
            callback.destination,
            calling_conventions::NativePlace::Parameter(_)
        ) && let [
            ValueLocation::Stack {
                stack_byte_offset,
                byte_size,
                alignment,
                ..
            },
        ] = callback.application.placement.locations.as_slice()
        {
            builder
                .transport
                .slots
                .push(selected_instructions::SelectedOutgoingArgumentSlot {
                    id: selected_instructions::OutgoingArgumentSlotId {
                        invocation_site,
                        argument_index: callback.application.native_ordinal,
                        role: selected_instructions::OutgoingArgumentSlotRole::Argument,
                    },
                    byte_size: *byte_size,
                    alignment: *alignment,
                    abi_stack_byte_offset: *stack_byte_offset,
                });
        }
    }
    let saved_controls = operation
        .filter(|_| call.binding.requires_floating_control_preservation())
        .map(|operation| LocalStorageSlotId::Boundary {
            operation: operation.operation,
        });
    use selected_instructions::calls::normalized_foreign::ScalarArgumentTransport;
    let mut scalar_arguments = Vec::with_capacity(call.scalar_arguments.len());
    let mut operands = Vec::new();
    for argument in call.scalar_arguments.iter() {
        let value = argument.source.source_value();
        let start = builder.instructions.len();
        if super::super::scalar_stack::invocation_argument(
            builder,
            invocation_site,
            argument.parameter_index as usize,
            value,
            &argument.placement,
        )? {
            let [address, store] = &builder.instructions[start..] else {
                return Err(SelectedInstructionError::custody());
            };
            scalar_arguments.push(ScalarArgumentTransport::Stack([address.id, store.id]));
            continue;
        }
        let (_, input, site, scalar_type) = builder
            .resolve(value)
            .ok_or_else(|| SelectedInstructionError::custody())?;
        if scalar_type.as_checking() != argument.source.scalar_type()
            || scalar_shape(scalar_type) != Some(argument.placement.shape)
        {
            return Err(SelectedInstructionError::custody());
        }
        let output = builder.register(value, site, scalar_type)?;
        let (kind, transfer_key) =
            outgoing_float_transfer(scalar_type.as_checking(), builder.constraints).unwrap_or((
                SelectedInstructionKind::CopyI64,
                builder.constraints.copy_i64,
            ));
        builder.registers[output.0 as usize].class = row(builder.catalog, transfer_key)?
            .operands
            .get(1)
            .ok_or_else(|| SelectedInstructionError::custody())?
            .class;
        builder.emit(
            kind,
            transfer_key,
            &[input, output],
            SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: invocation_site.operation().into_iter().collect(),
                    edges: completion_edges(invocation_site),
                    values: vec![value],
                    ..Default::default()
                },
            ),
        )?;
        scalar_arguments.push(ScalarArgumentTransport::Register(
            builder.instructions[start].id,
        ));
        operands.push((argument.parameter_index, output));
    }
    for ((argument_index, argument), indices) in
        crate::instruction_selection::selection::scalar_call_abi::normalized_foreign::structural_parameter_positions(
            call,
        )
        .zip(call.structural_arguments.iter())
        .zip(call.structural_indices.iter())
    {
        let semantic = terminal_psi::StructuralArgument {
            place: argument.place,
            path: argument.path.as_ref().into(),
            access: argument.access,
        };
        super::super::call_arguments::structural_argument(
            source,
            operation.ok_or(SelectedInstructionError::custody())?,
            super::super::call_arguments::StructuralCallArgument {
                argument_index,
                semantic: &semantic,
                target: argument,
                indices,
            },
            builder,
            |register| operands.push((argument_index as u32, register)),
        )?;
    }
    let placements = call.binding.operand_placements();
    let operand_order = |(position, _): &(u32, VirtualRegisterId)| {
        (
            placements
                .get(*position as usize)
                .expect("validated source transport operand")
                .shape
                .class
                == calling_conventions::ValueClass::Float,
            *position,
        )
    };
    if operands.len() > 1 && !operands.is_sorted_by_key(operand_order) {
        operands.sort_by_key(operand_order);
    }
    let mut operands: Vec<VirtualRegisterId> =
        operands.into_iter().map(|(_, register)| register).collect();
    let indirect_scalar = scalar_result_buffer::is_indirect(call);
    let scalar_pointer = if indirect_scalar {
        Some(scalar_result_buffer::prepare(
            call,
            operation.ok_or_else(SelectedInstructionError::custody)?,
            builder,
        )?)
    } else {
        None
    };
    let hidden = match operation {
        Some(operation) => structural::indirect_results::prepare_call(source, operation, builder)?,
        None => None,
    };
    let result_address = if hidden.is_some() || scalar_pointer.is_some() {
        Some(
            builder
                .instructions
                .last()
                .ok_or_else(SelectedInstructionError::custody)?
                .id,
        )
    } else {
        None
    };
    let save = if let Some(saved_controls) = saved_controls {
        builder
            .transport
            .local_slots
            .push(SelectedLocalStorageSlot {
                id: saved_controls,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::NonInlinedAbiCall(
                    saved_controls
                        .operation()
                        .ok_or_else(SelectedInstructionError::custody)?,
                ),
            });
        builder.emit(
            SelectedInstructionKind::SaveFloatingControl {
                slot: saved_controls.into(),
            },
            builder
                .constraints
                .save_floating_control
                .ok_or_else(|| SelectedInstructionError::custody())?,
            &[],
            SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: invocation_site.operation().into_iter().collect(),
                    ..Default::default()
                },
            ),
        )?;
        Some(
            builder
                .instructions
                .last()
                .ok_or_else(SelectedInstructionError::custody)?
                .id,
        )
    } else {
        None
    };
    let mut result_registers = Vec::new();
    if let Some(pointer) = hidden {
        operands.push(pointer);
    } else if let Some((result, placement)) = operation.and_then(|operation| {
        crate::instruction_selection::selection::aggregate_result_input::call_completion(
            source, operation,
        )
    }) {
        for location in &placement.locations {
            let ValueLocation::Register {
                value_byte_offset, ..
            } = location
            else {
                return Err(SelectedInstructionError::custody());
            };
            let register = super::super::structural_case::register(
                builder,
                result.place,
                *value_byte_offset,
                64,
                false,
            )?;
            builder.registers[register.0 as usize].class = constraint
                .operands
                .get(operands.len())
                .ok_or(SelectedInstructionError::custody())?
                .class;
            operands.push(register);
            result_registers.push(register);
        }
    }
    if let Some(pointer) = scalar_pointer {
        operands.push(pointer);
    }
    let short_result = if let Some(result) = result.filter(|_| !indirect_scalar) {
        let register =
            builder.register(result.value, result.definition_site, result.scalar_type)?;
        builder.registers[register.0 as usize].class = constraint
            .operands
            .last()
            .ok_or_else(|| SelectedInstructionError::custody())?
            .class;
        operands.push(register);
        Some(register)
    } else {
        None
    };
    let ordinal = builder.transport.normalized_foreign_calls.len();
    builder
        .transport
        .normalized_foreign_calls
        .push(SelectedNormalizedForeignCall {
            transport: selected_instructions::calls::normalized_foreign::ForeignCallTransport {
                scalar_arguments,
                descriptor_guard,
                result_address,
                ..Default::default()
            },
            instruction: SelectedInstructionId(super::super::next_index(
                builder.instructions.len(),
            )?),
            invocation_site,
            call: call.clone(),
            effect,
            ownership: ownership.to_vec(),
        });
    builder.emit(
        SelectedInstructionKind::NormalizedForeignCall {
            boundary: call.boundary,
            ordinal: ordinal
                .try_into()
                .map_err(|_| SelectedInstructionError::custody())?,
        },
        key,
        &operands,
        call_provenance,
    )?;
    if let Some(saved_controls) = saved_controls {
        builder.emit(
            SelectedInstructionKind::RestoreFloatingControl {
                slot: saved_controls.into(),
            },
            builder
                .constraints
                .restore_floating_control
                .ok_or_else(|| SelectedInstructionError::custody())?,
            &[],
            SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: invocation_site.operation().into_iter().collect(),
                    ..Default::default()
                },
            ),
        )?;
        let restore = builder
            .instructions
            .last()
            .ok_or_else(SelectedInstructionError::custody)?
            .id;
        builder.transport.normalized_foreign_calls[ordinal]
            .transport
            .controls = Some([save.ok_or_else(SelectedInstructionError::custody)?, restore]);
    }
    let capture_start = builder.instructions.len();
    if let Some(operation) = operation {
        if hidden.is_some() {
            structural::indirect_results::finish_call(source, operation, builder)?;
        } else {
            super::super::unit_call::retain_result(source, operation, &result_registers, builder)?;
        }
    }
    let short_result = if indirect_scalar {
        Some(scalar_result_buffer::load(
            call,
            operation.ok_or_else(SelectedInstructionError::custody)?,
            builder,
        )?)
    } else {
        short_result
    };
    if let (Some(short_result), Some(result)) = (short_result, result) {
        let output = builder.register(result.value, result.definition_site, result.scalar_type)?;
        let floating_transfer = if indirect_scalar {
            None
        } else {
            incoming_float_transfer(result.scalar_type.as_checking(), builder.constraints)
        };
        let (kind, transfer_key) = floating_transfer.unwrap_or_else(|| {
            crate::instruction_selection::selection::scalar_call_abi::integer_carrier_transfer(
                result.scalar_type,
                builder.constraints,
            )
        });
        builder.emit(
            kind,
            transfer_key,
            &[short_result, output],
            SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: invocation_site.operation().into_iter().collect(),
                    values: vec![result.value],
                    ..Default::default()
                },
            ),
        )?;
        builder.definitions.push((
            result.value,
            output,
            result.definition_site,
            result.scalar_type,
        ));
    }
    builder.transport.normalized_foreign_calls[ordinal]
        .transport
        .result_capture = builder.instructions[capture_start..]
        .iter()
        .map(|instruction| instruction.id)
        .collect();
    Ok(())
}

fn completion_edges(site: InvocationSite) -> Vec<semantic_vocabulary::EdgeId> {
    match site {
        InvocationSite::Operation(_) => Vec::new(),
        InvocationSite::ExternalCompletion(edge)
        | InvocationSite::InvokeNoNormal(edge)
        | InvocationSite::Cleanup { edge, .. } => {
            vec![edge]
        }
    }
}
