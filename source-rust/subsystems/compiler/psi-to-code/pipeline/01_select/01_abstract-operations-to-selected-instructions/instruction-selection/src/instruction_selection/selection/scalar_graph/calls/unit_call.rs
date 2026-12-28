// Instruction selection for unit- and aggregate-returning direct calls and post-call aggregate result capture.

use super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedInstructionKind,
    SelectedInstructionProvenance, ValueLocation,
};
use crate::instruction_selection::SelectedInstructionError;
use legalized_operations::LegalizedScalarInstruction;

pub(crate) fn emit(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &LegalizedScalarInstruction,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::Call(call) = &operation.kind else {
        return Err(SelectedInstructionError::custody());
    };
    if operation.result.is_some()
        || (call.result_placement.is_some() && call.structural_result.is_none())
    {
        return Err(SelectedInstructionError::custody());
    }
    call.validate_source(&operation.ownership)
        .map_err(|reason| {
            SelectedInstructionError::custody_because(match reason {
                legalized_operations::LegalizedCallSourceError::ProviderIdentityMismatch => {
                    "call provider identity differs from its installed source"
                }
                legalized_operations::LegalizedCallSourceError::ArgumentSignatureMismatch => {
                    "call arguments differ from the installed provider signature"
                }
                legalized_operations::LegalizedCallSourceError::CompletionEvidenceMismatch => {
                    "call completion evidence differs from its source"
                }
                legalized_operations::LegalizedCallSourceError::OwnershipMismatch => {
                    "call ownership events differ from its source transfers"
                }
            })
        })?;
    if super::super::structural::scalars::packed_integer::emit_checked_crypto_round(
        source, operation, call, builder,
    )? {
        return Ok(());
    }
    let key = super::super::call_arguments::validated_call_key(
        function,
        source,
        call,
        target_vocabulary::CallSiteOwner::Operation(operation.operation),
        builder,
        environment,
        SelectedInstructionError::custody,
    )?;
    let mut operands = super::super::call_arguments::marshal_validated(
        source,
        operation,
        call,
        builder,
        SelectedInstructionError::custody,
    )?;
    let hidden =
        super::super::structural::indirect_results::prepare_call(source, operation, builder)?;
    let mut inline_result_registers = [selected_instructions::VirtualRegisterId(0); 4];
    let mut inline_result_len = 0usize;
    let mut overflow_result_registers = Vec::new();
    if let Some(pointer) = hidden {
        operands.push(pointer);
    } else if let Some(result) = &call.structural_result {
        let result_placement = call
            .result_placement
            .as_ref()
            .ok_or_else(|| SelectedInstructionError::custody())?;
        let is_vector128 =
            result_placement.shape.class == calling_conventions::ValueClass::Vector128;
        if result_placement.locations.len() > inline_result_registers.len() {
            overflow_result_registers.reserve(result_placement.locations.len());
        }
        for location in &result_placement.locations {
            let ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            } = location
            else {
                return Err(SelectedInstructionError::custody());
            };
            let register = if is_vector128 && *byte_size == 16 {
                let copy_key = builder
                    .constraints
                    .packed_copy_128_reg
                    .ok_or_else(|| SelectedInstructionError::custody())?;
                super::super::structural::views_and_bytes::byte_copy::vector128_transport_register(
                    builder,
                    copy_key,
                    result.place,
                    *value_byte_offset,
                )?
            } else {
                super::super::structural_case::register(
                    builder,
                    result.place,
                    *value_byte_offset,
                    64,
                    false,
                )?
            };
            operands.push(register);
            if overflow_result_registers.is_empty()
                && inline_result_len < inline_result_registers.len()
            {
                inline_result_registers[inline_result_len] = register;
                inline_result_len += 1;
            } else {
                if overflow_result_registers.is_empty() {
                    overflow_result_registers
                        .extend_from_slice(&inline_result_registers[..inline_result_len]);
                }
                overflow_result_registers.push(register);
            }
        }
    }
    let result_registers: &[selected_instructions::VirtualRegisterId] =
        if overflow_result_registers.is_empty() {
            &inline_result_registers[..inline_result_len]
        } else {
            &overflow_result_registers
        };
    if let Some(selector) = call.target.selector() {
        let (_, input, site, scalar_type) = builder
            .resolve(selector)
            .ok_or(SelectedInstructionError::custody())?;
        if call.target.operand_type() != Some(scalar_type.as_checking()) {
            return Err(SelectedInstructionError::custody());
        }
        let dispatch = builder.copy(input, selector, site, scalar_type)?;
        let inputs = operands
            .len()
            .checked_sub(result_registers.len())
            .ok_or(SelectedInstructionError::custody())?;
        operands.push(dispatch);
        operands[inputs..].rotate_right(1);
    }
    let kind = if call.structural_result.is_some()
        && !call.result_placement.as_ref().is_some_and(
            crate::instruction_selection::selection::scalar_call_abi::empty_aggregate_placement,
        ) {
        SelectedInstructionKind::CallAggregate {
            target: selected_instructions::SelectedCallTarget::from_native(call.target),
        }
    } else {
        SelectedInstructionKind::CallUnit {
            target: selected_instructions::SelectedCallTarget::from_native(call.target),
        }
    };
    super::super::call_arguments::emit_call(
        builder,
        target_vocabulary::CallSiteOwner::Operation(operation.operation),
        std::sync::Arc::clone(call),
        operation.effect,
        operation.ownership.to_vec(),
        kind,
        key,
        &operands,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![operation.operation],
                values: {
                    let has_selector = call.target.selector().is_some();
                    let scalar_count = call
                        .arguments
                        .iter()
                        .filter(|argument| argument.scalar_source().is_some())
                        .count()
                        + usize::from(has_selector);
                    if scalar_count == 0 {
                        Vec::new()
                    } else {
                        let mut values = Vec::with_capacity(scalar_count);
                        for argument in call.arguments.iter() {
                            if let Some(value) = argument.scalar_source() {
                                values.push(value);
                            }
                        }
                        if let Some(selector) = call.target.selector() {
                            values.push(selector);
                        }
                        values
                    }
                },
                obligations: call.requirement_obligations.to_vec(),
                work: operation.work.to_vec(),
                ..Default::default()
            },
        ),
    )?;
    if hidden.is_some() {
        return super::super::structural::indirect_results::finish_call(source, operation, builder);
    }
    retain_result(source, operation, result_registers, builder)
}

pub(crate) fn retain_result(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &LegalizedScalarInstruction,
    result_registers: &[selected_instructions::VirtualRegisterId],
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    if let Some((result, placement)) =
        crate::instruction_selection::selection::aggregate_result_input::call_completion(
            source, operation,
        )
    {
        use selected_instructions::SelectedMemoryAccessRole;
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        let reference = match &operation.kind {
            LegalizedScalarInstructionKind::NormalizedForeignCall(call) => match &call.result {
                target_vocabulary::TargetBoundaryResult::ScalarReference { home, codec } => Some((
                    home.layout.shape(),
                    runtime_abi::ScalarStorageCodec::decode(*codec)
                        .ok_or(SelectedInstructionError::custody())?,
                )),
                target_vocabulary::TargetBoundaryResult::Unit
                | target_vocabulary::TargetBoundaryResult::Structural(_)
                | target_vocabulary::TargetBoundaryResult::Scalar(_) => None,
            },
            _ => None,
        };
        let is_vector128 = placement.shape.class == calling_conventions::ValueClass::Vector128;
        if reference.is_none()
            && !placement.locations.is_empty()
            && placement.locations.len() == result_registers.len()
            && !is_vector128
            && result.claims.is_empty()
            && result.qualification_establishments.is_empty()
            && matches!(
                result.multiplicity,
                terminal_psi::StructuralMultiplicity::Unrestricted
                    | terminal_psi::StructuralMultiplicity::Affine
            )
            && builder
                .transport
                .place_aliasing
                .is_fragment_eligible(result.place)
            && crate::instruction_selection::selection::aggregate_result_input::direct_fragments(
                placement,
            )
            && !super::super::structural::aggregates::place_aliasing::is_view_descriptor(
                source,
                result.structural_type,
            )
        {
            for (location, &value) in placement.locations.iter().zip(result_registers) {
                let ValueLocation::Register {
                    value_byte_offset,
                    byte_size,
                    ..
                } = location
                else {
                    return Err(SelectedInstructionError::custody());
                };
                let output = super::super::structural::transport_register(
                    builder,
                    result.place,
                    *value_byte_offset,
                )?;
                if builder.registers[value.0 as usize].class != builder.class {
                    let (kind, key) = match byte_size {
                        4 => (
                            SelectedInstructionKind::Float32ToBits,
                            builder.constraints.float32_to_bits,
                        ),
                        8 => (
                            SelectedInstructionKind::Float64ToBits,
                            builder.constraints.float64_to_bits,
                        ),
                        _ => return Err(SelectedInstructionError::custody()),
                    };
                    builder.emit(
                        kind,
                        key.ok_or(SelectedInstructionError::custody())?,
                        &[value, output],
                        Default::default(),
                    )?;
                } else {
                    builder.emit_copy_i64(value, output, Default::default())?;
                }
                builder
                    .transport
                    .fragments
                    .push(super::super::structural::TransportFragment {
                        place: result.place,
                        byte_offset: *value_byte_offset,
                        byte_size: *byte_size,
                        register: output,
                    });
            }
            return Ok(());
        }
        if placement.locations.len() != result_registers.len() {
            return Err(SelectedInstructionError::custody());
        }
        let block = if let Some((active_op, active_block)) = builder.current_source_block
            && active_op == operation.operation
        {
            active_block
        } else {
            match builder.open_block.as_ref().map(|open| open.origin) {
                Some(selected_instructions::SelectedBlockOrigin::Source(open_block_id))
                    if source.block(open_block_id).is_some_and(|block| {
                        block
                            .instructions
                            .iter()
                            .any(|row| row.operation == operation.operation)
                    }) =>
                {
                    open_block_id
                }
                _ => super::super::block_containing_operation(source, operation.operation)?,
            }
        };
        let storage = reference.map_or(placement.shape, |(shape, _)| shape);
        let slot = builder.transport.push_structural_local_slot(
            operation.operation,
            result.place,
            storage.byte_size.max(1),
            storage.alignment,
        );
        let pointer = super::super::structural_case::register(builder, result.place, 0, 64, false)?;
        super::super::structural_case::memory(
            builder,
            block,
            result.place,
            0,
            storage.byte_size.max(1),
            SelectedMemoryAccessRole::AddressLocal { slot },
        )?;
        // Foreign result custody requires separate emitted spans for the capture.
        // Preserve the invocation owner so native peepholes keep those rows intact.
        let operation_provenance = super::super::structural::provenance_for(builder, operation);
        let capture_provenance = if matches!(
            operation.kind,
            LegalizedScalarInstructionKind::NormalizedForeignCall(_)
        ) {
            operation_provenance.clone()
        } else {
            Default::default()
        };
        builder.emit_local_frame_address(slot, pointer, capture_provenance.clone())?;
        for (location, &value) in placement.locations.iter().zip(result_registers) {
            let ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            } = location
            else {
                return Err(SelectedInstructionError::custody());
            };
            if is_vector128 && *byte_size == 16 {
                let store128_key = builder
                    .constraints
                    .packed_store_128
                    .ok_or_else(|| SelectedInstructionError::custody())?;
                let (pointer, displacement) = super::super::structural::displaced_memory_pointer(
                    builder,
                    result.place,
                    pointer,
                    *value_byte_offset,
                    16,
                    operation_provenance.clone(),
                )?;
                super::super::structural_case::memory(
                    builder,
                    block,
                    result.place,
                    *value_byte_offset,
                    16,
                    SelectedMemoryAccessRole::WritePlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedStore128 {
                        byte_offset: displacement,
                    },
                    store128_key,
                    &[pointer, value],
                    capture_provenance.clone(),
                )?;
                continue;
            }
            let value = if builder.registers[value.0 as usize].class != builder.class {
                let (kind, key) = match byte_size {
                    4 => (
                        SelectedInstructionKind::Float32ToBits,
                        builder.constraints.float32_to_bits,
                    ),
                    8 => (
                        SelectedInstructionKind::Float64ToBits,
                        builder.constraints.float64_to_bits,
                    ),
                    _ => return Err(SelectedInstructionError::custody()),
                };
                let output = super::super::structural_case::register(
                    builder,
                    result.place,
                    *value_byte_offset,
                    64,
                    false,
                )?;
                builder.emit(
                    kind,
                    key.ok_or(SelectedInstructionError::custody())?,
                    &[value, output],
                    capture_provenance.clone(),
                )?;
                output
            } else {
                value
            };
            let (pointer, displacement) = super::super::structural::displaced_memory_pointer(
                builder,
                result.place,
                pointer,
                *value_byte_offset,
                *byte_size,
                operation_provenance.clone(),
            )?;
            super::super::structural_case::memory(
                builder,
                block,
                result.place,
                *value_byte_offset,
                *byte_size,
                SelectedMemoryAccessRole::WritePlace,
            )?;
            super::super::aggregate_memory::store(
                builder,
                pointer,
                value,
                displacement,
                *byte_size,
                capture_provenance.clone(),
            )?;
        }
        if let Some((_, codec)) = reference {
            let descriptor = runtime_abi::ScalarReferenceLayout::NATIVE;
            let value = super::super::structural::encoded_scalar::constant_codec(
                builder,
                operation,
                result.place,
                codec,
            )?;
            let (codec_pointer, displacement) = super::super::structural::displaced_memory_pointer(
                builder,
                result.place,
                pointer,
                descriptor.codec_byte_offset,
                descriptor.codec_byte_size,
                operation_provenance,
            )?;
            super::super::structural_case::memory(
                builder,
                block,
                result.place,
                descriptor.codec_byte_offset,
                descriptor.codec_byte_size,
                SelectedMemoryAccessRole::WritePlace,
            )?;
            super::super::aggregate_memory::store(
                builder,
                codec_pointer,
                value,
                displacement,
                descriptor.codec_byte_size,
                capture_provenance,
            )?;
        }
        builder.transport.pointers.push((result.place, pointer));
    }
    Ok(())
}
