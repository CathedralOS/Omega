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
    let key = super::super::call_arguments::validated_call_key(
        function,
        source,
        call,
        target_vocabulary::CallSiteOwner::Operation(operation.operation),
        builder,
        environment,
        SelectedInstructionError::custody,
    )?;
    let mut operands = super::super::call_arguments::marshal(
        source,
        operation,
        call,
        builder,
        SelectedInstructionError::custody,
    )?;
    let hidden =
        super::super::structural::indirect_results::prepare_call(source, operation, builder)?;
    let mut result_registers = Vec::new();
    if let Some(pointer) = hidden {
        operands.push(pointer);
    } else if let Some(result) = &call.structural_result {
        let result_placement = call
            .result_placement
            .as_ref()
            .ok_or_else(|| SelectedInstructionError::custody())?;
        for location in &result_placement.locations {
            let ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            } = location
            else {
                return Err(SelectedInstructionError::custody());
            };
            let register = if result_placement.shape.class
                == calling_conventions::ValueClass::Vector128
                && *byte_size == 16
            {
                let copy_key = builder
                    .constraints
                    .keys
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
            result_registers.push(register);
        }
    }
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
        operands.insert(inputs, dispatch);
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
        call,
        operation.effect,
        operation.ownership.clone(),
        kind,
        key,
        &operands,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![operation.operation],
                values: call
                    .arguments
                    .iter()
                    .filter_map(|argument| argument.scalar_source())
                    .chain(call.target.selector())
                    .collect(),
                obligations: call.requirement_obligations.clone(),
                work: operation.work.clone(),
                ..Default::default()
            },
        ),
    )?;
    if hidden.is_some() {
        return super::super::structural::indirect_results::finish_call(source, operation, builder);
    }
    retain_result(source, operation, &result_registers, builder)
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
        let reference = match &operation.kind {
            LegalizedScalarInstructionKind::NormalizedForeignCall(call) => match &call.result {
                target_vocabulary::TargetBoundaryResult::ScalarReference { home, codec } => Some((
                    home.layout.shape(),
                    runtime_abi::ScalarStorageCodec::decode(*codec)
                        .ok_or(SelectedInstructionError::custody())?,
                )),
                _ => None,
            },
            _ => None,
        };
        if reference.is_none()
            && !placement.locations.is_empty()
            && placement.locations.len() == result_registers.len()
            && crate::instruction_selection::selection::aggregate_result_input::direct_fragments(
                placement,
            )
            && result.claims.is_empty()
            && result.qualification_establishments.is_empty()
            && matches!(
                result.multiplicity,
                terminal_psi::StructuralMultiplicity::Unrestricted
                    | terminal_psi::StructuralMultiplicity::Affine
            )
            && !super::super::structural::aggregates::place_aliasing::is_view_descriptor(
                source,
                result.structural_type,
            )
            && builder
                .transport
                .place_aliasing
                .is_fragment_eligible(result.place)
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
                if placement.shape.class == calling_conventions::ValueClass::Vector128
                    && *byte_size == 16
                {
                    let copy_key = builder
                        .constraints
                        .keys
                        .packed_copy_128_reg
                        .ok_or_else(|| SelectedInstructionError::custody())?;
                    let output = super::super::structural::views_and_bytes::byte_copy::vector128_transport_register(
                        builder,
                        copy_key,
                        result.place,
                        *value_byte_offset,
                    )?;
                    builder.emit(
                        SelectedInstructionKind::PackedCopy128Reg,
                        copy_key,
                        &[value, output],
                        Default::default(),
                    )?;
                    builder
                        .transport
                        .fragments
                        .push(super::super::structural::TransportFragment {
                            place: result.place,
                            byte_offset: *value_byte_offset,
                            byte_size: *byte_size,
                            register: output,
                        });
                    continue;
                }
                let output = super::super::structural::transport_register(
                    builder,
                    result.place,
                    *value_byte_offset,
                )?;
                if builder.registers[value.0 as usize].class != builder.class {
                    let (kind, key) = match byte_size {
                        4 => (
                            SelectedInstructionKind::Float32ToBits,
                            builder.constraints.keys.float32_to_bits,
                        ),
                        8 => (
                            SelectedInstructionKind::Float64ToBits,
                            builder.constraints.keys.float64_to_bits,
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
        let storage = reference.map_or(placement.shape, |(shape, _)| shape);
        let slot = builder.transport.push_structural_local_slot(
            operation.operation,
            result.place,
            storage.byte_size.max(1),
            storage.alignment,
        );
        let block = super::super::block_containing_operation(source, operation.operation)?;
        let pointer = super::super::structural_case::register(builder, result.place, 0, 64, false)?;
        super::super::structural_case::memory(
            builder,
            block,
            result.place,
            0,
            storage.byte_size.max(1),
            SelectedMemoryAccessRole::AddressLocal { slot },
        )?;
        builder.emit_local_frame_address(slot, pointer, Default::default())?;
        if placement.locations.len() != result_registers.len() {
            return Err(SelectedInstructionError::custody());
        }
        for (location, &value) in placement.locations.iter().zip(result_registers) {
            let ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            } = location
            else {
                return Err(SelectedInstructionError::custody());
            };
            if placement.shape.class == calling_conventions::ValueClass::Vector128
                && *byte_size == 16
            {
                let store128_key = builder
                    .constraints
                    .keys
                    .packed_store_128
                    .ok_or_else(|| SelectedInstructionError::custody())?;
                let (pointer, displacement) = super::super::structural::displaced_memory_pointer(
                    builder,
                    result.place,
                    pointer,
                    *value_byte_offset,
                    16,
                    super::super::structural::provenance(operation),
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
                    Default::default(),
                )?;
                continue;
            }
            let value = if builder.registers[value.0 as usize].class != builder.class {
                let (kind, key) = match byte_size {
                    4 => (
                        SelectedInstructionKind::Float32ToBits,
                        builder.constraints.keys.float32_to_bits,
                    ),
                    8 => (
                        SelectedInstructionKind::Float64ToBits,
                        builder.constraints.keys.float64_to_bits,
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
                    Default::default(),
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
                super::super::structural::provenance(operation),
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
                super::super::structural::provenance(operation),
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
            )?;
        }
        builder.transport.pointers.push((result.place, pointer));
    }
    Ok(())
}
