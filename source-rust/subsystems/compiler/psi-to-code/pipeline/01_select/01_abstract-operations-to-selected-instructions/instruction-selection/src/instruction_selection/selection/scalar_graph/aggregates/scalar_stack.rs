// Stack-passed scalar parameter entry loads and outgoing scalar call argument stores.

use super::super::{
    Builder, IntegerSign, ScalarType, SelectedInstructionId, SelectedInstructionProvenance,
    ValueDefinitionSite, ValueId, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_call_abi::{
    load_transfer, scalar_stack_placement,
};
use calling_conventions::ValuePlacement;
use selected_instructions::{
    FrameStorageSlotId, OutgoingArgumentSlotId, SelectedOutgoingArgumentSlot,
};
use semantic_vocabulary::IntegerType;

fn address_type() -> Result<ScalarType, SelectedInstructionError> {
    IntegerType::new(IntegerSign::Unsigned, 64)
        .map(ScalarType::Integer)
        .map_err(|_| SelectedInstructionError::custody())
}

pub(crate) fn address_register(
    builder: &mut Builder<'_>,
    value: ValueId,
    site: ValueDefinitionSite,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let id = VirtualRegisterId(super::super::next_index(builder.registers.len())?);
    builder.registers.push(VirtualRegister {
        id,
        scalar_type: address_type()?,
        class: builder.class,
        origin: VirtualRegisterOrigin::ScalarAbiAddress {
            instruction: SelectedInstructionId(super::super::next_index(
                builder.instructions.len(),
            )?),
            source_value: value,
        },
        definition_site: Some(site),
        entry_fixed_view: None,
    });
    Ok(id)
}

pub(crate) fn entry(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let accepts_stack_parameters =
        crate::instruction_selection::selection::scalar_call_abi::accepts_stack_parameter_entry(
            source,
        );
    for (parameter_index, parameter) in source.parameters.iter().enumerate() {
        if !builder.required_values.contains(&parameter.value) {
            continue;
        }
        let Some((abi_stack_byte_offset, byte_size, _)) =
            scalar_stack_placement(&parameter.placement)
        else {
            continue;
        };
        if !accepts_stack_parameters
            || calling_conventions::ValueShape::for_internal_scalar(parameter.scalar_type)
                != Some(parameter.placement.shape)
            || source.call_plan.parameters.get(parameter_index) != Some(&parameter.placement)
        {
            return Err(SelectedInstructionError::custody());
        }
        let provenance = super::super::value_provenance(parameter.value);
        let address = address_register(builder, parameter.value, parameter.definition_site)?;
        builder.emit_frame_address(
            FrameStorageSlotId::Incoming {
                parameter_index: parameter_index
                    .try_into()
                    .map_err(|_| SelectedInstructionError::custody())?,
                abi_stack_byte_offset,
            },
            address,
            provenance.clone(),
        )?;
        let value = builder.register(
            parameter.value,
            parameter.definition_site,
            parameter.scalar_type,
        )?;
        let (kind, key) = load_transfer(builder.constraints, u32::from(byte_size), 0)
            .ok_or_else(SelectedInstructionError::custody)?;
        builder.emit(
            kind,
            key.ok_or_else(|| SelectedInstructionError::custody())?,
            &[address, value],
            provenance.clone(),
        )?;
        let parameter_type = parameter.scalar_type;
        let value = if matches!(parameter_type, semantic_vocabulary::ClosedScalarType::Integer(integer)
            if integer.bits() < 64 && (integer.sign() == IntegerSign::Signed || integer.bits() < byte_size * 8))
        {
            let normalized = builder.register(
                parameter.value,
                parameter.definition_site,
                parameter.scalar_type,
            )?;
            let (kind, key) =
                crate::instruction_selection::selection::scalar_call_abi::integer_carrier_transfer(
                    parameter.scalar_type,
                    builder.constraints,
                );
            builder.emit(kind, key, &[value, normalized], provenance)?;
            normalized
        } else {
            value
        };
        builder.definitions.push((
            parameter.value,
            value,
            parameter.definition_site,
            parameter.scalar_type,
        ));
    }
    Ok(())
}

pub(crate) fn invocation_argument(
    builder: &mut Builder<'_>,
    invocation_site: semantic_vocabulary::InvocationSite,
    argument_index: usize,
    value: ValueId,
    placement: &ValuePlacement,
) -> Result<bool, SelectedInstructionError> {
    let Some((abi_stack_byte_offset, byte_size, alignment)) = scalar_stack_placement(placement)
    else {
        return Ok(false);
    };
    let (_, input, site, scalar_type) = builder
        .resolve(value)
        .ok_or_else(|| SelectedInstructionError::custody())?;
    if calling_conventions::ValueShape::for_internal_scalar(scalar_type) != Some(placement.shape) {
        return Err(SelectedInstructionError::custody());
    }
    let slot = OutgoingArgumentSlotId {
        role: selected_instructions::OutgoingArgumentSlotRole::Argument,
        invocation_site,
        argument_index: argument_index
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    };
    builder
        .transport
        .push_outgoing_slot(SelectedOutgoingArgumentSlot {
            id: slot,
            byte_size: u32::from(byte_size),
            alignment,
            abi_stack_byte_offset,
        });
    let provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: invocation_site.operation().into_iter().collect(),
            edges: match invocation_site {
                semantic_vocabulary::InvocationSite::ExternalCompletion(edge) => vec![edge],
                semantic_vocabulary::InvocationSite::Operation(_)
                | semantic_vocabulary::InvocationSite::InvokeNoNormal(_)
                | semantic_vocabulary::InvocationSite::Cleanup { .. } => Vec::new(),
            },
            values: vec![value],
            ..Default::default()
        },
    );
    let address = address_register(builder, value, site)?;
    builder.emit_frame_address(
        FrameStorageSlotId::Outgoing(slot),
        address,
        provenance.clone(),
    )?;
    builder.emit_store(0, byte_size as u8, address, input, provenance.clone())?;
    Ok(true)
}
