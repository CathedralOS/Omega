// Instruction selection for direct calls returning a single scalar, including native float-register bridging.

use super::super::{
    Builder, SelectedInstructionKind, SelectedInstructionProvenance, VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::row;
use crate::instruction_selection::selection::scalar_call_abi::incoming_float_transfer;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;

pub(crate) fn emit(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &EmissionRow<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    builder: &mut Builder<'_>,
) -> Result<Option<VirtualRegisterId>, SelectedInstructionError> {
    let invalid = || SelectedInstructionError::unsupported_shape(function);
    let Some(call) = operation.call_ref() else {
        return Err(invalid());
    };
    let result = operation.result.ok_or_else(invalid)?;
    let scalar_type = result.scalar_type;
    let result_shape =
        calling_conventions::ValueShape::for_internal_scalar(scalar_type).ok_or_else(invalid)?;
    if call
        .result_placement
        .as_ref()
        .map(|placement| placement.shape)
        != Some(result_shape)
    {
        return Err(invalid());
    }
    if call.structural_result.is_some() {
        return Err(invalid());
    }
    let key = super::super::call_arguments::validated_call_key(
        function,
        source,
        call,
        target_vocabulary::CallSiteOwner::Operation(operation.operation),
        builder,
        environment,
        invalid,
    )?;
    let mut operands =
        super::super::call_arguments::marshal(source, operation, call, builder, invalid)?;
    if let Some(selector) = call.target.selector() {
        let (_, input, site, scalar_type) = builder.resolve(selector).ok_or_else(invalid)?;
        if call.target.operand_type() != Some(scalar_type.as_checking()) {
            return Err(invalid());
        }
        operands.push(builder.copy(input, selector, site, scalar_type)?);
    }
    let short_result = builder.register(result.value, result.definition_site, scalar_type)?;
    builder.registers[short_result.0 as usize].class = row(builder.catalog, key)?
        .operands
        .last()
        .ok_or_else(invalid)?
        .class;
    operands.push(short_result);
    super::super::call_arguments::emit_call(
        builder,
        target_vocabulary::CallSiteOwner::Operation(operation.operation),
        std::sync::Arc::clone(
            operation
                .call_contract()
                .ok_or_else(SelectedInstructionError::custody)?,
        ),
        operation.effect,
        operation.ownership.to_vec(),
        SelectedInstructionKind::CallScalar {
            target: selected_instructions::SelectedCallTarget::from_native(call.target),
        },
        key,
        &operands,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![operation.operation],
                values: {
                    let mut values = Vec::with_capacity(
                        call.arguments.len() + 1 + usize::from(call.target.selector().is_some()),
                    );
                    for argument in call.arguments.iter() {
                        if let Some(value) = argument.scalar_source() {
                            values.push(value);
                        }
                    }
                    if let Some(selector) = call.target.selector() {
                        values.push(selector);
                    }
                    values.push(result.value);
                    values
                },
                obligations: call.requirement_obligations.to_vec(),
                work: operation.work.to_vec(),
                ..Default::default()
            },
        ),
    )?;
    if let Some(reg_keys) = builder.scalar_float_plan.keys
        && builder.scalar_float_plan.is_vec_only(result.value)
        && builder.registers[short_result.0 as usize].class == reg_keys.float64_class
    {
        let vec_output = builder.register(result.value, result.definition_site, scalar_type)?;
        builder.registers[vec_output.0 as usize].class = reg_keys.vec128_class;
        let (bridge_kind, bridge_key) = reg_keys.float64_bridge_to_arith();
        let prov = builder.value_provenance(result.value);
        builder.emit(bridge_kind, bridge_key, &[short_result, vec_output], prov)?;
        builder.live_float_registers.insert(
            result.value,
            vec_output,
            result.definition_site,
            scalar_type,
            true,
        );
        return Ok(None);
    }
    if let Some(reg_keys) = builder.scalar_float_plan.keys
        && let Some(copy_key) = reg_keys.copy_float64_key
        && builder.scalar_float_plan.is_float64(result.value)
        && builder.registers[short_result.0 as usize].class == reg_keys.float64_class
    {
        let f64_output = builder.register(result.value, result.definition_site, scalar_type)?;
        builder.registers[f64_output.0 as usize].class = reg_keys.float64_class;
        let prov = builder.value_provenance(result.value);
        builder.emit(
            SelectedInstructionKind::CopyFloat64,
            copy_key,
            &[short_result, f64_output],
            prov,
        )?;
        builder.float64_definitions.push((
            result.value,
            f64_output,
            result.definition_site,
            scalar_type,
        ));
        return Ok(None);
    }
    let output = builder.register(result.value, result.definition_site, scalar_type)?;
    let (kind, key) = incoming_float_transfer(scalar_type.as_checking(), builder.constraints)
        .unwrap_or_else(|| {
            // Direct calls to internal Omega machines always return integers and
            // Booleans already normalized to their 64-bit register carrier.
            if matches!(
                call.target,
                target_vocabulary::AbstractCallTarget::Machine(_)
            ) {
                (
                    SelectedInstructionKind::CopyI64,
                    builder.constraints.copy_i64,
                )
            } else {
                crate::instruction_selection::selection::scalar_call_abi::integer_carrier_transfer(
                    scalar_type,
                    builder.constraints,
                )
            }
        });
    let prov = builder.value_provenance(result.value);
    builder.emit(kind, key, &[short_result, output], prov)?;
    Ok(Some(output))
}
