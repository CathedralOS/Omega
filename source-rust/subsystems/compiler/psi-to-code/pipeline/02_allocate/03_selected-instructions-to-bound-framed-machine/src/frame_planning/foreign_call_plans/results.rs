// Bind the selected result transport to physical positions. Allocation can
// insert private copies inside a span while preserving its selected endpoints.
use super::*;

pub(super) fn foreign_scalar_result_custody(
    roster: &crate::SelectedInstructionRoster<'_>,
    function: &selected_instructions::SelectedFunction,
    block: &selected_instructions::SelectedBlock,
    record: &selected_instructions::SelectedNormalizedForeignCall,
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
            .map(|locator| std::sync::Arc::from(format!("{locator:?}"))),
        parameter: None,
        reason,
        transport: None,
    };
    let plan = &record.call.binding.boundary_entry_plan.call;
    let position = |id| {
        roster
            .position_in(block, id)
            .ok_or_else(|| invalid("foreign result instruction is missing or repeated"))
    };
    let call_position = position(record.instruction)?;
    let transport = &record.transport;
    let indirect = plan.result.as_ref().is_some_and(|result| {
        matches!(
            result.locations.as_slice(),
            [ValueLocation::Indirect { .. }]
        )
    });
    if indirect != transport.result_address.is_some() {
        return Err(invalid("foreign result address differs from its ABI"));
    }
    if let Some(address) = transport.result_address {
        if position(address)? >= call_position {
            return Err(invalid("foreign result address must precede its call"));
        }
        spans.push(InstructionSpanObligation::NonEmpty(address));
        spans.push(InstructionSpanObligation::Before {
            first: address,
            second: record.instruction,
        });
    }
    let mut previous = record.instruction;
    let mut last_position = call_position;
    for &id in &transport.result_capture {
        let next = position(id)?;
        if next <= last_position {
            return Err(invalid("foreign result capture order changed"));
        }
        if record.call.result.structural_home().is_some() {
            spans.push(InstructionSpanObligation::NonEmpty(id));
            spans.push(InstructionSpanObligation::Before {
                first: previous,
                second: id,
            });
        }
        previous = id;
        last_position = next;
    }
    if record.call.result.structural_home().is_some() {
        if plan.result.is_none() || transport.result_capture.is_empty() {
            return Err(invalid("structural result has no selected capture"));
        }
        return Ok(None);
    }
    let (Some(home), Some(placement)) = (record.call.result.scalar_home(), &plan.result) else {
        if matches!(
            record.call.result,
            target_vocabulary::TargetBoundaryResult::Unit
        ) && plan.result.is_none()
            && transport.result_capture.is_empty()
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
    if transport.result_capture.is_empty() {
        return Err(invalid("scalar result normalization is absent"));
    }
    let normalization = &block.instructions[last_position];
    let Some(kind) = scalar_result_normalization_kind(
        home.scalar_type,
        matches!(
            placement.locations.as_slice(),
            [ValueLocation::Indirect { .. }]
        ),
    ) else {
        return Err(invalid("scalar result has no supported normalization kind"));
    };
    let [_, output] = normalization.operands.as_slice() else {
        return Err(invalid(
            "scalar result normalization does not have input and output operands",
        ));
    };
    let output_origin = function
        .virtual_registers
        .get(output.virtual_register.0 as usize)
        .map(|register| register.origin);
    if normalization.kind != kind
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
            block.instructions[call_position..=last_position]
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
