// Instruction selection for `ExternalCompletion` process-exit terminators via direct call, foreign boundary, or hosted builtin.

use super::super::{
    Builder, IntegerSign, SelectedBlockId, SelectedInstructionKind, SelectedInstructionProvenance,
};
use crate::instruction_selection::SelectedInstructionError;
use legalized_operations::{LegalizedScalarBlock, LegalizedScalarTerminator};
use selected_instructions::{
    SelectedBoundarySettlement, SelectedBoundarySettlementPayload, SelectedTerminator,
};

pub(crate) fn build(
    function: usize,
    source_function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    block: &LegalizedScalarBlock,
    block_id: SelectedBlockId,
    start: usize,
    builder: &mut Builder<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<Option<SelectedTerminator>, SelectedInstructionError> {
    let LegalizedScalarTerminator::ExternalCompletion {
        psi_edge,
        boundary,
        kind,
        arguments,
        binding,
        structural_arguments,
        work,
        effect,
        ownership,
        ..
    } = &block.terminator
    else {
        return Ok(None);
    };
    let [argument] = arguments.as_ref() else {
        return Err(SelectedInstructionError::custody());
    };
    let source = argument.source.source_value();
    let (_, input, _, scalar_type) = builder
        .resolve(source)
        .ok_or(SelectedInstructionError::custody())?;
    if *kind != semantic_vocabulary::ExternalCompletionKind::ProcessExit
        || !structural_arguments.is_empty()
        || !matches!(scalar_type, semantic_vocabulary::ClosedScalarType::Integer(integer) if integer.bits() == 32 && integer.sign() == IntegerSign::Signed)
    {
        return Err(SelectedInstructionError::custody());
    }
    if let Some(call) = block.terminator.checked_completion_call() {
        call.validate_source(&[])
            .map_err(|_| SelectedInstructionError::custody())?;
        let key = super::super::call_arguments::validated_call_key(
            function,
            source_function,
            &call,
            target_vocabulary::CallSiteOwner::ExternalCompletion(*psi_edge),
            builder,
            environment,
            SelectedInstructionError::custody,
        )?;
        let mut operands = Vec::with_capacity(call.arguments.len());
        for (argument_position, argument) in call.arguments.iter().enumerate() {
            let legalized_operations::LegalizedScalarArgument::Scalar { source, placement } =
                argument
            else {
                return Err(SelectedInstructionError::custody());
            };
            if let Some(register) = super::super::call_arguments::scalar_argument(
                semantic_vocabulary::InvocationSite::ExternalCompletion(*psi_edge),
                argument_position,
                source.value,
                placement,
                builder,
            )? {
                operands.push((argument_position, register));
            }
        }
        let operands = super::super::call_arguments::register_ordered_operands(
            &call,
            &operands,
            SelectedInstructionError::custody,
        )?;
        let target = selected_instructions::SelectedCallTarget::from_native(call.target);
        let obligations = call.requirement_obligations.to_vec();
        super::super::call_arguments::emit_call(
            builder,
            target_vocabulary::CallSiteOwner::ExternalCompletion(*psi_edge),
            std::sync::Arc::new(call),
            *effect,
            ownership.to_vec(),
            SelectedInstructionKind::CallUnit { target },
            key,
            &operands,
            SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    edges: vec![*psi_edge],
                    values: vec![source],
                    obligations,
                    work: work.to_vec(),
                    ..Default::default()
                },
            ),
        )?;
        return exit_after(builder, *psi_edge).map(Some);
    }
    let target_vocabulary::ExternalCompletionBinding::Boundary(binding) = binding else {
        return Err(SelectedInstructionError::custody());
    };
    if binding.boundary != *boundary
        || !matches!(
            binding.execution,
            target_vocabulary::BoundaryExecutionBinding::AdmittedProvider(_)
                | target_vocabulary::BoundaryExecutionBinding::NativeBinding(_)
                | target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                    target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32
                )
        )
    {
        return Err(SelectedInstructionError::custody());
    }
    if let target_vocabulary::BoundarySettlementRealization::NormalizedForeignCall(foreign) =
        &binding.realization
    {
        let provider_execution = foreign
            .external_execution(binding.execution)
            .ok_or_else(SelectedInstructionError::custody)?;
        let call = legalized_operations::LegalizedNormalizedForeignCall {
            suspension_crossing: None,
            boundary: *boundary,
            provider_execution,
            binding: foreign.clone(),
            scalar_arguments: arguments.to_vec().into(),
            structural_arguments: std::sync::Arc::from([]),
            structural_indices: std::sync::Arc::from([]),
            result: target_vocabulary::TargetBoundaryResult::Unit,
            callbacks: std::sync::Arc::from([]),
            descriptor_input: None,
        };
        super::super::normalized_foreign::emit_invocation(
            function,
            source_function,
            &call,
            super::super::normalized_foreign::Invocation::ExternalCompletion {
                edge: *psi_edge,
                effect: *effect,
                ownership,
                work,
            },
            environment,
            builder,
        )?;
        return exit_after(builder, *psi_edge).map(Some);
    }
    if !matches!(
        binding.realization,
        target_vocabulary::BoundarySettlementRealization::Builtin(
            target_vocabulary::BoundaryRealization::HostedExitProcessI32(_)
        )
    ) {
        return Err(SelectedInstructionError::custody());
    }
    builder
        .transport
        .settlements
        .push(SelectedBoundarySettlement {
            block: block_id,
            instruction_index: u32::try_from(
                builder
                    .instructions
                    .len()
                    .checked_sub(start)
                    .ok_or(SelectedInstructionError::custody())?,
            )
            .map_err(|_| SelectedInstructionError::custody())?,
            settlement: SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                edge: *psi_edge,
                execution: binding.execution,
                boundary: *boundary,
                source,
            },
        });
    builder.emit(
        SelectedInstructionKind::HostedExitProcessI32,
        builder
            .constraints
            .hosted_exit_process_i32
            .ok_or(SelectedInstructionError::custody())?,
        &[input],
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                edges: vec![*psi_edge],
                values: vec![source],
                work: work.to_vec(),
                ..Default::default()
            },
        ),
    )?;
    exit_terminator(builder, *psi_edge).map(Some)
}

fn exit_after(
    builder: &mut Builder<'_>,
    psi_edge: semantic_vocabulary::EdgeId,
) -> Result<SelectedTerminator, SelectedInstructionError> {
    builder.emit(
        SelectedInstructionKind::Crash,
        builder.constraints.crash,
        &[],
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                edges: vec![psi_edge],
                ..Default::default()
            },
        ),
    )?;
    exit_terminator(builder, psi_edge)
}

fn exit_terminator(
    builder: &Builder<'_>,
    psi_edge: semantic_vocabulary::EdgeId,
) -> Result<SelectedTerminator, SelectedInstructionError> {
    let instruction = builder.instructions.last().cloned();
    Ok(SelectedTerminator::HostedExitProcess {
        instruction: instruction.ok_or_else(SelectedInstructionError::custody)?,
        completion_edge: psi_edge,
    })
}
