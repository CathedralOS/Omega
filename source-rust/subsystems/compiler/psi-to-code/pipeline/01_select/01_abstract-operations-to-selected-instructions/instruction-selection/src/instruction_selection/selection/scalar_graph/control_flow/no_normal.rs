// Instruction selection for `InvokeNoNormal` terminators and their scratch result slots.

use super::super::{
    Builder, SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
    VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_call_abi::{
    ResolvedCallValidation, no_normal_key_indexed, validate_with_resolved_key,
};
use legalized_operations::{LegalizedScalarBlock, LegalizedScalarTerminator};
use selected_instructions::{FrameStorageSlotId, LocalStorageSlotId, SelectedTerminator};

pub(crate) fn scratch(
    builder: &mut Builder<'_>,
    class: register_model::RegisterClassId,
    scalar_type: semantic_vocabulary::ScalarType,
    operand: usize,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let id = VirtualRegisterId(super::super::next_index(builder.registers.len())?);
    builder.registers.push(VirtualRegister {
        id,
        class,
        scalar_type,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(super::super::next_index(
                builder.instructions.len(),
            )?),
            operand: operand
                .try_into()
                .map_err(|_| SelectedInstructionError::custody())?,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    Ok(id)
}

pub(crate) fn build(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    block: &LegalizedScalarBlock,
    builder: &mut Builder<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<SelectedTerminator, SelectedInstructionError> {
    let LegalizedScalarTerminator::InvokeNoNormal {
        psi_edge,
        call,
        declared_result,
        work,
        effect,
        ownership,
    } = &block.terminator
    else {
        return Err(SelectedInstructionError::custody());
    };
    let owner = target_vocabulary::CallSiteOwner::InvokeNoNormal(*psi_edge);
    call.validate_no_normal_shape()
        .map_err(|_| SelectedInstructionError::custody())?;
    call.validate_source(ownership)
        .map_err(|_| SelectedInstructionError::custody())?;
    let key = no_normal_key_indexed(call, declared_result, environment, builder.call_key_index)
        .ok_or_else(|| {
            SelectedInstructionError::custody_because(
                "no-normal declared ABI has no unique canonical constraint in its result family",
            )
        })?;
    let row = super::super::row(builder.catalog, key)?;
    validate_with_resolved_key(
        function,
        source,
        call,
        ResolvedCallValidation {
            owner,
            key,
            row,
            environment,
            key_index: builder.call_key_index,
            call_tables: builder.call_tables,
            key_already_verified: true,
        },
    )?;
    let site = super::super::call_arguments::TerminalInvocation {
        site: semantic_vocabulary::InvocationSite::InvokeNoNormal(*psi_edge),
        call,
        ownership,
        work,
    };
    let mut operands = super::super::call_arguments::marshal_validated(
        source,
        &site,
        call,
        builder,
        SelectedInstructionError::custody,
    )?;
    let integer = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            edges: vec![*psi_edge],
            ..Default::default()
        },
    );
    if let Some(placement) = &call.result_placement {
        if crate::instruction_selection::selection::aggregate_result_input::indirect_result(
            placement,
        )
        .is_some()
        {
            let slot = LocalStorageSlotId::InvocationResult { edge: *psi_edge };
            if builder
                .transport
                .local_slots
                .iter()
                .any(|existing| existing.id == slot)
            {
                return Err(SelectedInstructionError::custody());
            }
            builder
                .transport
                .local_slots
                .push(selected_instructions::SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: placement.shape.byte_size,
                    alignment: placement.shape.alignment,
                    reason: selected_instructions::StackSlotReason::EdgeTransferScratch(*psi_edge),
                });
            let class = builder.class;
            let pointer = scratch(builder, class, integer, 0)?;
            builder.emit_frame_address(
                FrameStorageSlotId::Local(slot),
                pointer,
                provenance.clone(),
            )?;
            operands.push(pointer);
        } else {
            let scalar_type = match declared_result {
                operation_operands::values::AbstractFunctionResult::Scalar(result) => {
                    result.scalar_type
                }
                operation_operands::values::AbstractFunctionResult::Unit
                | operation_operands::values::AbstractFunctionResult::Structural(_) => integer,
            };
            for _ in &placement.locations {
                let position = operands.len();
                let definition = row
                    .operands
                    .get(position)
                    .ok_or_else(SelectedInstructionError::custody)?;
                if definition.access != register_model::RegisterOperandAccess::Def {
                    return Err(SelectedInstructionError::custody());
                }
                operands.push(scratch(builder, definition.class, scalar_type, position)?);
            }
        }
    }
    super::super::call_arguments::emit_call(
        builder,
        owner,
        std::sync::Arc::clone(call),
        *effect,
        ownership.to_vec(),
        SelectedInstructionKind::InvokeNoNormal {
            target: selected_instructions::SelectedCallTarget::from_native(call.target),
        },
        key,
        &operands,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                edges: vec![*psi_edge],
                values: call
                    .arguments
                    .iter()
                    .filter_map(|argument| argument.scalar_source())
                    .collect(),
                obligations: call.requirement_obligations.to_vec(),
                work: work.to_vec(),
                ..Default::default()
            },
        ),
    )?;
    Ok(SelectedTerminator::InvokeNoNormal {
        instruction: builder
            .instructions
            .last()
            .cloned()
            .ok_or_else(SelectedInstructionError::custody)?,
        psi_edge: *psi_edge,
    })
}
