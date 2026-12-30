// Stack-slot allocation, address generation, and post-call reload for indirect scalar foreign call results.

use super::super::super::scalar_stack::address_register;
use super::super::super::{Builder, SelectedInstructionProvenance, VirtualRegisterId};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_call_abi::load_transfer;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use calling_conventions::ValueLocation;
use legalized_operations::LegalizedNormalizedForeignCall;
use selected_instructions::{FrameStorageSlotId, LocalStorageSlotId, SelectedLocalStorageSlot};

pub(crate) fn is_indirect(call: &LegalizedNormalizedForeignCall) -> bool {
    call.result.scalar_home().is_some()
        && call
            .binding
            .boundary_entry_plan
            .call
            .result
            .as_ref()
            .is_some_and(|placement| {
                matches!(
                    placement.locations.as_slice(),
                    [ValueLocation::Indirect { .. }]
                )
            })
}

fn address(
    operation: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let result = operation
        .result
        .ok_or_else(SelectedInstructionError::custody)?;
    let address = address_register(builder, result.value, result.definition_site)?;
    builder.emit_frame_address(
        FrameStorageSlotId::Local(LocalStorageSlotId::BoundaryResult {
            operation: operation.operation,
        }),
        address,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![operation.operation],
                values: vec![result.value],
                ..Default::default()
            },
        ),
    )?;
    Ok(address)
}

pub(crate) fn prepare(
    call: &LegalizedNormalizedForeignCall,
    operation: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let placement = call
        .binding
        .boundary_entry_plan
        .call
        .result
        .as_ref()
        .ok_or_else(SelectedInstructionError::custody)?;
    if !placement.is_complete_scalar_result() {
        return Err(SelectedInstructionError::custody());
    }
    builder
        .transport
        .local_slots
        .push(SelectedLocalStorageSlot {
            id: LocalStorageSlotId::BoundaryResult {
                operation: operation.operation,
            },
            byte_size: placement.shape.byte_size,
            alignment: placement.shape.alignment,
            reason: selected_instructions::StackSlotReason::NonInlinedAbiCall(operation.operation),
        });
    address(operation, builder)
}

pub(crate) fn load(
    call: &LegalizedNormalizedForeignCall,
    operation: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let result = operation
        .result
        .ok_or_else(SelectedInstructionError::custody)?;
    let home = call
        .result
        .scalar_home()
        .ok_or_else(SelectedInstructionError::custody)?;
    let pointer = address(operation, builder)?;
    let output = builder.register(result.value, result.definition_site, result.scalar_type)?;
    let (kind, key) = load_transfer(builder.constraints, home.shape.byte_size, 0)
        .ok_or_else(SelectedInstructionError::custody)?;
    builder.emit(
        kind,
        key.ok_or_else(SelectedInstructionError::custody)?,
        &[pointer, output],
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![operation.operation],
                values: vec![result.value],
                ..Default::default()
            },
        ),
    )?;
    Ok(output)
}
