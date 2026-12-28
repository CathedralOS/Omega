// Project and validate `HostedWriteByteI32` boundary settlements by decoding
// the emitted byte-output instruction and checking its 1-byte frame scratch
// slot geometry.

use super::{Error, attribution, host, placed_text_offset, source};
use crate::ObjectBoundarySettlement;
use crate::object_artifact::replay::boundary::runtime_scalar_custody::hosted_i32_argument;
use crate::object_input::ObjectEmissionInput;
use machine_code::{
    BoundaryExecutionRecord, BoundaryResultRecord, BoundarySettlementRecord,
    InternalUnitScalarArgumentSourceRecord, SemanticCodeSite,
};
use selected_instructions::{LocalStorageSlotId, SelectedBoundarySettlementPayload};
use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ScalarType};

pub(super) fn settlement_record(
    native: target::NativeTarget,
    fragment: &machine_code::FunctionFragment,
    frame: &machine_code::FunctionTargetFrameLayout,
    publication: &target_vocabulary::NativeFunctionPublication,
    located: &machine_code::boundary_settlements::PhysicalBoundarySettlement,
) -> Result<BoundarySettlementRecord, Error> {
    let SelectedBoundarySettlementPayload::HostedWriteByteI32 {
        operation,
        boundary,
        source: value,
        execution,
    } = located.settlement
    else {
        return Err(Error::Mismatch("selected byte output payload"));
    };
    let slot = LocalStorageSlotId::Boundary { operation };
    let span = fragment
        .instruction_span(located.anchor)
        .ok_or(Error::Mismatch("selected byte output span"))?;
    let (register, offset) =
        crate::object_artifact::replay::boundary::runtime_scalar_custody::decode_selected_byte_output(native, &span.bytes)
            .ok_or(Error::Mismatch("selected byte output encoding"))?;
    let scratch = frame
        .local_storage_slot(slot)
        .ok_or(Error::Mismatch("byte output scratch slot"))?;
    // The hosted write-byte sequence passes the address of its 1-byte scratch
    // slot into a host call, so the slot must live inside an allocated frame
    // (`red_zone_resident_bytes == 0`) rather than a callee-clobbered red zone.
    if frame.red_zone_resident_bytes != 0
        || scratch.frame_offset_bytes != u64::from(offset)
        || scratch.size_bytes != 1
        || scratch.alignment_bytes != 1
        || u64::from(offset) >= frame.frame_size_bytes
    {
        return Err(Error::Mismatch("byte output scratch geometry"));
    }
    let code_offset = host(span.offset)?;
    let scalar_type = ScalarType::Integer(
        IntegerType::new(IntegerSign::Signed, 32).map_err(|_| Error::Mismatch("i32"))?,
    );
    let (execution, realization) = current_settlement(execution)?;
    Ok(BoundarySettlementRecord {
        invocation_site: operation.into(),
        boundary,
        execution: execution.into(),
        realization,
        scalar_arguments: std::sync::Arc::from([]),
        runtime_scalar_arguments: std::sync::Arc::from([hosted_i32_argument(
            InternalUnitScalarArgumentSourceRecord::SelectedBoundary {
                source_value: value,
                scalar_type,
                instruction: located.anchor,
                scratch_byte_offset: scratch.frame_offset_bytes,
            },
            register,
            code_offset,
            span.bytes.len(),
        )]),
        arguments: std::sync::Arc::from([]),
        byte_sequence_arguments: std::sync::Arc::from([]),
        completion_claim_sources: std::sync::Arc::from([]),
        completion_receipts: std::sync::Arc::from([]),
        completion_provider_custody: std::sync::Arc::from([]),
        native_result: BoundaryResultRecord::Unit,
        operation_ordinal: attribution::ordinal(
            publication,
            SemanticCodeSite::Operation(operation),
        )?,
        code_offset,
        byte_count: span.bytes.len(),
    })
}

pub(super) fn settlement(
    container: &ObjectEmissionInput,
    fragment: &machine_code::FunctionFragment,
    machine: MachineId,
    frame: &machine_code::FunctionTargetFrameLayout,
    located: &machine_code::boundary_settlements::PhysicalBoundarySettlement,
) -> Result<ObjectBoundarySettlement, Error> {
    let settlement = settlement_record(
        container.text_section().target,
        fragment,
        frame,
        source::publication_function(container, machine)?,
        located,
    )?;
    let placed = container
        .text_section()
        .function(machine)
        .ok_or(Error::Mismatch("byte output placed function"))?;
    let code_offset = settlement.code_offset;
    Ok(ObjectBoundarySettlement {
        machine,
        text_offset: placed_text_offset(placed.section_offset, code_offset)?,
        settlement,
    })
}

pub(super) fn validate(
    container: &ObjectEmissionInput,
    fragment: &machine_code::FunctionFragment,
    machine: MachineId,
    frame: &machine_code::FunctionTargetFrameLayout,
    located: &machine_code::boundary_settlements::PhysicalBoundarySettlement,
    proposed: &ObjectBoundarySettlement,
) -> Result<(), Error> {
    let invalid = || Error::Mismatch("selected byte output publication custody");
    let SelectedBoundarySettlementPayload::HostedWriteByteI32 {
        operation,
        boundary,
        source: value,
        execution,
    } = located.settlement
    else {
        return Err(invalid());
    };
    let slot = LocalStorageSlotId::Boundary { operation };
    let span = fragment
        .instruction_span(located.anchor)
        .ok_or_else(invalid)?;
    let scratch = frame.local_storage_slot(slot).ok_or_else(invalid)?;
    let placed = container
        .text_section()
        .function(machine)
        .ok_or_else(invalid)?;
    let settlement = &proposed.settlement;
    let [argument] = settlement.runtime_scalar_arguments.as_ref() else {
        return Err(invalid());
    };
    let InternalUnitScalarArgumentSourceRecord::SelectedBoundary {
        source_value,
        scalar_type,
        instruction,
        scratch_byte_offset,
    } = argument.source
    else {
        return Err(invalid());
    };
    let offset = host(span.offset)?;
    let (execution, realization) = current_settlement(execution)?;
    if proposed.machine != machine
        || settlement.execution != BoundaryExecutionRecord::from(execution)
        || settlement.realization != realization
        || settlement.invocation_site != operation.into()
        || settlement.boundary != boundary
        || source_value != value
        || instruction != located.anchor
        || !matches!(scalar_type, ScalarType::Integer(integer) if integer.sign() == IntegerSign::Signed && integer.bits() == Some(32))
        || frame.red_zone_resident_bytes != 0
        || scratch_byte_offset != scratch.frame_offset_bytes
        || scratch.size_bytes != 1
        || scratch.alignment_bytes != 1
        || scratch_byte_offset >= frame.frame_size_bytes
        || settlement.code_offset != offset
        || settlement.byte_count != span.bytes.len()
        || proposed.text_offset != placed_text_offset(placed.section_offset, offset)?
        || settlement.operation_ordinal
            != attribution::ordinal(
                source::publication_function(container, machine)?,
                SemanticCodeSite::Operation(operation),
            )?
        || !crate::object_artifact::replay::boundary::runtime_scalar_custody::selected_byte_output_bytes_are_exact(
            container.text_section().target,
            settlement,
            &fragment.bytes,
        )
    {
        return Err(invalid());
    }
    Ok(())
}

/// Read the byte writer from the current boundary contract. Only an
/// admitted provider or the compiler's built-in host byte output may
/// write a byte.
fn current_settlement(
    execution: target_vocabulary::BoundaryExecutionBinding,
) -> Result<
    (
        target_vocabulary::BoundaryExecutionBinding,
        target_vocabulary::BoundaryRealization,
    ),
    Error,
> {
    use target_vocabulary::{
        BoundaryExecutionBinding, BoundaryRealization, CompilerBuiltinExecution,
        HostedWriteByteI32Realization,
    };
    if !matches!(
        execution,
        BoundaryExecutionBinding::AdmittedProvider(_)
            | BoundaryExecutionBinding::CompilerBuiltin(
                CompilerBuiltinExecution::HostedWriteByteI32
            )
    ) {
        return Err(Error::Mismatch("byte output current settlement custody"));
    }
    Ok((
        execution,
        BoundaryRealization::HostedWriteByteI32(HostedWriteByteI32Realization),
    ))
}
