// Project and validate `HostedExitProcessI32` boundary settlements by decoding
// the emitted process-exit instruction and verifying its `HostedExitProcess`
// completion-edge control provenance.

use super::{Error, attribution, host, placed_text_offset, source};
use crate::ObjectBoundarySettlement;
use crate::object_artifact::replay::boundary::runtime_scalar_custody::hosted_i32_argument;
use crate::object_input::ObjectEmissionInput;
use machine_code::{
    BoundaryResultRecord, BoundarySettlementRecord, InternalUnitScalarArgumentSourceRecord,
    SemanticCodeSite,
};
use selected_instructions::SelectedBoundarySettlementPayload;
use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ScalarType};

pub(super) fn settlement_record(
    native: target::NativeTarget,
    fragment: &machine_code::FunctionFragment,
    publication: &target_vocabulary::NativeFunctionPublication,
    located: &machine_code::boundary_settlements::PhysicalBoundarySettlement,
) -> Result<BoundarySettlementRecord, Error> {
    let SelectedBoundarySettlementPayload::HostedExitProcessI32 {
        edge,
        execution,
        boundary,
        source: value,
    } = located.settlement
    else {
        return Err(Error::Mismatch("selected process exit payload"));
    };
    let span = fragment
        .instruction_span(located.anchor)
        .ok_or(Error::Mismatch("process exit span"))?;
    if span.control
        != (machine_code::FunctionFragmentControlProvenance::HostedExitProcess {
            completion_edge: edge,
        })
    {
        return Err(Error::Mismatch("process exit completion edge"));
    }
    let register =
        crate::object_artifact::replay::boundary::runtime_scalar_custody::process_exit::decode(
            native,
            &span.bytes,
        )
        .ok_or(Error::Mismatch("process exit encoding"))?;
    let code_offset = host(span.offset)?;
    let scalar_type = ScalarType::Integer(
        IntegerType::new(IntegerSign::Signed, 32).map_err(|_| Error::Mismatch("i32"))?,
    );
    Ok(BoundarySettlementRecord {
        invocation_site: semantic_vocabulary::InvocationSite::ExternalCompletion(edge),
        boundary,
        execution: execution.into(),
        realization: target_vocabulary::BoundaryRealization::HostedExitProcessI32(
            Default::default(),
        ),
        scalar_arguments: std::sync::Arc::from([]),
        runtime_scalar_arguments: std::sync::Arc::from([hosted_i32_argument(
            InternalUnitScalarArgumentSourceRecord::SelectedProcessExit {
                source_value: value,
                scalar_type,
                instruction: located.anchor,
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
        operation_ordinal: attribution::ordinal(publication, SemanticCodeSite::Edge(edge))?,
        code_offset,
        byte_count: span.bytes.len(),
    })
}

pub(super) fn settlement(
    container: &ObjectEmissionInput,
    fragment: &machine_code::FunctionFragment,
    machine: MachineId,
    located: &machine_code::boundary_settlements::PhysicalBoundarySettlement,
) -> Result<ObjectBoundarySettlement, Error> {
    let settlement = settlement_record(
        container.text_section().target,
        fragment,
        source::publication_function(container, machine)?,
        located,
    )?;
    let placed = container
        .text_section()
        .function(machine)
        .ok_or(Error::Mismatch("process exit placed function"))?;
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
    located: &machine_code::boundary_settlements::PhysicalBoundarySettlement,
    proposed: &ObjectBoundarySettlement,
) -> Result<(), Error> {
    let invalid = || Error::Mismatch("process exit publication custody");
    let SelectedBoundarySettlementPayload::HostedExitProcessI32 {
        edge,
        execution,
        boundary,
        source: value,
    } = located.settlement
    else {
        return Err(invalid());
    };
    let span = fragment
        .instruction_span(located.anchor)
        .ok_or_else(invalid)?;
    let [argument] = proposed.settlement.runtime_scalar_arguments.as_ref() else {
        return Err(invalid());
    };
    let InternalUnitScalarArgumentSourceRecord::SelectedProcessExit {
        source_value,
        instruction: source_instruction,
        ..
    } = argument.source
    else {
        return Err(invalid());
    };
    let placed = container
        .text_section()
        .function(machine)
        .ok_or_else(invalid)?;
    let offset = host(span.offset)?;
    if source_value != value
        || source_instruction != located.anchor
        || span.control
            != (machine_code::FunctionFragmentControlProvenance::HostedExitProcess {
                completion_edge: edge,
            })
        || proposed.machine != machine
        || proposed.text_offset != placed_text_offset(placed.section_offset, offset)?
        || proposed.settlement.invocation_site != semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
        || proposed.settlement.execution != execution.into()
        || proposed.settlement.boundary != boundary
        || proposed.settlement.operation_ordinal
            != attribution::ordinal(source::publication_function(container, machine)?, SemanticCodeSite::Edge(edge))?
        || proposed.settlement.code_offset != offset
        || proposed.settlement.byte_count != span.bytes.len()
        || !crate::object_artifact::replay::boundary::runtime_scalar_custody::process_exit::bytes_are_exact(
            container.text_section().target,
            &proposed.settlement,
            &fragment.bytes,
        )
    {
        return Err(invalid());
    }
    Ok(())
}
