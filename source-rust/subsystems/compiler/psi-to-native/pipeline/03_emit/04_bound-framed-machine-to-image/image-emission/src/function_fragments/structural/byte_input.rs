use super::{Error, attribution, fragment, host, placed_text_offset, source};
use crate::ObjectBoundarySettlement;
use crate::object_artifact::replay::boundary::result_placement::hosted_read_byte_declaration_is_valid;
use crate::object_input::ObjectEmissionInput;
use machine_code::{
    BoundaryExecutionRecord, BoundaryResultRecord, BoundarySettlementRecord,
    BoundaryStructuralResultRecord, SemanticCodeSite,
};
use selected_instructions::{LocalStorageSlotId, SelectedBoundarySettlementPayload};
use semantic_vocabulary::MachineId;
use target::{Architecture, NativeTarget};
use target_vocabulary::{BoundaryRealization, CompilerBuiltinExecution};

fn decoded_home(target: NativeTarget, bytes: &[u8]) -> Option<u32> {
    if !target_vocabulary::HostedReadByteRealization::supports_target(target) {
        return None;
    }
    match target.architecture {
        Architecture::X86_64 => {
            target_x86_64::inspection::decode_x86_64_selected_hosted_read_byte(target, bytes)
        }
        Architecture::Aarch64 => {
            target_aarch64::inspection::decode_aarch64_selected_hosted_read_byte(target, bytes)
        }
        Architecture::Wasm32 | Architecture::Wasm64 => None,
    }
}

pub(super) fn settlement(
    container: &ObjectEmissionInput,
    machine: MachineId,
    located: &machine_code::boundary_settlements::PhysicalBoundarySettlement,
) -> Result<ObjectBoundarySettlement, Error> {
    let invalid = || Error::Mismatch("selected byte input result custody");
    let SelectedBoundarySettlementPayload::HostedReadByte {
        operation,
        boundary,
        result,
        layout,
    } = &located.settlement
    else {
        return Err(invalid());
    };
    let fragment = fragment(container, machine)?;
    let slot = LocalStorageSlotId::Structural {
        operation: *operation,
        place: result.place,
    };
    let span = fragment
        .instruction_span(located.anchor)
        .ok_or_else(invalid)?;
    let offset = decoded_home(container.text_section().target, &span.bytes).ok_or_else(invalid)?;
    let frame = source::frame(container, machine)?.ok_or_else(invalid)?;
    let home = frame.local_storage_slot(slot).ok_or_else(invalid)?;
    if frame.red_zone_resident_bytes != 0
        || home.frame_offset_bytes != u64::from(offset)
        || home.size_bytes != layout.shape.byte_size
        || home.alignment_bytes != layout.shape.alignment
        || home
            .frame_offset_bytes
            .checked_add(u64::from(home.size_bytes))
            .is_none_or(|end| end > frame.frame_size_bytes)
    {
        return Err(invalid());
    }
    let code_offset = host(span.offset)?;
    let record = BoundarySettlementRecord {
        invocation_site: (*operation).into(),
        boundary: *boundary,
        execution: BoundaryExecutionRecord::CompilerBuiltin(
            CompilerBuiltinExecution::HostedReadByte,
        ),
        realization: BoundaryRealization::HostedReadByte(Default::default()),
        scalar_arguments: Vec::new(),
        runtime_scalar_arguments: Vec::new(),
        arguments: Vec::new(),
        byte_sequence_arguments: Vec::new(),
        completion_claim_sources: Vec::new(),
        completion_receipts: Vec::new(),
        completion_provider_custody: Vec::new(),
        native_result: BoundaryResultRecord::Structural(BoundaryStructuralResultRecord {
            defining_operation: *operation,
            result: result.clone(),
            declaration: result_declaration(located, result.structural_type)?.clone(),
            layout: layout.clone(),
            home_byte_offset: offset,
        }),
        operation_ordinal: attribution::ordinal(
            source::publication_function(container, machine)?,
            SemanticCodeSite::Operation(*operation),
        )?,
        code_offset,
        byte_count: span.bytes.len(),
    };
    let placed = container
        .text_section()
        .function(machine)
        .ok_or_else(invalid)?;
    Ok(ObjectBoundarySettlement {
        machine,
        text_offset: placed_text_offset(placed.section_offset, code_offset)?,
        settlement: record,
    })
}

pub(super) fn validate(
    container: &ObjectEmissionInput,
    machine: MachineId,
    located: &machine_code::boundary_settlements::PhysicalBoundarySettlement,
    proposed: &ObjectBoundarySettlement,
) -> Result<(), Error> {
    let invalid = || Error::Mismatch("selected byte input publication custody");
    let SelectedBoundarySettlementPayload::HostedReadByte {
        operation,
        boundary,
        result,
        layout,
    } = &located.settlement
    else {
        return Err(invalid());
    };
    let fragment = fragment(container, machine)?;
    let slot = LocalStorageSlotId::Structural {
        operation: *operation,
        place: result.place,
    };
    let span = fragment
        .instruction_span(located.anchor)
        .ok_or_else(invalid)?;
    let frame = source::frame(container, machine)?.ok_or_else(invalid)?;
    let home = frame.local_storage_slot(slot).ok_or_else(invalid)?;
    let placed = container
        .text_section()
        .function(machine)
        .ok_or_else(invalid)?;
    let record = &proposed.settlement;
    let BoundaryResultRecord::Structural(produced) = &record.native_result else {
        return Err(invalid());
    };
    let code_offset = host(span.offset)?;
    if proposed.machine != machine
        || &produced.declaration != result_declaration(located, result.structural_type)?
        || proposed.text_offset != placed_text_offset(placed.section_offset, code_offset)?
        || record.invocation_site != (*operation).into()
        || record.boundary != *boundary
        || record.operation_ordinal
            != attribution::ordinal(
                source::publication_function(container, machine)?,
                SemanticCodeSite::Operation(*operation),
            )?
        || record.execution
            != BoundaryExecutionRecord::CompilerBuiltin(CompilerBuiltinExecution::HostedReadByte)
        || record.realization != BoundaryRealization::HostedReadByte(Default::default())
        || produced.defining_operation != *operation
        || produced.result != *result
        || produced.layout != *layout
        || frame.red_zone_resident_bytes != 0
        || u64::from(produced.home_byte_offset) != home.frame_offset_bytes
        || home.size_bytes != layout.shape.byte_size
        || home.alignment_bytes != layout.shape.alignment
        || home
            .frame_offset_bytes
            .checked_add(u64::from(home.size_bytes))
            .is_none_or(|end| end > frame.frame_size_bytes)
        || record.code_offset != code_offset
        || record.byte_count != span.bytes.len()
        || decoded_home(container.text_section().target, &span.bytes)
            != Some(produced.home_byte_offset)
        || fragment.bytes.get(
            code_offset
                ..code_offset
                    .checked_add(record.byte_count)
                    .ok_or(Error::Overflow)?,
        ) != Some(span.bytes.as_slice())
        || !record.scalar_arguments.is_empty()
        || !record.runtime_scalar_arguments.is_empty()
        || !record.arguments.is_empty()
        || !record.byte_sequence_arguments.is_empty()
        || !record.completion_claim_sources.is_empty()
        || !record.completion_receipts.is_empty()
        || !record.completion_provider_custody.is_empty()
    {
        return Err(invalid());
    }
    Ok(())
}

fn result_declaration(
    plan: &machine_code::boundary_settlements::PhysicalBoundarySettlement,
    structural_type: semantic_vocabulary::StructuralTypeId,
) -> Result<&terminal_psi::StructuralTypeDeclaration, Error> {
    plan.read_result_declaration
        .as_ref()
        .filter(|declaration| {
            declaration.id == structural_type && hosted_read_byte_declaration_is_valid(declaration)
        })
        .ok_or(Error::Mismatch("selected byte input declaration custody"))
}
