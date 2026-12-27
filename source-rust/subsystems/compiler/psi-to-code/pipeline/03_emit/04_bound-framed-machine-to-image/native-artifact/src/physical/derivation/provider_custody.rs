// Support module for `derivation`: rejoins admitted provider executions and validates physical custody for privileged port writes, direct port reads, and completion receipts.

use crate::OptimizedBoundaryOccurrence;
use crate::physical::derivation::evidence::{sole_match, span, text_relocation_overlaps};
pub(crate) use crate::physical::native_byte_span;
use crate::{NativeProviderExecution, NativeSelectedProviderPlan};
use machine_code::PortEffectRecord;
use provider_admission::ProviderExecutionEvidence;
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
use target::{Architecture, NativeTarget};
use target_vocabulary::{ProviderExecutionBinding, ProviderPlanReportIdentity};

pub(crate) fn rejoin_admitted_provider_execution(
    requirement_identity: &str,
    selected_plan: &NativeSelectedProviderPlan,
    provider_executions: &[NativeProviderExecution],
    execution_record: machine_code::ProviderExecutionRecord,
) -> Result<ProviderExecutionBinding, &'static str> {
    if execution_record.provider_plan_report_identity != selected_plan.report_identity() {
        return Err("installed D41 settlement names the wrong selected provider plan");
    }
    let selected_requirement = selected_plan.selected_requirement_identity(requirement_identity);
    let matching_executions = provider_executions
        .iter()
        .filter(|execution| {
            execution.requirement_identity() == selected_requirement
                && execution.provider_plan_report_identity()
                    == execution_record.provider_plan_report_identity
                && execution.provider_execution_report_identity()
                    == execution_record.provider_execution_report_identity
                && execution.provider_execution_report_fingerprint()
                    == execution_record.provider_execution_report_fingerprint
                && execution.normalized_root_report_identity()
                    == execution_record.normalized_root_report_identity
                && execution.boundary_contract_report_fingerprint()
                    == execution_record.boundary_contract_report_fingerprint
        })
        .take(2)
        .count();
    if matching_executions != 1 {
        return Err("installed D41 settlement cannot rejoin one retained provider execution");
    }
    let plan_report_identity =
        ProviderPlanReportIdentity::new(execution_record.provider_plan_report_identity)
            .ok_or("installed D41 settlement has a zero provider-plan report identity")?;
    ProviderExecutionBinding::from_execution_record(
        plan_report_identity,
        execution_record.provider_execution_report_identity,
        execution_record.provider_execution_report_fingerprint,
        execution_record.normalized_root_report_identity,
        execution_record.boundary_contract_report_fingerprint,
    )
    .ok_or("installed D41 settlement has an invalid provider execution")
}

pub(crate) fn metadata_port_effect_custody(
    object: &image_emission::ObjectArtifact,
    image: &[u8],
    occurrence: &OptimizedBoundaryOccurrence,
    settlement: &machine_code::BoundarySettlementRecord,
    realization: &target_vocabulary::MetadataOnlyPortRealization,
    target: NativeTarget,
    function: &image_emission::ObjectFunction,
    operation: &terminal_psi::OperationResult,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    consumed_port_effects: &mut [bool],
) -> Result<PortEffectRecord, &'static str> {
    if target.architecture != Architecture::X86_64
        || !settlement.scalar_arguments.is_empty()
        || !settlement.runtime_scalar_arguments.is_empty()
        || !settlement.byte_sequence_arguments.is_empty()
        || !settlement.native_result.is_unit()
        || settlement.byte_count != 0
        || !matches!(operation, terminal_psi::OperationResult::Unit)
        || !declaration.result.is_unit()
    {
        return Err("metadata port D41 settlement custody is incomplete or substituted");
    }
    // The privileged port-write instruction must sit immediately before the
    // zero-byte metadata settlement marker in both operation order and code bytes.
    let Some((effect_index, object_effect)) = sole_match(
        object
            .port_effects()
            .iter()
            .enumerate()
            .filter(|(_, candidate)| {
                let effect = &candidate.effect;
                candidate.machine == occurrence.machine()
                    && effect.psi_operation == realization.effect_operation
                    && effect.service == realization.service
                    && effect.port == realization.port
                    && effect.value == realization.value
                    && effect.operation_ordinal.checked_add(1) == Some(settlement.operation_ordinal)
                    && effect.code_offset.checked_add(effect.byte_count)
                        == Some(settlement.code_offset)
            }),
    ) else {
        return Err("metadata port D41 settlement does not rejoin one privileged port effect");
    };
    let effect = &object_effect.effect;
    let calls = object
        .emission_facts()
        .admission
        .calls()
        .ok_or("port effect missing admission")?;
    let mut writes = calls
        .operations
        .writes
        .iter()
        .filter(|row| row.0 == occurrence.machine() && row.1 == effect.psi_operation);
    let (Some(&(_, _, service, port, value)), None) = (writes.next(), writes.next()) else {
        return Err("port effect does not name one admitted port write");
    };
    if service != effect.service || port != effect.port || value != effect.value {
        return Err("metadata port D41 effect changed its semantic port write");
    }
    if !function
        .provenance
        .operations
        .contains(&effect.psi_operation)
        || effect.byte_count != target_x86_64::form_effects::port_write::IMMEDIATE_PORT_WRITE_WIDTH
    {
        return Err("metadata port D41 effect left its function provenance or width");
    }
    let expected_object_offset = function
        .text_offset
        .checked_add(effect.code_offset)
        .ok_or("metadata port D41 effect object span overflow")?;
    if object_effect.text_offset != expected_object_offset {
        return Err("metadata port D41 effect object span is detached");
    }
    let machine_span = native_byte_span(effect.code_offset, effect.byte_count);
    let object_span = native_byte_span(object_effect.text_offset, effect.byte_count);
    let machine_bytes = span(function.bytes(object), machine_span)?;
    let object_bytes = span(object.text_bytes(), object_span)?;
    let final_image_bytes = span(image, object_span)?;
    if target_x86_64::inspection::decode_immediate_port_write(machine_bytes)
        != Some((effect.port, effect.value))
        || machine_bytes != object_bytes
        || object_bytes != final_image_bytes
    {
        return Err("metadata port D41 effect bytes changed across physical custody");
    }
    let object_end = object_effect
        .text_offset
        .checked_add(effect.byte_count)
        .ok_or("metadata port D41 effect relocation span overflow")?;
    if text_relocation_overlaps(object, (object_effect.text_offset, object_end)) {
        return Err("metadata port D41 effect unexpectedly contains a relocation");
    }
    consumed_port_effects[effect_index] = true;
    Ok(effect.clone())
}

pub(crate) fn direct_port_read_custody(
    object: &image_emission::ObjectArtifact,
    image: &[u8],
    occurrence: &OptimizedBoundaryOccurrence,
    settlement: &machine_code::BoundarySettlementRecord,
    realization: &target_vocabulary::DirectPortReadU8Realization,
    target: NativeTarget,
    function: &image_emission::ObjectFunction,
    operation: &terminal_psi::OperationResult,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
) -> Result<(), &'static str> {
    let u8_type =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid"));
    let Some(result) = settlement.native_result.scalar() else {
        return Err("direct port-read D41 settlement requires one scalar result");
    };
    if target.architecture != Architecture::X86_64
        || !settlement.scalar_arguments.is_empty()
        || !settlement.runtime_scalar_arguments.is_empty()
        || !settlement.byte_sequence_arguments.is_empty()
        || settlement.byte_count != target_x86_64::inspection::IMMEDIATE_PORT_READ_U8_WIDTH
        || result.scalar_type != u8_type
        || result.placement.shape != calling_conventions::ValueShape::integer(1, 1)
        || result.placement.locations.as_slice()
            != [calling_conventions::ValueLocation::Register {
                register: calling_conventions::MachineRegister::X86Rax,
                value_byte_offset: 0,
                byte_size: 1,
            }]
        || function.unit_stack.is_some()
        || function.scalar_stack.is_none()
    {
        return Err("direct port-read D41 settlement custody is incomplete or substituted");
    }
    if !settlement.arguments.iter().all(|argument| {
        argument.path.is_empty()
            && function
                .scalar_structural_parameter(argument.place)
                .is_some()
    }) {
        return Err("direct port-read D41 settlement changed a structural argument place");
    }
    let result_matches = matches!(
        operation,
        terminal_psi::OperationResult::Scalar(value)
            if value.id == result.value && value.scalar_type == u8_type
    ) && matches!(
        declaration.result,
        terminal_psi::BoundaryMachineResult::Scalar(scalar) if scalar == u8_type.into()
    );
    if !result_matches {
        return Err("direct port-read D41 settlement changed its semantic scalar result");
    }
    let Some(return_ordinal) = settlement.operation_ordinal.checked_add(1) else {
        return Err("direct port-read D41 return ordinal overflow");
    };
    let Some(return_offset) = settlement.code_offset.checked_add(settlement.byte_count) else {
        return Err("direct port-read D41 return offset overflow");
    };
    let Some(return_attribution) = sole_match(
        object
            .semantic_code_attribution_for_ordinal(occurrence.machine(), return_ordinal)
            .iter()
            .filter(|attribution| {
                attribution.attribution.site
                    == machine_code::SemanticCodeSite::Edge(result.return_edge)
                    && attribution.attribution.code_offset == return_offset
                    && attribution.attribution.byte_count == 1
            }),
    ) else {
        return Err("direct port-read D41 settlement does not rejoin one return edge");
    };
    let expected_return_object_offset = function
        .text_offset
        .checked_add(return_offset)
        .ok_or("direct port-read D41 return object span overflow")?;
    let function_bytes = function.bytes(object);
    let machine_span = native_byte_span(settlement.code_offset, settlement.byte_count);
    let bytes = span(function_bytes, machine_span)?;
    if return_attribution.text_offset != expected_return_object_offset {
        return Err("direct port-read D41 return moved away from its custody");
    }
    // Confirm the port-read encoding and the immediately following x86-64 `ret`
    // (`0xc3`) stay byte-identical across machine, object text, and final image.
    if target_x86_64::inspection::decode_immediate_port_read_u8(bytes) != Some(realization.port)
        || function_bytes.get(return_offset) != Some(&0xc3)
        || object.text_bytes().get(return_attribution.text_offset) != Some(&0xc3)
        || image.get(return_attribution.text_offset) != Some(&0xc3)
    {
        return Err("direct port-read D41 custody changed across physical custody");
    }
    Ok(())
}

pub(crate) fn settlement_completion_custody_is_exact(
    settlement: &machine_code::BoundarySettlementRecord,
    identities: &terminal_psi::TerminalIdentityTable,
) -> bool {
    // Reject uninterned field segments up front so absent identities cannot
    // match or bypass downstream completion-receipt custody checks.
    if settlement.arguments.iter().any(|argument| {
        argument.path.iter().any(
            |segment| matches!(segment, terminal_psi::StructuralPathSegment::Field(identity) if *identity == terminal_psi::TerminalIdentityIndex::ABSENT),
        )
    }) {
        return false;
    }
    if settlement.completion_claim_sources.is_empty() && settlement.completion_receipts.is_empty() {
        return settlement.completion_provider_custody.is_empty();
    }
    if settlement.completion_receipts.iter().any(|receipt| {
        usize::try_from(receipt.argument_index)
            .map_or(true, |index| index >= settlement.arguments.len())
    }) {
        return false;
    }
    if !image_emission::completion_receipts_have_exact_custody(
        identities,
        &settlement.arguments,
        &settlement.completion_claim_sources,
        &settlement.completion_receipts,
    ) {
        return false;
    }
    let Some(expected) = machine_code::derive_completion_provider_custody(
        settlement.execution,
        &settlement.completion_claim_sources,
        &settlement.completion_receipts,
    ) else {
        return false;
    };
    *expected == *settlement.completion_provider_custody
}
