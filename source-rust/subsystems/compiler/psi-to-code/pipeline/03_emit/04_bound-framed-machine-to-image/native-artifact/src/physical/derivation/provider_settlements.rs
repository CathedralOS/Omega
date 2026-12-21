// Support module for `derivation`: derives physical children for in-place admitted provider settlements after checking their operation, completion, and byte custody.

use crate::BoundaryTraitSettlementRole;
use crate::NativePhysicalChild;
use crate::NativePhysicalOccurrence;
use crate::NativeProviderExecution;
use crate::NativeSelectedProviderPlan;
use crate::OptimizedBoundaryOccurrence;
use crate::PhysicalChildParent;
use crate::PhysicalRelocationDisposition;
use crate::physical::derivation::evidence::PhysicalChildPlacement;
use crate::physical::derivation::evidence::span;
use crate::physical::derivation::evidence::text_relocation_overlaps;
use crate::physical::derivation::provider_custody::direct_port_read_custody;
use crate::physical::derivation::provider_custody::metadata_port_effect_custody;
use crate::physical::derivation::provider_custody::rejoin_admitted_provider_execution;
use crate::physical::derivation::provider_custody::settlement_completion_custody_is_exact;
use crate::physical::derivation::settlement_identity::admitted_provider_settlement_identity;
use crate::physical::native_byte_span;
use machine_code::BoundaryExecutionRecord;
use target::NativeTarget;
use target_vocabulary::BoundaryRealization;

pub(super) fn derive_admitted_provider_settlement_child(
    object: &image_emission::ObjectArtifact,
    image: &[u8],
    occurrence: &OptimizedBoundaryOccurrence,
    placement: PhysicalChildPlacement,
    requirement_identity: &str,
    selected_plan: &NativeSelectedProviderPlan,
    provider_executions: &[NativeProviderExecution],
    target: NativeTarget,
    installed: &image_emission::ObjectBoundarySettlement,
    consumed_port_effects: &mut [bool],
) -> Result<Option<NativePhysicalChild>, &'static str> {
    let settlement = &installed.settlement;
    let BoundaryExecutionRecord::AdmittedProvider(execution_record) = settlement.execution else {
        return Ok(None);
    };
    // Return `Ok(None)` for realizations outside the in-place set so the caller
    // can dispatch them elsewhere or record an explicit evidence gap.
    let supported = matches!(
        settlement.realization,
        BoundaryRealization::MetadataOnlyPort(_)
            | BoundaryRealization::DirectPortReadU8(_)
            | BoundaryRealization::LinuxWriteLine(_)
            | BoundaryRealization::ClaimCompletionOnly(_)
    );
    if !supported {
        return Ok(None);
    }
    let admission = &object.emission_facts().admission;
    let calls = admission
        .calls()
        .ok_or("settlement has no admitted calls")?;
    let call = calls
        .site(occurrence.machine(), occurrence.invocation_site())
        .ok_or("settlement has no admitted site")?;
    let operation = call
        .result
        .as_ref()
        .ok_or("settlement requires a returning operation")?;
    let boundary = &call.boundary;
    let arguments = &call.arguments;
    let structural_arguments = &call.structural_arguments;
    let completion_receipts = &call.receipts;
    let declaration = calls
        .supply(*boundary)
        .ok_or("missing admitted boundary")?
        .declaration
        .as_ref();
    if *boundary != occurrence.boundary()
        || settlement.invocation_site != occurrence.invocation_site()
        || settlement.boundary != *boundary
        || admission
            .entry_facts()
            .identities
            .text(declaration.identity)
            != Some(requirement_identity)
        || !arguments.is_empty()
        || *structural_arguments != settlement.arguments
        || *completion_receipts != settlement.completion_receipts
    {
        return Err("installed D41 settlement changed its semantic operation custody");
    }
    if !settlement_completion_custody_is_exact(settlement, &admission.entry_facts().identities) {
        return Err("installed D41 settlement changed its completion custody");
    }
    let function = object
        .function_on_machine(occurrence.machine())
        .ok_or("installed D41 settlement names an absent object function")?;
    if !function.provenance.operations.contains(
        &occurrence
            .operation()
            .ok_or("settlement has no operation")?,
    ) {
        return Err("installed D41 settlement operation left its function provenance");
    }
    let port_effect = match &settlement.realization {
        BoundaryRealization::MetadataOnlyPort(realization) => Some(metadata_port_effect_custody(
            object,
            image,
            occurrence,
            settlement,
            realization,
            target,
            function,
            operation,
            declaration,
            consumed_port_effects,
        )?),
        BoundaryRealization::DirectPortReadU8(realization) => {
            direct_port_read_custody(
                object,
                image,
                occurrence,
                settlement,
                realization,
                target,
                function,
                operation,
                declaration,
            )?;
            None
        }
        BoundaryRealization::LinuxWriteLine(_) => {
            if !image_emission::linux_write_line_custody_is_exact(
                target,
                settlement,
                Some(function.bytes(object)),
            ) || function.unit_stack.is_none()
                || function.scalar_stack.is_some()
                || !matches!(operation, terminal_psi::OperationResult::Unit)
                || !declaration.result.is_unit()
            {
                return Err("installed D41 write-line custody is incomplete or substituted");
            }
            None
        }
        BoundaryRealization::ClaimCompletionOnly(_) => {
            if !settlement.scalar_arguments.is_empty()
                || !settlement.runtime_scalar_arguments.is_empty()
                || !settlement.byte_sequence_arguments.is_empty()
                || !settlement.native_result.is_unit()
                || settlement.byte_count != 0
                || !matches!(operation, terminal_psi::OperationResult::Unit)
                || !declaration.result.is_unit()
            {
                return Err("installed D41 claim-completion custody is incomplete or substituted");
            }
            None
        }
        BoundaryRealization::EmptyRunRelease
        | BoundaryRealization::RunPartition(_)
        | BoundaryRealization::RunSlice(_)
        | BoundaryRealization::ByteRun(_)
        | BoundaryRealization::ZeroedRun { .. }
        | BoundaryRealization::CoreResident(_)
        | BoundaryRealization::CoreResidentPinnedFieldMut { .. }
        | BoundaryRealization::CoreEach(_)
        | BoundaryRealization::StaticInterrupt { .. }
        | BoundaryRealization::AccessLifecycle { .. }
        | BoundaryRealization::ProgramImageRetainedSuffixStart
        | BoundaryRealization::WasmIntrinsic
        | BoundaryRealization::AlphaConsoleReadByte
        | BoundaryRealization::AlphaConsoleWriteByte
        | BoundaryRealization::AccessorScalarAccess(_)
        | BoundaryRealization::HostedExitProcessI32(_)
        | BoundaryRealization::HostedWriteByteI32(_)
        | BoundaryRealization::NearestIeeeFloatArithmetic(_) => {
            unreachable!("supported installed realizations were dispatched above")
        }
    };
    let execution = rejoin_admitted_provider_execution(
        requirement_identity,
        selected_plan,
        provider_executions,
        execution_record,
    )?;

    let expected_object_offset = function
        .text_offset
        .checked_add(settlement.code_offset)
        .ok_or("installed D41 settlement object span overflow")?;
    if installed.text_offset != expected_object_offset {
        return Err("installed D41 settlement object span is detached");
    }
    let machine_span = native_byte_span(settlement.code_offset, settlement.byte_count);
    let object_span = native_byte_span(installed.text_offset, settlement.byte_count);
    let machine_bytes = span(function.bytes(object), machine_span)?;
    let object_bytes = span(object.text_bytes(), object_span)?;
    let final_image_bytes = span(image, object_span)?;
    if machine_bytes != object_bytes || object_bytes != final_image_bytes {
        return Err("installed D41 settlement bytes changed across physical custody");
    }
    // All four in-place realizations emit direct instruction bytes with no
    // linker fixups, so any overlapping text relocation indicates tampering.
    let object_end = installed
        .text_offset
        .checked_add(settlement.byte_count)
        .ok_or("installed D41 settlement relocation span overflow")?;
    if text_relocation_overlaps(object, (installed.text_offset, object_end)) {
        return Err("installed D41 settlement unexpectedly contains a relocation");
    }

    let parent_identity = admitted_provider_settlement_identity(
        occurrence,
        requirement_identity,
        selected_plan.plan_digest(),
        target,
        execution,
        settlement,
        port_effect.as_ref(),
    )?;
    let role = BoundaryTraitSettlementRole::AdmittedProviderSettlement {
        execution,
        settlement: settlement.clone(),
        port_effect,
    };
    let parent =
        PhysicalChildParent::BoundaryTraitSettlement(crate::physical::BoundaryTraitSettlement {
            occurrence: *occurrence,
            requirement_identity: requirement_identity.to_owned(),
            selected_supply: selected_plan.plan_digest().into(),
            target,
            role,
            identity: parent_identity,
        });
    Ok(Some(placement.seal_boundary(
        parent,
        NativePhysicalOccurrence::Boundary(occurrence.identity()),
        machine_span,
        object_span,
        object_bytes,
        PhysicalRelocationDisposition::DirectInstructionBytes,
    )?))
}
