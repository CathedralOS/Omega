// Derives physical evidence for selected boundary calls realized as resolved internal calls, rejoining call-stack custody and fragment call origins against installed provider conformances.

use crate::BoundaryInternalCallCustody;
use crate::BoundaryTraitSettlementRole;
use crate::NativePhysicalChild;
use crate::NativePhysicalOccurrence;
use crate::NativeSelectedProviderPlan;
use crate::OptimizedBoundaryOccurrence;
use crate::PhysicalChildParent;
use crate::PhysicalRelocationDisposition;
use crate::physical::derivation::evidence::PhysicalChildPlacement;
use crate::physical::derivation::evidence::span;
use crate::physical::derivation::evidence::text_relocation_overlaps;
use crate::physical::derivation::settlement_identity::installed_provider_internal_call_identity;
use crate::physical::fragment_publication::FragmentPublicationBinding;
use crate::physical::native_byte_span;
use crate::physical::operator_applications::fragment_call::validate_object_destination;
use machine_code::SemanticCodeSite;
use semantic_vocabulary::{InvocationSite, MachineId};
use target::{Architecture, NativeTarget};
use target_vocabulary::CallSiteOwner;

enum InternalCallRow<'artifact> {
    Unit(&'artifact image_emission::ObjectUnitCallStack),
    Scalar(&'artifact image_emission::ObjectScalarCallStack),
}

fn rejoin_call_custody<'publication>(
    publication: &'publication FragmentPublicationBinding,
    occurrence: &OptimizedBoundaryOccurrence,
    callee: MachineId,
    field_offset: usize,
) -> Result<&'publication target_vocabulary::LegalizedScalarCall, &'static str> {
    let owner = CallSiteOwner::from(occurrence.invocation_site());
    let function = publication
        .call_origins()
        .function(occurrence.machine())
        .ok_or("selected boundary internal call lacks one selected caller")?;
    let mut records = function.calls.iter().filter(|record| record.owner == owner);
    let (Some(record), None) = (records.next(), records.next()) else {
        return Err("selected boundary internal call has no unique retained origin");
    };
    let instruction = record
        .occurrence
        .as_ref()
        .ok_or("selected boundary internal call lacks its selected instruction")?;
    let retains_owner = match occurrence.invocation_site() {
        semantic_vocabulary::InvocationSite::Operation(operation) => {
            instruction.operations.contains(&operation)
        }
        semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
        | semantic_vocabulary::InvocationSite::InvokeNoNormal(edge) => {
            instruction.edges.contains(&edge)
        }
        InvocationSite::Cleanup { .. } => {
            return Err("owned module cleanup cannot carry selected boundary call custody");
        }
    };
    if record.call.target.machine() != Some(callee)
        || instruction.callee != Some(callee)
        || !retains_owner
    {
        return Err("selected boundary internal call changed its selected owner or callee");
    }
    let mut resolutions = publication
        .text_section()
        .resolved_internal_machine_calls
        .iter()
        .filter(|resolution| {
            resolution.caller == occurrence.machine() && resolution.owner == owner
        });
    let (Some(resolution), None) = (resolutions.next(), resolutions.next()) else {
        return Err("selected boundary internal call lacks one placed resolution");
    };
    if resolution.instruction != record.instruction
        || resolution.block != instruction.block
        || resolution.callee != callee
        || usize::try_from(resolution.field_section_offset) != Ok(field_offset)
    {
        return Err("selected boundary internal call changed its placed occurrence or callee");
    }
    Ok(&record.call)
}

impl InternalCallRow<'_> {
    fn owner(&self) -> CallSiteOwner {
        match self {
            Self::Unit(call) => call.owner,
            Self::Scalar(call) => call.owner,
        }
    }

    fn target(&self) -> semantic_vocabulary::MachineId {
        match self {
            Self::Unit(call) => call.target,
            Self::Scalar(call) => call.target,
        }
    }

    fn text_offset(&self) -> usize {
        match self {
            Self::Unit(call) => call.text_offset,
            Self::Scalar(call) => call.text_offset,
        }
    }
}

pub(crate) fn boundary_internal_call_exists(
    object: &image_emission::ObjectArtifact,
    occurrence: &OptimizedBoundaryOccurrence,
) -> bool {
    if matches!(occurrence.invocation_site(), InvocationSite::Cleanup { .. }) {
        return false;
    }
    let invocation_owner = CallSiteOwner::from(occurrence.invocation_site());
    object
        .function_on_machine(occurrence.machine())
        .is_some_and(|function| {
            function
                .unit_call_stacks
                .iter()
                .map(|call| call.owner)
                .chain(function.scalar_call_stacks.iter().map(|call| call.owner))
                .any(|owner| owner == invocation_owner)
        })
}

pub(in crate::physical) fn inline_run_origin(
    program: &target_vocabulary::publication::EmissionProgramFacts,
    occurrence: &OptimizedBoundaryOccurrence,
) -> Result<(semantic_vocabulary::MachineId, InvocationSite), &'static str> {
    let row = program
        .functions
        .iter()
        .find(|function| function.machine == occurrence.machine())
        .and_then(|function| {
            function
                .source_occurrences
                .get(occurrence.operation_ordinal())
        })
        .ok_or("inline run has no emitted source occurrence")?;
    let Some((boundary, machine, site @ InvocationSite::Operation(_))) = row.admitted_boundary
    else {
        return Err("inline run does not originate at a boundary operation");
    };
    if row.operation != occurrence.operation() || boundary != occurrence.boundary() {
        return Err("inline run changed its emitted operation or boundary");
    }
    Ok((machine, site))
}

pub(super) fn derive_boundary_internal_call_child(
    object: &image_emission::ObjectArtifact,
    image: &[u8],
    occurrence: &OptimizedBoundaryOccurrence,
    placement: PhysicalChildPlacement,
    requirement_identity: &str,
    plan: Option<&NativeSelectedProviderPlan>,
    target: NativeTarget,
    fragment_publication: Option<&FragmentPublicationBinding>,
    optimized_inline_run: bool,
) -> Result<Option<NativePhysicalChild>, &'static str> {
    let admission = &object.emission_facts().admission;
    let admitted_calls = admission.calls().ok_or("missing admitted provider calls")?;
    // A compiler-owned inline run emits no call. Only its original
    // invocation is admitted. An actual provider call must still rejoin
    // the emitted site and all of its custody below.
    let (machine, site) = if optimized_inline_run {
        inline_run_origin(&object.emission_facts().program, occurrence)?
    } else {
        (occurrence.machine(), occurrence.invocation_site())
    };
    let call = admitted_calls
        .site(machine, site)
        .ok_or("selected boundary has no admitted invocation")?;
    let boundary = &call.boundary;
    let completion_receipts = call.receipts.as_slice();
    let semantic_site = match occurrence.invocation_site() {
        InvocationSite::InvokeNoNormal(_) | InvocationSite::Cleanup { .. } => {
            return Err("invocation cannot acquire boundary selection authority");
        }
        InvocationSite::Operation(operation) => SemanticCodeSite::Operation(operation),
        InvocationSite::ExternalCompletion(edge) => SemanticCodeSite::Edge(edge),
    };
    if *boundary != occurrence.boundary() {
        return Err("selected boundary internal call changed its boundary");
    }
    let function = object
        .function_on_machine(occurrence.machine())
        .ok_or("selected boundary internal call names an absent object function")?;
    let retains_owner = match occurrence.invocation_site() {
        InvocationSite::Operation(operation) => function.provenance.operations.contains(&operation),
        InvocationSite::ExternalCompletion(edge) | InvocationSite::InvokeNoNormal(edge) => {
            function.provenance.edges.contains(&edge)
        }
        InvocationSite::Cleanup { .. } => false,
    };
    if !retains_owner {
        return Err("selected boundary internal call left its function provenance");
    }
    let mut calls = function
        .unit_call_stacks
        .iter()
        .map(InternalCallRow::Unit)
        .chain(
            function
                .scalar_call_stacks
                .iter()
                .map(InternalCallRow::Scalar),
        )
        .filter(|call| call.owner() == CallSiteOwner::from(occurrence.invocation_site()));
    let Some(call) = calls.next() else {
        return Ok(None);
    };
    let plan = plan.ok_or("selected boundary internal call lacks a provider plan")?;
    if calls.next().is_some() {
        return Err("selected boundary internal call rejoins duplicate call custody");
    }
    let record = rejoin_call_custody(
        fragment_publication.ok_or("selected boundary internal call lacks fragment custody")?,
        occurrence,
        call.target(),
        call.text_offset(),
    )?;
    if record.claim_transfers.len() != completion_receipts.len()
        || !record
            .claim_transfers
            .iter()
            .zip(completion_receipts)
            .all(|(transfer, receipt)| {
                transfer.claim == receipt.claim
                    && transfer.argument_index == receipt.argument_index
                    && transfer.path == receipt.path
            })
    {
        return Err("selected boundary internal call changed its completion transfers");
    }

    let target_vocabulary::NativeCallOrigin::InstalledProvider {
        boundary: selected_boundary,
        provider,
        completion_receipts: retained_receipts,
        ..
    } = &record.source
    else {
        return Err("installed provider internal call lost its exact selected origin");
    };
    if selected_boundary != boundary
        || provider.boundary != *boundary
        || provider.candidate != call.target()
        || retained_receipts != completion_receipts
    {
        return Err("installed provider internal call changed its selection or completion custody");
    }
    let mut conformances = admitted_calls
        .operations
        .candidates
        .iter()
        .filter(|conformance| *conformance == provider);
    let (Some(conformance), None) = (conformances.next(), conformances.next()) else {
        return Err("installed provider internal call cannot rejoin one provider conformance");
    };
    if admission
        .entry_facts()
        .identities
        .text(conformance.requirement_identity)
        != Some(requirement_identity)
    {
        return Err("installed provider internal call changed its requirement");
    }
    let callee = object
        .function_on_machine(call.target())
        .ok_or("selected boundary internal call names an absent object callee")?;
    let call_field_offset = call.text_offset();
    // On x86-64 `call_field_offset` points at the 4-byte rel32 displacement immediately after the
    // 1-byte `0xe8` opcode; on AArch64 it points directly at the 4-byte `bl` instruction.
    let opcode = match target.architecture {
        Architecture::X86_64 => call_field_offset.checked_sub(1),
        Architecture::Aarch64 => Some(call_field_offset),
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    }
    .ok_or("selected boundary internal call opcode offset underflow")?;
    let end = call_field_offset
        .checked_add(4)
        .ok_or("selected boundary internal call extent overflow")?;
    let bytes = object
        .text_bytes()
        .get(opcode..end)
        .ok_or("selected boundary internal call is outside object text")?;
    validate_object_destination(target.architecture, opcode, bytes, callee, object)?;
    let mut attribution = object
        .semantic_code_attribution_for_ordinal(function.machine, occurrence.operation_ordinal())
        .iter()
        .filter(|row| {
            row.attribution.site == semantic_site
                && row.text_offset <= opcode
                && row
                    .text_offset
                    .checked_add(row.attribution.byte_count)
                    .is_some_and(|limit| end <= limit)
        });
    let interval = attribution
        .next()
        .ok_or("selected boundary internal call lacks its exact semantic interval")?;
    if attribution.next().is_some()
        || function
            .text_offset
            .checked_add(interval.attribution.code_offset)
            != Some(interval.text_offset)
        || text_relocation_overlaps(object, (opcode, end))
    {
        return Err("selected boundary internal call has ambiguous attribution or a relocation");
    }
    let machine_span = native_byte_span(
        interval.attribution.code_offset,
        interval.attribution.byte_count,
    );
    let object_span = native_byte_span(interval.text_offset, interval.attribution.byte_count);
    let machine_bytes = span(function.bytes(object), machine_span)?;
    let object_bytes = span(object.text_bytes(), object_span)?;
    let final_image_bytes = span(image, object_span)?;
    if machine_bytes != object_bytes || object_bytes != final_image_bytes {
        return Err("selected boundary internal call bytes changed across physical custody");
    }

    let custody = match call {
        InternalCallRow::Unit(call) => BoundaryInternalCallCustody::Unit {
            owner: call.owner,
            target: call.target,
            call_field_offset: call.text_offset,
            active_frame_bytes: call.active_frame_bytes,
            transient_bytes: call.transient_bytes,
            caller_live_bytes: call.caller_live_bytes,
        },
        InternalCallRow::Scalar(call) => BoundaryInternalCallCustody::Scalar {
            owner: call.owner,
            target: call.target,
            call_field_offset: call.text_offset,
            caller_live_bytes: call.caller_live_bytes,
        },
    };
    let parent = {
        let provider_declaration = admission
            .entry_facts()
            .identities
            .text(conformance.provider_declaration.identity())
            .ok_or("installed provider physical identity lost its choosing declaration")?;
        let parent_identity = installed_provider_internal_call_identity(
            occurrence,
            requirement_identity,
            plan.plan_digest(),
            target,
            *boundary,
            provider_declaration,
            admission
                .entry_facts()
                .identities
                .text(conformance.provider_identity)
                .unwrap_or_default(),
            admission
                .entry_facts()
                .identities
                .text(conformance.candidate_identity)
                .unwrap_or_default(),
            &custody,
        );
        let role = BoundaryTraitSettlementRole::InstalledProviderInternalCall {
            boundary: *boundary,
            provider_declaration: provider_declaration.into(),
            provider_identity: admission
                .entry_facts()
                .identities
                .text(conformance.provider_identity)
                .unwrap_or_default()
                .into(),
            candidate_identity: admission
                .entry_facts()
                .identities
                .text(conformance.candidate_identity)
                .unwrap_or_default()
                .into(),
            call: custody,
        };
        PhysicalChildParent::BoundaryTraitSettlement(crate::physical::BoundaryTraitSettlement {
            occurrence: *occurrence,
            requirement_identity: requirement_identity.into(),
            selected_supply: plan.plan_digest().into(),
            target,
            role,
            identity: parent_identity,
        })
    };
    Ok(Some(placement.seal_boundary(
        parent,
        NativePhysicalOccurrence::Boundary(occurrence.identity()),
        machine_span,
        object_span,
        object_bytes,
        PhysicalRelocationDisposition::ResolvedInternalCall,
    )?))
}
