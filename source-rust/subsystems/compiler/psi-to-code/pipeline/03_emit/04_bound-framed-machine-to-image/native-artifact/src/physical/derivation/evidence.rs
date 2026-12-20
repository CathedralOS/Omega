// Drives artifact-wide physical evidence derivation across surviving boundary and operator occurrences, checking port-effect consumption and exact child-to-occurrence bijection.

use crate::NativeByteSpan;
use crate::NativeOptimizationProjection;
use crate::NativePhysicalChild;
use crate::NativePhysicalChildParts;
use crate::NativePhysicalEvidence;
use crate::NativePhysicalOccurrence;
pub(crate) use crate::NormalizedForeignCallbackRelocations;
use crate::PhysicalChildParent;
use crate::PhysicalRelocationDisposition;
use crate::digest_encoder::DomainDigestEncoder;
use crate::native_artifact::boundary_application_coverage_identity;
use crate::native_artifact::provider_execution::{
    NativeForeignLookupIndex, SelectedPlanRequirementMatch, SelectedProviderPlanIndex,
};
use crate::physical::derivation::foreign_calls::derive_normalized_foreign_child;
use crate::physical::derivation::hashing::{
    hash_callback_relocation, hash_machine_function_identity, hash_object_symbol,
    hash_relocation_origin, physical_evidence_gap_identity,
};
use crate::physical::derivation::hosted_builtins::{
    derive_hosted_builtin_child, hosted_builtin_settlement,
};
use crate::physical::derivation::internal_calls::{
    boundary_internal_call_exists, derive_boundary_internal_call_child,
};
use crate::physical::derivation::provider_settlements::derive_admitted_provider_settlement_child;
use crate::physical::identity_bytes::append_boundary_occurrence_identity;
use crate::physical::identity_bytes::append_operator_occurrence_identity;
use crate::physical::native_optimization_projection;
use crate::physical::native_physical_evidence;
use crate::physical::native_physical_evidence_gap;
use crate::physical::operator_applications::derive_operator_physical_span;
use crate::physical::optimized_boundary_occurrence;
use crate::physical::optimized_operator_occurrence;
use crate::physical::{NativePhysicalEvidenceGap, NativePhysicalEvidenceGapSubject};
use crate::{NativePhysicalEvidenceScope, NativeProviderExecution, NativeSelectedProviderPlan};
use boundary_applications::TerminalBoundaryApplicationCoverage;
use native_object::relocation_kind_tag;
use optimization_core::{
    NativeOptimizationProjectionIdentity, OptimizedBoundaryOccurrenceIdentity,
    OptimizedOperatorOccurrenceIdentity,
};
use semantic_vocabulary::InvocationSite;
use target::NativeTarget;
use target_vocabulary::CallSiteOwner;
use terminal_psi::OperationKind;
use terminal_psi::Terminator;

/// What an audit derives from an artifact's emitted bytes: no evidence for an
/// unavailable scope, complete evidence, or the gap that blocks it.
#[derive(Debug)]
pub enum NativePhysicalEvidenceDerivation {
    Unavailable,
    Complete(NativePhysicalEvidence),
    Blocked(NativePhysicalEvidenceGap),
}

impl NativePhysicalEvidenceDerivation {
    pub fn split(
        self,
    ) -> (
        Option<NativePhysicalEvidence>,
        Option<NativePhysicalEvidenceGap>,
    ) {
        match self {
            Self::Complete(evidence) => (Some(evidence), None),
            Self::Unavailable => (None, None),
            Self::Blocked(gap) => (None, Some(gap)),
        }
    }
}

pub(super) fn inline_run_execution(
    execution: Option<terminal_psi::CheckedBoundaryExecution>,
) -> bool {
    use terminal_psi::CheckedBoundaryExecution;
    matches!(
        execution,
        Some(
            CheckedBoundaryExecution::EmptyRunRelease
                | CheckedBoundaryExecution::RunPartition(_)
                | CheckedBoundaryExecution::RunSlice(_)
                | CheckedBoundaryExecution::ByteRun(_)
                | CheckedBoundaryExecution::ZeroedRun { .. }
        )
    )
}

fn blocked(subject: NativePhysicalEvidenceGapSubject) -> NativePhysicalEvidenceDerivation {
    NativePhysicalEvidenceDerivation::Blocked(native_physical_evidence_gap(
        subject,
        physical_evidence_gap_identity(&subject),
    ))
}

pub(crate) fn derive_physical_evidence(
    scope: &NativePhysicalEvidenceScope,
    terminal_artifact: terminal_codec::TerminalExecutionView<'_>,
    target: NativeTarget,
    object: &image_emission::ObjectArtifact,
    image: &[u8],
    final_image_symbol_digest: [u8; 32],
    selected_provider_plans: &[NativeSelectedProviderPlan],
    provider_executions: &[NativeProviderExecution],
    native_bindings: &native_binding_admission::RetainedNativeBindings,
    native_calling: &[calling_conventions::BoundaryCallingApplication],
    boundary_application_coverage: Option<&TerminalBoundaryApplicationCoverage>,
    originals: &crate::NativePhysicalOriginals,
    seal_digests: bool,
) -> Result<NativePhysicalEvidenceDerivation, &'static str> {
    originals.require_roster(object)?;
    derive_object_physical_evidence(
        scope,
        terminal_artifact,
        target,
        object,
        object,
        0,
        image,
        final_image_symbol_digest,
        selected_provider_plans,
        provider_executions,
        native_bindings,
        native_calling,
        boundary_application_coverage,
        originals,
        seal_digests,
    )
}

fn derive_object_physical_evidence(
    scope: &NativePhysicalEvidenceScope,
    terminal_artifact: terminal_codec::TerminalExecutionView<'_>,
    target: NativeTarget,
    object: &image_emission::ObjectArtifact,
    linked_object: &image_emission::ObjectArtifact,
    image_text_offset: usize,
    image: &[u8],
    final_image_symbol_digest: [u8; 32],
    selected_provider_plans: &[NativeSelectedProviderPlan],
    provider_executions: &[NativeProviderExecution],
    native_bindings: &native_binding_admission::RetainedNativeBindings,
    native_calling: &[calling_conventions::BoundaryCallingApplication],
    boundary_application_coverage: Option<&TerminalBoundaryApplicationCoverage>,
    originals: &crate::NativePhysicalOriginals,
    seal_digests: bool,
) -> Result<NativePhysicalEvidenceDerivation, &'static str> {
    if matches!(scope, NativePhysicalEvidenceScope::Unavailable) {
        return Ok(NativePhysicalEvidenceDerivation::Unavailable);
    }
    if let NativePhysicalEvidenceScope::ValidatedOptimizedProjection(optimized) = scope
        && let Some(publication) = optimized.fragment_publication()
    {
        publication.validate_object(object)?;
        publication.replay_foreign_call_custody(object)?;
    }
    let module = terminal_artifact.module();
    // Physical homes retain the selected record geometry from lowering. Replay
    // that selection on the original Psi before comparing a fragment's claims.
    let layouts;
    let records = if !module.layouts.target_layout_applications.is_empty()
        && let Some(profile) = object.profile()
        && let Some(facts) = profile.layout_target_facts()
    {
        if profile.native_realization() != Some(target) {
            return Err("physical result layout belongs to another native target");
        }
        let selections =
            psi_target_layouts::terminal_target_context(terminal_artifact, profile.target_name());
        layouts = psi_target_layouts::admit_target_layouts(terminal_artifact, &selections, &facts)
            .map_err(|_| "physical evidence could not admit the selected target layouts")?;
        layouts
            .geometry(terminal_artifact)
            .map_err(|_| "physical result layout belongs to another artifact")?
    } else {
        psi_target_layouts::TargetLayoutGeometry::unscoped(terminal_artifact)
    };
    let result_geometry =
        calling_conventions::terminal_layout::StructuralLayoutResolver::new(records.declarations())
            .map_err(|_| "physical result declarations have invalid identities")?;
    let boundary_application_coverage = boundary_application_coverage
        .ok_or("native physical evidence requires exact boundary-application coverage custody")?;

    let projection = match scope {
        NativePhysicalEvidenceScope::Unavailable => {
            return Ok(NativePhysicalEvidenceDerivation::Unavailable);
        }
        NativePhysicalEvidenceScope::UnoptimizedCompleteBoundaryEvidence => {
            derive_identity_projection(
                terminal_artifact.identity(),
                module,
                boundary_application_coverage,
            )?
        }
        NativePhysicalEvidenceScope::ValidatedOptimizedProjection(optimized) => {
            if optimized.projection().terminal() != terminal_artifact.identity()
                || optimized.boundary_application_coverage()
                    != &boundary_application_coverage_identity(Some(boundary_application_coverage))
                        .ok_or("physical scope lost its boundary-application coverage identity")?
            {
                return Err(
                    "optimized physical scope is detached from its Terminal or D29 coverage",
                );
            }
            optimized.projection().clone()
        }
    };
    let mut settlements = Vec::with_capacity(object.boundary_settlements().len());
    let mut settlements_strictly_increasing = true;
    for installed in object.boundary_settlements() {
        let key = (
            installed.machine,
            installed.settlement.invocation_site,
            installed.settlement.boundary,
            installed.settlement.operation_ordinal,
        );
        if let Some(&(prev_key, _)) = settlements.last()
            && key <= prev_key
        {
            settlements_strictly_increasing = false;
        }
        settlements.push((key, installed));
    }
    if !settlements.is_empty() {
        if !settlements_strictly_increasing {
            if !settlements.is_sorted_by_key(|(key, _)| *key) {
                settlements.sort_unstable_by_key(|(key, _)| *key);
            }
            if settlements.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err("native physical evidence found duplicate boundary settlements");
            }
        }
        let mut occurrence_keys: Vec<_> = projection
            .boundary_occurrences()
            .iter()
            .map(|occurrence| {
                (
                    occurrence.machine(),
                    occurrence.invocation_site(),
                    occurrence.boundary(),
                    occurrence.operation_ordinal(),
                )
            })
            .collect();
        if !occurrence_keys.is_sorted() {
            occurrence_keys.sort_unstable();
        }
        if settlements
            .iter()
            .any(|(key, _)| occurrence_keys.binary_search(key).is_err())
        {
            return Err("native physical evidence found a stale boundary settlement");
        }
    }

    let fragment_publication = match scope {
        NativePhysicalEvidenceScope::ValidatedOptimizedProjection(optimized) => {
            optimized.fragment_publication()
        }
        NativePhysicalEvidenceScope::Unavailable
        | NativePhysicalEvidenceScope::UnoptimizedCompleteBoundaryEvidence => None,
    };
    let mut foreign_calls: Vec<(_, _)> = Vec::with_capacity(object.foreign_calls().len());
    let mut foreign_calls_strictly_increasing = true;
    for foreign in object.foreign_calls() {
        let invocation_site = match foreign.owner {
            CallSiteOwner::Operation(operation) => InvocationSite::Operation(operation),
            CallSiteOwner::ExternalCompletion(edge) => InvocationSite::ExternalCompletion(edge),
            CallSiteOwner::InvokeNoNormal(_) => {
                return Err(
                    "ordinary no-normal invocation cannot carry normalized foreign custody",
                );
            }
            CallSiteOwner::Installation { .. } => {
                return Err("installation helper cannot carry normalized foreign custody");
            }
            CallSiteOwner::CleanupAction { .. } => {
                return Ok(blocked(
                    NativePhysicalEvidenceGapSubject::ForeignCallSiteOwner {
                        machine: foreign.machine,
                        owner: foreign.owner,
                    },
                ));
            }
        };
        let key = (foreign.machine, invocation_site);
        if let Some(&(prev_key, _)) = foreign_calls.last()
            && key <= prev_key
        {
            foreign_calls_strictly_increasing = false;
        }
        foreign_calls.push((key, foreign));
    }
    if !foreign_calls.is_empty() {
        if !foreign_calls_strictly_increasing {
            if !foreign_calls.is_sorted_by_key(|(key, _)| *key) {
                foreign_calls.sort_unstable_by_key(|(key, _)| *key);
            }
            if foreign_calls.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err("native physical evidence found duplicate normalized foreign calls");
            }
        }
        let mut foreign_occurrence_keys: Vec<_> = projection
            .boundary_occurrences()
            .iter()
            .map(|occurrence| (occurrence.machine(), occurrence.invocation_site()))
            .collect();
        if !foreign_occurrence_keys.is_sorted() {
            foreign_occurrence_keys.sort_unstable();
        }
        if foreign_calls
            .iter()
            .any(|(key, _)| foreign_occurrence_keys.binary_search(key).is_err())
        {
            return Err("native physical evidence found a stale normalized foreign call");
        }
    }

    let boundary_identities: Vec<_> = if projection.boundary_occurrences().is_empty() {
        Vec::new()
    } else {
        let mut identities = Vec::with_capacity(module.interfaces.boundary_machines.len());
        let mut strictly_increasing = true;
        for boundary in &module.interfaces.boundary_machines {
            let entry = (
                boundary.id,
                module
                    .identities
                    .text(boundary.identity)
                    .unwrap_or_default(),
            );
            if let Some(&(prev_id, _)) = identities.last()
                && entry.0 <= prev_id
            {
                strictly_increasing = false;
            }
            identities.push(entry);
        }
        if !strictly_increasing {
            if !identities.is_sorted_by_key(|(id, _)| *id) {
                identities.sort_by_key(|(id, _)| *id);
            }
            let mut write = 0;
            for read in 0..identities.len() {
                if write > 0 && identities[write - 1].0 == identities[read].0 {
                    identities[write - 1] = identities[read];
                } else {
                    identities[write] = identities[read];
                    write += 1;
                }
            }
            identities.truncate(write);
        }
        identities
    };
    let placement = PhysicalChildPlacement {
        projection: projection.identity(),
        image_text_offset,
        seal_digests,
    };
    let plan_index = SelectedProviderPlanIndex::new(selected_provider_plans);
    let native_index = NativeForeignLookupIndex::new(native_bindings, native_calling);
    let mut children = Vec::with_capacity(
        projection.boundary_occurrences().len() + projection.operator_occurrences().len(),
    );
    let mut consumed_port_effects = vec![false; object.port_effects().len()];
    for occurrence in projection.boundary_occurrences() {
        let key = (
            occurrence.machine(),
            occurrence.invocation_site(),
            occurrence.boundary(),
            occurrence.operation_ordinal(),
        );
        let installed = settlements
            .binary_search_by_key(&key, |(existing, _)| *existing)
            .ok()
            .map(|index| settlements[index].1);
        let foreign = foreign_calls
            .binary_search_by_key(
                &(occurrence.machine(), occurrence.invocation_site()),
                |(existing, _)| *existing,
            )
            .ok()
            .map(|index| foreign_calls[index].1);
        let internal_call = boundary_internal_call_exists(object, occurrence);
        if [installed.is_some(), foreign.is_some(), internal_call]
            .into_iter()
            .filter(|present| *present)
            .count()
            > 1
        {
            return Err("native physical evidence found two realizations for one boundary call");
        }
        let requirement = boundary_identities
            .binary_search_by_key(&occurrence.boundary(), |(id, _)| *id)
            .ok()
            .map(|index| boundary_identities[index].1)
            .ok_or("native physical evidence names an absent boundary requirement")?;
        let plan_match = plan_index.find_unique_by_requirement(requirement);
        let native = foreign.is_some_and(|foreign| {
            matches!(
                foreign.provider_execution,
                machine_code::ExternalExecutionRecord::NativeBinding(_)
                    | machine_code::ExternalExecutionRecord::FixedActivation(_)
            )
        });
        let selected_plan = if native {
            if !matches!(plan_match, SelectedPlanRequirementMatch::Absent) {
                return Err("native physical occurrence has competing checked supply");
            }
            None
        } else if installed.is_none()
            && foreign.is_none()
            && !internal_call
            && occurrence.operation().is_some()
            && matches!(plan_match, SelectedPlanRequirementMatch::Absent)
            && inline_run_execution(
                terminal_psi::find_boundary_machine(
                    &module.interfaces.boundary_machines,
                    occurrence.boundary(),
                )
                .and_then(|header| header.declaration.as_ref())
                .map(|declaration| declaration.execution),
            )
        {
            // Run intrinsics can lower inline without a provider or a call.
            // Rejoin the operation and its provenance below. Without a call
            // record this reports an evidence gap, never a physical child.
            None
        } else {
            let SelectedPlanRequirementMatch::Unique(selected) = plan_match else {
                return Err(
                    "native physical evidence cannot rejoin one exact selected provider plan",
                );
            };
            selected.validate_external_requirement_applications()?;
            Some(selected)
        };
        match (installed, foreign) {
            (Some(installed), None) => {
                let selected_plan = selected_plan
                    .ok_or("native binding cannot supply a builtin or provider-only settlement")?;
                if let Some(builtin) = hosted_builtin_settlement(&installed.settlement) {
                    children.push(derive_hosted_builtin_child(
                        builtin,
                        occurrence,
                        placement,
                        requirement,
                        selected_plan.plan_digest(),
                        target,
                        object,
                        image,
                        installed,
                    )?);
                } else if let Some(child) = derive_admitted_provider_settlement_child(
                    module,
                    object,
                    image,
                    occurrence,
                    placement,
                    requirement,
                    selected_plan,
                    provider_executions,
                    target,
                    installed,
                    &mut consumed_port_effects,
                )? {
                    children.push(child);
                } else {
                    return Ok(blocked(
                        NativePhysicalEvidenceGapSubject::UnsupportedSettlementRealization {
                            occurrence: *occurrence,
                        },
                    ));
                }
            }
            (None, Some(foreign)) => {
                let Some(child) = derive_normalized_foreign_child(
                    &result_geometry,
                    occurrence,
                    placement,
                    requirement,
                    selected_plan,
                    &native_index,
                    provider_executions,
                    target,
                    module,
                    object,
                    &foreign_calls,
                    linked_object,
                    image,
                    final_image_symbol_digest,
                    foreign,
                    fragment_publication,
                )?
                else {
                    return Ok(blocked(
                        NativePhysicalEvidenceGapSubject::UnsupportedNormalizedForeignCall {
                            occurrence: *occurrence,
                        },
                    ));
                };
                children.push(child);
            }
            (None, None) => {
                if let Some(child) = derive_boundary_internal_call_child(
                    module,
                    object,
                    image,
                    occurrence,
                    placement,
                    requirement,
                    selected_plan,
                    target,
                    fragment_publication,
                )? {
                    children.push(child);
                } else {
                    return Ok(blocked(
                        NativePhysicalEvidenceGapSubject::UnrealizedBoundaryOccurrence {
                            occurrence: *occurrence,
                        },
                    ));
                }
            }
            (Some(_), Some(_)) => {
                unreachable!("dual boundary realizations rejected above")
            }
        }
    }
    if let Some(index) = consumed_port_effects.iter().position(|consumed| !*consumed) {
        let effect = &object.port_effects()[index];
        return Ok(blocked(
            NativePhysicalEvidenceGapSubject::UnownedPortEffect {
                machine: effect.machine,
                psi_operation: effect.effect.psi_operation,
                service: effect.effect.service,
                port: effect.effect.port,
                value: effect.effect.value,
                operation_ordinal: effect.effect.operation_ordinal,
                code_offset: effect.effect.code_offset,
                byte_count: effect.effect.byte_count,
            },
        ));
    }
    let operator_occurrences = projection.operator_occurrences();
    let coverage_references = boundary_application_coverage.references();
    let coverage_realizations = boundary_application_coverage.realizations().rows();
    let index_operators = operator_occurrences.len() > 1;
    let refs_sorted = index_operators
        && coverage_references.is_sorted_by_key(|reference| reference.terminal_operation());
    let refs_order: Vec<usize> = if index_operators && !refs_sorted {
        let mut order: Vec<usize> = (0..coverage_references.len()).collect();
        order.sort_unstable_by_key(|&idx| coverage_references[idx].terminal_operation());
        order
    } else {
        Vec::new()
    };
    let reals_sorted = index_operators
        && coverage_realizations.is_sorted_by_key(|realization| realization.terminal_operation());
    let reals_order: Vec<usize> = if index_operators && !reals_sorted {
        let mut order: Vec<usize> = (0..coverage_realizations.len()).collect();
        order.sort_unstable_by_key(|&idx| coverage_realizations[idx].terminal_operation());
        order
    } else {
        Vec::new()
    };
    for occurrence in operator_occurrences {
        let operation = occurrence.operation();
        let reference = if refs_sorted {
            let pos = coverage_references
                .partition_point(|candidate| candidate.terminal_operation() < operation);
            coverage_references.get(pos).filter(|candidate| {
                candidate.terminal_operation() == operation
                    && coverage_references
                        .get(pos + 1)
                        .is_none_or(|next| next.terminal_operation() != operation)
            })
        } else if !refs_order.is_empty() {
            let pos = refs_order
                .partition_point(|&idx| coverage_references[idx].terminal_operation() < operation);
            refs_order.get(pos).and_then(|&idx| {
                let candidate = &coverage_references[idx];
                (candidate.terminal_operation() == operation
                    && refs_order.get(pos + 1).is_none_or(|&next_idx| {
                        coverage_references[next_idx].terminal_operation() != operation
                    }))
                .then_some(candidate)
            })
        } else {
            sole_match(
                coverage_references
                    .iter()
                    .filter(|candidate| candidate.terminal_operation() == operation),
            )
        }
        .ok_or("D29 physical occurrence does not rejoin one coverage reference")?;
        let realization = if reals_sorted {
            let pos = coverage_realizations
                .partition_point(|candidate| candidate.terminal_operation() < operation);
            coverage_realizations.get(pos).filter(|candidate| {
                candidate.terminal_operation() == operation
                    && coverage_realizations
                        .get(pos + 1)
                        .is_none_or(|next| next.terminal_operation() != operation)
            })
        } else if !reals_order.is_empty() {
            let pos = reals_order.partition_point(|&idx| {
                coverage_realizations[idx].terminal_operation() < operation
            });
            reals_order.get(pos).and_then(|&idx| {
                let candidate = &coverage_realizations[idx];
                (candidate.terminal_operation() == operation
                    && reals_order.get(pos + 1).is_none_or(|&next_idx| {
                        coverage_realizations[next_idx].terminal_operation() != operation
                    }))
                .then_some(candidate)
            })
        } else {
            sole_match(
                coverage_realizations
                    .iter()
                    .filter(|candidate| candidate.terminal_operation() == operation),
            )
        }
        .ok_or("D29 physical occurrence does not rejoin one realization companion")?;
        let Some(span) = derive_operator_physical_span(
            occurrence,
            realization.realization(),
            module,
            target,
            object,
            image,
            matches!(scope, NativePhysicalEvidenceScope::ValidatedOptimizedProjection(optimized)
                if optimized.fragment_publication().is_some()),
        )?
        else {
            return Ok(blocked(
                NativePhysicalEvidenceGapSubject::UnsupportedOperatorSpan {
                    occurrence: *occurrence,
                },
            ));
        };
        let parent = PhysicalChildParent::OperatorApplicationCoverage(*reference);
        let physical_occurrence = NativePhysicalOccurrence::Operator(occurrence.identity());
        children.push(placement.seal(
            parent,
            physical_occurrence,
            vec![span.machine],
            vec![span.object],
            span.object_bytes_digest,
            span.final_image_bytes_digest,
            span.relocation,
        )?);
    }
    children.sort_unstable_by_key(|child| child.occurrence());
    validate_exact_physical_children(&projection, &children)?;
    let identity = if seal_digests {
        physical_evidence_identity(projection.identity(), &children)
    } else {
        [0; 32]
    };
    let mut evidence = native_physical_evidence(projection, children, identity);
    for private in object.private_functions() {
        let Some(source) = originals.private(private.identity) else {
            return Ok(blocked(
                NativePhysicalEvidenceGapSubject::UncoveredPrivateFunction {
                    function: private.identity,
                },
            ));
        };
        if source.view().identity() != private.source_psi
            || private.body.psi() != private.source_psi
        {
            return Err("private physical source differs from the linked body namespace");
        }
        let final_text = span(
            image,
            crate::physical::native_byte_span(private.text_offset, private.body.text_bytes().len()),
        )?;
        let scope = NativePhysicalEvidenceScope::from_fragment_publication(
            source.coverage(),
            &private.body,
        )?;
        let derived = derive_object_physical_evidence(
            &scope,
            source.view(),
            target,
            &private.body,
            linked_object,
            private.text_offset,
            final_text,
            final_image_symbol_digest,
            selected_provider_plans,
            provider_executions,
            native_bindings,
            native_calling,
            Some(source.coverage()),
            originals,
            seal_digests,
        )?;
        let NativePhysicalEvidenceDerivation::Complete(body_evidence) = derived else {
            return Ok(derived);
        };
        if !body_evidence.private_functions.is_empty() {
            return Err("private object physical evidence contains a nested composition");
        }
        evidence
            .private_functions
            .push(super::super::PrivatePhysicalEvidence {
                function: private.identity,
                text_offset: private.text_offset,
                evidence: body_evidence,
            });
    }
    if seal_digests && !evidence.private_functions.is_empty() {
        let mut digest = DomainDigestEncoder::new(b"omega.native-physical-composition.blake3.v1\0");
        digest.raw(&evidence.identity);
        digest.len(evidence.private_functions.len());
        for private in &evidence.private_functions {
            hash_machine_function_identity(&mut digest, private.function);
            digest.len(private.text_offset);
            digest.raw(private.evidence.identity());
        }
        evidence.identity = digest.finish();
    }
    Ok(NativePhysicalEvidenceDerivation::Complete(evidence))
}

#[derive(Clone, Copy)]
pub(crate) struct PhysicalChildCoordinate {
    pub(crate) projection: NativeOptimizationProjectionIdentity,
    pub(crate) occurrence: NativePhysicalOccurrence,
    pub(crate) parent_role: u8, // Must match `occurrence.role_tag()` (1 = operator, 2 = boundary) so parents cannot swap roles.
}

fn validate_exact_physical_children(
    projection: &NativeOptimizationProjection,
    children: &[NativePhysicalChild],
) -> Result<(), &'static str> {
    for child in children {
        validate_physical_child_spans(child)?;
        if !child
            .parent()
            .owns_occurrence(projection.terminal(), child.occurrence())
        {
            return Err("native physical child is detached from its semantic parent occurrence");
        }
    }
    validate_exact_physical_child_coordinates(
        projection,
        children.iter().map(|child| PhysicalChildCoordinate {
            projection: child.projection(),
            occurrence: child.occurrence(),
            parent_role: child.parent().role_tag(),
        }),
    )
}

pub(crate) fn validate_exact_physical_child_coordinates(
    projection: &NativeOptimizationProjection,
    children: impl IntoIterator<Item = PhysicalChildCoordinate>,
) -> Result<(), &'static str> {
    let total_expected = projection
        .operator_occurrences()
        .len()
        .checked_add(projection.boundary_occurrences().len())
        .ok_or("native physical evidence occurrence count overflow")?;
    let mut expected = Vec::with_capacity(total_expected);
    for occurrence in projection.operator_occurrences() {
        expected.push((
            NativePhysicalOccurrence::Operator(occurrence.identity()),
            1u8,
        ));
    }
    for occurrence in projection.boundary_occurrences() {
        expected.push((
            NativePhysicalOccurrence::Boundary(occurrence.identity()),
            2u8,
        ));
    }
    expected.sort_unstable_by_key(|(occurrence, _)| *occurrence);
    if expected.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err("native physical evidence projection repeats an optimized occurrence");
    }

    let mut seen = vec![false; expected.len()];
    let mut seen_count = 0usize;
    for child in children {
        if child.projection != projection.identity() {
            return Err("native physical child is detached from its optimized projection");
        }
        let Ok(index) =
            expected.binary_search_by_key(&child.occurrence, |(occurrence, _)| *occurrence)
        else {
            return Err("native physical child swapped or substituted its semantic parent role");
        };
        if child.parent_role != child.occurrence.role_tag()
            || expected[index].1 != child.parent_role
        {
            return Err("native physical child swapped or substituted its semantic parent role");
        }
        if seen[index] {
            return Err("native physical evidence contains duplicate optimized occurrences");
        }
        seen[index] = true;
        seen_count += 1;
    }
    if seen_count != expected.len() {
        return Err("native physical evidence does not cover the exact surviving occurrence set");
    }
    Ok(())
}

fn derive_identity_projection(
    terminal: terminal_psi::TerminalPsiIdentity,
    module: &terminal_psi::TerminalModule,
    boundary_application_coverage: &TerminalBoundaryApplicationCoverage,
) -> Result<NativeOptimizationProjection, &'static str> {
    let mut operator_operations: Vec<_> = boundary_application_coverage
        .references()
        .iter()
        .map(|reference| reference.terminal_operation())
        .collect();
    operator_operations.sort_unstable();
    if operator_operations
        .windows(2)
        .any(|pair| pair[0] == pair[1])
    {
        return Err("native optimization projection contains duplicate D29 operations");
    }
    let mut operator_occurrences = Vec::with_capacity(operator_operations.len());
    let mut boundary_occurrences = Vec::new();
    for machine in &module.machines {
        let mut operation_ordinal = 0_usize;
        for block in &machine.blocks {
            for operation in &block.operations {
                if operator_operations.binary_search(&operation.id).is_ok() {
                    let identity = operator_occurrence_identity(
                        terminal,
                        machine.id,
                        operation.id,
                        operation_ordinal,
                    );
                    operator_occurrences.push(optimized_operator_occurrence(
                        terminal,
                        machine.id,
                        operation.id,
                        operation_ordinal,
                        identity,
                    ));
                }
                if let OperationKind::BoundaryCall { boundary, .. } = operation.kind {
                    let identity = boundary_occurrence_identity(
                        terminal,
                        machine.id,
                        operation.id,
                        boundary,
                        operation_ordinal,
                    );
                    boundary_occurrences.push(optimized_boundary_occurrence(
                        terminal,
                        machine.id,
                        operation.id,
                        boundary,
                        operation_ordinal,
                        identity,
                    ));
                }
                operation_ordinal = operation_ordinal
                    .checked_add(1)
                    .ok_or("native optimization projection operation ordinal overflow")?;
            }
            if let Terminator::ExternalCompletion { edge, boundary, .. } = &block.terminator {
                let site = InvocationSite::ExternalCompletion(*edge);
                let identity = boundary_occurrence_identity(
                    terminal,
                    machine.id,
                    site,
                    *boundary,
                    operation_ordinal,
                );
                boundary_occurrences.push(optimized_boundary_occurrence(
                    terminal,
                    machine.id,
                    site,
                    *boundary,
                    operation_ordinal,
                    identity,
                ));
            }
            operation_ordinal = operation_ordinal
                .checked_add(1)
                .ok_or("native optimization projection terminator ordinal overflow")?;
        }
    }
    if operator_occurrences.len() != operator_operations.len() {
        return Err("native optimization projection cannot rejoin every D29 operation");
    }
    let mut canonical = crate::physical::identity_bytes::terminal_identity_bytes(terminal);
    canonical.push(1);
    crate::codec_bytes::push_count_u64(&mut canonical, operator_occurrences.len());
    for occurrence in &operator_occurrences {
        canonical.extend_from_slice(&occurrence.identity().bytes());
    }
    canonical.push(2);
    crate::codec_bytes::push_count_u64(&mut canonical, boundary_occurrences.len());
    for occurrence in &boundary_occurrences {
        canonical.extend_from_slice(&occurrence.identity().bytes());
    }
    let identity = NativeOptimizationProjectionIdentity::from_canonical_bytes(&canonical);
    Ok(native_optimization_projection(
        terminal,
        operator_occurrences,
        boundary_occurrences,
        identity,
    ))
}

pub(crate) fn operator_occurrence_identity(
    terminal: terminal_psi::TerminalPsiIdentity,
    machine: semantic_vocabulary::MachineId,
    operation: semantic_vocabulary::OperationId,
    operation_ordinal: usize,
) -> OptimizedOperatorOccurrenceIdentity {
    let mut canonical = crate::physical::identity_bytes::terminal_identity_bytes(terminal);
    append_operator_occurrence_identity(&mut canonical, machine, operation, operation_ordinal);
    OptimizedOperatorOccurrenceIdentity::from_canonical_bytes(&canonical)
}

pub(crate) fn boundary_occurrence_identity(
    terminal: terminal_psi::TerminalPsiIdentity,
    machine: semantic_vocabulary::MachineId,
    site: impl Into<InvocationSite>,
    boundary: semantic_vocabulary::BoundaryMachineId,
    operation_ordinal: usize,
) -> OptimizedBoundaryOccurrenceIdentity {
    let mut canonical = crate::physical::identity_bytes::terminal_identity_bytes(terminal);
    append_boundary_occurrence_identity(&mut canonical, machine, site, boundary, operation_ordinal);
    OptimizedBoundaryOccurrenceIdentity::from_canonical_bytes(&canonical)
}

pub(crate) fn physical_child_identity(
    parent: &PhysicalChildParent,
    projection: NativeOptimizationProjectionIdentity,
    occurrence: NativePhysicalOccurrence,
    machine_spans: &[NativeByteSpan],
    object_spans: &[NativeByteSpan],
    final_image_spans: &[NativeByteSpan],
    machine_bytes_digest: [u8; 32],
    object_bytes_digest: [u8; 32],
    final_image_bytes_digest: [u8; 32],
    relocation: &PhysicalRelocationDisposition,
) -> [u8; 32] {
    let mut digest = DomainDigestEncoder::new(b"omega.native-physical-child.blake3.v3\0");
    digest.byte(parent.role_tag());
    digest.raw(&parent.identity());
    digest.raw(&projection.bytes());
    digest.byte(occurrence.role_tag());
    digest.raw(&occurrence.identity());
    for spans in [machine_spans, object_spans, final_image_spans] {
        digest.len(spans.len());
        for span in spans {
            digest.len(span.offset());
            digest.len(span.byte_count());
        }
    }
    digest.raw(&machine_bytes_digest);
    digest.raw(&object_bytes_digest);
    digest.raw(&final_image_bytes_digest);
    digest.byte(match *relocation {
        PhysicalRelocationDisposition::DirectInstructionBytes => 1,
        PhysicalRelocationDisposition::ResolvedInternalCall => 2,
        PhysicalRelocationDisposition::UnresolvedNormalizedForeignCall(_) => 3,
        PhysicalRelocationDisposition::UnresolvedNormalizedForeignCallImportField(_) => 4,
    });
    if let PhysicalRelocationDisposition::UnresolvedNormalizedForeignCall(relocation) = relocation {
        digest.raw(relocation.locator_identity());
        digest.raw(relocation.boundary_plan_identity());
        hash_object_symbol(&mut digest, relocation.object_symbol());
        hash_relocation_origin(&mut digest, relocation.origin());
        digest.len(relocation.offset());
        digest.len(relocation.byte_width());
        digest.raw(&relocation.addend().to_le_bytes());
        digest.byte(relocation_kind_tag(relocation.kind()));
        digest.len(relocation.callbacks().len());
        for callback in relocation.callbacks() {
            match callback {
                NormalizedForeignCallbackRelocations::X86_64Relative32 {
                    callback_function,
                    relocation,
                } => {
                    digest.byte(1);
                    hash_machine_function_identity(&mut digest, *callback_function);
                    hash_callback_relocation(&mut digest, *relocation);
                }
                NormalizedForeignCallbackRelocations::Aarch64PageAddress {
                    callback_function,
                    page,
                    page_offset,
                } => {
                    digest.byte(2);
                    hash_machine_function_identity(&mut digest, *callback_function);
                    hash_callback_relocation(&mut digest, *page);
                    hash_callback_relocation(&mut digest, *page_offset);
                }
            }
        }
        digest.raw(relocation.final_image_symbol_identity());
    }
    if let PhysicalRelocationDisposition::UnresolvedNormalizedForeignCallImportField(field) =
        relocation
    {
        digest.raw(field.locator_identity());
        digest.raw(field.boundary_plan_identity());
        digest.raw(&field.caller().get().to_le_bytes());
        crate::physical::derivation::hashing::hash_invocation_site(
            &mut digest,
            field.invocation_site(),
        );
        digest.raw(&field.boundary().get().to_le_bytes());
        digest.raw(&field.ordinal().to_le_bytes());
        digest.raw(&field.object_symbol().get().to_le_bytes());
        digest.len(field.offset());
        digest.len(field.byte_width());
        digest.raw(&field.addend().to_le_bytes());
        digest.byte(relocation_kind_tag(field.kind()));
        digest.raw(field.final_image_symbol_identity());
    }
    digest.finish()
}

fn physical_evidence_identity(
    projection: NativeOptimizationProjectionIdentity,
    children: &[NativePhysicalChild],
) -> [u8; 32] {
    let mut digest = DomainDigestEncoder::new(b"omega.native-physical-evidence.blake3.v2\0");
    digest.raw(&projection.bytes());
    digest.len(children.len());
    for child in children {
        digest.raw(child.identity());
    }
    digest.finish()
}

pub(crate) fn span(bytes: &[u8], span: NativeByteSpan) -> Result<&[u8], &'static str> {
    let end = span
        .offset()
        .checked_add(span.byte_count())
        .ok_or("native physical child byte span overflow")?;
    bytes
        .get(span.offset()..end)
        .ok_or("native physical child byte span is out of bounds")
}

pub(crate) fn ranges_overlap(
    left_start: usize,
    left_end: usize,
    right_start: usize,
    right_end: usize,
) -> bool {
    left_start < right_end && right_start < left_end
}

pub(crate) fn text_relocation_overlaps(
    object: &image_emission::ObjectArtifact,
    (start, end): (usize, usize),
) -> bool {
    object.has_text_relocation_in_range(start, end)
}

fn validate_physical_child_spans(child: &NativePhysicalChild) -> Result<(), &'static str> {
    let domains = [
        child.machine_spans(),
        child.object_spans(),
        child.final_image_spans(),
    ];
    if domains[0].is_empty() || domains.iter().any(|spans| spans.len() != domains[0].len()) {
        return Err("native physical child has inconsistent covered span inventories");
    }
    for spans in domains {
        let mut previous_end = None;
        for span in spans {
            let end = span
                .offset()
                .checked_add(span.byte_count())
                .ok_or("native physical child span end overflow")?;
            if span.byte_count() == 0
                || previous_end.is_some_and(|previous| previous >= span.offset())
            {
                return Err(
                    "native physical child spans are empty, unordered, overlapping or nonmaximal",
                );
            }
            previous_end = Some(end);
        }
    }
    if domains[0]
        .iter()
        .zip(domains[1])
        .zip(domains[2])
        .any(|((machine, object), image)| {
            machine.byte_count() != object.byte_count()
                || machine.byte_count() != image.byte_count()
        })
    {
        return Err("native physical child span lengths differ across custody domains");
    }
    Ok(())
}

/// The audit reads bytes in the object's own text slice. Its published child
/// names those bytes at their linked offset in the containing image.
#[derive(Clone, Copy)]
pub(super) struct PhysicalChildPlacement {
    pub(super) projection: NativeOptimizationProjectionIdentity,
    pub(super) image_text_offset: usize, // Linked `.text` base offset added to object-local spans (0 for the root object; private function offset when recursing).
    pub(super) seal_digests: bool, // `false` during `validate()` to skip throwaway BLAKE3 child/composition digests; `true` for explicit audits.
}

impl PhysicalChildPlacement {
    pub(super) fn seal_boundary(
        self,
        parent: PhysicalChildParent,
        occurrence: NativePhysicalOccurrence,
        machine_span: NativeByteSpan,
        object_span: NativeByteSpan,
        unchanged_bytes: &[u8],
        relocation: PhysicalRelocationDisposition,
    ) -> Result<NativePhysicalChild, &'static str> {
        let digest = if self.seal_digests {
            crate::digest_encoder::content_identity(unchanged_bytes)
        } else {
            [0; 32]
        };
        self.seal(
            parent,
            occurrence,
            vec![machine_span],
            vec![object_span],
            digest,
            digest,
            relocation,
        )
    }

    pub(super) fn seal(
        self,
        parent: PhysicalChildParent,
        occurrence: NativePhysicalOccurrence,
        machine_spans: Vec<NativeByteSpan>,
        object_spans: Vec<NativeByteSpan>,
        object_bytes_digest: [u8; 32],
        final_image_bytes_digest: [u8; 32],
        relocation: PhysicalRelocationDisposition,
    ) -> Result<NativePhysicalChild, &'static str> {
        let final_image_spans = object_spans
            .iter()
            .map(|span| {
                let offset = self
                    .image_text_offset
                    .checked_add(span.offset())
                    .ok_or("private physical image span overflow")?;
                Ok(crate::physical::native_byte_span(offset, span.byte_count()))
            })
            .collect::<Result<Vec<_>, &'static str>>()?;
        // Every derivation compares the original machine bytes with the object bytes.
        let machine_bytes_digest = object_bytes_digest;
        let identity = if self.seal_digests {
            physical_child_identity(
                &parent,
                self.projection,
                occurrence,
                &machine_spans,
                &object_spans,
                &final_image_spans,
                machine_bytes_digest,
                object_bytes_digest,
                final_image_bytes_digest,
                &relocation,
            )
        } else {
            [0; 32]
        };
        Ok(NativePhysicalChildParts {
            parent,
            projection: self.projection,
            occurrence,
            machine_spans,
            object_spans,
            final_image_spans,
            machine_bytes_digest,
            object_bytes_digest,
            final_image_bytes_digest,
            relocation,
            identity,
        }
        .into())
    }
}

pub(crate) fn sole_match<T>(mut iter: impl Iterator<Item = T>) -> Option<T> {
    let first = iter.next()?;
    if iter.next().is_some() {
        return None;
    }
    Some(first)
}
