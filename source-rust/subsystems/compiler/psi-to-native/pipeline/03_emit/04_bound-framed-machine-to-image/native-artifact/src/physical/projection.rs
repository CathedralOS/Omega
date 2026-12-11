/*
We derive the validated optimized physical evidence scope and its surviving
operator and boundary occurrence roster from an optimized abstract operation
plan and Terminal boundary-application coverage.
*/

use boundary_applications::TerminalBoundaryApplicationCoverage;
use optimization_core::{
    NativeOptimizationProjectionIdentity, OptimizationSelectionIdentity, OptimizationUnitIdentity,
    OptimizedBoundaryOccurrenceIdentity, OptimizedOperatorOccurrenceIdentity,
};
use semantic_vocabulary::OperationId;
use target_vocabulary::publication::EmissionProgramFacts;
use terminal_psi::TerminalPsiIdentity;

use super::{
    ValidatedOptimizedNativePhysicalEvidenceScope, native_optimization_projection,
    optimized_boundary_occurrence, optimized_operator_occurrence,
    validated_optimized_native_physical_evidence_scope,
};
use semantic_vocabulary::InvocationSite;

const OPTIMIZED_SCOPE_IDENTITY_DOMAIN: &[u8] =
    b"omega.native-artifact.validated-optimized-physical-scope.blake3.v2\0";

#[derive(Clone, Copy)]
struct ValidatedProjectionCoordinates {
    terminal: TerminalPsiIdentity,
    selection: OptimizationSelectionIdentity,
    final_unit: OptimizationUnitIdentity,
}

#[derive(Clone, Copy)]
struct D29ReferenceCoordinate {
    terminal: TerminalPsiIdentity,
    operation: OperationId,
}

pub(crate) fn derive_validated_optimization_scope(
    final_plan: &EmissionProgramFacts,
    terminal: TerminalPsiIdentity,
    selection: OptimizationSelectionIdentity,
    final_unit: OptimizationUnitIdentity,
    boundary_application_coverage: &TerminalBoundaryApplicationCoverage,
    boundary_application_coverage_identity: [u8; 32],
) -> Result<ValidatedOptimizedNativePhysicalEvidenceScope, &'static str> {
    boundary_application_coverage
        .validate_for_terminal(terminal)
        .map_err(|_| "optimized physical scope has invalid D29 coverage")?;
    let references = boundary_application_coverage
        .references()
        .iter()
        .map(|reference| D29ReferenceCoordinate {
            terminal: reference.terminal(),
            operation: reference.terminal_operation(),
        });
    derive_optimized_scope_iter(
        ValidatedProjectionCoordinates {
            terminal,
            selection,
            final_unit,
        },
        final_plan,
        references,
        boundary_application_coverage_identity,
    )
}

#[cfg(test)]
fn derive_optimized_scope(
    authority: ValidatedProjectionCoordinates,
    final_plan: &EmissionProgramFacts,
    d29_references: &[D29ReferenceCoordinate],
    boundary_application_coverage_identity: [u8; 32],
) -> Result<ValidatedOptimizedNativePhysicalEvidenceScope, &'static str> {
    derive_optimized_scope_iter(
        authority,
        final_plan,
        d29_references.iter().copied(),
        boundary_application_coverage_identity,
    )
}

fn derive_optimized_scope_iter(
    authority: ValidatedProjectionCoordinates,
    final_plan: &EmissionProgramFacts,
    d29_references: impl ExactSizeIterator<Item = D29ReferenceCoordinate>,
    boundary_application_coverage_identity: [u8; 32],
) -> Result<ValidatedOptimizedNativePhysicalEvidenceScope, &'static str> {
    if final_plan.psi != authority.terminal {
        return Err("optimized physical scope is detached from its validated Terminal identity");
    }

    let mut d29_operations = Vec::with_capacity(d29_references.len());
    for reference in d29_references {
        if reference.terminal != authority.terminal {
            return Err("optimized physical scope contains a detached D29 reference");
        }
        d29_operations.push(reference.operation);
    }
    d29_operations.sort_unstable();
    if d29_operations.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err("optimized physical scope contains duplicate D29 references");
    }

    // Ordinary operation numbers belong to their machine. D29 demands have a
    // stricter module-wide unique-source contract, established by Terminal
    // admission; keep that constraint when deriving surviving occurrences.
    let total_occurrences = final_plan
        .functions
        .iter()
        .map(|function| function.source_occurrences.len())
        .sum();
    let mut final_operations = Vec::with_capacity(total_occurrences);
    let mut surviving_d29 = vec![false; d29_operations.len()];
    for function in &final_plan.functions {
        for operation in function.source_occurrences.iter() {
            let Some(psi_operation) = operation.operation else {
                continue;
            };
            final_operations.push((function.machine, psi_operation));
            if let Ok(ordinal) = d29_operations.binary_search(&psi_operation) {
                if surviving_d29[ordinal] {
                    return Err("optimized physical scope repeats a surviving D29 operation");
                }
                surviving_d29[ordinal] = true;
            }
        }
    }
    final_operations.sort_unstable();
    if final_operations.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err("optimized physical scope contains duplicate final operation identities");
    }

    let mut operator_occurrences = Vec::new();
    let mut boundary_occurrences = Vec::new();
    for function in &final_plan.functions {
        for (operation_ordinal, operation) in function.source_occurrences.iter().enumerate() {
            if let Some(psi_operation) = operation.operation
                && d29_operations.binary_search(&psi_operation).is_ok()
            {
                let identity = optimized_operator_occurrence_identity(
                    authority,
                    function.machine,
                    psi_operation,
                    operation_ordinal,
                );
                operator_occurrences.push(optimized_operator_occurrence(
                    authority.terminal,
                    function.machine,
                    psi_operation,
                    operation_ordinal,
                    identity,
                ));
            }
            let invocation = operation.boundary;
            if let Some((boundary, site)) = invocation {
                let identity = optimized_boundary_occurrence_identity(
                    authority,
                    function.machine,
                    site,
                    boundary,
                    operation_ordinal,
                );
                boundary_occurrences.push(optimized_boundary_occurrence(
                    authority.terminal,
                    function.machine,
                    site,
                    boundary,
                    operation_ordinal,
                    identity,
                ));
            }
        }
    }

    let projection_identity = optimized_projection_identity(
        authority,
        boundary_application_coverage_identity,
        &operator_occurrences,
        &boundary_occurrences,
    );
    let projection = native_optimization_projection(
        authority.terminal,
        operator_occurrences,
        boundary_occurrences,
        projection_identity,
    );
    let scope_identity = optimized_scope_identity(
        authority,
        boundary_application_coverage_identity,
        projection_identity,
    );
    Ok(validated_optimized_native_physical_evidence_scope(
        authority.selection,
        authority.final_unit,
        boundary_application_coverage_identity,
        projection,
        scope_identity,
    ))
}

fn optimized_projection_identity(
    authority: ValidatedProjectionCoordinates,
    boundary_application_coverage: [u8; 32],
    operator_occurrences: &[super::OptimizedOperatorOccurrence],
    boundary_occurrences: &[super::OptimizedBoundaryOccurrence],
) -> NativeOptimizationProjectionIdentity {
    let mut canonical = validated_authority_bytes(authority);
    canonical.extend_from_slice(&boundary_application_coverage);
    canonical.push(1);
    crate::codec_bytes::push_count_u64(&mut canonical, operator_occurrences.len());
    for occurrence in operator_occurrences {
        canonical.extend_from_slice(&occurrence.identity().bytes());
    }
    canonical.push(2);
    crate::codec_bytes::push_count_u64(&mut canonical, boundary_occurrences.len());
    for occurrence in boundary_occurrences {
        canonical.extend_from_slice(&occurrence.identity().bytes());
    }
    NativeOptimizationProjectionIdentity::from_canonical_bytes(&canonical)
}

fn optimized_scope_identity(
    authority: ValidatedProjectionCoordinates,
    boundary_application_coverage: [u8; 32],
    projection: NativeOptimizationProjectionIdentity,
) -> [u8; 32] {
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(OPTIMIZED_SCOPE_IDENTITY_DOMAIN);
    digest.raw(&validated_authority_bytes(authority));
    digest.raw(&boundary_application_coverage);
    digest.raw(&projection.bytes());
    digest.finish()
}

fn optimized_operator_occurrence_identity(
    authority: ValidatedProjectionCoordinates,
    machine: semantic_vocabulary::MachineId,
    operation: OperationId,
    operation_ordinal: usize,
) -> OptimizedOperatorOccurrenceIdentity {
    let mut canonical = validated_authority_bytes(authority);
    super::identity_bytes::append_operator_occurrence_identity(
        &mut canonical,
        machine,
        operation,
        operation_ordinal,
    );
    OptimizedOperatorOccurrenceIdentity::from_canonical_bytes(&canonical)
}

fn optimized_boundary_occurrence_identity(
    authority: ValidatedProjectionCoordinates,
    machine: semantic_vocabulary::MachineId,
    site: impl Into<InvocationSite>,
    boundary: semantic_vocabulary::BoundaryMachineId,
    operation_ordinal: usize,
) -> OptimizedBoundaryOccurrenceIdentity {
    let mut canonical = validated_authority_bytes(authority);
    super::identity_bytes::append_boundary_occurrence_identity(
        &mut canonical,
        machine,
        site,
        boundary,
        operation_ordinal,
    );
    OptimizedBoundaryOccurrenceIdentity::from_canonical_bytes(&canonical)
}

fn validated_authority_bytes(authority: ValidatedProjectionCoordinates) -> Vec<u8> {
    let mut canonical = Vec::with_capacity(104);
    canonical.extend_from_slice(&super::identity_bytes::terminal_identity_bytes(
        authority.terminal,
    ));
    canonical.extend_from_slice(&authority.selection.bytes());
    canonical.extend_from_slice(&authority.final_unit.bytes());
    canonical
}

#[cfg(test)]
mod tests;
