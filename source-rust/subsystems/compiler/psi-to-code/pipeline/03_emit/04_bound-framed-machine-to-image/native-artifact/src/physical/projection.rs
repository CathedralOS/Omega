// Support module for `physical`: derives the validated optimized physical evidence scope and its surviving operator and boundary occurrence rosters from emission facts and D29 coverage.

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
    if d29_operations.len() > 1 {
        if !d29_operations.is_sorted() {
            d29_operations.sort_unstable();
        }
        if d29_operations.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("optimized physical scope contains duplicate D29 references");
        }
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
    let mut operator_occurrences = Vec::with_capacity(d29_operations.len());
    let mut boundary_occurrences = Vec::new();
    // Reuse one scratch buffer prefixed with the authority bytes, truncating
    // back to `authority_len` per occurrence to avoid per-row heap allocations.
    let mut occurrence_scratch = validated_authority_bytes(authority);
    let authority_len = occurrence_scratch.len();
    let has_d29 = !d29_operations.is_empty();
    for function in &final_plan.functions {
        for (operation_ordinal, operation) in function.source_occurrences.iter().enumerate() {
            if let Some(psi_operation) = operation.operation {
                final_operations.push((function.machine, psi_operation));
                if has_d29 && let Ok(ordinal) = d29_operations.binary_search(&psi_operation) {
                    if surviving_d29[ordinal] {
                        return Err("optimized physical scope repeats a surviving D29 operation");
                    }
                    surviving_d29[ordinal] = true;
                    occurrence_scratch.truncate(authority_len);
                    super::identity_bytes::append_operator_occurrence_identity(
                        &mut occurrence_scratch,
                        function.machine,
                        psi_operation,
                        operation_ordinal,
                    );
                    let identity = OptimizedOperatorOccurrenceIdentity::from_canonical_bytes(
                        &occurrence_scratch,
                    );
                    operator_occurrences.push(optimized_operator_occurrence(
                        authority.terminal,
                        function.machine,
                        psi_operation,
                        operation_ordinal,
                        identity,
                    ));
                }
            }
            if let Some((boundary, site)) = operation.boundary {
                occurrence_scratch.truncate(authority_len);
                super::identity_bytes::append_boundary_occurrence_identity(
                    &mut occurrence_scratch,
                    function.machine,
                    site,
                    boundary,
                    operation_ordinal,
                );
                let identity =
                    OptimizedBoundaryOccurrenceIdentity::from_canonical_bytes(&occurrence_scratch);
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
    if final_operations.len() > 1 {
        if !final_operations.is_sorted() {
            final_operations.sort_unstable();
        }
        if final_operations.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("optimized physical scope contains duplicate final operation identities");
        }
    }

    occurrence_scratch.truncate(authority_len);
    let projection_identity = optimized_projection_identity(
        &occurrence_scratch,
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
        &occurrence_scratch,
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
    authority_bytes: &[u8],
    boundary_application_coverage: [u8; 32],
    operator_occurrences: &[super::OptimizedOperatorOccurrence],
    boundary_occurrences: &[super::OptimizedBoundaryOccurrence],
) -> NativeOptimizationProjectionIdentity {
    let capacity = authority_bytes.len()
        + 32
        + 1
        + 8
        + operator_occurrences.len() * 32
        + 1
        + 8
        + boundary_occurrences.len() * 32;
    let mut canonical = Vec::with_capacity(capacity);
    canonical.extend_from_slice(authority_bytes);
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
    authority_bytes: &[u8],
    boundary_application_coverage: [u8; 32],
    projection: NativeOptimizationProjectionIdentity,
) -> [u8; 32] {
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(OPTIMIZED_SCOPE_IDENTITY_DOMAIN);
    digest.raw(authority_bytes);
    digest.raw(&boundary_application_coverage);
    digest.raw(&projection.bytes());
    digest.finish()
}

fn validated_authority_bytes(authority: ValidatedProjectionCoordinates) -> Vec<u8> {
    let mut canonical = Vec::with_capacity(136);
    canonical.extend_from_slice(&super::identity_bytes::terminal_identity_bytes(
        authority.terminal,
    ));
    canonical.extend_from_slice(&authority.selection.bytes());
    canonical.extend_from_slice(&authority.final_unit.bytes());
    canonical
}

#[cfg(test)]
mod tests;
