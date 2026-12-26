// Unit tests for `projection`: verifies survivor filtering, machine-local vs module-wide D29 uniqueness, and rejection of duplicate or detached inputs.

use super::{D29ReferenceCoordinate, ValidatedProjectionCoordinates, derive_optimized_scope};
use operation_operands::values::AbstractFunctionResult;
use optimization_core::{OptimizationSelectionIdentity, OptimizationUnitIdentity};
use semantic_vocabulary::{BoundaryMachineId, InvocationSite, MachineId, OperationId};
use target_vocabulary::publication::{
    EmissionFunctionFacts, EmissionOperationProvenance, EmissionProgramFacts,
};
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

fn terminal(marker: u8) -> TerminalPsiIdentity {
    TerminalPsiIdentity {
        vocabulary_marker: VocabularyMarker::CURRENT,
        program_fingerprint: SemanticFingerprint::from_bytes([marker; 32]),
    }
}

fn authority(terminal: TerminalPsiIdentity) -> ValidatedProjectionCoordinates {
    ValidatedProjectionCoordinates {
        terminal,
        selection: OptimizationSelectionIdentity::from_bytes([7; 32]),
        final_unit: OptimizationUnitIdentity::from_canonical_bytes(b"final unit"),
    }
}

fn operation(value: u64) -> OperationId {
    OperationId::new(value).expect("nonzero operation")
}

fn final_plan(terminal: TerminalPsiIdentity) -> EmissionProgramFacts {
    let machine = MachineId::new(1).unwrap();
    EmissionProgramFacts {
        psi: terminal,
        entry: machine,
        functions: vec![EmissionFunctionFacts {
            machine,
            attachment: None,
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            result: AbstractFunctionResult::Unit,
            entry_claims: Vec::new(),
            source_occurrences: vec![
                EmissionOperationProvenance {
                    operation: Some(operation(10)),
                    admitted_boundary: None,
                },
                EmissionOperationProvenance {
                    operation: Some(operation(11)),
                    admitted_boundary: Some((
                        BoundaryMachineId::new(30).unwrap(),
                        machine,
                        InvocationSite::Operation(operation(11)),
                    )),
                },
                EmissionOperationProvenance {
                    operation: None,
                    admitted_boundary: None,
                },
            ],
            descriptors: Vec::new(),
            primitive_locals: Vec::new(),
            scalar_call_results: Vec::new(),
            ram_obligations: Vec::new(),
        }],
    }
}

#[test]
fn optimized_projection_requires_children_only_for_final_survivors() {
    let psi = terminal(1);
    let references = [
        D29ReferenceCoordinate {
            terminal: psi,
            operation: operation(10),
        },
        D29ReferenceCoordinate {
            terminal: psi,
            operation: operation(12),
        },
    ];
    let scope = derive_optimized_scope(authority(psi), &final_plan(psi), &references, [7; 32])
        .expect("validated final survivor projection");

    assert_eq!(scope.projection().operator_occurrences().len(), 1);
    assert_eq!(
        scope.projection().operator_occurrences()[0].operation(),
        operation(10)
    );
    assert_eq!(
        scope.projection().operator_occurrences()[0].operation_ordinal(),
        0
    );
    assert_eq!(scope.projection().boundary_occurrences().len(), 1);
    assert_eq!(
        scope.projection().boundary_occurrences()[0].operation(),
        Some(operation(11))
    );
    assert_eq!(
        scope.projection().boundary_occurrences()[0].operation_ordinal(),
        1
    );
}

#[test]
fn optimized_occurrence_identity_binds_validation_and_final_unit() {
    let psi = terminal(1);
    let references = [D29ReferenceCoordinate {
        terminal: psi,
        operation: operation(10),
    }];
    let baseline =
        derive_optimized_scope(authority(psi), &final_plan(psi), &references, [7; 32]).unwrap();
    let mut changed_authority = authority(psi);
    changed_authority.final_unit =
        OptimizationUnitIdentity::from_canonical_bytes(b"different final unit");
    let changed =
        derive_optimized_scope(changed_authority, &final_plan(psi), &references, [7; 32]).unwrap();

    assert_ne!(
        baseline.projection().operator_occurrences()[0].identity(),
        changed.projection().operator_occurrences()[0].identity(),
    );
    assert_ne!(baseline.identity(), changed.identity());
}

#[test]
fn optimized_projection_scopes_ordinary_operation_numbers_to_their_machine() {
    let psi = terminal(1);
    let mut plan = final_plan(psi);
    let mut second = plan.functions[0].clone();
    second.machine = MachineId::new(2).unwrap();
    plan.functions.push(second);
    let scope = derive_optimized_scope(authority(psi), &plan, &[], [7; 32])
        .expect("distinct machines may reuse ordinary operation numbers");
    let boundaries = scope.projection().boundary_occurrences();
    assert_eq!(boundaries.len(), 2);
    assert_eq!(boundaries[0].operation(), boundaries[1].operation());
    assert_ne!(boundaries[0].machine(), boundaries[1].machine());
    assert_ne!(boundaries[0].identity(), boundaries[1].identity());
}

#[test]
fn optimized_projection_rejects_duplicate_operations_in_one_machine() {
    let psi = terminal(1);
    let mut plan = final_plan(psi);
    let duplicate = plan.functions[0].source_occurrences[0];
    plan.functions[0].source_occurrences.push(duplicate);
    assert_eq!(
        derive_optimized_scope(authority(psi), &plan, &[], [7; 32]).unwrap_err(),
        "optimized physical scope contains duplicate final operation identities",
    );
}

#[test]
fn optimized_projection_retains_unique_d29_source_among_machine_local_operations() {
    let psi = terminal(1);
    let mut plan = final_plan(psi);
    let mut second = plan.functions[0].clone();
    second.machine = MachineId::new(2).unwrap();
    second.source_occurrences[0].operation = Some(operation(12));
    plan.functions.push(second);
    let references = [D29ReferenceCoordinate {
        terminal: psi,
        operation: operation(12),
    }];
    let scope = derive_optimized_scope(authority(psi), &plan, &references, [7; 32])
        .expect("unique D29 source survives alongside reused ordinary numbers");
    let operators = scope.projection().operator_occurrences();
    assert_eq!(operators.len(), 1);
    assert_eq!(operators[0].machine(), MachineId::new(2).unwrap());
    assert_eq!(operators[0].operation(), operation(12));
    assert_eq!(operators[0].operation_ordinal(), 0);
}

#[test]
fn optimized_projection_rejects_ambiguous_d29_sources_across_machines() {
    let psi = terminal(1);
    let mut plan = final_plan(psi);
    let mut second = plan.functions[0].clone();
    second.machine = MachineId::new(2).unwrap();
    plan.functions.push(second);
    let references = [D29ReferenceCoordinate {
        terminal: psi,
        operation: operation(10),
    }];
    assert_eq!(
        derive_optimized_scope(authority(psi), &plan, &references, [7; 32]).unwrap_err(),
        "optimized physical scope repeats a surviving D29 operation",
    );
}

#[test]
fn optimized_projection_rejects_duplicate_and_detached_d29_references() {
    let psi = terminal(1);
    let duplicate = D29ReferenceCoordinate {
        terminal: psi,
        operation: operation(10),
    };
    assert_eq!(
        derive_optimized_scope(
            authority(psi),
            &final_plan(psi),
            &[duplicate, duplicate],
            [7; 32],
        )
        .unwrap_err(),
        "optimized physical scope contains duplicate D29 references",
    );
    assert_eq!(
        derive_optimized_scope(
            authority(psi),
            &final_plan(psi),
            &[D29ReferenceCoordinate {
                terminal: terminal(2),
                operation: operation(10),
            }],
            [7; 32],
        )
        .unwrap_err(),
        "optimized physical scope contains a detached D29 reference",
    );
}

#[test]
fn optimized_projection_rejects_a_detached_final_plan() {
    let psi = terminal(1);
    assert_eq!(
        derive_optimized_scope(authority(psi), &final_plan(terminal(2)), &[], [7; 32]).unwrap_err(),
        "optimized physical scope is detached from its validated Terminal identity",
    );
}

#[test]
fn inlined_run_keeps_local_identity_and_rejoins_original_invocation() {
    use crate::physical::derivation::internal_calls::inline_run_origin;
    let psi = terminal(1);
    let mut plan = final_plan(psi);
    let caller = plan.functions[0].machine;
    let callee = MachineId::new(7).unwrap();
    let original = InvocationSite::Operation(operation(3));
    let boundary = BoundaryMachineId::new(30).unwrap();
    plan.functions[0].source_occurrences[1].admitted_boundary = Some((boundary, callee, original));

    let scope = derive_optimized_scope(authority(psi), &plan, &[], [7; 32]).unwrap();
    let occurrence = &scope.projection().boundary_occurrences()[0];
    assert_eq!(occurrence.machine(), caller);
    assert_eq!(occurrence.operation(), Some(operation(11)));
    assert_eq!(
        inline_run_origin(&plan, occurrence).unwrap(),
        (callee, original)
    );

    plan.functions[0].source_occurrences[1].operation = Some(operation(12));
    assert!(inline_run_origin(&plan, occurrence).is_err());
    plan.functions[0].source_occurrences[1].operation = Some(operation(11));
    plan.functions[0].source_occurrences[1].admitted_boundary =
        Some((BoundaryMachineId::new(31).unwrap(), callee, original));
    assert!(inline_run_origin(&plan, occurrence).is_err());
    plan.functions[0].source_occurrences[1].admitted_boundary = None;
    assert!(inline_run_origin(&plan, occurrence).is_err());
}
