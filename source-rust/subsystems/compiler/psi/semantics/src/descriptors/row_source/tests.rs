// Tests that descriptor row builders produce identical results from a shared
// `ModuleAnalyses` bundle and from a bare `TerminalModule`, including failed
// rows, duplicate-machine refusals, and shared-family pointer identity.

use super::*;
use crate::descriptors::descriptor_results::{
    DescriptorInvocationTarget, terminal_graph_closure, terminal_graph_rows,
};
use semantic_vocabulary::{
    BlockId, ContractId, EdgeId, IntegerSign, IntegerType, OperationId, PlaceId, ScalarType,
    StructuralPlaceKind, StructuralTypeId, ValueId,
};
use terminal_psi::{
    Block, BoundaryParameterKind, MachineContract, Operation, OperationKind, OperationResult,
    RegisterTargetApplicability, StructuralAccess, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalIdentityIndex, TerminalMachine, TerminalMachineResult, Terminator,
};

const ROOT: u64 = 1;
const SELECTING: u64 = 2;
const LEAF: u64 = 3;
const BORROWER: u64 = 4;
const REALIZATION: u64 = 5;
const CALLS_MISSING: u64 = 6;
const MISSING: u64 = 9;
const SCALAR: u64 = 1;
const REFERENCE: u64 = 2;

const KINDS: [DescriptorSlotKind; 4] = [
    DescriptorSlotKind::Views,
    DescriptorSlotKind::References,
    DescriptorSlotKind::BorrowedStorage,
    DescriptorSlotKind::AccessOrigins,
];

fn id(number: u64) -> MachineId {
    MachineId::new(number).unwrap()
}

fn machine(identity: u64, operations: Vec<Operation>) -> TerminalMachine {
    let entry = BlockId::new(1).unwrap();
    let mut block = Block::plain(
        entry,
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    block.operations = operations.into();
    TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: id(identity),
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry,
        blocks: vec![block].into(),
        contract: MachineContract {
            result: TerminalMachineResult::Unit,
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
    }
}

fn call(operation: u64, callee: u64) -> Operation {
    Operation::unsuspended(
        OperationId::new(operation).unwrap(),
        OperationResult::Unit,
        OperationKind::CallUnit {
            callee: id(callee),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
        },
    )
}

/// Takes a shared reference to a scalar and calls the selecting machine.
fn borrower() -> TerminalMachine {
    let mut body = machine(BORROWER, vec![call(10, SELECTING)]);
    let place = PlaceId::new(1).unwrap();
    body.contract.structural_parameters = vec![StructuralParameterDeclaration {
        place,
        position: 0,
        structural_type: StructuralTypeId::new(REFERENCE).unwrap(),
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::Owned,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }];
    body.contract.parameter_order = vec![BoundaryParameterKind::Structural];
    body.structural_places = vec![StructuralPlaceDeclaration {
        id: place,
        kind: StructuralPlaceKind::Parameter { position: 0 },
    }]
    .into();
    body
}

fn types() -> Vec<StructuralTypeDeclaration> {
    let scalar = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: StructuralTypeId::new(SCALAR).unwrap(),
        identity: TerminalIdentityIndex(1),
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        )),
        scalar_restriction: None,
    };
    let reference = StructuralTypeDeclaration {
        id: StructuralTypeId::new(REFERENCE).unwrap(),
        identity: TerminalIdentityIndex(2),
        shape: StructuralTypeShape::Reference {
            referent: scalar.id,
            access: StructuralAccess::SharedBorrow,
        },
        ..scalar.clone()
    };
    vec![scalar, reference]
}

/// Machines are declared in identity order, as the reference-end builder
/// requires.
fn module() -> TerminalModule {
    let mut module = TerminalModule::for_entry(id(ROOT));
    module.types.structural_types = types();
    module.machines = vec![
        machine(ROOT, vec![call(1, SELECTING), call(2, LEAF)]),
        machine(SELECTING, Vec::new()),
        machine(LEAF, Vec::new()),
        borrower(),
        machine(REALIZATION, Vec::new()),
    ];
    module
}

/// `module`, plus a machine whose call names an undeclared machine, so its
/// row fails, with the machines out of identity order.
fn module_with_failure() -> TerminalModule {
    let mut module = module();
    module
        .machines
        .push(machine(CALLS_MISSING, vec![call(5, MISSING)]));
    module.machines.reverse();
    module
}

fn twins() -> Vec<(&'static str, TerminalModule)> {
    vec![
        ("static", module()),
        ("static with a failed row", module_with_failure()),
    ]
}

fn root_sets() -> Vec<Vec<MachineId>> {
    vec![
        vec![id(ROOT)],
        vec![id(LEAF)],
        vec![id(BORROWER)],
        vec![id(ROOT), id(BORROWER)],
        vec![id(CALLS_MISSING)],
        vec![id(MISSING)],
        Vec::new(),
    ]
}

/// Every row field that can be printed, plus each call's targets.
fn shape(row: &DescriptorMachine) -> String {
    let calls = row
        .calls
        .iter()
        .map(|(position, calls)| {
            let targets = calls.as_ref().map(|calls| {
                calls
                    .iter()
                    .map(|call| match &call.target {
                        DescriptorInvocationTarget::Machine(callee) => {
                            format!("machine {callee:?}")
                        }
                        DescriptorInvocationTarget::PrepareWorker { worker, .. } => {
                            format!("prepare {worker:?}")
                        }
                        DescriptorInvocationTarget::Public {
                            effects_machine,
                            realizations,
                            invalidates_contents,
                            ..
                        } => format!(
                            "public {effects_machine:?} {realizations:?} {invalidates_contents}"
                        ),
                        DescriptorInvocationTarget::Provider {
                            invalidates_contents,
                            ..
                        } => format!("provider {invalidates_contents}"),
                    })
                    .collect::<Vec<_>>()
            });
            format!("{position:?}: {targets:?}")
        })
        .collect::<Vec<_>>();
    format!(
        "{:?} returns {:?} places {:?} types {:?} entry {:?} flow {:?} cases {:?} {:?} {:?} \
         origins {:?} projections {:?} queries {:?} producers {:?} literals {:?} \
         derivations {:?} unresolved {:?} exits {:?} calls {:?}",
        row.id,
        row.returns,
        row.places
            .iter()
            .map(|place| place.place)
            .collect::<Vec<_>>(),
        row.place_types,
        row.entry,
        row.flow.keys().collect::<Vec<_>>(),
        row.case_constructors,
        row.zeroed_case_roots,
        row.case_successors,
        row.originations,
        row.projections,
        row.contents_queries,
        row.payload_producers,
        row.unsigned_index_literals,
        row.storage_derivations,
        row.unresolved_contents_writes,
        row.normal_exits,
        calls,
    )
}

fn shapes<'a>(rows: impl IntoIterator<Item = &'a DescriptorMachine>) -> Vec<String> {
    rows.into_iter().map(shape).collect()
}

fn closure_shapes(
    rows: Result<DescriptorRows<'_>, DescriptorGraphError>,
) -> Result<Vec<String>, DescriptorGraphError> {
    rows.map(|rows| shapes(rows.iter()))
}

#[test]
fn closures_from_a_bundle_or_the_bare_module_match_the_free_closures() {
    for (twin, module) in twins() {
        let analyses = ModuleAnalyses::new(&module).unwrap();
        let shared = DescriptorRowSource::of(&analyses);
        let alone = DescriptorRowSource::new(&module);
        for kind in KINDS {
            for roots in root_sets() {
                let expected = terminal_graph_closure(&module, roots.iter().copied(), kind, &[])
                    .map(|rows| shapes(&rows));
                assert_eq!(
                    closure_shapes(shared.closure(kind, roots.iter().copied())),
                    expected,
                    "{twin} {kind:?} {roots:?} from the caller's bundle"
                );
                assert_eq!(
                    closure_shapes(alone.closure(kind, roots.iter().copied())),
                    expected,
                    "{twin} {kind:?} {roots:?} from the bare module"
                );
            }
        }
    }
}

#[test]
fn successful_rows_and_module_rows_match_the_free_rows() {
    for (twin, module) in twins() {
        let analyses = ModuleAnalyses::new(&module).unwrap();
        let shared = DescriptorRowSource::of(&analyses);
        let alone = DescriptorRowSource::new(&module);
        for kind in KINDS {
            for roots in root_sets() {
                let expected = terminal_graph_rows(&module, roots.iter().copied(), kind, &[])
                    .into_iter()
                    .filter_map(Result::ok)
                    .collect::<Vec<_>>();
                let expected = shapes(&expected);
                for (source, rows) in [("bundle", &shared), ("module", &alone)] {
                    assert_eq!(
                        shapes(rows.successful_rows(kind, roots.iter().copied()).iter()),
                        expected,
                        "{twin} {kind:?} {roots:?} successful rows from the {source}"
                    );
                }
            }
            let expected = terminal_graph_for(&module, kind, &[]).map(|rows| shapes(&rows));
            for (source, rows) in [("bundle", &shared), ("module", &alone)] {
                assert_eq!(
                    rows.module_graph(kind).map(|rows| shapes(&rows)),
                    expected,
                    "{twin} {kind:?} module rows from the {source}"
                );
            }
        }
    }
}

#[test]
fn a_module_that_declares_one_machine_twice_is_refused_as_the_free_closures_refuse_it() {
    let mut module = module();
    module.machines.push(machine(LEAF, Vec::new()));
    assert!(ModuleAnalyses::new(&module).is_err());
    let alone = DescriptorRowSource::new(&module);
    for kind in KINDS {
        for roots in root_sets() {
            let expected = terminal_graph_closure(&module, roots.iter().copied(), kind, &[])
                .map(|rows| shapes(&rows));
            assert!(expected.is_err());
            assert_eq!(
                closure_shapes(alone.closure(kind, roots.iter().copied())),
                expected
            );
            assert!(
                alone
                    .successful_rows(kind, roots.iter().copied())
                    .is_empty()
            );
        }
        assert!(terminal_graph_for(&module, kind, &[]).is_none());
        assert!(alone.module_graph(kind).is_none());
    }
}

#[test]
fn closures_of_one_source_share_the_bundle_it_builds() {
    let module = module();
    let alone = DescriptorRowSource::new(&module);
    let kind = DescriptorSlotKind::BorrowedStorage;
    let first = alone.closure(kind, [id(ROOT)]).unwrap();
    let second = alone.closure(kind, [id(BORROWER)]).unwrap();
    let (
        DescriptorRows::Shared {
            family: first_family,
            ..
        },
        DescriptorRows::Shared {
            family: second_family,
            ..
        },
    ) = (&first, &second)
    else {
        panic!("closures share their rows");
    };
    assert!(std::ptr::eq(*first_family, *second_family));
}

/// Candidates print but do not copy, so answers compare as text.
type CandidateAnswer = Result<Vec<(MachineId, String)>, (MachineId, Option<OperationId>, String)>;

fn candidate_answer(
    answer: Result<
        arena::IdTable<MachineId, crate::reference_ends::Candidates>,
        crate::reference_ends::Error,
    >,
) -> CandidateAnswer {
    answer
        .map(|table| {
            table
                .iter()
                .map(|(machine, candidates)| (machine, format!("{candidates:?}")))
                .collect()
        })
        .map_err(|error| (error.machine, error.operation, error.detail.to_string()))
}

#[test]
fn builders_reading_a_bundle_answer_as_their_module_entry_points() {
    for (twin, module) in twins() {
        let analyses = ModuleAnalyses::new(&module).unwrap();
        assert_eq!(
            candidate_answer(crate::reference_ends::candidates_in(&analyses)),
            candidate_answer(crate::reference_ends::candidates(&module)),
            "{twin} reference ends"
        );
        assert_eq!(
            crate::structural_qualifications::validate_in(&analyses),
            crate::structural_qualifications::validate(&module),
            "{twin} structural qualifications"
        );
        assert_eq!(
            crate::calls::callable_refinement::validate_callable_result_refinements_in(&analyses),
            crate::calls::callable_refinement::validate_callable_result_refinements(&module),
            "{twin} callable result refinements"
        );
        assert_eq!(
            crate::references::validate_provider_reference_outputs_in(&analyses),
            crate::references::validate_provider_reference_outputs(&module),
            "{twin} provider reference outputs"
        );
        let value_types = arena::IdTable::<ValueId, ScalarType>::default();
        for body in &module.machines {
            assert_eq!(
                crate::target_scalar_ranges_in(&analyses, body, &value_types),
                crate::target_scalar_ranges(&module, body, &value_types),
                "{twin} target ranges of {:?}",
                body.id
            );
            assert_eq!(
                crate::layout_call_conditions_in(&analyses, body),
                crate::layout_call_conditions(&module, body),
                "{twin} layout call conditions of {:?}",
                body.id
            );
            assert_eq!(
                crate::array_extent_literal_conditions_in(&analyses, body),
                crate::array_extent_literal_conditions(&module, body),
                "{twin} array extent conditions of {:?}",
                body.id
            );
        }
    }
}

/// The reference-end builder reaches the borrowing machine's callees, so
/// its rows depend on whether machine 2 calls dynamically.
#[test]
fn reference_ends_read_the_borrowing_closure_from_the_bundle() {
    let module = module();
    let analyses = ModuleAnalyses::new(&module).unwrap();
    let answer = candidate_answer(crate::reference_ends::candidates_in(&analyses));
    assert_eq!(
        answer,
        candidate_answer(crate::reference_ends::candidates(&module))
    );
    let candidates =
        answer.unwrap_or_else(|error| panic!("reference ends refused the fixture: {error:?}"));
    assert_eq!(candidates.len(), module.machines.len());
}

#[test]
fn borrowed_storage_wave_cursor_evicting_shared_and_malformed_agree_and_fail_closed() {
    // Positive twin: multi-wave streaming with eviction (wave_size = 1) matches the shared cursor.
    let valid = module();
    let roots = [id(ROOT), id(BORROWER)];

    let shared_analyses = ModuleAnalyses::new(&valid).unwrap();
    let mut shared_cursor = BorrowedStorageWaveCursor::shared(&shared_analyses);
    let mut shared_seen = Vec::new();
    let shared_closure = shared_cursor
        .extract_borrowed_storage_closure(
            &roots,
            1,
            &mut shared_seen,
            Vec::clear,
            |seen, row| -> Result<(), ()> {
                seen.push(row.id);
                Ok(())
            },
        )
        .unwrap()
        .expect("shared cursor accepts valid module");

    let mut evicting_analyses = ModuleAnalyses::new(&valid).unwrap();
    let mut evicting_cursor = BorrowedStorageWaveCursor::evicting(&mut evicting_analyses);
    let mut evicting_seen = Vec::new();
    let evicting_closure = evicting_cursor
        .extract_borrowed_storage_closure(
            &roots,
            1,
            &mut evicting_seen,
            Vec::clear,
            |seen, row| -> Result<(), ()> {
                seen.push(row.id);
                Ok(())
            },
        )
        .unwrap()
        .expect("evicting cursor accepts valid module across 1-machine waves");
    evicting_cursor.evict_descriptor_rows();

    shared_seen.sort_unstable();
    evicting_seen.sort_unstable();
    assert_eq!(shared_seen, evicting_seen);
    assert_eq!(
        evicting_seen,
        vec![id(ROOT), id(SELECTING), id(LEAF), id(BORROWER)]
    );
    match (&shared_closure, &evicting_closure) {
        (
            BorrowedStorageClosure::Members(shared_members),
            BorrowedStorageClosure::Members(evicting_members),
        ) => {
            let mut left = shared_members.to_vec();
            let mut right = evicting_members.to_vec();
            left.sort_unstable();
            right.sort_unstable();
            assert_eq!(left, right);
        }
        _ => panic!("static module must stay on shared member slots"),
    }
    assert!(
        shared_cursor
            .type_index()
            .find(StructuralTypeId::new(SCALAR).unwrap())
            .is_some()
    );
    assert!(
        evicting_cursor
            .type_index()
            .find(StructuralTypeId::new(SCALAR).unwrap())
            .is_some()
    );

    // Negative twin 1: undeclared callee fails closed identically across shared and evicting cursors.
    let failing = module_with_failure();
    let failing_roots = [id(CALLS_MISSING)];
    let shared_failing = ModuleAnalyses::new(&failing).unwrap();
    let mut shared_fail_cursor = BorrowedStorageWaveCursor::shared(&shared_failing);
    let mut dummy: Vec<MachineId> = Vec::new();
    let shared_err = shared_fail_cursor
        .extract_borrowed_storage_closure(
            &failing_roots,
            1,
            &mut dummy,
            Vec::clear,
            |_, _| -> Result<(), ()> { Ok(()) },
        )
        .unwrap()
        .err()
        .expect("shared cursor must reject undeclared callee");
    let mut evicting_failing = ModuleAnalyses::new(&failing).unwrap();
    let mut evicting_fail_cursor = BorrowedStorageWaveCursor::evicting(&mut evicting_failing);
    let evicting_err = evicting_fail_cursor
        .extract_borrowed_storage_closure(
            &failing_roots,
            1,
            &mut dummy,
            Vec::clear,
            |_, _| -> Result<(), ()> { Ok(()) },
        )
        .unwrap()
        .err()
        .expect("evicting cursor must reject undeclared callee");
    assert_eq!(shared_err, evicting_err);

    // Negative twin 2: duplicate-machine malformed module fails closed while still exposing type_index.
    let mut duplicate = module();
    duplicate.machines.push(machine(LEAF, Vec::new()));
    let Err(malformed_err) = ModuleAnalyses::new(&duplicate) else {
        panic!("duplicate-machine module must fail ModuleAnalyses::new");
    };
    let mut malformed_cursor = BorrowedStorageWaveCursor::malformed(&duplicate, malformed_err);
    assert_eq!(
        malformed_cursor
            .extract_borrowed_storage_closure(
                &roots,
                1,
                &mut dummy,
                Vec::clear,
                |_, _| -> Result<(), ()> { Ok(()) },
            )
            .unwrap()
            .err(),
        Some(malformed_err)
    );
    assert!(
        malformed_cursor
            .type_index()
            .find(StructuralTypeId::new(SCALAR).unwrap())
            .is_some()
    );
}
