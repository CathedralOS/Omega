// Tests for `activation_storage::flow`: module-wide error priority, machine ordering, and `CycleClaimLifetime` distinction between in-cycle release and cycle escape.

use super::{validate_machine, validate_module};
use semantic_vocabulary::{
    BlockId, ContractId, EdgeId, MachineId, OperationId, PlaceId, StructuralCaseId,
    StructuralTypeId, ValueId,
};
use terminal_psi::{
    Block, Operation, OperationKind, OperationResult, StructuralAccess, StructuralMultiplicity,
    StructuralParameterDeclaration, TerminalMachine, TerminalMachineResult, TerminalModule,
    Terminator,
};

fn machine(id: u64) -> TerminalMachine {
    let block = BlockId::new(1).unwrap();
    TerminalMachine {
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        id: MachineId::new(id).unwrap(),
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: block,
        blocks: vec![Block::plain(
            block,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
        )]
        .into(),
        contract: terminal_psi::MachineContract {
            selected_application: None,
            declaration: None,
            parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            result: TerminalMachineResult::Unit,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            closed_reach_application: None,
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
            content_entry_claims: Vec::new(),
            ..terminal_psi::MachineContract::empty(ContractId::new(1).unwrap())
        },
    }
}

#[test]
fn module_activation_batch_preserves_global_error_priority_and_machine_order() {
    let mut module = TerminalModule::declarations();
    assert_eq!(validate_module(&module), Ok(()));
    module.machines = vec![machine(1), machine(2)];
    assert_eq!(validate_module(&module), Ok(()));
    for machine in &module.machines {
        assert_eq!(validate_machine(&module, machine), Ok(0));
    }

    module.machines[1].blocks.clear();
    assert_eq!(
        validate_module(&module),
        Err("activation control target is absent")
    );
    module.machines[1].id = module.machines[0].id;
    assert_eq!(
        validate_module(&module),
        Err("activation control target is absent")
    );
    let parameter = |ty| StructuralParameterDeclaration {
        place: PlaceId::new(1).unwrap(),
        position: 0,
        structural_type: StructuralTypeId::new(ty).unwrap(),
        multiplicity: StructuralMultiplicity::Affine,
        access: StructuralAccess::Owned,
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
        additional_input_qualifications: Vec::new(),
    };
    module.machines[0].structural_parameters = vec![parameter(1), parameter(2)];
    let roots = Err("activation carrier root has inconsistent structural types");
    let absent = Err("activation control target is absent");
    assert_eq!(validate_module(&module), roots);
    module.machines.swap(0, 1);
    assert_eq!(validate_module(&module), absent);

    module.machines[1].blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::EstablishActivationClaim {
                bound: 1,
                committed: ValueId::new(1).unwrap(),
                backing_type: StructuralTypeId::new(1).unwrap(),
                established_case: StructuralCaseId::new(1).unwrap(),
                rejected_case: StructuralCaseId::new(2).unwrap(),
            },
        ));
    let global = Err("activation establishment requires a structural result");
    assert_eq!(validate_module(&module), global);
    assert_eq!(
        validate_machine(&module, &module.machines[0]).map(|_| ()),
        global
    );
    module.machines[1].blocks[0].operations.clear();
    assert_eq!(validate_module(&module), absent);

    module.machines = vec![machine(1), machine(2)];
    assert_eq!(validate_module(&module), Ok(()));
    let mut external = machine(3);
    external.blocks.clear();
    assert_eq!(validate_machine(&module, &external).map(|_| ()), absent);
}

#[test]
fn cycle_claim_lifetime_distinguishes_in_cycle_multi_block_release_from_escape() {
    use super::{CycleClaimLifetime, ModuleActivationFlow};
    use language_core::BindingRelevance;
    use semantic_vocabulary::{ClaimId, StructuralFieldId};
    use terminal_psi::{
        ByteSequenceCarrier, StructuralArgument, StructuralCaseDeclaration,
        StructuralCaseSuccessorEdge, StructuralFieldDeclaration, StructuralFieldType,
        StructuralOperationResult, StructuralPathSegment, StructuralResultClaimBinding,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    let backing_type = StructuralTypeId::new(1).unwrap();
    let claim_type = StructuralTypeId::new(2).unwrap();
    let attempt_type = StructuralTypeId::new(3).unwrap();
    let established_case = StructuralCaseId::new(1).unwrap();
    let rejected_case = StructuralCaseId::new(2).unwrap();
    let claim_field_id = StructuralFieldId::new(1).unwrap();
    let claim_field_identity = TerminalIdentityIndex(10);
    let claim_id = ClaimId::new(1).unwrap();

    let mut module = TerminalModule::declarations();
    module.types.structural_types = vec![
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            id: backing_type,
            identity: TerminalIdentityIndex(1),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned {
                capacity: 64,
            }),
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            id: claim_type,
            identity: TerminalIdentityIndex(2),
            owns_linear_claim: true,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            id: attempt_type,
            identity: TerminalIdentityIndex(3),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Sum {
                cases: vec![
                    StructuralCaseDeclaration {
                        declaration_identity: TerminalIdentityIndex::ABSENT,
                        id: established_case,
                        identity: TerminalIdentityIndex(4),
                        fields: vec![StructuralFieldDeclaration {
                            declaration_identity: TerminalIdentityIndex::ABSENT,
                            inline_carrier: None,
                            id: claim_field_id,
                            identity: claim_field_identity,
                            relevance: BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Structural(claim_type),
                            storage: None,
                        }],
                    },
                    StructuralCaseDeclaration {
                        declaration_identity: TerminalIdentityIndex::ABSENT,
                        id: rejected_case,
                        identity: TerminalIdentityIndex(5),
                        fields: Vec::new(),
                    },
                ],
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ];

    let attempt_place = PlaceId::new(1).unwrap();
    let claim_path = vec![
        StructuralPathSegment::Case(established_case),
        StructuralPathSegment::Field(claim_field_identity),
    ];
    let establish_site = OperationId::new(10).unwrap();
    let establish_operation = Operation::unsuspended(
        establish_site,
        OperationResult::Structural(std::sync::Arc::new(StructuralOperationResult {
            place: attempt_place,
            structural_type: attempt_type,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: vec![StructuralResultClaimBinding {
                path: claim_path.clone(),
                claim: claim_id,
            }],
        })),
        OperationKind::EstablishActivationClaim {
            bound: 64,
            committed: ValueId::new(1).unwrap(),
            backing_type,
            established_case,
            rejected_case,
        },
    );
    let release_operation = Operation::unsuspended(
        OperationId::new(11).unwrap(),
        OperationResult::Unit,
        OperationKind::ReleaseActivationClaim {
            source: StructuralArgument {
                place: attempt_place,
                path: claim_path,
                access: StructuralAccess::Owned,
            },
            claim: claim_id,
        },
    );

    let block_with_ops = |id: BlockId, operations: Vec<Operation>, terminator: Terminator| {
        let mut block = Block::plain(id, Vec::new(), terminator);
        block.operations = operations.into();
        block
    };
    let jump = |edge: u64, target: BlockId| Terminator::Jump {
        edge: EdgeId::new(edge).unwrap(),
        target,
        arguments: Vec::new(),
        erased_arguments: Vec::new(),
        erased_proof_arguments: Vec::new(),
        structural_arguments: Vec::new(),
        cleanup_actions: Vec::new(),
    };
    let case_edge =
        |edge: u64, case: StructuralCaseId, target: BlockId| StructuralCaseSuccessorEdge {
            edge: EdgeId::new(edge).unwrap(),
            target,
            case,
            payload_fields: Vec::new(),
            structural_arguments: Vec::new(),
            cleanup_actions: Vec::new(),
        };

    let entry_block = BlockId::new(1).unwrap();
    let header_block = BlockId::new(2).unwrap();
    let middle_block = BlockId::new(3).unwrap();
    let release_block = BlockId::new(4).unwrap();
    let exit_block = BlockId::new(5).unwrap();

    // Machine 1: multi-block in-cycle release (header -> middle -> release -> header).
    let mut in_cycle_machine = machine(1);
    in_cycle_machine.entry = entry_block;
    in_cycle_machine.blocks = vec![
        block_with_ops(entry_block, Vec::new(), jump(1, header_block)),
        block_with_ops(
            header_block,
            vec![establish_operation.clone()],
            Terminator::StructuralCase {
                source: attempt_place,
                path: Vec::new(),
                cases: vec![
                    case_edge(2, established_case, middle_block),
                    case_edge(3, rejected_case, exit_block),
                ],
            },
        ),
        block_with_ops(middle_block, Vec::new(), jump(4, release_block)),
        block_with_ops(
            release_block,
            vec![release_operation.clone()],
            jump(5, header_block),
        ),
        block_with_ops(
            exit_block,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(6).unwrap(),
                cleanup_actions: Vec::new(),
            },
        ),
    ]
    .into();

    // Machine 2: claim escapes cycle to exit_block where it is released.
    let mut escaping_machine = machine(2);
    escaping_machine.entry = entry_block;
    escaping_machine.blocks = vec![
        block_with_ops(entry_block, Vec::new(), jump(1, header_block)),
        block_with_ops(
            header_block,
            vec![establish_operation],
            Terminator::StructuralCase {
                source: attempt_place,
                path: Vec::new(),
                cases: vec![
                    case_edge(2, established_case, exit_block),
                    case_edge(3, rejected_case, header_block),
                ],
            },
        ),
        block_with_ops(
            exit_block,
            vec![release_operation],
            Terminator::ReturnUnit {
                edge: EdgeId::new(4).unwrap(),
                cleanup_actions: Vec::new(),
            },
        ),
    ]
    .into();

    module.machines = vec![in_cycle_machine, escaping_machine];
    let prepared = ModuleActivationFlow::new(&module).expect("valid activation module");

    let in_cycle_flow = prepared
        .analyze_machine(&module.machines[0])
        .expect("in-cycle machine validates");
    assert_eq!(in_cycle_flow.peak_demand(), 64);
    let cycle_one = [header_block, middle_block, release_block];
    assert_eq!(
        in_cycle_flow.cycle_claim_lifetime(
            &module.machines[0],
            establish_site,
            header_block,
            &cycle_one,
        ),
        CycleClaimLifetime::Iteration
    );
    // Unreachable operation ID fails closed to Activation.
    assert_eq!(
        in_cycle_flow.cycle_claim_lifetime(
            &module.machines[0],
            OperationId::new(999).unwrap(),
            header_block,
            &cycle_one,
        ),
        CycleClaimLifetime::Activation
    );

    let escaping_flow = prepared
        .analyze_machine(&module.machines[1])
        .expect("escaping machine validates");
    assert_eq!(escaping_flow.peak_demand(), 64);
    let cycle_two = [header_block];
    assert_eq!(
        escaping_flow.cycle_claim_lifetime(
            &module.machines[1],
            establish_site,
            header_block,
            &cycle_two,
        ),
        CycleClaimLifetime::Activation
    );
}
