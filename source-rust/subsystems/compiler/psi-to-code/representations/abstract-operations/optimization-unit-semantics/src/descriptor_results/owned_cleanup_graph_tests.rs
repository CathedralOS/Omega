// Tests owned cleanup invocation ownership and decomposition observations in reconstructed reference catalog graphs.

use super::*;
use abstract_operations::{
    AbstractBlock, AbstractFunction, AbstractFunctionResult, AbstractSuccessor,
};
use semantic_vocabulary::{
    BlockId, EdgeId, OperationId, StructuralFieldId, StructuralTypeId, ValueId,
};
use terminal_psi::{
    BindingRelevance, NominalCleanupSelection, NominalDeclarationIdentity, OwnedCleanupInvocation,
    StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralRecordStorage,
    TerminalAffineCleanupAction as Cleanup, TerminalIdentityIndex,
};

fn place(value: u64) -> PlaceId {
    PlaceId::new(value).unwrap()
}
fn machine(value: u64) -> MachineId {
    MachineId::new(value).unwrap()
}
fn edge(value: u64) -> EdgeId {
    EdgeId::new(value).unwrap()
}
fn block(value: u64) -> BlockId {
    BlockId::new(value).unwrap()
}
fn op(value: u64) -> OperationId {
    OperationId::new(value).unwrap()
}
fn ty(value: u64) -> StructuralTypeId {
    StructuralTypeId::new(value).unwrap()
}
fn parameter(value: u64, position: u32) -> StructuralParameterDeclaration {
    StructuralParameterDeclaration {
        place: place(value),
        position,
        structural_type: ty(3),
        multiplicity: StructuralMultiplicity::Affine,
        access: StructuralAccess::Owned,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }
}
fn function(
    value: u64,
    parameters: Vec<StructuralParameterDeclaration>,
    blocks: Vec<AbstractBlock>,
) -> AbstractFunction {
    AbstractFunction {
        machine: machine(value),
        attachment: None,
        entry: blocks[0].block,
        parameters: std::sync::Arc::from([]),
        structural_parameters: parameters.into(),
        result: AbstractFunctionResult::Unit,
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks,
        place_facts: Default::default(),
        inlined_origins: Default::default(),
        secret_values: Default::default(),
    }
}
fn body(value: u64, operations: Vec<O>) -> AbstractBlock {
    AbstractBlock {
        block: block(value),
        structural_parameters: Vec::new(),
        parameters: Vec::new(),
        operations,
    }
}
fn cleanup(value: u64) -> Vec<Cleanup> {
    vec![
        Cleanup::InvokeOwned(OwnedCleanupInvocation {
            subject: StructuralArgument::whole(place(value), StructuralAccess::Owned),
            structural_type: ty(3),
            cleanup_machine: machine(2),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
        }),
        Cleanup::RetireHome(place(value)),
    ]
}
fn types() -> Vec<StructuralTypeDeclaration> {
    let declaration = |value, shape| StructuralTypeDeclaration {
        requires: Vec::new(),
        quotient_carrier: None,
        id: ty(value),
        identity: TerminalIdentityIndex(value as u32),
        declaration_identity: TerminalIdentityIndex(value as u32),
        owns_linear_claim: false,
        multiplicity: if value == 1 {
            terminal_psi::StructuralMultiplicity::Unrestricted
        } else {
            terminal_psi::StructuralMultiplicity::Affine
        },
        no_code_affine_cleanup: value == 1,
        descriptor_cleanup: value == 2,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
    };
    let mut resource = declaration(
        3,
        StructuralTypeShape::Record {
            fields: vec![StructuralFieldDeclaration {
                id: StructuralFieldId::new(1).unwrap(),
                identity: TerminalIdentityIndex(4),
                declaration_identity: TerminalIdentityIndex(4),
                relevance: BindingRelevance::Relevant,
                storage: None,
                field_type: StructuralFieldType::Structural(ty(2)),
                inline_carrier: None,
            }],
            storage: StructuralRecordStorage::Packed,
        },
    );
    resource.nominal_cleanup = Some(NominalCleanupSelection {
        declaration: NominalDeclarationIdentity::new(resource.identity),
        cleanup_machine: Some(machine(2)),
        authorized_consumers: vec![machine(2)],
    });
    vec![
        declaration(
            1,
            StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        ),
        declaration(
            2,
            StructuralTypeShape::Reference {
                referent: ty(1),
                access: StructuralAccess::MutableBorrow,
            },
        ),
        resource,
    ]
}

#[test]
fn native_cleanup_calls_keep_edge_action_owners_and_normal_return_calls() {
    let mut forward = cleanup(1);
    forward.extend(cleanup(2));
    let mut reverse = cleanup(2);
    reverse.extend(cleanup(1));
    let successor = |identity, target, cleanup_actions| AbstractSuccessor {
        psi_edge: edge(identity),
        target: block(target),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        cleanup_actions,
    };
    let caller = function(
        1,
        vec![parameter(1, 0), parameter(2, 1)],
        vec![
            body(
                1,
                vec![
                    O::BooleanConstant {
                        result_type: semantic_vocabulary::ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                        psi_operation: op(10),
                        result: ValueId::new(1).unwrap(),
                        value: true,
                    },
                    O::Conditional {
                        condition: ValueId::new(1).unwrap(),
                        when_true: successor(1, 2, forward),
                        when_false: successor(2, 3, reverse),
                    },
                ],
            ),
            body(
                2,
                vec![O::ReturnUnit {
                    psi_edge: edge(4),
                    cleanup_actions: Vec::new(),
                }],
            ),
            body(
                3,
                vec![O::ReturnUnit {
                    psi_edge: edge(5),
                    cleanup_actions: Vec::new(),
                }],
            ),
        ],
    );
    let consumer = function(
        2,
        vec![parameter(1, 0)],
        vec![body(
            1,
            vec![
                O::DecomposeStructuralValue {
                    psi_operation: op(1),
                    subject: StructuralArgument::whole(place(1), StructuralAccess::Owned),
                },
                O::ReleaseReference {
                    psi_operation: op(2),
                    source: place(1),
                    path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(4))],
                },
                O::ReturnUnit {
                    psi_edge: edge(3),
                    cleanup_actions: vec![Cleanup::RetireHome(place(1))],
                },
            ],
        )],
    );
    let returning = function(
        3,
        vec![parameter(1, 0)],
        vec![body(
            1,
            vec![O::ReturnUnit {
                psi_edge: edge(6),
                cleanup_actions: cleanup(1),
            }],
        )],
    );
    let types = types();
    let graphs = abstract_reference_catalog_graph(
        [&caller, &consumer, &returning],
        [],
        &types,
        &Default::default(),
    )
    .unwrap();
    let caller = graphs.iter().find(|graph| graph.id == machine(1)).unwrap();
    let position = (block(1), 1);
    assert_eq!(caller.calls_at(position).len(), 4);
    for (identity, ordinal) in [(1, 0), (1, 2), (2, 0), (2, 2)] {
        assert!(
            caller
                .invocation(
                    position,
                    DescriptorInvocationOwner::Cleanup {
                        edge: edge(identity),
                        action_ordinal: ordinal
                    }
                )
                .is_some()
        );
    }
    assert_eq!(
        caller.flow[&position]
            .successors
            .iter()
            .map(|edge| edge.edge)
            .collect::<Vec<_>>(),
        [Some(edge(1)), Some(edge(2))]
    );
    let consumer = graphs.iter().find(|graph| graph.id == machine(2)).unwrap();
    let decomposition = &consumer.flow[&(block(1), 0)];
    assert_eq!(
        decomposition.observed_inputs().cloned().collect::<Vec<_>>(),
        [DescriptorLocation::whole(place(1))]
    );
    assert!(decomposition.definitions.is_empty());
    assert!(decomposition.derivations.is_empty());
    assert!(!consumer.payload_invalidations.contains_key(&(block(1), 0)));
    let returning = graphs.iter().find(|graph| graph.id == machine(3)).unwrap();
    assert_eq!(returning.calls_at((block(1), 0)).len(), 1);
    assert!(
        returning
            .invocation(
                (block(1), 0),
                DescriptorInvocationOwner::Cleanup {
                    edge: edge(6),
                    action_ordinal: 0
                }
            )
            .is_some()
    );
    assert!(returning.flow[&(block(1), 0)].definitions.is_empty());
}

#[test]
fn run_slice_returned_view_preserves_caller_argument_origin() {
    use abstract_operations::{
        AbstractBoundaryResult, AbstractCallTarget, AbstractStructuralCallResult,
    };
    use semantic_vocabulary::{
        BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind, IntegerSign, IntegerType,
        ScalarType,
    };
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryLifetimeDependency, BoundaryMachineDeclaration,
        BoundaryMachineResult, BoundaryParameterKind, BoundaryReferenceDestination,
        BoundaryReferenceOutput, BoundaryStructuralResultDeclaration, ByteSequenceCarrier,
        CheckedBoundaryCallable, CheckedBoundaryExecution, CheckedMachineDeclaration,
        StructuralOperationResult, StructuralPathSegment, StructuralResultDeclaration,
    };
    use terminal_semantics::descriptor_results::{DescriptorAnalysis, DescriptorCallOrigin};

    let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let addr64_type = ScalarType::Integer(IntegerType::address(64).unwrap());
    let make_type = |id: u64, multiplicity, shape| StructuralTypeDeclaration {
        requires: Vec::new(),
        quotient_carrier: None,
        id: ty(id),
        identity: TerminalIdentityIndex(id as u32),
        declaration_identity: TerminalIdentityIndex(id as u32),
        owns_linear_claim: false,
        multiplicity,
        no_code_affine_cleanup: multiplicity == StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
    };
    let field = |id: u64, field_type| StructuralFieldDeclaration {
        id: StructuralFieldId::new(id).unwrap(),
        identity: TerminalIdentityIndex(100 + id as u32),
        declaration_identity: TerminalIdentityIndex(100 + id as u32),
        relevance: BindingRelevance::Relevant,
        storage: None,
        field_type,
        inline_carrier: None,
    };
    let extent_type = make_type(
        1,
        StructuralMultiplicity::Linear,
        StructuralTypeShape::Record {
            fields: vec![
                field(1, StructuralFieldType::Scalar(addr64_type)),
                field(2, StructuralFieldType::Scalar(u64_type)),
            ],
            storage: StructuralRecordStorage::Packed,
        },
    );
    let run_type = make_type(
        2,
        StructuralMultiplicity::Linear,
        StructuralTypeShape::Record {
            fields: vec![
                field(1, StructuralFieldType::Structural(ty(1))),
                field(2, StructuralFieldType::Scalar(u64_type)),
            ],
            storage: StructuralRecordStorage::Packed,
        },
    );
    let holder_type = make_type(
        3,
        StructuralMultiplicity::Linear,
        StructuralTypeShape::Record {
            fields: vec![field(1, StructuralFieldType::Structural(ty(2)))],
            storage: StructuralRecordStorage::Packed,
        },
    );
    let byte_view_type = make_type(
        4,
        StructuralMultiplicity::Unrestricted,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None }),
    );
    let catalog = vec![extent_type, run_type, holder_type, byte_view_type];

    let boundary_id = BoundaryMachineId::new(1).unwrap();
    let make_boundary = |execution: CheckedBoundaryExecution| BoundaryMachineDeclaration {
        id: boundary_id,
        declaration: Some(CheckedBoundaryCallable {
            service_declaration: [0u8; 32],
            source: CheckedMachineDeclaration {
                crypto_round: None,
                machine: NominalDeclarationIdentity::new(TerminalIdentityIndex(201)),
                state: NominalDeclarationIdentity::new(TerminalIdentityIndex::ABSENT),
                semantic_declaration: TerminalIdentityIndex(202),
                parameter_types: Vec::new(),
                callable: TerminalIdentityIndex(203),
                result_type: TerminalIdentityIndex(204),
                contract: [1u8; 32],
                published_may_suspend: false,
                published_may_block: false,
                specialization: None,
            },
            execution,
            method_arguments: Vec::new(),
            operational_dependencies: None,
        }),
        numeric_intrinsic: None,
        role: BoundaryDeclarationRole::Callable,
        kind: BoundaryRequirementKind::Machine,
        completion: BoundaryCompletion::NormalReturn,
        unconditional_termination: true,
        identity: TerminalIdentityIndex(200),
        owner: NominalDeclarationIdentity::new(TerminalIdentityIndex::ABSENT),
        attachment: None,
        parameter_order: vec![BoundaryParameterKind::Structural],
        scalar_parameters: Vec::new(),
        scalar_secret_parameters: Vec::new(),
        crash_routes: Vec::new(),
        structural_parameters: vec![StructuralParameterDeclaration {
            place: place(1),
            position: 0,
            structural_type: ty(2),
            multiplicity: StructuralMultiplicity::Linear,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }],
        result: BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
            structural_type: ty(4),
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        }),
        result_lifetimes: None,
        requires: Vec::new(),
        normal_qualifications: Vec::new(),
        scalar_domain_requirements: Vec::new(),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        scalar_requires: Vec::new(),
        scalar_ensures: Vec::new(),
        reference_outputs: vec![BoundaryReferenceOutput {
            destination: BoundaryReferenceDestination::Parameter(0),
            path: Vec::new(),
            access: StructuralAccess::SharedBorrow,
            dependencies: vec![BoundaryLifetimeDependency::Referent {
                argument_index: 0,
                access: StructuralAccess::SharedBorrow,
            }],
        }],
        program_local_root_introductions: Vec::new(),
        content_guarantees: Vec::new(),
        fixed_service_reach: Vec::new(),
        service_reach_is_installation_bound: false,
        owning_service: None,
        published_service_ceiling: Vec::new(),
        published_synchronous_entries: Vec::new(),
    };
    let op_result = |place_id: u64, type_id: u64| StructuralOperationResult {
        place: place(place_id),
        structural_type: ty(type_id),
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
        qualification_establishments: Vec::new().into(),
        claims: Vec::new().into(),
    };

    let callee = AbstractFunction {
        machine: machine(2),
        attachment: None,
        entry: block(1),
        parameters: std::sync::Arc::from([]),
        structural_parameters: std::sync::Arc::from([StructuralParameterDeclaration {
            place: place(1),
            position: 0,
            structural_type: ty(3),
            multiplicity: StructuralMultiplicity::Linear,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }]),
        result: AbstractFunctionResult::Structural(StructuralResultDeclaration {
            place: place(3),
            structural_type: ty(4),
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            reference_sources: Vec::new().into(),
        }),
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks: vec![body(
            1,
            vec![
                O::BoundaryCall {
                    psi_operation: op(1),
                    suspension_crossing: None,
                    boundary: boundary_id,
                    arguments: Vec::new(),
                    structural_arguments: vec![StructuralArgument {
                        place: place(1),
                        path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(101))].into(),
                        access: StructuralAccess::SharedBorrow,
                    }],
                    result: AbstractBoundaryResult::Structural(op_result(2, 4)),
                    completion_claim_sources: Vec::new(),
                    completion_receipts: Vec::new(),
                },
                O::ReturnStructural {
                    psi_edge: edge(1),
                    source: place(2),
                    returned_claims: Vec::new(),
                    trivial_affine_locals: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
        place_facts: Default::default(),
        inlined_origins: Default::default(),
        secret_values: Default::default(),
    };

    let caller = AbstractFunction {
        machine: machine(1),
        attachment: None,
        entry: block(1),
        parameters: std::sync::Arc::from([]),
        structural_parameters: std::sync::Arc::from([StructuralParameterDeclaration {
            place: place(1),
            position: 0,
            structural_type: ty(3),
            multiplicity: StructuralMultiplicity::Linear,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }]),
        result: AbstractFunctionResult::Unit,
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks: vec![body(
            1,
            vec![
                O::CallStructural {
                    psi_operation: op(2),
                    suspension_crossing: None,
                    callee: AbstractCallTarget::Machine(machine(2)),
                    opening: None,
                    arguments: Vec::new(),
                    structural_arguments: vec![StructuralArgument::whole(
                        place(1),
                        StructuralAccess::SharedBorrow,
                    )],
                    claim_transfers: Vec::new(),
                    result: AbstractStructuralCallResult::Structural {
                        result: op_result(2, 4),
                        selected_evidence: Vec::new(),
                    },
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
                O::ReturnUnit {
                    psi_edge: edge(2),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
        place_facts: Default::default(),
        inlined_origins: Default::default(),
        secret_values: Default::default(),
    };

    let opt_functions: Vec<_> = [&caller, &callee]
        .into_iter()
        .map(|function| reconstruct_psi_optimization_function_seed(function).unwrap())
        .collect();
    let resident_slice_boundary = make_boundary(CheckedBoundaryExecution::CoreResident(
        language_core::sealed_intrinsics::CoreResidentOperation::BorrowSlice,
    ));
    let graphs = optimized_catalog_graph::<optimization_unit::function_ranges::SingleRange>(
        opt_functions.iter(),
        std::iter::once(&resident_slice_boundary),
        &catalog,
        &Default::default(),
        |_, node| Some(Cow::Borrowed(node.operation)),
        None,
    )
    .expect("resident-slice catalog graph");
    let mut analysis = DescriptorAnalysis::for_native_returned_views(&catalog, &graphs);
    let origins = analysis.try_call_origins(machine(1), place(2)).expect(
        "CoreResident::borrow_slice returned view should resolve to caller argument origin",
    );
    assert_eq!(origins.len(), 1);
    let DescriptorCallOrigin::Argument { source, projection } = &origins[0] else {
        panic!("expected caller argument origin, got {:?}", origins[0]);
    };
    assert_eq!(*source, place(1));
    assert!(!projection.exact);

    // Negative twin: an ordinary provider boundary returning a view still fails closed.
    let provider_boundary = make_boundary(CheckedBoundaryExecution::Provider);
    let provider_resolved =
        optimized_catalog_graph::<optimization_unit::function_ranges::SingleRange>(
            opt_functions.iter(),
            std::iter::once(&provider_boundary),
            &catalog,
            &Default::default(),
            |_, node| Some(Cow::Borrowed(node.operation)),
            None,
        )
        .and_then(|provider_graphs| {
            let mut provider_analysis =
                DescriptorAnalysis::for_native_returned_views(&catalog, &provider_graphs);
            provider_analysis
                .try_call_origins(machine(1), place(2))
                .ok()
        });
    assert!(
        provider_resolved.is_none(),
        "ordinary provider boundary must remain fail-closed"
    );
}

#[test]
fn indexed_module_call_with_complete_contents_preserves_sibling_stored_references() {
    use abstract_operations::{
        AbstractCallTarget, AbstractParameter, AbstractStructuralCallResult,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, ObligationId, ScalarType};
    use terminal_psi::{StructuralPathSegment, StructuralTypeShape};
    use terminal_semantics::descriptor_results::DescriptorAnalysis;

    let make_decl = |value: u64, shape: StructuralTypeShape| StructuralTypeDeclaration {
        requires: Vec::new(),
        quotient_carrier: None,
        id: ty(value),
        identity: TerminalIdentityIndex(value as u32),
        declaration_identity: TerminalIdentityIndex(value as u32),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
    };
    let catalog = vec![
        make_decl(
            1,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
        ),
        make_decl(
            2,
            StructuralTypeShape::ElementView {
                element: ty(1),
                access: Some(StructuralAccess::SharedBorrow),
            },
        ),
        make_decl(
            3,
            StructuralTypeShape::Reference {
                referent: ty(1),
                access: StructuralAccess::MutableBorrow,
            },
        ),
        make_decl(
            4,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: TerminalIdentityIndex(40),
                    inline_carrier: None,
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(41),
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(ty(3)),
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        ),
    ];
    let make_param = |place_id: u64, position: u32, type_id: u64, access: StructuralAccess| {
        StructuralParameterDeclaration {
            place: place(place_id),
            position,
            structural_type: ty(type_id),
            multiplicity: StructuralMultiplicity::Unrestricted,
            access,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }
    };

    // Callee receives a borrowed scalar record and a mutable reference-bearing
    // holder, without rewriting the holder's stored reference field.
    let callee = AbstractFunction {
        machine: machine(2),
        attachment: None,
        entry: block(1),
        parameters: std::sync::Arc::from([]),
        structural_parameters: std::sync::Arc::from([
            make_param(1, 0, 1, StructuralAccess::SharedBorrow),
            make_param(2, 1, 4, StructuralAccess::MutableBorrow),
        ]),
        result: AbstractFunctionResult::Unit,
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks: vec![body(
            1,
            vec![O::ReturnUnit {
                psi_edge: edge(1),
                cleanup_actions: Vec::new(),
            }],
        )],
        place_facts: Default::default(),
        inlined_origins: Default::default(),
        secret_values: Default::default(),
    };

    // Caller passes a runtime-indexed element `@view[index]` alongside
    // `@mutable holder`. `arguments[0]` is `None`, while `argument_contents[0]`
    // is `Some(...)`, so `adapt_module_call` must rely on the callee's summary
    // rather than treating the call as escaped and clobbering `holder`'s stored
    // reference slot.
    let index_value = ValueId::new(1).unwrap();
    let caller = AbstractFunction {
        machine: machine(1),
        attachment: None,
        entry: block(1),
        parameters: std::sync::Arc::from([AbstractParameter {
            value: index_value,
            scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        }]),
        structural_parameters: std::sync::Arc::from([
            make_param(1, 0, 2, StructuralAccess::SharedBorrow),
            make_param(2, 1, 4, StructuralAccess::MutableBorrow),
        ]),
        result: AbstractFunctionResult::Unit,
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks: vec![body(
            1,
            vec![
                O::CallStructural {
                    psi_operation: op(1),
                    suspension_crossing: None,
                    callee: AbstractCallTarget::Machine(machine(2)),
                    opening: None,
                    arguments: Vec::new(),
                    structural_arguments: vec![
                        StructuralArgument {
                            place: place(1),
                            path: vec![StructuralPathSegment::RuntimeIndex {
                                index: index_value,
                                obligation: ObligationId::new(1).unwrap(),
                            }]
                            .into(),
                            access: StructuralAccess::SharedBorrow,
                        },
                        StructuralArgument::whole(place(2), StructuralAccess::MutableBorrow),
                    ],
                    claim_transfers: Vec::new(),
                    result: AbstractStructuralCallResult::Unit,
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
                O::ReturnUnit {
                    psi_edge: edge(2),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
        place_facts: Default::default(),
        inlined_origins: Default::default(),
        secret_values: Default::default(),
    };

    let opt_functions: Vec<_> = [&caller, &callee]
        .into_iter()
        .map(|function| reconstruct_psi_optimization_function_seed(function).unwrap())
        .collect();
    let graphs = optimized_reference_catalog_graph(
        opt_functions.iter(),
        std::iter::empty(),
        &catalog,
        &Default::default(),
        |_, node| Some(Cow::Borrowed(node.operation)),
    )
    .expect("indexed call reference catalog graph");
    let caller_graph = graphs
        .iter()
        .find(|row| row.id == machine(1))
        .expect("caller graph");
    let call_step = &caller_graph.flow[&(block(1), 0)];
    assert!(
        !call_step.may_escape,
        "complete argument_contents on an indexed call must not mark the call escaped"
    );
    assert!(
        call_step.definitions.is_empty(),
        "complete argument_contents must not clobber sibling stored-reference slots"
    );

    let mut analysis = DescriptorAnalysis::with_reference_slots(&catalog, &graphs);
    let effects = analysis
        .stored_effects(machine(1))
        .expect("caller stored_effects must remain observed across indexed module call");
    assert!(effects.is_empty());
}
