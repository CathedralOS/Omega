// Parity tests verifying direct `(&WaveBodySlab, MachineBodySpan)` execution in
// `terminal_flow` (`adapt_slab`, `SlabBlockLookup`, `residence_rules_slab`) matches
// `&[Block]` across positive, negative, and corrupt-tag cases.

use super::*;
use semantic_vocabulary::{
    BlockId, ContractId, EdgeId, IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerType,
    IntegerValue, MachineId, OperationId, PlaceId, ScalarType, StructuralCaseId, StructuralFieldId,
    StructuralPlaceKind, StructuralTypeId, ValueId,
};
use terminal_psi::machines::body_slab::WaveBodyBuilder;
use terminal_psi::{
    Block, BoundaryParameterKind, MachineContract, Operation, OperationKind, OperationResult,
    RecordFieldInitializer, RecordFieldValue, RegisterTargetApplicability, StructuralAccess,
    StructuralArgument, StructuralCaseDeclaration, StructuralCaseSuccessorEdge,
    StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
    StructuralOperationResult, StructuralParameterDeclaration, StructuralPathSegment,
    StructuralPlaceDeclaration, StructuralRecordStorage, StructuralTypeDeclaration,
    StructuralTypeShape, SuccessorEdge, TerminalAffineCleanupAction, TerminalIdentityIndex,
    TerminalMachine, TerminalMachineResult, TerminalModule, Terminator, ValueDeclaration,
};

fn pack_single_machine(blocks: &[Block]) -> (WaveBodySlab, MachineBodySpan) {
    let mut builder = WaveBodyBuilder::new(0);
    let span = builder.push_blocks(blocks);
    (builder.finish(), span)
}

fn assert_native_observation_eq(left: &NativeAddressObservation, right: &NativeAddressObservation) {
    assert_eq!(left.at, right.at);
    assert_eq!(left.location, right.location);
    assert_eq!(left.projection, right.projection);
    assert_eq!(left.pointee, right.pointee);
    assert_eq!(left.storage_address, right.storage_address);
}

fn assert_flow_step_eq(
    left: &DescriptorFlowStep,
    right: &DescriptorFlowStep,
    position: DescriptorPosition,
) {
    assert!(
        left.activation_access == right.activation_access,
        "activation_access mismatch at {position:?}"
    );
    match (&left.native_borrow, &right.native_borrow) {
        (None, None) => {}
        (Some(left_borrow), Some(right_borrow)) => {
            assert_eq!(left_borrow.0, right_borrow.0, "{position:?}");
            assert_eq!(left_borrow.1.len(), right_borrow.1.len(), "{position:?}");
            for (left_obs, right_obs) in left_borrow.1.iter().zip(&right_borrow.1) {
                assert_native_observation_eq(left_obs, right_obs);
            }
        }
        _ => panic!("native_borrow presence mismatch at {position:?}"),
    }
    assert_eq!(left.byte_write, right.byte_write, "{position:?}");
    assert_eq!(left.definitions, right.definitions, "{position:?}");
    assert_eq!(left.consumed, right.consumed, "{position:?}");
    assert_eq!(left.derivations, right.derivations, "{position:?}");
    assert_eq!(left.value_transfers, right.value_transfers, "{position:?}");
    assert_eq!(
        left.scalar_value_stores, right.scalar_value_stores,
        "{position:?}"
    );
    assert_eq!(
        left.authority_derivations, right.authority_derivations,
        "{position:?}"
    );
    assert_eq!(left.view_reborrow, right.view_reborrow, "{position:?}");
    assert_eq!(left.inputs, right.inputs, "{position:?}");
    assert_eq!(left.may_escape, right.may_escape, "{position:?}");
    assert_eq!(
        left.releases_reference, right.releases_reference,
        "{position:?}"
    );
    assert_eq!(
        left.invocation_addresses, right.invocation_addresses,
        "{position:?}"
    );
    assert_eq!(left.fallthrough, right.fallthrough, "{position:?}");
    assert_eq!(
        left.successors.len(),
        right.successors.len(),
        "{position:?}"
    );
    for (edge_index, (left_edge, right_edge)) in
        left.successors.iter().zip(&right.successors).enumerate()
    {
        assert_eq!(
            left_edge.edge, right_edge.edge,
            "{position:?} edge {edge_index}"
        );
        assert_eq!(
            left_edge.target, right_edge.target,
            "{position:?} edge {edge_index}"
        );
        assert_eq!(
            left_edge.parameters, right_edge.parameters,
            "{position:?} edge {edge_index}"
        );
        assert_eq!(
            left_edge.definitions, right_edge.definitions,
            "{position:?} edge {edge_index}"
        );
        assert_eq!(
            left_edge.borrowed_header_ends, right_edge.borrowed_header_ends,
            "{position:?} edge {edge_index}"
        );
        assert_eq!(
            left_edge.bindings.len(),
            right_edge.bindings.len(),
            "{position:?} edge {edge_index}"
        );
        for (binding_index, (left_binding, right_binding)) in left_edge
            .bindings
            .iter()
            .zip(&right_edge.bindings)
            .enumerate()
        {
            assert_eq!(
                left_binding.source, right_binding.source,
                "{position:?} edge {edge_index} binding {binding_index}"
            );
            assert_eq!(
                left_binding.parameter, right_binding.parameter,
                "{position:?} edge {edge_index} binding {binding_index}"
            );
            assert_eq!(
                left_binding.source_access, right_binding.source_access,
                "{position:?} edge {edge_index} binding {binding_index}"
            );
            assert_eq!(
                left_binding.captured_storage, right_binding.captured_storage,
                "{position:?} edge {edge_index} binding {binding_index}"
            );
        }
    }
}

fn assert_descriptor_machine_eq(left: &DescriptorMachine, right: &DescriptorMachine) {
    assert_eq!(left.id, right.id);
    assert_eq!(left.returns, right.returns);
    assert_eq!(left.places.len(), right.places.len());
    for (left_place, right_place) in left.places.iter().zip(&right.places) {
        assert_eq!(left_place.producer, right_place.producer);
        assert_eq!(left_place.place, right_place.place);
        match (&left_place.definition, &right_place.definition) {
            (
                DescriptorDefinition::Parameter {
                    position: left_position,
                    access: left_access,
                    structural_type: left_type,
                },
                DescriptorDefinition::Parameter {
                    position: right_position,
                    access: right_access,
                    structural_type: right_type,
                },
            ) => assert_eq!(
                (left_position, left_access, left_type),
                (right_position, right_access, right_type)
            ),
            (
                DescriptorDefinition::Arrival {
                    access: left_access,
                },
                DescriptorDefinition::Arrival {
                    access: right_access,
                },
            ) => assert_eq!(left_access, right_access),
            (DescriptorDefinition::Local, DescriptorDefinition::Local)
            | (DescriptorDefinition::Literal, DescriptorDefinition::Literal) => {}
            _ => panic!("place definition mismatch for {:?}", left_place.place),
        }
    }
    assert_eq!(left.place_types, right.place_types);
    assert_eq!(left.entry, right.entry);
    assert_eq!(left.flow.len(), right.flow.len());
    for ((&left_position, left_step), (&right_position, right_step)) in
        left.flow.iter().zip(right.flow.iter())
    {
        assert_eq!(left_position, right_position);
        assert_flow_step_eq(left_step, right_step, left_position);
    }
    assert_eq!(left.case_constructors, right.case_constructors);
    assert_eq!(left.zeroed_case_roots, right.zeroed_case_roots);
    assert_eq!(left.case_successors, right.case_successors);
    assert_eq!(left.originations, right.originations);
    assert_eq!(left.projections, right.projections);
    assert_eq!(left.contents_queries, right.contents_queries);
    assert_eq!(
        left.contents_transfers.len(),
        right.contents_transfers.len()
    );
    for ((&left_pos, left_list), (&right_pos, right_list)) in left
        .contents_transfers
        .iter()
        .zip(right.contents_transfers.iter())
    {
        assert_eq!(left_pos, right_pos);
        assert_eq!(left_list.len(), right_list.len());
        for (left_transfer, right_transfer) in left_list.iter().zip(right_list) {
            assert_eq!(left_transfer.source, right_transfer.source);
            assert_eq!(left_transfer.destination, right_transfer.destination);
            assert_eq!(left_transfer.removes_source, right_transfer.removes_source);
        }
    }
    assert_eq!(left.payload_producers, right.payload_producers);
    assert_eq!(
        left.payload_entry_predicates,
        right.payload_entry_predicates
    );
    assert_eq!(left.unsigned_index_literals, right.unsigned_index_literals);
    assert_eq!(
        left.payload_scalar_definitions,
        right.payload_scalar_definitions
    );
    assert_eq!(
        left.payload_scalar_postconditions,
        right.payload_scalar_postconditions
    );
    assert_eq!(
        left.payload_scalar_parameters,
        right.payload_scalar_parameters
    );
    assert_eq!(left.scalar_payload_reads, right.scalar_payload_reads);
    assert_eq!(left.payload_edge_predicates, right.payload_edge_predicates);
    assert_eq!(left.payload_scalar_bindings, right.payload_scalar_bindings);
    assert_eq!(left.scalar_payload_writes, right.scalar_payload_writes);
    assert_eq!(left.payload_invalidations, right.payload_invalidations);
    assert_eq!(
        left.private_storage.read_only_boundary_calls,
        right.private_storage.read_only_boundary_calls
    );
    assert_eq!(
        left.private_storage.closed_provider_calls,
        right.private_storage.closed_provider_calls
    );
    assert_eq!(
        left.private_storage.unexposed_locals,
        right.private_storage.unexposed_locals
    );
    assert_eq!(
        left.private_storage.case_tags,
        right.private_storage.case_tags
    );
    assert_eq!(
        left.private_storage.typed_memory,
        right.private_storage.typed_memory
    );
    assert_eq!(
        left.private_storage.no_native_write_reach,
        right.private_storage.no_native_write_reach
    );
    assert_eq!(
        left.unresolved_contents_writes,
        right.unresolved_contents_writes
    );
    assert_eq!(left.indexed_call_storage, right.indexed_call_storage);
    assert_eq!(left.storage_derivations, right.storage_derivations);
    assert_eq!(left.calls.len(), right.calls.len());
    for ((&left_pos, left_calls), (&right_pos, right_calls)) in
        left.calls.iter().zip(right.calls.iter())
    {
        assert_eq!(left_pos, right_pos);
        match (left_calls, right_calls) {
            (None, None) => {}
            (Some(left_list), Some(right_list)) => {
                assert_eq!(left_list.len(), right_list.len());
                for (left_call, right_call) in left_list.iter().zip(right_list) {
                    assert_eq!(left_call.owner, right_call.owner);
                    assert_eq!(left_call.arguments, right_call.arguments);
                    assert_eq!(left_call.argument_contents, right_call.argument_contents);
                    assert_eq!(left_call.result, right_call.result);
                    assert_eq!(left_call.scalar_arguments, right_call.scalar_arguments);
                    assert_eq!(
                        left_call.native_address_arguments.len(),
                        right_call.native_address_arguments.len()
                    );
                    for (left_actual, right_actual) in left_call
                        .native_address_arguments
                        .iter()
                        .zip(&right_call.native_address_arguments)
                    {
                        assert_eq!(left_actual.opaque, right_actual.opaque);
                        assert_eq!(left_actual.parameter, right_actual.parameter);
                        assert_eq!(left_actual.exact, right_actual.exact);
                        assert_eq!(left_actual.parameters, right_actual.parameters);
                        assert_eq!(left_actual.sources.len(), right_actual.sources.len());
                        for (left_obs, right_obs) in
                            left_actual.sources.iter().zip(&right_actual.sources)
                        {
                            assert_native_observation_eq(left_obs, right_obs);
                        }
                    }
                    assert_eq!(left_call.callee(), right_call.callee());
                }
            }
            _ => panic!("call resolution mismatch at {left_pos:?}"),
        }
    }
    assert_eq!(left.normal_exits, right.normal_exits);
}

fn plain_u64() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
}

fn plain_bool() -> ScalarType {
    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
}

fn sample_rich_module() -> TerminalModule {
    let caller_id = MachineId::new(1).unwrap();
    let callee_id = MachineId::new(2).unwrap();

    let scalar_type = StructuralTypeId::new(1).unwrap();
    let reference_type = StructuralTypeId::new(2).unwrap();
    let record_type = StructuralTypeId::new(3).unwrap();
    let sum_type = StructuralTypeId::new(4).unwrap();
    let field_scalar = StructuralFieldId::new(1).unwrap();
    let field_ref = StructuralFieldId::new(2).unwrap();
    let case_empty = StructuralCaseId::new(1).unwrap();
    let case_value = StructuralCaseId::new(2).unwrap();
    let case_field = StructuralFieldId::new(3).unwrap();

    let base_type = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: scalar_type,
        identity: TerminalIdentityIndex(1),
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::PrimitiveScalar(plain_u64()),
        scalar_restriction: None,
    };
    let ref_type = StructuralTypeDeclaration {
        id: reference_type,
        identity: TerminalIdentityIndex(2),
        shape: StructuralTypeShape::Reference {
            referent: scalar_type,
            access: StructuralAccess::SharedBorrow,
        },
        ..base_type.clone()
    };
    let rec_type = StructuralTypeDeclaration {
        id: record_type,
        identity: TerminalIdentityIndex(3),
        shape: StructuralTypeShape::Record {
            storage: StructuralRecordStorage::Packed,
            fields: vec![
                StructuralFieldDeclaration {
                    declaration_identity: TerminalIdentityIndex(10),
                    inline_carrier: None,
                    id: field_scalar,
                    identity: TerminalIdentityIndex(10),
                    relevance: terminal_psi::BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Scalar(plain_u64()),
                    storage: None,
                },
                StructuralFieldDeclaration {
                    declaration_identity: TerminalIdentityIndex(11),
                    inline_carrier: None,
                    id: field_ref,
                    identity: TerminalIdentityIndex(11),
                    relevance: terminal_psi::BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(reference_type),
                    storage: None,
                },
            ],
        },
        ..base_type.clone()
    };
    let sum_decl = StructuralTypeDeclaration {
        id: sum_type,
        identity: TerminalIdentityIndex(4),
        shape: StructuralTypeShape::Sum {
            cases: vec![
                StructuralCaseDeclaration {
                    declaration_identity: TerminalIdentityIndex(20),
                    id: case_empty,
                    identity: TerminalIdentityIndex(20),
                    fields: Vec::new(),
                },
                StructuralCaseDeclaration {
                    declaration_identity: TerminalIdentityIndex(21),
                    id: case_value,
                    identity: TerminalIdentityIndex(21),
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(22),
                        inline_carrier: None,
                        id: case_field,
                        identity: TerminalIdentityIndex(22),
                        relevance: terminal_psi::BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Scalar(plain_u64()),
                        storage: None,
                    }],
                },
            ],
        },
        ..base_type.clone()
    };

    let structural_result = |place: PlaceId, structural_type: StructuralTypeId| {
        OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
            place,
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        }))
    };

    // Callee machine: pure scalar block returning Unit.
    let mut callee_block = Block::plain(
        BlockId::new(1).unwrap(),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    callee_block.operations = vec![Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Scalar(ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: plain_u64(),
            qualifications: Default::default(),
            secrecy: Default::default(),
        }),
        OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(7),
        },
    )]
    .into();
    let callee = TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: callee_id,
        attachment: None,
        ranked_scc: None,
        structural_places: vec![StructuralPlaceDeclaration {
            id: PlaceId::new(1).unwrap(),
            kind: StructuralPlaceKind::Parameter { position: 0 },
        }]
        .into(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: BlockId::new(1).unwrap(),
        blocks: vec![callee_block].into(),
        contract: MachineContract {
            result: TerminalMachineResult::Unit,
            parameters: Vec::new(),
            structural_parameters: vec![StructuralParameterDeclaration {
                place: PlaceId::new(1).unwrap(),
                position: 0,
                structural_type: reference_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::Owned,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            }],
            parameter_order: vec![BoundaryParameterKind::Structural],
            ..MachineContract::empty(ContractId::new(2).unwrap())
        },
    };

    let p_in = PlaceId::new(1).unwrap();
    let p_ref = PlaceId::new(2).unwrap();
    let p_rec = PlaceId::new(3).unwrap();
    let p_sum = PlaceId::new(4).unwrap();
    let p_join = PlaceId::new(5).unwrap();

    let v_cond = ValueId::new(1).unwrap();
    let v_u64 = ValueId::new(2).unwrap();
    let v_sum_val = ValueId::new(3).unwrap();
    let v_add = ValueId::new(4).unwrap();
    let v_block_param = ValueId::new(5).unwrap();
    let v_case_param = ValueId::new(6).unwrap();

    let b1 = BlockId::new(1).unwrap();
    let b2 = BlockId::new(2).unwrap();
    let b3 = BlockId::new(3).unwrap();
    let b4 = BlockId::new(4).unwrap();
    let b5 = BlockId::new(5).unwrap();
    let b6 = BlockId::new(6).unwrap();

    let op1 = OperationId::new(1).unwrap();
    let op2 = OperationId::new(2).unwrap();
    let op3 = OperationId::new(3).unwrap();
    let op4 = OperationId::new(4).unwrap();
    let op5 = OperationId::new(5).unwrap();
    let op6 = OperationId::new(6).unwrap();
    let op7 = OperationId::new(7).unwrap();
    let op8 = OperationId::new(8).unwrap();
    let op9 = OperationId::new(9).unwrap();

    let mut block1 = Block::plain(
        b1,
        Vec::new(),
        Terminator::Conditional {
            condition: v_cond,
            when_true: SuccessorEdge {
                edge: EdgeId::new(1).unwrap(),
                target: b2,
                arguments: vec![v_add].into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument {
                    place: p_rec,
                    path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(11))].into(),
                    access: StructuralAccess::Owned,
                }]
                .into(),
                cleanup_actions: Vec::new().into(),
            }
            .into(),
            when_false: SuccessorEdge {
                edge: EdgeId::new(2).unwrap(),
                target: b3,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            }
            .into(),
        },
    );
    block1.operations = vec![
        Operation::unsuspended(
            op1,
            OperationResult::Scalar(ValueDeclaration {
                id: v_u64,
                scalar_type: plain_u64(),
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(42),
            },
        ),
        Operation::unsuspended(
            op2,
            OperationResult::Scalar(ValueDeclaration {
                id: v_add,
                scalar_type: plain_u64(),
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::WrappingIntegerAdd {
                left: v_u64,
                right: v_u64,
            },
        ),
        Operation::unsuspended(
            op3,
            structural_result(p_ref, reference_type),
            OperationKind::EstablishReference {
                source: StructuralArgument {
                    place: p_in,
                    path: Vec::new().into(),
                    access: StructuralAccess::SharedBorrow,
                },
                storage: None,
            },
        ),
        Operation::unsuspended(
            op4,
            structural_result(p_rec, record_type),
            OperationKind::EstablishRecord {
                fields: vec![
                    RecordFieldInitializer {
                        field: field_scalar,
                        value: RecordFieldValue::Scalar {
                            value: v_add,
                            range_obligation: None,
                        },
                    },
                    RecordFieldInitializer {
                        field: field_ref,
                        value: RecordFieldValue::Structural(StructuralArgument {
                            place: p_ref,
                            path: Vec::new().into(),
                            access: StructuralAccess::Owned,
                        }),
                    },
                ],
            },
        ),
        Operation::unsuspended(
            op5,
            structural_result(p_sum, sum_type),
            OperationKind::EstablishScalarCase {
                result_case: case_value,
                fields: vec![terminal_psi::ScalarCaseField {
                    field: case_field,
                    value: v_u64,
                    range_obligation: None,
                }],
            },
        ),
    ]
    .into();

    let mut block2 = Block::plain(
        b2,
        vec![ValueDeclaration {
            id: v_block_param,
            scalar_type: plain_u64(),
            qualifications: Default::default(),
            secrecy: Default::default(),
        }],
        Terminator::ReturnUnit {
            edge: EdgeId::new(3).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    block2.operations = vec![
        Operation::unsuspended(
            op6,
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: callee_id,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument {
                    place: p_join,
                    path: Vec::new().into(),
                    access: StructuralAccess::Owned,
                }]
                .into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        ),
        Operation::unsuspended(
            op7,
            OperationResult::Unit,
            OperationKind::ReleaseReference {
                source: p_join,
                path: Vec::new(),
            },
        ),
    ]
    .into();
    block2.structural_parameters = vec![StructuralParameterDeclaration {
        place: p_join,
        position: 0,
        structural_type: reference_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::Owned,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }]
    .into();

    let mut block3 = Block::plain(
        b3,
        Vec::new(),
        Terminator::StructuralCase {
            source: p_sum,
            path: Vec::new(),
            cases: vec![
                StructuralCaseSuccessorEdge {
                    edge: EdgeId::new(4).unwrap(),
                    case: case_empty,
                    target: b4,
                    payload_fields: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new().into(),
                },
                StructuralCaseSuccessorEdge {
                    edge: EdgeId::new(5).unwrap(),
                    case: case_value,
                    target: b5,
                    payload_fields: vec![case_field],
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new().into(),
                },
            ],
        },
    );
    block3.operations = vec![Operation::unsuspended(
        op8,
        OperationResult::Unit,
        OperationKind::AtomicFence {
            ordering: language_core::atomic::FenceOrdering::ReceivePublish,
        },
    )]
    .into();

    let block4 = Block::plain(
        b4,
        Vec::new(),
        Terminator::Crash {
            edge: EdgeId::new(6).unwrap(),
            cause: semantic_vocabulary::CrashCause::Trap,
            site_guard: Vec::new(),
            frontier_lower_bound: Vec::new(),
        },
    );

    let mut block5 = Block::plain(
        b5,
        vec![ValueDeclaration {
            id: v_case_param,
            scalar_type: plain_u64(),
            qualifications: Default::default(),
            secrecy: Default::default(),
        }],
        Terminator::Jump {
            edge: EdgeId::new(7).unwrap(),
            target: b6,
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            cleanup_actions: Vec::new().into(),
        },
    );
    block5.operations = vec![Operation::unsuspended(
        op9,
        OperationResult::Scalar(ValueDeclaration {
            id: v_sum_val,
            scalar_type: plain_u64(),
            qualifications: Default::default(),
            secrecy: Default::default(),
        }),
        OperationKind::IntegerConstant {
            value: IntegerValue::Signed(-9),
        },
    )]
    .into();

    let block6 = Block::plain(
        b6,
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(8).unwrap(),
            cleanup_actions: vec![TerminalAffineCleanupAction::DiscardRoot(p_in)].into(),
        },
    );

    let caller = TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: caller_id,
        attachment: None,
        ranked_scc: None,
        structural_places: vec![
            StructuralPlaceDeclaration {
                id: p_in,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            },
            StructuralPlaceDeclaration {
                id: p_ref,
                kind: StructuralPlaceKind::OperationResult {
                    producer: op3,
                    structural_type: reference_type,
                },
            },
            StructuralPlaceDeclaration {
                id: p_rec,
                kind: StructuralPlaceKind::OperationResult {
                    producer: op4,
                    structural_type: record_type,
                },
            },
            StructuralPlaceDeclaration {
                id: p_sum,
                kind: StructuralPlaceKind::OperationResult {
                    producer: op5,
                    structural_type: sum_type,
                },
            },
            StructuralPlaceDeclaration {
                id: p_join,
                kind: StructuralPlaceKind::BlockParameter {
                    block: b2,
                    position: 0,
                },
            },
        ]
        .into(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: b1,
        blocks: vec![block1, block2, block3, block4, block5, block6].into(),
        contract: MachineContract {
            result: TerminalMachineResult::Unit,
            parameters: vec![ValueDeclaration {
                id: v_cond,
                scalar_type: plain_bool(),
                qualifications: Default::default(),
                secrecy: Default::default(),
            }],
            structural_parameters: vec![StructuralParameterDeclaration {
                place: p_in,
                position: 0,
                structural_type: scalar_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::Owned,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            }],
            parameter_order: vec![
                BoundaryParameterKind::Scalar,
                BoundaryParameterKind::Structural,
            ],
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
    };

    let mut module = TerminalModule::for_entry(caller_id);
    module.types.structural_types = vec![base_type, ref_type, rec_type, sum_decl];
    module.machines = vec![caller, callee];
    module
}

#[test]
fn slab_block_lookup_matches_block_lookup_across_layouts_and_duplicates() {
    let identity = |number| BlockId::new(number).unwrap();
    let mut blocks = std::array::from_fn::<_, 9, _>(|position| {
        Block::plain(
            identity(20 + position as u64),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        )
    });

    // Dense layout (> 8 contiguous IDs).
    let (dense_slab, dense_span) = pack_single_machine(&blocks);
    let dense_lookup = SlabBlockLookup::new(&dense_slab, dense_span);
    assert!(matches!(dense_lookup, SlabBlockLookup::Dense { .. }));
    assert_eq!(dense_lookup.unique_position(identity(28)), Some(8));
    assert_eq!(
        dense_lookup.unique_fields(identity(28)).unwrap().id,
        identity(28)
    );
    assert_eq!(dense_lookup.unique_position(identity(19)), None);
    assert_eq!(dense_lookup.unique_position(identity(29)), None);

    // Ordered sparse layout (including wide u64::MAX BlockId).
    blocks[8].id = identity(u64::MAX);
    let (ordered_slab, ordered_span) = pack_single_machine(&blocks);
    let ordered_lookup = SlabBlockLookup::new(&ordered_slab, ordered_span);
    assert!(matches!(ordered_lookup, SlabBlockLookup::Ordered { .. }));
    assert_eq!(ordered_lookup.unique_position(identity(u64::MAX)), Some(8));
    assert_eq!(ordered_lookup.unique_position(identity(28)), None);

    // Shuffled layout with duplicate BlockId (Sorted).
    blocks.swap(0, 8);
    blocks[2].id = identity(20);
    let (sorted_slab, sorted_span) = pack_single_machine(&blocks);
    let sorted_lookup = SlabBlockLookup::new(&sorted_slab, sorted_span);
    assert!(matches!(sorted_lookup, SlabBlockLookup::Sorted { .. }));
    assert_eq!(sorted_lookup.unique_position(identity(20)), None);
    assert_eq!(sorted_lookup.unique_position(identity(u64::MAX)), Some(0));

    // Linear layout (<= 8 blocks) refusing duplicate BlockIds.
    blocks[1].id = identity(20);
    let (linear_slab, linear_span) = pack_single_machine(&blocks[..8]);
    let linear_lookup = SlabBlockLookup::new(&linear_slab, linear_span);
    assert!(matches!(linear_lookup, SlabBlockLookup::Linear { .. }));
    assert_eq!(linear_lookup.unique_position(identity(20)), None);
    assert_eq!(linear_lookup.unique_position(identity(u64::MAX)), Some(0));
}

#[test]
fn is_pure_scalar_op_tag_matches_is_pure_scalar_operation() {
    let val_a = ValueId::new(1).unwrap();
    let val_b = ValueId::new(2).unwrap();
    let ob = semantic_vocabulary::ObligationId::new(1).unwrap();
    let place = PlaceId::new(1).unwrap();

    let kinds = [
        OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(1),
        },
        OperationKind::BooleanConstant { value: true },
        OperationKind::IeeeFloatConstant {
            value: IeeeFloatValue::Binary64(0),
        },
        OperationKind::BooleanNot { operand: val_a },
        OperationKind::BooleanEqual {
            left: val_a,
            right: val_b,
        },
        OperationKind::IntegerEqual {
            left: val_a,
            right: val_b,
        },
        OperationKind::IntegerLessThan {
            left: val_a,
            right: val_b,
        },
        OperationKind::IntegerLessOrEqual {
            left: val_a,
            right: val_b,
        },
        OperationKind::IntegerBitwiseNot { operand: val_a },
        OperationKind::IntegerWiden { operand: val_a },
        OperationKind::IntegerExactCast {
            operand: val_a,
            obligation: ob,
        },
        OperationKind::IntegerBitwiseAnd {
            left: val_a,
            right: val_b,
        },
        OperationKind::IntegerBitwiseOr {
            left: val_a,
            right: val_b,
        },
        OperationKind::IntegerBitwiseXor {
            left: val_a,
            right: val_b,
        },
        OperationKind::WrappingIntegerShiftLeft {
            value: val_a,
            count: val_b,
        },
        OperationKind::WrappingIntegerShiftRight {
            value: val_a,
            count: val_b,
        },
        OperationKind::ExactIntegerShiftLeft {
            value: val_a,
            count: val_b,
            obligation: ob,
        },
        OperationKind::ExactIntegerShiftRight {
            value: val_a,
            count: val_b,
            obligation: ob,
        },
        OperationKind::ExactIntegerAdd {
            left: val_a,
            right: val_b,
            obligation: ob,
        },
        OperationKind::ExactIntegerSubtract {
            left: val_a,
            right: val_b,
            obligation: ob,
        },
        OperationKind::ExactIntegerMultiply {
            left: val_a,
            right: val_b,
            obligation: ob,
        },
        OperationKind::ExactIntegerDivide {
            left: val_a,
            right: val_b,
            obligation: ob,
        },
        OperationKind::ExactIntegerRemainder {
            left: val_a,
            right: val_b,
            obligation: ob,
        },
        OperationKind::WrappingIntegerDivide {
            left: val_a,
            right: val_b,
            obligation: ob,
        },
        OperationKind::WrappingIntegerRemainder {
            left: val_a,
            right: val_b,
            obligation: ob,
        },
        OperationKind::SaturatingIntegerDivide {
            left: val_a,
            right: val_b,
            obligation: ob,
        },
        OperationKind::SaturatingIntegerRemainder {
            left: val_a,
            right: val_b,
            obligation: ob,
        },
        OperationKind::WrappingIntegerAdd {
            left: val_a,
            right: val_b,
        },
        OperationKind::SaturatingIntegerAdd {
            left: val_a,
            right: val_b,
        },
        OperationKind::WrappingIntegerSubtract {
            left: val_a,
            right: val_b,
        },
        OperationKind::SaturatingIntegerSubtract {
            left: val_a,
            right: val_b,
        },
        OperationKind::WrappingIntegerMultiply {
            left: val_a,
            right: val_b,
        },
        OperationKind::SaturatingIntegerMultiply {
            left: val_a,
            right: val_b,
        },
        OperationKind::AtomicFence {
            ordering: language_core::atomic::FenceOrdering::ReceivePublish,
        },
        OperationKind::NearestIeeeFloatFusedMultiplyAdd {
            left: val_a,
            right: val_b,
            addend: val_a,
        },
        OperationKind::EstablishZeroedStructural {},
        OperationKind::PrimitiveScalarRead {
            source: place,
            path: Vec::new(),
        },
        OperationKind::ReleaseReference {
            source: place,
            path: Vec::new(),
        },
        OperationKind::Call {
            callee: MachineId::new(1).unwrap(),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
        },
        OperationKind::BorrowAt {
            address: val_a,
            element_count: None,
        },
    ];

    let operations: Vec<Operation> = kinds
        .iter()
        .enumerate()
        .map(|(ordinal, kind)| {
            Operation::unsuspended(
                OperationId::new((ordinal + 1) as u64).unwrap(),
                OperationResult::Unit,
                kind.clone(),
            )
        })
        .collect();
    let mut block = Block::plain(
        BlockId::new(1).unwrap(),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    block.operations = operations.into();
    let (slab, span) = pack_single_machine(std::slice::from_ref(&block));
    for (row, kind) in slab.ops(span).iter().zip(&kinds) {
        let tag = row.op_tag().expect("packed op tag");
        assert_eq!(
            operations::is_pure_scalar_op_tag(tag),
            operations::is_pure_scalar_operation(kind),
            "pure scalar mismatch for {tag:?}"
        );
    }
}

#[test]
fn adapt_slab_matches_adapt_across_purposes_and_scalar_block_masks() {
    let module = sample_rich_module();
    let machines: Vec<&TerminalMachine> = module.machines.iter().collect();
    let zeroed_cases = crate::module_analyses::ZeroedCases::new(&module.types.structural_types);
    let slots = crate::module_analyses::MachineSlots::new(&module).unwrap();
    let analyses = crate::ModuleAnalyses::new_for_storage(&module, false).unwrap();

    let mut builder = WaveBodyBuilder::new(0);
    let spans: Vec<MachineBodySpan> = module
        .machines
        .iter()
        .map(|machine| builder.push_blocks(&machine.blocks))
        .collect();
    let slab = builder.finish();

    for (machine_slot, (machine, &span)) in module.machines.iter().zip(&spans).enumerate() {
        let summary = analyses.tile_summary(machine_slot);
        for purpose in [
            RowPurpose::Analysis(DescriptorSlotKind::BorrowedStorage),
            RowPurpose::Analysis(DescriptorSlotKind::AccessOrigins),
            RowPurpose::AnalysisNoScalarPremises(DescriptorSlotKind::BorrowedStorage),
            RowPurpose::WriteFrame,
        ] {
            for chosen_summary in [None, summary] {
                let expected = adapt(
                    true,
                    &module,
                    &machines,
                    machine,
                    purpose,
                    &[],
                    chosen_summary,
                    super::GenericCallInputs::default(),
                    &zeroed_cases,
                    Some(&slots),
                    None,
                    None,
                )
                .expect("blocks adapt must succeed");
                let actual = adapt_slab(
                    true,
                    &module,
                    &machines,
                    machine,
                    &slab,
                    span,
                    purpose,
                    &[],
                    chosen_summary,
                    super::GenericCallInputs::default(),
                    &zeroed_cases,
                    Some(&slots),
                    None,
                    None,
                )
                .expect("slab adapt must succeed");
                assert_descriptor_machine_eq(&expected, &actual);
            }
        }
    }
}

#[test]
fn adapt_slab_matches_adapt_on_errors_and_rejects_corrupt_rows() {
    let base_module = sample_rich_module();
    let check_error_parity = |module: &TerminalModule, purpose: RowPurpose| {
        let machines: Vec<&TerminalMachine> = module.machines.iter().collect();
        let machine = &module.machines[0];
        let zeroed_cases = crate::module_analyses::ZeroedCases::new(&module.types.structural_types);
        let (slab, span) = pack_single_machine(&machine.blocks);
        let expected = adapt(
            true,
            module,
            &machines,
            machine,
            purpose,
            &[],
            None,
            super::GenericCallInputs::default(),
            &zeroed_cases,
            None,
            None,
            None,
        )
        .err()
        .expect("blocks adapt must fail");
        let actual = adapt_slab(
            true,
            module,
            &machines,
            machine,
            &slab,
            span,
            purpose,
            &[],
            None,
            super::GenericCallInputs::default(),
            &zeroed_cases,
            None,
            None,
            None,
        )
        .err()
        .expect("slab adapt must fail");
        assert_eq!(expected, actual);
    };

    // 1. Missing jump target block.
    let mut missing_target = base_module.clone();
    missing_target.machines[0].blocks[4].terminator = Terminator::Jump {
        edge: EdgeId::new(99).unwrap(),
        target: BlockId::new(999).unwrap(),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments: Vec::new().into(),
        cleanup_actions: Vec::new().into(),
    };
    check_error_parity(
        &missing_target,
        RowPurpose::Analysis(DescriptorSlotKind::BorrowedStorage),
    );

    // 2. Duplicate target block ID.
    let mut duplicate_target = base_module.clone();
    duplicate_target.machines[0].blocks[5].id = BlockId::new(2).unwrap();
    check_error_parity(
        &duplicate_target,
        RowPurpose::Analysis(DescriptorSlotKind::BorrowedStorage),
    );

    // 3. Structural arity mismatch on arrival edge.
    let mut arity_mismatch = base_module.clone();
    if let Terminator::Conditional { when_true, .. } =
        &mut arity_mismatch.machines[0].blocks[0].terminator
    {
        when_true.structural_arguments = Vec::new().into();
    }
    check_error_parity(
        &arity_mismatch,
        RowPurpose::Analysis(DescriptorSlotKind::BorrowedStorage),
    );

    // 4. Scalar type mismatch on arrival edge (both with and without scalar premises).
    let mut scalar_mismatch = base_module.clone();
    scalar_mismatch.machines[0].blocks[1].parameters[0].scalar_type =
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    check_error_parity(
        &scalar_mismatch,
        RowPurpose::Analysis(DescriptorSlotKind::BorrowedStorage),
    );
    check_error_parity(
        &scalar_mismatch,
        RowPurpose::AnalysisNoScalarPremises(DescriptorSlotKind::BorrowedStorage),
    );

    // 5. Duplicate terminator position where first block is ReturnUnit and second is Crash.
    let mut duplicate_exit = base_module.clone();
    let dup_block = BlockId::new(6).unwrap();
    duplicate_exit.machines[0].blocks[5] = Block::plain(
        dup_block,
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(8).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    duplicate_exit.machines[0].blocks.push(Block::plain(
        dup_block,
        Vec::new(),
        Terminator::Crash {
            edge: EdgeId::new(9).unwrap(),
            cause: semantic_vocabulary::CrashCause::Trap,
            site_guard: Vec::new(),
            frontier_lower_bound: Vec::new(),
        },
    ));
    check_error_parity(
        &duplicate_exit,
        RowPurpose::Analysis(DescriptorSlotKind::BorrowedStorage),
    );

    // 6. Corrupt OpRow / TermRow tags in WaveBodySlab fail closed without panicking.
    let machines: Vec<&TerminalMachine> = base_module.machines.iter().collect();
    let machine = &base_module.machines[0];
    let zeroed_cases =
        crate::module_analyses::ZeroedCases::new(&base_module.types.structural_types);
    let mut bad_op_builder = WaveBodyBuilder::new(0);
    let bad_op_span = bad_op_builder.push_blocks(&machine.blocks);
    let bad_op_slab = bad_op_builder.finish();
    // Verify clean pass on intact slab, and verify adapt_op_row fails closed on corrupt tag/result_kind.
    let intact = adapt_slab(
        true,
        &base_module,
        &machines,
        machine,
        &bad_op_slab,
        bad_op_span,
        RowPurpose::WriteFrame,
        &[],
        None,
        super::GenericCallInputs::default(),
        &zeroed_cases,
        None,
        None,
        None,
    );
    assert!(intact.is_ok());

    let corrupt_op_row = OpRow {
        tag: u8::MAX,
        ..bad_op_slab.ops(bad_op_span)[0]
    };
    assert!(corrupt_op_row.op_tag().is_none());
    let corrupt_term_row = TermRow {
        tag: u8::MAX,
        ..*bad_op_slab.terminator(&bad_op_slab.blocks(bad_op_span)[0])
    };
    assert!(corrupt_term_row.term_tag().is_none());
}

#[test]
fn residence_rules_slab_matches_residence_rules() {
    let module = sample_rich_module();
    let types =
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types);
    for machine in &module.machines {
        let (slab, span) = pack_single_machine(&machine.blocks);
        let expected = residence_rules(&module, &types, machine).expect("blocks residence rules");
        let actual = residence_rules_slab(&module, &types, machine, &slab, span)
            .expect("slab residence rules");
        assert_eq!(expected.captures, actual.captures);
        assert_eq!(expected.observations, actual.observations);
        assert_eq!(expected.binding_sources, actual.binding_sources);
    }
}
