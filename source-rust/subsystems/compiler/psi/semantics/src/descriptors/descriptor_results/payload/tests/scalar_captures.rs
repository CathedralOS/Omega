// Unit tests for scalar write/arrival captures, resident value transfers,
// sequence capture cuts, and cleanup/external-completion access frames.

use super::*;
use crate::descriptor_results::{
    DescriptorCallOrigin, DescriptorInvocation, DescriptorInvocationOwner,
    DescriptorInvocationTarget, DescriptorPayloadTarget,
};
use crate::descriptors::descriptor_lifetimes::DescriptorPathSegment;
use crate::descriptors::descriptor_lifetimes::{DescriptorContentsQuery, DescriptorContentsStep};
use crate::storage::borrowed_storage::Projection;
use semantic_vocabulary::{
    BlockId, ContractId, EdgeId, MachineId, OperationId, PlaceId, ScalarQualificationSetId,
    StructuralTypeId,
};
use terminal_psi::{
    Block, ByteSequenceCarrier, OperationResult, StructuralAccess, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape, SuccessorEdge, TerminalIdentityIndex, TerminalMachineResult,
    ValueDeclaration,
};
fn block_id(id: u64) -> BlockId {
    BlockId::new(id).unwrap()
}

fn contract_id(id: u64) -> ContractId {
    ContractId::new(id).unwrap()
}

fn edge_id(id: u64) -> EdgeId {
    EdgeId::new(id).unwrap()
}

fn machine_id(id: u64) -> MachineId {
    MachineId::new(id).unwrap()
}

fn operation_id(id: u64) -> OperationId {
    OperationId::new(id).unwrap()
}

fn place_id(id: u64) -> PlaceId {
    PlaceId::new(id).unwrap()
}

fn type_id(id: u64) -> StructuralTypeId {
    StructuralTypeId::new(id).unwrap()
}

fn value_id(id: u64) -> semantic_vocabulary::ValueId {
    semantic_vocabulary::ValueId::new(id).unwrap()
}

fn field_id(id: u64) -> semantic_vocabulary::StructuralFieldId {
    semantic_vocabulary::StructuralFieldId::new(id).unwrap()
}

fn obligation_id(id: u64) -> semantic_vocabulary::ObligationId {
    semantic_vocabulary::ObligationId::new(id).unwrap()
}

fn whole_argument(place: PlaceId, access: StructuralAccess) -> terminal_psi::StructuralArgument {
    terminal_psi::StructuralArgument::whole(place, access)
}

fn owned_argument(place: u64) -> terminal_psi::StructuralArgument {
    whole_argument(place_id(place), StructuralAccess::Owned)
}

fn structural_parameter(
    place: PlaceId,
    position: u32,
    structural_type: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
    access: StructuralAccess,
) -> StructuralParameterDeclaration {
    StructuralParameterDeclaration {
        place,
        position,
        structural_type,
        multiplicity,
        access,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }
}

fn parameter_place(place: PlaceId, position: u32) -> terminal_psi::StructuralPlaceDeclaration {
    terminal_psi::StructuralPlaceDeclaration {
        id: place,
        kind: StructuralPlaceKind::Parameter { position },
    }
}

fn result_place(
    place: PlaceId,
    producer: OperationId,
    structural_type: StructuralTypeId,
) -> terminal_psi::StructuralPlaceDeclaration {
    terminal_psi::StructuralPlaceDeclaration {
        id: place,
        kind: StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        },
    }
}

fn push_structural_parameter(
    body: &mut TerminalMachine,
    place: PlaceId,
    position: u32,
    structural_type: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
    access: StructuralAccess,
) {
    body.parameter_order
        .push(terminal_psi::BoundaryParameterKind::Structural);
    body.structural_parameters.push(structural_parameter(
        place,
        position,
        structural_type,
        multiplicity,
        access,
    ));
    body.structural_places
        .push(parameter_place(place, position));
}

fn value_declaration(id: u64, scalar_type: ScalarType) -> ValueDeclaration {
    ValueDeclaration {
        id: value_id(id),
        scalar_type,
        qualifications: ScalarQualificationSetId::ZERO,
    }
}

fn scalar_operation(id: u64, declaration: ValueDeclaration, kind: OperationKind) -> Operation {
    Operation::unsuspended(operation_id(id), OperationResult::Scalar(declaration), kind)
}

fn unit_operation(id: u64, kind: OperationKind) -> Operation {
    Operation::unsuspended(operation_id(id), OperationResult::Unit, kind)
}

fn replace_store_operation(
    id: u64,
    destination: u64,
    path: Vec<StructuralPathSegment>,
    value_place: u64,
) -> Operation {
    unit_operation(
        id,
        OperationKind::StoreStructuralField {
            streaming: false,
            disposition: terminal_psi::StructuralStoreDisposition::ReplaceDiscardable,
            destination: place_id(destination),
            path,
            field: None,
            value: owned_argument(value_place),
        },
    )
}

fn call_structural_kind(
    callee: MachineId,
    structural_arguments: Vec<terminal_psi::StructuralArgument>,
) -> OperationKind {
    OperationKind::CallStructural {
        callee,
        structural_arguments: structural_arguments.into(),
        claim_transfers: Vec::new().into(),
        requirement_obligations: Vec::new().into(),
        crash_continuations: Vec::new().into(),
        selected_evidence: Vec::new().into(),
    }
}

fn structural_return_terminator(edge: u64, source: PlaceId) -> Terminator {
    Terminator::ReturnStructural {
        edge: edge_id(edge),
        source,
        returned_claims: Vec::new(),
        cleanup_actions: Vec::new().into(),
    }
}

fn set_structural_return(
    body: &mut TerminalMachine,
    place: PlaceId,
    structural_type: StructuralTypeId,
) {
    body.result = TerminalMachineResult::Structural(terminal_psi::StructuralResultDeclaration {
        place,
        structural_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        reference_sources: Vec::new().into(),
    });
    body.blocks[0].terminator = structural_return_terminator(1, place);
}

fn plain_edge(
    edge: u64,
    target: BlockId,
    arguments: Vec<semantic_vocabulary::ValueId>,
) -> SuccessorEdge {
    SuccessorEdge {
        edge: edge_id(edge),
        target,
        arguments: arguments.into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments: Vec::new().into(),
        cleanup_actions: Vec::new().into(),
    }
}

fn cleanup_invocation(edge: u64, action_ordinal: u32, callee: u64) -> DescriptorInvocation {
    DescriptorInvocation {
        native_address_arguments: Vec::new(),
        scalar_arguments: Vec::new(),
        owner: DescriptorInvocationOwner::Cleanup {
            edge: edge_id(edge),
            action_ordinal,
        },
        target: DescriptorInvocationTarget::Machine(machine_id(callee)),
        arguments: Vec::new(),
        argument_contents: Vec::new(),
        result: None,
    }
}

fn borrowed_storage_dataflow<'a>(
    module: &'a TerminalModule,
    graph: &'a [crate::descriptor_results::DescriptorMachine],
) -> crate::descriptors::dataflow::engine::DescriptorDataflow<'a> {
    crate::descriptors::dataflow::engine::DescriptorDataflow::with_slot_kind(
        &module.types.structural_types,
        graph,
        crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
    )
}

fn borrowed_storage_graph_for(
    module: &TerminalModule,
    entry: MachineId,
) -> Vec<crate::descriptor_results::DescriptorMachine> {
    crate::descriptor_results::terminal_borrowed_storage_graph_from(module, [entry], &[]).unwrap()
}

fn whole_argument_origin(source: u64) -> crate::descriptors::dataflow::engine::Origin {
    crate::descriptors::dataflow::engine::Origin::Backing(DescriptorCallOrigin::Argument {
        source: place_id(source),
        projection: Projection::new(&[]),
    })
}

fn field_location(
    root: PlaceId,
    field: semantic_vocabulary::StructuralFieldId,
) -> DescriptorLocation {
    DescriptorLocation {
        root,
        path: vec![DescriptorPathSegment::Field(field)],
    }
}

fn any_element_query(root: u64, element: StructuralTypeId) -> DescriptorContentsQuery {
    DescriptorContentsQuery {
        root: place_id(root),
        steps: vec![DescriptorContentsStep::any_element(element)],
    }
}

fn fixed_index_query(root: u64, index: u64) -> DescriptorContentsQuery {
    DescriptorContentsQuery {
        root: place_id(root),
        steps: vec![DescriptorContentsStep::Address(
            DescriptorPathSegment::FixedIndex(index),
        )],
    }
}

fn machine(id: u64) -> TerminalMachine {
    let block = block_id(1);
    TerminalMachine {
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: machine_id(id),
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
                edge: edge_id(1),
                cleanup_actions: Vec::new().into(),
            },
        )]
        .into(),
        contract: terminal_psi::MachineContract {
            selected_application: Default::default(),
            declaration: None,
            parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            result: TerminalMachineResult::Unit,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            closed_reach_application: Default::default(),
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
            content_entry_claims: Vec::new(),
            ..terminal_psi::MachineContract::empty(contract_id(1))
        },
    }
}

fn sequence_capture_module() -> TerminalModule {
    let bytes = type_id(1);
    let sequence = type_id(2);
    let declaration = |id, shape| StructuralTypeDeclaration {
        descriptor_cleanup: true,
        ..crate::fixtures::structural_type(id, TerminalIdentityIndex::ABSENT, shape)
    };
    let mut module = TerminalModule::declarations();
    module.types.structural_types = vec![
        declaration(
            bytes,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None }),
        ),
        declaration(
            sequence,
            StructuralTypeShape::ElementView {
                element: bytes,
                access: None,
            },
        ),
    ];
    let mut body = machine(1);
    for position in 0..2 {
        push_structural_parameter(
            &mut body,
            place_id(u64::from(position) + 1),
            position,
            bytes,
            StructuralMultiplicity::Unrestricted,
            StructuralAccess::Owned,
        );
    }
    for (operation, place) in [(1, 3), (2, 4), (3, 5)] {
        body.structural_places.push(result_place(
            place_id(place),
            operation_id(operation),
            sequence,
        ));
    }
    body.blocks[0].operations = vec![
        sequence_result(
            1,
            3,
            sequence,
            OperationKind::EstablishStructuralArray {
                elements: vec![owned_argument(1), owned_argument(2)],
            },
        ),
        sequence_result(
            2,
            4,
            sequence,
            OperationKind::StructuralLeafCopy {
                source: place_id(3),
                path: Vec::new(),
            },
        ),
        sequence_result(
            3,
            5,
            sequence,
            OperationKind::EstablishStructuralArray {
                elements: vec![owned_argument(2), owned_argument(2)],
            },
        ),
        replace_store_operation(4, 3, Vec::new(), 5),
    ]
    .into();
    module.machines = vec![body];
    module
}

fn sequence_result(
    id: u64,
    place: u64,
    type_id: StructuralTypeId,
    kind: OperationKind,
) -> Operation {
    Operation::unsuspended(
        operation_id(id),
        OperationResult::Structural(terminal_psi::SlabItem::new(
            terminal_psi::StructuralOperationResult {
                place: place_id(place),
                structural_type: type_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            },
        )),
        kind,
    )
}

fn reference_flow_module(record: bool) -> TerminalModule {
    let scalar = type_id(1);
    let reference = type_id(2);
    let pair = type_id(3);
    let declaration = |id, copyable, shape| StructuralTypeDeclaration {
        multiplicity: if copyable {
            StructuralMultiplicity::Unrestricted
        } else {
            StructuralMultiplicity::Affine
        },
        descriptor_cleanup: true,
        ..crate::fixtures::structural_type(id, TerminalIdentityIndex::ABSENT, shape)
    };
    let field = |number: u32| terminal_psi::StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        id: field_id(u64::from(number)),
        identity: TerminalIdentityIndex(number),
        inline_carrier: None,
        relevance: terminal_psi::BindingRelevance::Relevant,
        field_type: terminal_psi::StructuralFieldType::Structural(reference),
        storage: None,
    };
    let mut module = TerminalModule::declarations();
    module.types.structural_types = vec![
        declaration(
            scalar,
            true,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
        ),
        declaration(
            reference,
            true,
            StructuralTypeShape::Reference {
                referent: scalar,
                access: StructuralAccess::SharedBorrow,
            },
        ),
        declaration(
            pair,
            false,
            StructuralTypeShape::Record {
                fields: vec![field(1), field(2)],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
        ),
    ];
    let mut body = machine(1);
    let value_type = if record { pair } else { reference };
    let source = place_id(1);
    push_structural_parameter(
        &mut body,
        source,
        0,
        value_type,
        if record {
            StructuralMultiplicity::Affine
        } else {
            StructuralMultiplicity::Unrestricted
        },
        StructuralAccess::Owned,
    );
    for (operation, place) in [(1, 2), (2, 3)] {
        body.structural_places.push(result_place(
            place_id(place),
            operation_id(operation),
            value_type,
        ));
    }
    module.machines = vec![body];
    module
}

#[test]
fn successor_diagnostics_keep_actual_operands_and_target_parameters() {
    use crate::descriptor_results::{DescriptorGraphError, terminal_reference_graph_from};
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

    let mut module = TerminalModule::declarations();
    let mut body = machine(1);
    let target = block_id(2);
    let actual = value_id(1);
    let edge = edge_id(1);
    body.blocks[0].operations.push(scalar_operation(
        1,
        ValueDeclaration {
            id: actual,
            scalar_type: ScalarType::Boolean,
            qualifications: ScalarQualificationSetId::ZERO,
        },
        OperationKind::BooleanConstant { value: true },
    ));
    body.blocks[0].terminator = Terminator::Jump {
        edge,
        target,
        arguments: vec![actual].into(),
        erased_arguments: vec![].into(),
        erased_proof_arguments: vec![].into(),
        structural_arguments: vec![].into(),
        cleanup_actions: vec![].into(),
    };
    let mut arrival = Block::plain(
        target,
        vec![],
        Terminator::ReturnUnit {
            edge: edge_id(2),
            cleanup_actions: vec![].into(),
        },
    );
    arrival.parameters.push(ValueDeclaration {
        id: value_id(2),
        scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        qualifications: ScalarQualificationSetId::ZERO,
    });
    body.blocks.push(arrival);
    module.machines.push(body);
    let failure = terminal_reference_graph_from(&module, [machine_id(1)])
        .err()
        .expect("a Boolean actual cannot initialize an integer parameter");
    assert_eq!(
        failure.detail(),
        Some("descriptor arrival scalar type differs from target parameter")
    );
    assert!(matches!(failure, DescriptorGraphError::IncompleteMachine {
        successor: Some((found, destination)), ..
    } if found == edge && destination == target));
    let detail = failure.in_module(&module);
    assert!(detail.contains("terminator Jump"), "{detail}");
    assert!(
        detail.contains(&format!(
            "scalar actuals [(ValueId(1), Some({:?}))]",
            ScalarType::Boolean
        )),
        "{detail}"
    );
    assert!(
        detail.contains("ValueId(2)") && detail.contains("Integer"),
        "{detail}"
    );

    let Terminator::Jump { arguments, .. } = &mut module.machines[0].blocks[0].terminator else {
        unreachable!()
    };
    arguments.clear();
    let failure = terminal_reference_graph_from(&module, [machine_id(1)])
        .err()
        .expect("missing actuals remain refused");
    assert_eq!(
        failure.detail(),
        Some("descriptor arrival scalar arity differs from target parameters")
    );
    let Terminator::Jump { arguments, .. } = &mut module.machines[0].blocks[0].terminator else {
        unreachable!()
    };
    arguments.push(actual);
    module.machines[0].blocks[1].parameters[0].scalar_type = ScalarType::Boolean;
    assert!(terminal_reference_graph_from(&module, [machine_id(1)]).is_ok());

    let bit = ScalarType::boolean_storage_type(1).unwrap();
    let OperationResult::Scalar(declaration) =
        &mut module.machines[0].blocks[0].operations[0].result
    else {
        unreachable!()
    };
    declaration.scalar_type = bit;
    let mismatch = terminal_reference_graph_from(&module, [machine_id(1)])
        .err()
        .expect("a one-bit actual cannot initialize a byte parameter");
    assert_eq!(
        mismatch.detail(),
        Some("descriptor arrival scalar type differs from target parameter")
    );
    module.machines[0].blocks[1].parameters[0].scalar_type = bit;
    assert!(terminal_reference_graph_from(&module, [machine_id(1)]).is_ok());
}

#[test]
fn nonreturning_call_to_a_header_retains_its_borrow_and_unknown_writes() {
    use crate::descriptor_results::{DescriptorAnalysis, terminal_borrowed_storage_graph_from};

    let mut module = reference_flow_module(false);
    let caller = &mut module.machines[0];
    caller.structural_places.truncate(1);
    let parameter = &mut caller.structural_parameters[0];
    parameter.structural_type = type_id(1);
    parameter.access = StructuralAccess::MutableBorrow;
    let actual = parameter.place;
    let caller_id = caller.id;
    let mut header = machine(2);
    header.contract.id = contract_id(2);
    header.parameter_order = caller.parameter_order.clone();
    header.structural_parameters = caller.structural_parameters.clone();
    header.structural_places = caller.structural_places.clone();
    header.blocks.clear();
    let edge = edge_id(1);
    let position = (caller.entry, 0);
    caller.blocks[0].terminator = Terminator::InvokeNoNormal {
        edge,
        static_reach_binding: None,
        required_contract: None,
        callee: header.id,
        arguments: vec![].into(),
        erased_arguments: vec![].into(),
        erased_proof_arguments: vec![].into(),
        structural_arguments: vec![whole_argument(actual, StructuralAccess::MutableBorrow)].into(),
        claim_transfers: vec![].into(),
        requirement_obligations: vec![].into(),
        crash_continuations: vec![].into(),
    };
    module.machines.push(header);

    let graph = terminal_borrowed_storage_graph_from(&module, [caller_id], &[]).unwrap();
    let caller = graph.iter().find(|row| row.id == caller_id).unwrap();
    let call = caller
        .invocation(position, DescriptorInvocationOwner::InvokeNoNormal(edge))
        .unwrap();
    assert_eq!(call.arguments, [Some(DescriptorLocation::whole(actual))]);
    let mut analysis =
        DescriptorAnalysis::with_borrowed_storage_slots(&module.types.structural_types, &graph);
    assert!(
        analysis.flow_arc(caller_id).unwrap()[&position]
            .successors
            .is_empty()
    );
    assert_eq!(analysis.storage_writes(caller_id, position).unwrap(), None);

    module.machines[1].structural_parameters[0].access = StructuralAccess::SharedBorrow;
    let error = terminal_borrowed_storage_graph_from(&module, [caller_id], &[])
        .err()
        .expect("the callee header must agree with the terminal edge's borrow");
    assert_eq!(
        error.detail(),
        Some("descriptor terminal invocation does not match its callee header")
    );
}

#[test]
fn nonreturning_local_calls_retain_write_effects_and_actual_backing() {
    use crate::descriptor_results::{DescriptorAnalysis, DescriptorSourceOrigin};
    use semantic_vocabulary::{InvocationSite, ScalarType};
    // An ordinary borrowed object has exact storage. An owned
    // pointer without its pointee supply must remain unknown.
    for indirect in [false, true] {
        let path = if indirect {
            vec![StructuralPathSegment::Referent]
        } else {
            vec![]
        };
        let mut module = reference_flow_module(false);
        let scalar = type_id(1);
        module.types.structural_types[1].shape = StructuralTypeShape::Reference {
            referent: scalar,
            access: StructuralAccess::MutableBorrow,
        };
        module.types.structural_types[1].multiplicity = StructuralMultiplicity::Affine;
        let actual = place_id(1);
        let formal = place_id(7);
        let mut caller = module.machines.remove(0);
        caller.structural_places.truncate(1);
        caller.structural_parameters[0].multiplicity = StructuralMultiplicity::Affine;
        if !indirect {
            caller.structural_parameters[0].structural_type = scalar;
            caller.structural_parameters[0].multiplicity = StructuralMultiplicity::Unrestricted;
        }
        let mut helper = machine(u64::MAX);
        helper.contract.id = contract_id(2);
        helper.parameter_order = caller.parameter_order.clone();
        helper.structural_parameters = caller.structural_parameters.clone();
        helper.structural_parameters[0].place = formal;
        if !indirect {
            helper.structural_parameters[0].access = StructuralAccess::MutableBorrow;
        }
        helper.structural_places = caller.structural_places.clone();
        helper.structural_places[0].id = formal;
        helper.blocks[0].operations = vec![
            Operation::unsuspended(
                operation_id(1),
                OperationResult::Scalar(value_declaration(1, ScalarType::Boolean)),
                OperationKind::BooleanConstant { value: true },
            ),
            unit_operation(
                2,
                OperationKind::WriteOnlyPrimitiveStore {
                    destination: formal,
                    path: path.clone(),
                    value: value_id(1),
                    range_obligation: None,
                },
            ),
        ]
        .into();
        helper.blocks[0].terminator = Terminator::Crash {
            edge: edge_id(1),
            cause: semantic_vocabulary::CrashCause::Trap,
            site_guard: vec![],
            frontier_lower_bound: vec![],
        };
        caller.blocks[0].operations.clear();
        caller.blocks[0].terminator = Terminator::InvokeNoNormal {
            edge: edge_id(1),
            static_reach_binding: None,
            required_contract: None,
            callee: helper.id,
            arguments: vec![].into(),
            erased_arguments: vec![].into(),
            erased_proof_arguments: vec![].into(),
            structural_arguments: vec![whole_argument(
                actual,
                if indirect {
                    StructuralAccess::Owned
                } else {
                    StructuralAccess::MutableBorrow
                },
            )]
            .into(),
            claim_transfers: vec![].into(),
            requirement_obligations: vec![].into(),
            crash_continuations: vec![].into(),
        };
        module.machines = vec![caller, helper];
        let caller = module.machines[0].id;
        let helper = module.machines[1].id;
        module.machines.reverse();
        let graph = borrowed_storage_graph_for(&module, caller);
        assert_eq!(
            graph.iter().map(|row| row.id).collect::<Vec<_>>(),
            [helper, caller],
            "a sorted sparse lookup must preserve module output order"
        );
        let body = graph.iter().find(|row| row.id == caller).unwrap();
        let cut = (block_id(1), 0);
        let call = body
            .known_invocation(&cut)
            .expect("the exact local terminal call has an account");
        assert_eq!(
            semantic_vocabulary::InvocationSite::from(call.owner),
            InvocationSite::InvokeNoNormal(edge_id(1))
        );
        assert_eq!(call.callee(), Some(helper));
        assert!(!body.unresolved_contents_writes.contains(&cut));
        let mut analysis =
            DescriptorAnalysis::with_borrowed_storage_slots(&module.types.structural_types, &graph);
        assert_eq!(
            analysis.storage_access_frame(caller).unwrap(),
            Some([].as_slice())
        );
        let accesses = analysis
            .storage_access_frame(helper)
            .unwrap()
            .unwrap()
            .to_vec();
        assert!(accesses.iter().any(|&input| matches!(
            analysis.storage_access(helper, input),
            Some((access_vocabulary::AccessOperation::Write, _))
        )));
        if indirect {
            assert!(
                analysis.storage_writes(caller, cut).unwrap().is_none(),
                "an unprovided pointee cannot become a known-empty write"
            );
            continue;
        }
        let written = analysis.storage_writes(caller, cut).unwrap().unwrap();
        assert!(
            written
                .iter()
                .any(|row| row.root == actual && row.path.is_empty()),
            "a write before Trap still changes the actual referent: {written:?}"
        );
        let origin = DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
            source: formal,
            projection: Projection::new(&path),
        });
        let actuals = analysis
            .substitute_call_source(caller, cut, &origin)
            .unwrap();
        assert_eq!(
            actuals,
            vec![DescriptorSourceOrigin::Backing(
                DescriptorCallOrigin::Argument {
                    source: actual,
                    projection: Projection::new(&path),
                }
            )]
        );
        let mut duplicate = module.clone();
        duplicate.machines.push(
            module
                .machines
                .iter()
                .find(|row| row.id == helper)
                .unwrap()
                .clone(),
        );
        assert!(matches!(
            crate::descriptor_results::terminal_borrowed_storage_graph_from(&duplicate, [caller], &[]),
            Err(crate::descriptor_results::DescriptorGraphError::MissingOrAmbiguousMachine(id)) if id == helper
        ));
        assert!(terminal_borrowed_storage_graph(&duplicate).is_empty());
        let mut missing = module.clone();
        missing.machines.retain(|row| row.id != helper);
        let missing_graph = borrowed_storage_graph_for(&missing, caller);
        let mut unknown = DescriptorAnalysis::with_borrowed_storage_slots(
            &missing.types.structural_types,
            &missing_graph,
        );
        assert!(unknown.storage_access_frame(caller).unwrap().is_none());
        assert!(unknown.storage_writes(caller, cut).unwrap().is_none());
    }
}

#[test]
fn borrowing_a_carrier_slot_does_not_copy_its_existing_permission() {
    use crate::descriptor_lifetimes::{descriptor_entry_lifetime, descriptor_location_lifetime};
    let mut module = reference_flow_module(false);
    let reference = type_id(2);
    let child_type = type_id(3);
    module.types.structural_types[2].shape = StructuralTypeShape::Reference {
        referent: reference,
        access: StructuralAccess::SharedBorrow,
    };
    module.types.structural_types[2].multiplicity =
        terminal_psi::StructuralMultiplicity::Unrestricted;
    let body = &mut module.machines[0];
    let source = place_id(1);
    let child = place_id(2);
    body.structural_places.pop();
    body.structural_places[1].kind = StructuralPlaceKind::OperationResult {
        producer: operation_id(1),
        structural_type: child_type,
    };
    let mut formation = sequence_result(
        1,
        2,
        child_type,
        OperationKind::EstablishReference {
            source: whole_argument(source, StructuralAccess::SharedBorrow),
            storage: None,
        },
    );
    let Some(result) = formation.result.structural_mut() else {
        unreachable!()
    };
    result.multiplicity = StructuralMultiplicity::Affine;
    body.blocks[0].operations = vec![formation].into();
    let identity = body.id;
    let graph =
        crate::descriptor_results::terminal_reference_graph_from(&module, [identity]).unwrap();
    let row = &graph[0];
    let after = (row.entry.0, 1);
    let parent =
        descriptor_entry_lifetime(&row.flow, row.entry, &DescriptorLocation::whole(source));
    let child_life =
        descriptor_location_lifetime(&row.flow, row.entry, &DescriptorLocation::whole(child));
    assert_eq!(
        parent.surviving[&after],
        crate::descriptor_results::FlatIdSet::from([DescriptorLocation::whole(source)])
    );
    assert_eq!(
        child_life.surviving[&after],
        crate::descriptor_results::FlatIdSet::from([DescriptorLocation::whole(child)])
    );
    assert!(row.flow[&row.entry].authority_derivations.is_empty());
    assert!(
        !row.flow[&row.entry].derivations.is_empty(),
        "the child still captures its real carrier storage"
    );
}

#[test]
fn projected_release_retires_only_its_reference_leaf() {
    use crate::descriptor_lifetimes::descriptor_location_lifetime;
    let mut module = reference_flow_module(true);
    let body = &mut module.machines[0];
    let source = place_id(1);
    let carrier = place_id(2);
    let structural_type_id = type_id(3);
    let mut moved = sequence_result(
        1,
        2,
        structural_type_id,
        OperationKind::MoveStructuralValue {
            source: whole_argument(source, StructuralAccess::Owned),
        },
    );
    let Some(result) = moved.result.structural_mut() else {
        unreachable!();
    };
    result.multiplicity = StructuralMultiplicity::Affine;
    body.structural_places.pop();
    body.blocks[0].operations = vec![
        moved,
        unit_operation(
            2,
            OperationKind::ReleaseReference {
                source: carrier,
                path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(1))],
            },
        ),
    ]
    .into();
    let id = body.id;
    let graph = crate::descriptor_results::terminal_reference_graph_from(&module, [id]).unwrap();
    let row = &graph[0];
    let birth = (row.entry.0, 0);
    let release = (row.entry.0, 1);
    let after = (row.entry.0, 2);
    let leaf = |number| DescriptorLocation {
        root: carrier,
        path: vec![DescriptorPathSegment::Field(field_id(number))],
    };
    assert_eq!(
        row.flow[&release].observed_inputs().collect::<Vec<_>>(),
        vec![&leaf(1)]
    );
    assert_eq!(row.flow[&release].definitions, vec![leaf(1)]);
    let released = descriptor_location_lifetime(&row.flow, birth, &leaf(1));
    let sibling = descriptor_location_lifetime(&row.flow, birth, &leaf(2));
    assert!(!released.authorized[&after].contains(&leaf(1)));
    assert!(sibling.authorized[&after].contains(&leaf(2)));
}

#[test]
fn moving_a_carrier_retires_its_old_name_while_copying_keeps_the_source() {
    use crate::descriptor_lifetimes::descriptor_location_lifetime;
    let mut module = reference_flow_module(false);
    let body = &mut module.machines[0];
    let source = place_id(1);
    let moved = place_id(2);
    let copied = place_id(3);
    let structural_type_id = type_id(2);
    body.blocks[0].operations = vec![
        sequence_result(
            1,
            2,
            structural_type_id,
            OperationKind::MoveStructuralValue {
                source: whole_argument(source, StructuralAccess::Owned),
            },
        ),
        sequence_result(
            2,
            3,
            structural_type_id,
            OperationKind::StructuralLeafCopy {
                source: moved,
                path: Vec::new(),
            },
        ),
    ]
    .into();
    let id = body.id;
    let graph = crate::descriptor_results::terminal_reference_graph_from(&module, [id]).unwrap();
    let row = &graph[0];
    let moving = (row.entry.0, 0);
    let copying = (row.entry.0, 1);
    let after = (row.entry.0, 2);
    assert!(
        row.flow[&moving]
            .definitions
            .contains(&DescriptorLocation::whole(source))
    );
    assert!(
        !row.flow[&copying]
            .definitions
            .contains(&DescriptorLocation::whole(moved))
    );
    let lifetime =
        descriptor_location_lifetime(&row.flow, moving, &DescriptorLocation::whole(moved));
    assert!(lifetime.authorized[&after].contains(&DescriptorLocation::whole(moved)));
    assert!(lifetime.authorized[&after].contains(&DescriptorLocation::whole(copied)));
    let names = crate::descriptors::descriptor_lifetimes::value_locations(
        &row.flow,
        moving,
        &DescriptorLocation::whole(source),
        true,
    );
    assert!(!names[&copying].contains(&DescriptorLocation::whole(source)));
    assert!(names[&copying].contains(&DescriptorLocation::whole(moved)));
}

#[test]
fn constructing_with_fresh_permission_uses_its_retained_custody() {
    let mut module = reference_flow_module(false);
    let body = &mut module.machines[0];
    let backing = place_id(1);
    let source = place_id(2);
    let carrier = place_id(3);
    let sibling = place_id(4);
    let scalar = type_id(1);
    let reference = type_id(2);
    let pair = type_id(3);
    let mut parameter = body.structural_parameters[0].clone();
    parameter.place = sibling;
    parameter.position = 1;
    body.structural_parameters.push(parameter);
    body.parameter_order
        .push(terminal_psi::BoundaryParameterKind::Structural);
    body.structural_parameters[0].structural_type = scalar;
    body.structural_parameters[0].access = StructuralAccess::SharedBorrow;
    body.structural_places[2].kind = StructuralPlaceKind::OperationResult {
        producer: operation_id(2),
        structural_type: pair,
    };
    body.structural_places.push(parameter_place(sibling, 1));
    let field = |number, place| terminal_psi::RecordFieldInitializer {
        field: field_id(number),
        value: RecordFieldValue::Structural(whole_argument(place, StructuralAccess::Owned)),
    };
    body.blocks[0].operations = vec![
        sequence_result(
            1,
            2,
            reference,
            OperationKind::EstablishReference {
                source: whole_argument(backing, StructuralAccess::SharedBorrow),
                storage: None,
            },
        ),
        sequence_result(
            2,
            3,
            pair,
            OperationKind::EstablishRecord {
                fields: vec![field(1, source), field(2, sibling)],
            },
        ),
    ]
    .into();
    for operation in &mut body.blocks[0].operations {
        let Some(result) = operation.result.structural_mut() else {
            unreachable!();
        };
        result.multiplicity = StructuralMultiplicity::Affine;
    }
    let id = body.id;
    let graph = crate::descriptor_results::terminal_reference_graph_from(&module, [id]).unwrap();
    let row = &graph[0];
    let constructor = (row.entry.0, 1);
    let after = (row.entry.0, 2);
    let source = DescriptorLocation::whole(source);
    assert!(row.flow[&constructor].definitions.contains(&source));
    assert!(
        !row.flow[&constructor]
            .definitions
            .contains(&DescriptorLocation::whole(sibling))
    );
    let mut analysis = crate::descriptor_results::DescriptorAnalysis::with_reference_slots(
        &module.types.structural_types,
        &graph,
    );
    let original = analysis.symbolic_source_origins(id, constructor, &source);
    assert!(original.is_some());
    let stored = DescriptorLocation {
        root: carrier,
        path: vec![DescriptorPathSegment::Field(field_id(1))],
    };
    assert_eq!(
        analysis.symbolic_source_origins(id, after, &stored),
        original,
        "the destination reads the origin before source consumption",
    );
    assert!(
        analysis
            .symbolic_source_origins(id, after, &source)
            .is_none()
    );
    assert!(
        analysis
            .symbolic_source_origins(id, after, &DescriptorLocation::whole(sibling))
            .is_some()
    );
}

// Replacing a descriptor cannot retarget a previously copied
// sequence. Its two elements keep distinct sources at construction.
#[test]
fn stored_sequence_ordinals_keep_the_completed_constructor_cut() {
    use crate::descriptors::dataflow::engine::Origin;
    let module = sequence_capture_module();
    let id = module.machines[0].id;
    let block = module.machines[0].entry;
    let graph = borrowed_storage_graph_for(&module, id);
    let row = &graph[0];
    let mut dataflow = borrowed_storage_dataflow(&module, &graph);
    let states = dataflow.states(id, 0).unwrap();
    let current = states.get(&(block, 4)).unwrap();
    let origin = |source| whole_argument_origin(source);
    let query = |root| DescriptorContentsQuery {
        root: place_id(root),
        steps: vec![DescriptorContentsStep::any_element(type_id(1))],
    };
    use crate::descriptors::dataflow::engine::OriginSet;
    assert_eq!(
        dataflow.read_contents(row, current, &query(4)),
        Some(OriginSet::from([origin(1), origin(2)]))
    );
    assert_eq!(
        dataflow.read_contents(row, current, &query(3)),
        Some(OriginSet::from([origin(2)]))
    );
    let targets = dataflow.contents_targets(row, current, &query(4)).unwrap();
    assert_eq!(
        targets,
        (0..2)
            .map(|index| DescriptorPayloadTarget::Storage {
                location: DescriptorLocation {
                    root: place_id(3),
                    path: vec![DescriptorPathSegment::FixedIndex(index)]
                },
                completed: Some((id, (block, 1))),
            })
            .collect::<Vec<_>>()
    );
    for (index, source) in [(0, 1), (1, 2)] {
        let ordinal = fixed_index_query(3, index);
        assert_eq!(
            dataflow.read_contents(row, current, &ordinal),
            Some(OriginSet::from([origin(source)]))
        );
    }
    let outside = fixed_index_query(3, 2);
    assert!(dataflow.read_contents(row, current, &outside).is_none());
    assert!(
        crate::descriptor_lifetimes::descriptor_location(
            &module.types.structural_types,
            place_id(3),
            type_id(2),
            &[StructuralPathSegment::FixedIndex(0)],
            None,
        )
        .is_none(),
        "an internal constructor ordinal is not a proved source index"
    );
    let mut replacements = Vec::new();
    assert!(
        dataflow
            .contents_replacements(
                row,
                current,
                &query(4),
                Some(OriginSet::from([origin(2)])),
                &mut replacements
            )
            .is_none(),
        "captured contents do not grant a live write"
    );

    // Equal machine/block/instruction numbers in another immutable
    // owner cannot supply this constructor's history.
    let mut foreign = sequence_capture_module();
    let OperationKind::EstablishStructuralArray { elements } =
        &mut foreign.machines[0].blocks[0].operations[0].kind
    else {
        unreachable!()
    };
    elements.swap(0, 1);
    let foreign_graph = borrowed_storage_graph_for(&foreign, id);
    let mut other = borrowed_storage_dataflow(&foreign, &foreign_graph);
    let other_states = other.states(id, 0).unwrap();
    let wrong = crate::descriptors::dataflow::engine::DescriptorReadDepth::at(
        &foreign_graph[0],
        current,
        Some(&other_states),
    );
    assert!(
        dataflow
            .read_contents_with_depth(row, current, &query(4), &wrong)
            .is_none()
    );

    // Local owned construction is not permission to publish a
    // result borrowing that local backing without its public join.
    assert!(
        dataflow
            .exported(
                row,
                &Origin::Storage(DescriptorLocation::whole(place_id(3)))
            )
            .is_none()
    );
}

// Capture retains the pointer value; following that pointer still
// observes current contents under the already-held mutable loan.
#[test]
fn stored_sequence_reference_capture_keeps_the_referent_live() {
    use crate::descriptors::dataflow::engine::Origin;
    let mut module = sequence_capture_module();
    let bytes = type_id(1);
    let sequence = type_id(2);
    let reference = type_id(3);
    let mut pointer = module.types.structural_types[0].clone();
    pointer.id = reference;
    pointer.shape = StructuralTypeShape::Reference {
        referent: bytes,
        access: StructuralAccess::MutableBorrow,
    };
    module.types.structural_types.push(pointer);
    module.types.structural_types[1].shape = StructuralTypeShape::ElementView {
        element: reference,
        access: None,
    };
    let body = &mut module.machines[0];
    body.structural_parameters[0].structural_type = reference;
    body.structural_places.retain(|place| place.id.get() <= 3);
    body.blocks[0].operations = vec![
        sequence_result(
            1,
            3,
            sequence,
            OperationKind::EstablishStructuralArray {
                elements: vec![owned_argument(1)],
            },
        ),
        replace_store_operation(2, 1, vec![StructuralPathSegment::Referent], 2),
    ]
    .into();
    let id = body.id;
    let block = body.entry;
    let graph = borrowed_storage_graph_for(&module, id);
    let mut dataflow = borrowed_storage_dataflow(&module, &graph);
    let states = dataflow.states(id, 0).unwrap();
    let current = states.get(&(block, 2)).unwrap();
    let pointer = any_element_query(3, reference);
    use crate::descriptors::dataflow::engine::OriginSet;
    assert_eq!(
        dataflow.read_contents(&graph[0], current, &pointer),
        Some(OriginSet::from([Origin::Incoming(
            DescriptorLocation::whole(place_id(1))
        )]))
    );
    let mut pointee = pointer;
    pointee.steps.push(DescriptorContentsStep::Address(
        DescriptorPathSegment::Referent,
    ));
    let direct_query = DescriptorContentsQuery {
        root: place_id(1),
        steps: vec![DescriptorContentsStep::Address(
            DescriptorPathSegment::Referent,
        )],
    };
    let replacement = whole_argument_origin(2);
    let direct = dataflow.read_contents(&graph[0], current, &direct_query);
    let through_sequence = dataflow.read_contents(&graph[0], current, &pointee);
    let constructor =
        dataflow.read_contents(&graph[0], states.get(&(block, 1)).unwrap(), &direct_query);
    assert_eq!(
        direct,
        Some(OriginSet::from([replacement.clone()])),
        "the existing direct read after the write"
    );
    assert_ne!(
        direct, constructor,
        "the write changed the live pointee after construction"
    );
    assert_eq!(
        through_sequence, direct,
        "a captured pointer must use the same live read, not its old pointee snapshot"
    );
    assert!(
        dataflow
            .contents_targets(&graph[0], current, &pointee)
            .unwrap()
            .iter()
            .all(|target| !matches!(
                target,
                DescriptorPayloadTarget::Storage {
                    completed: Some(_),
                    ..
                }
            )),
        "the live referent is not frozen at the pointer's capture cut"
    );

    let mut redirected = module.clone();
    let body = &mut redirected.machines[0];
    for (number, value_type) in [(4, reference), (5, bytes)] {
        let position = u32::try_from(body.structural_parameters.len()).unwrap();
        let place = place_id(number);
        body.parameter_order
            .push(terminal_psi::BoundaryParameterKind::Structural);
        body.structural_parameters
            .push(StructuralParameterDeclaration {
                place,
                position,
                structural_type: value_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::Owned,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            });
        body.structural_places
            .push(terminal_psi::StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position },
            });
    }
    for (operation, path, value) in [
        (3, Vec::new(), 4),
        (4, vec![StructuralPathSegment::Referent], 5),
    ] {
        body.blocks[0].operations.push(unit_operation(
            operation,
            OperationKind::StoreStructuralField {
                streaming: false,
                disposition: terminal_psi::StructuralStoreDisposition::ReplaceDiscardable,
                destination: place_id(1),
                path,
                field: None,
                value: owned_argument(value),
            },
        ));
    }
    let graph = borrowed_storage_graph_for(&redirected, id);
    let mut dataflow = borrowed_storage_dataflow(&redirected, &graph);
    let states = dataflow.states(id, 0).unwrap();
    let current = states.get(&(block, 4)).unwrap();
    let next = whole_argument_origin(5);
    let direct = dataflow
        .read_contents(&graph[0], current, &direct_query)
        .unwrap();
    let retained = dataflow
        .read_contents(&graph[0], current, &pointee)
        .unwrap();
    assert!(
        direct.contains(&next),
        "the current variable now names the replacement pointer's referent"
    );
    assert!(
        retained.contains(&replacement),
        "the sequence keeps the first pointer and its live referent"
    );
    assert!(
        !retained.contains(&next),
        "a current-root shortcut must not retarget the captured pointer"
    );
    assert_ne!(retained, direct);
    let mut analysis = crate::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
        &redirected.types.structural_types,
        &graph,
    );
    let selected = analysis
        .symbolic_contents_origins(id, (block, 4), &pointee)
        .expect("the selected view still has its captured lender");
    let backing = |place| {
        crate::descriptor_results::DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
            source: place_id(place),
            projection: Projection::new(&[]),
        })
    };
    assert!(selected.contains(&backing(2)));
    assert!(!selected.contains(&backing(5)));
}

// A call reads the actual sequence in its caller's cut. Equal
// block and operation numbers in the callee do not name that cut.
#[test]
fn stored_sequence_call_inputs_keep_the_callers_capture() {
    use crate::descriptors::dataflow::engine::Origin;
    let mut module = sequence_capture_module();
    let bytes = type_id(1);
    let sequence = type_id(2);
    let reader_id = machine_id(2);
    module.machines[0]
        .structural_places
        .push(result_place(place_id(6), operation_id(5), bytes));
    module.machines[0].blocks[0]
        .operations
        .push(sequence_result(
            5,
            6,
            bytes,
            call_structural_kind(reader_id, vec![owned_argument(4)]),
        ));
    let mut reader = machine(2);
    reader.contract.id = contract_id(2);
    reader.parameter_order = vec![terminal_psi::BoundaryParameterKind::Structural];
    reader.structural_parameters = vec![structural_parameter(
        place_id(1),
        0,
        sequence,
        StructuralMultiplicity::Unrestricted,
        StructuralAccess::Owned,
    )];
    reader.structural_places = vec![
        parameter_place(place_id(1), 0),
        result_place(place_id(3), operation_id(3), bytes),
    ]
    .into();
    let integer =
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap();
    let scalar = |id, value| {
        Operation::unsuspended(
            operation_id(id),
            OperationResult::Scalar(value_declaration(id, ScalarType::Integer(integer))),
            OperationKind::IntegerConstant {
                value: semantic_vocabulary::IntegerValue::Unsigned(value),
            },
        )
    };
    reader.blocks[0].operations = vec![
        scalar(1, 0),
        scalar(2, 2),
        sequence_result(
            3,
            3,
            bytes,
            OperationKind::ElementViewRead {
                source: whole_argument(place_id(1), StructuralAccess::SharedBorrow),
                index: value_id(1),
                length: value_id(2),
                obligation: obligation_id(1),
                path: Vec::new(),
            },
        ),
    ]
    .into();
    set_structural_return(&mut reader, place_id(3), bytes);
    module.machines.push(reader);
    let caller = module.machines[0].id;
    let block = module.machines[0].entry;
    let graph = borrowed_storage_graph_for(&module, caller);
    let mut duplicate_module = module.clone();
    let duplicate = &mut duplicate_module.machines[0];
    let duplicate_block = &mut duplicate.blocks[0];
    let (ordinal, constructor) = duplicate_block
        .operations
        .iter_mut()
        .enumerate()
        .find(|(_, operation)| {
            matches!(
                operation.kind,
                OperationKind::EstablishStructuralArray { .. }
            )
        })
        .unwrap();
    let OperationKind::EstablishStructuralArray { elements } = &mut constructor.kind else {
        unreachable!()
    };
    elements.push(elements[0].clone());
    let expected: Vec<_> = elements.iter().map(|element| element.place).collect();
    let constructor_position = (duplicate_block.id, u32::try_from(ordinal).unwrap());
    let duplicates = terminal_borrowed_storage_graph(&duplicate_module);
    let duplicate = duplicates.iter().find(|row| row.id == caller).unwrap();
    assert_eq!(
        duplicate.flow[&constructor_position]
            .inputs
            .iter()
            .map(|(input, _)| input.as_ref().unwrap().root)
            .collect::<Vec<_>>(),
        expected,
        "captured constructor operands preserve order and duplicate elements"
    );
    let mut dataflow = borrowed_storage_dataflow(&module, &graph);
    let states = dataflow.states(caller, 0).unwrap();
    let row = graph.iter().find(|row| row.id == caller).unwrap();
    // This owner conservatively tracks every possible indexed
    // origin; the separate bounds owner still owes its proof.
    let expected = (1..=2).map(whole_argument_origin).collect();
    assert_eq!(
        dataflow.read(
            row,
            states.get(&(block, 5)).unwrap(),
            &DescriptorLocation::whole(place_id(6))
        ),
        Some(expected)
    );

    // A local owned allocation still cannot be substituted for a
    // public owned-result contract or an escaping borrowed source.
    let mut escaping = sequence_capture_module();
    let body = &mut escaping.machines[0];
    set_structural_return(body, place_id(4), sequence);
    let graph = borrowed_storage_graph_for(&escaping, caller);
    let mut dataflow = borrowed_storage_dataflow(&escaping, &graph);
    assert!(dataflow.summary(caller, 0).is_none());

    // Moving the roster carries its own storage, while each
    // ordinal must retain the distinct caller view it contains.
    let mut moved = sequence_capture_module();
    moved.types.structural_types[1].multiplicity = terminal_psi::StructuralMultiplicity::Affine;
    let body = &mut moved.machines[0];
    body.blocks[0].operations.truncate(1);
    body.structural_places.retain(|place| place.id.get() <= 3);
    set_structural_return(body, place_id(3), sequence);
    let graph = borrowed_storage_graph_for(&moved, caller);
    let mut dataflow = borrowed_storage_dataflow(&moved, &graph);
    let result = dataflow
        .summary(caller, 0)
        .and_then(|summary| summary.result.slots_without_contents().cloned())
        .unwrap();
    assert_eq!(result.len(), 1);
    let [crate::descriptors::dataflow::DescriptorStoredOrigin::Carried { element, elements }] =
        result[0].origins.as_slice()
    else {
        panic!("the returned roster needs its complete element account");
    };
    assert_eq!(*element, bytes);
    assert_eq!(elements.len(), 2);
    for (ordinal, slots) in elements.iter().enumerate() {
        assert_eq!(slots.len(), 1);
        assert!(slots[0].path.is_empty());
        assert!(matches!(slots[0].origins.as_slice(),
            [crate::descriptors::dataflow::DescriptorStoredOrigin::Parameter { position, projection }]
            if *position == ordinal && *projection == Projection::new(&[])));
    }

    // The caller has the same numeric block/instruction/place
    // coordinates as the constructor. Read its rebased account,
    // then move the result and reuse its old descriptor home.
    let mut returned = moved.clone();
    let mut receiver = sequence_capture_module().machines.remove(0);
    receiver.id = machine_id(2);
    receiver.contract.id = contract_id(2);
    receiver.blocks[0].operations[0].kind =
        call_structural_kind(caller, (1..=2).map(owned_argument).collect());
    receiver.blocks[0].operations[1].kind = OperationKind::MoveStructuralField {
        source: place_id(3),
        path: Vec::new(),
        field: None,
    };
    let OperationKind::StoreStructuralField { disposition, .. } =
        &mut receiver.blocks[0].operations[3].kind
    else {
        unreachable!()
    };
    *disposition = terminal_psi::StructuralStoreDisposition::Vacant;
    let receiver_id = receiver.id;
    let receiver_entry = receiver.entry;
    returned.machines.push(receiver);
    let graph = borrowed_storage_graph_for(&returned, receiver_id);
    let mut dataflow = borrowed_storage_dataflow(&returned, &graph);
    let states = dataflow.states(receiver_id, 0).unwrap();
    let receiver = graph.iter().find(|row| row.id == receiver_id).unwrap();
    let current = states.get(&(receiver_entry, 4)).unwrap();
    for (ordinal, source) in [(0, 1), (1, 2)] {
        let query = fixed_index_query(4, ordinal);
        assert_eq!(
            dataflow.read_contents(receiver, current, &query),
            Some(crate::descriptors::dataflow::engine::OriginSet::singleton(
                whole_argument_origin(source)
            ))
        );
    }
    let query = any_element_query(3, bytes);
    let after_call = states.get(&(receiver_entry, 1)).unwrap();
    let constructor = graph.iter().find(|row| row.id == caller).unwrap();
    let constructor_states = dataflow.states(caller, 0).unwrap();
    let wrong = crate::descriptors::dataflow::engine::DescriptorReadDepth::at(
        constructor,
        after_call,
        Some(&constructor_states),
    );
    assert!(
        dataflow
            .read_contents_with_depth(receiver, after_call, &query, &wrong)
            .is_none(),
        "callee instruction numbers cannot supply caller capture history"
    );

    // Packing a borrowed view into an owned outer roster does
    // not transfer ownership of the local storage it points at.
    let mut borrowed_leaf = moved.clone();
    let borrowed = type_id(3);
    let outer = type_id(4);
    let mut declaration = borrowed_leaf.types.structural_types[1].clone();
    declaration.id = borrowed;
    declaration.multiplicity = terminal_psi::StructuralMultiplicity::Unrestricted;
    declaration.shape = StructuralTypeShape::ElementView {
        element: bytes,
        access: Some(StructuralAccess::SharedBorrow),
    };
    borrowed_leaf.types.structural_types.push(declaration);
    let mut declaration = borrowed_leaf.types.structural_types[1].clone();
    declaration.id = outer;
    declaration.shape = StructuralTypeShape::ElementView {
        element: borrowed,
        access: None,
    };
    borrowed_leaf.types.structural_types.push(declaration);
    let argument = |place, access| whole_argument(place_id(place), access);
    let body = &mut borrowed_leaf.machines[0];
    for (operation, place, ty) in [(2, 4, borrowed), (3, 5, outer)] {
        body.structural_places
            .push(result_place(place_id(place), operation_id(operation), ty));
    }
    body.blocks[0].operations.extend([
        sequence_result(
            2,
            4,
            borrowed,
            OperationKind::EstablishElementView {
                destination: place_id(4),
                source: argument(3, StructuralAccess::SharedBorrow),
                element: bytes,
                region: terminal_psi::ElementViewRegion::WholeCollection,
            },
        ),
        sequence_result(
            3,
            5,
            outer,
            call_structural_kind(reader_id, vec![argument(4, StructuralAccess::Owned)]),
        ),
    ]);
    let TerminalMachineResult::Structural(result) = &mut body.result else {
        unreachable!()
    };
    result.place = place_id(5);
    result.structural_type = outer;
    let Terminator::ReturnStructural { source, .. } = &mut body.blocks[0].terminator else {
        unreachable!()
    };
    *source = place_id(5);
    let mut pack = moved.machines[0].clone();
    pack.id = reader_id;
    pack.contract.id = contract_id(2);
    pack.parameter_order.truncate(1);
    pack.structural_parameters.truncate(1);
    pack.structural_parameters[0].structural_type = borrowed;
    pack.structural_places.retain(|row| row.id.get() != 2);
    let StructuralPlaceKind::OperationResult {
        structural_type, ..
    } = &mut pack.structural_places[1].kind
    else {
        unreachable!()
    };
    *structural_type = outer;
    pack.blocks[0].operations = vec![sequence_result(
        1,
        3,
        outer,
        OperationKind::EstablishStructuralArray {
            elements: vec![argument(1, StructuralAccess::Owned)],
        },
    )]
    .into();
    let TerminalMachineResult::Structural(result) = &mut pack.result else {
        unreachable!()
    };
    result.structural_type = outer;
    borrowed_leaf.machines.push(pack);
    let graph = borrowed_storage_graph_for(&borrowed_leaf, caller);
    let mut dataflow = borrowed_storage_dataflow(&borrowed_leaf, &graph);
    assert!(
        dataflow
            .summary(reader_id, 0)
            .and_then(|summary| summary.result.slots_without_contents().cloned())
            .is_some(),
        "the helper can carry a view borrowed from its caller"
    );
    assert!(
        dataflow.summary(caller, 0).is_none(),
        "re-export must not turn a borrowed local leaf into owned storage"
    );

    // Each return keeps its own extent. A shorter literal roster
    // must merge without claiming the longer one's ordinal.
    let mut alternatives = moved.clone();
    let body = &mut alternatives.machines[0];
    body.parameters = vec![value_declaration(
        1,
        semantic_vocabulary::ScalarType::Boolean,
    )];
    body.parameter_order = vec![terminal_psi::BoundaryParameterKind::Scalar];
    body.structural_parameters.clear();
    for row in &mut body.structural_places {
        let place_number = row.id.get();
        row.kind = if place_number == 1 || place_number == 2 {
            StructuralPlaceKind::ByteSequenceLiteral {
                declaration_ordinal: (place_number - 1) as u32,
                structural_type: bytes,
            }
        } else if place_number == 3 {
            StructuralPlaceKind::OperationResult {
                producer: operation_id(3),
                structural_type: sequence,
            }
        } else {
            unreachable!()
        };
    }
    body.structural_places
        .push(result_place(place_id(5), operation_id(4), sequence));
    let mut long = body.blocks[0].clone();
    long.id = block_id(2);
    long.operations[0].id = operation_id(3);
    let mut short = long.clone();
    short.id = block_id(3);
    short.operations = vec![sequence_result(
        4,
        5,
        sequence,
        OperationKind::EstablishStructuralArray {
            elements: vec![owned_argument(1)],
        },
    )]
    .into();
    short.terminator = structural_return_terminator(4, place_id(5));
    let edge = |number, target| plain_edge(number, block_id(target), Vec::new());
    body.blocks[0].operations = (1..=2)
        .map(|number| {
            unit_operation(
                number,
                OperationKind::EstablishByteSequenceLiteral {
                    destination: place_id(number),
                    bytes: vec![number as u8],
                    qualifications: Vec::new(),
                },
            )
        })
        .collect();
    body.blocks[0].terminator = Terminator::Conditional {
        condition: body.parameters[0].id,
        when_true: edge(2, 2).into(),
        when_false: edge(3, 3).into(),
    };
    body.blocks.extend([long, short]);
    let graph = borrowed_storage_graph_for(&alternatives, caller);
    let mut dataflow = borrowed_storage_dataflow(&alternatives, &graph);
    let result = dataflow
        .summary(caller, 0)
        .and_then(|summary| summary.result.slots_without_contents().cloned())
        .unwrap();
    let mut lengths = result[0]
        .origins
        .iter()
        .map(|origin| {
            let crate::descriptors::dataflow::DescriptorStoredOrigin::Carried { elements, .. } =
                origin
            else {
                panic!("each alternative must retain its actual roster");
            };
            assert!(
                elements
                    .iter()
                    .flatten()
                    .all(|slot| slot.origins.iter().all(|origin| matches!(
                        origin,
                        crate::descriptors::dataflow::DescriptorStoredOrigin::Literal { .. }
                    )))
            );
            elements.len()
        })
        .collect::<Vec<_>>();
    lengths.sort_unstable();
    assert_eq!(lengths, [1, 2]);

    let mut receiver = machine(2);
    receiver.contract.id = contract_id(2);
    receiver.parameters = alternatives.machines[0].parameters.clone();
    receiver.parameter_order = vec![terminal_psi::BoundaryParameterKind::Scalar];
    receiver.structural_places = vec![result_place(place_id(3), operation_id(1), sequence)].into();
    receiver.blocks[0].operations = vec![sequence_result(
        1,
        3,
        sequence,
        OperationKind::CallStructuralWithScalarArguments {
            callee: caller,
            arguments: vec![receiver.parameters[0].id].into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
            selected_evidence: Vec::new().into(),
        },
    )]
    .into();
    let receiver_id = receiver.id;
    let receiver_entry = receiver.entry;
    alternatives.machines.push(receiver);
    let graph = borrowed_storage_graph_for(&alternatives, receiver_id);
    let mut dataflow = borrowed_storage_dataflow(&alternatives, &graph);
    let states = dataflow.states(receiver_id, 0).unwrap();
    let receiver = graph.iter().find(|row| row.id == receiver_id).unwrap();
    let current = states.get(&(receiver_entry, 1)).unwrap();
    let query = any_element_query(3, bytes);
    assert_eq!(
        dataflow.read_contents(receiver, current, &query),
        Some(
            (1..=2)
                .map(|source| Origin::Backing(DescriptorCallOrigin::Literal {
                    machine: caller,
                    place: place_id(source),
                }))
                .collect()
        ),
        "whole-roster enumeration retains both return alternatives"
    );
    let query = fixed_index_query(3, 1);
    assert!(
        dataflow.read_contents(receiver, current, &query).is_none(),
        "the shorter return cannot supply ordinal one"
    );

    // Follow the contents of each nested roster, including the
    // longer return's second element. A plain enumeration above
    // can read an installed slot without traversing its account.
    let mut nested = alternatives.clone();
    let outer = type_id(3);
    let mut declaration = nested.types.structural_types[1].clone();
    declaration.id = outer;
    declaration.shape = StructuralTypeShape::ElementView {
        element: sequence,
        access: None,
    };
    nested.types.structural_types.push(declaration);
    let argument = |place| owned_argument(place);
    let body = &mut nested.machines[0];
    for (operation, place) in [(3, 6), (4, 7)] {
        body.structural_places.push(result_place(
            place_id(place),
            operation_id(operation),
            sequence,
        ));
        body.blocks[0].operations.push(sequence_result(
            operation,
            place,
            sequence,
            OperationKind::EstablishStructuralArray {
                elements: vec![argument(place - 5)],
            },
        ));
    }
    for (block_index, operation, place, inputs) in [
        (1, 5, 3, vec![argument(6), argument(7)]),
        (2, 6, 5, vec![argument(6)]),
    ] {
        body.structural_places
            .iter_mut()
            .find(|row| row.id == place_id(place))
            .unwrap()
            .kind = StructuralPlaceKind::OperationResult {
            producer: operation_id(operation),
            structural_type: outer,
        };
        body.blocks[block_index].operations = vec![sequence_result(
            operation,
            place,
            outer,
            OperationKind::EstablishStructuralArray { elements: inputs },
        )]
        .into();
    }
    let TerminalMachineResult::Structural(result) = &mut body.result else {
        unreachable!()
    };
    result.structural_type = outer;
    let receiver = &mut nested.machines[1];
    let StructuralPlaceKind::OperationResult {
        structural_type, ..
    } = &mut receiver.structural_places[0].kind
    else {
        unreachable!()
    };
    *structural_type = outer;
    let Some(result) = receiver.blocks[0].operations[0].result.structural_mut() else {
        unreachable!()
    };
    result.structural_type = outer;
    let graph = borrowed_storage_graph_for(&nested, receiver_id);
    let mut dataflow = borrowed_storage_dataflow(&nested, &graph);
    let states = dataflow.states(receiver_id, 0).unwrap();
    let receiver = graph.iter().find(|row| row.id == receiver_id).unwrap();
    let current = states.get(&(receiver_entry, 1)).unwrap();
    let mut query = DescriptorContentsQuery {
        root: place_id(3),
        steps: vec![
            DescriptorContentsStep::any_element(sequence),
            DescriptorContentsStep::any_element(bytes),
        ],
    };
    assert_eq!(
        dataflow.read_contents(receiver, current, &query),
        Some(
            (1..=2)
                .map(|source| Origin::Backing(DescriptorCallOrigin::Literal {
                    machine: caller,
                    place: place_id(source),
                }))
                .collect()
        ),
        "nested enumeration follows each alternative's actual element contents",
    );
    query.steps[0] = DescriptorContentsStep::Address(DescriptorPathSegment::FixedIndex(1));
    assert!(
        dataflow.read_contents(receiver, current, &query).is_none(),
        "nested traversal cannot make ordinal one exist in the shorter return"
    );
}

#[test]
fn cleanup_rosters_ignore_internal_steps_and_reject_duplicate_named_successors() {
    use crate::descriptors::descriptor_lifetimes::DescriptorFlowEdge;

    let mut module = TerminalModule::declarations();
    module.machines.push(machine(1));
    let position = (module.machines[0].entry, 0);
    let mut graphs = terminal_borrowed_storage_graph(&module);
    let graph = &mut graphs[0];
    graph.normal_exits.clear();
    let high = (1u64 << 32) + 1;
    for (id, action_ordinal) in [(high, u32::MAX), (1, 0), (high, 0)] {
        let call = cleanup_invocation(id, action_ordinal, 2);
        graph.insert_call(position, call).unwrap();
    }
    let check = |graph: &mut crate::descriptor_results::DescriptorMachine, ids: &[u64]| {
        graph.flow.get_mut(&position).unwrap().successors = ids
            .iter()
            .map(|&id| DescriptorFlowEdge {
                borrowed_header_ends: std::sync::Arc::from([]),
                definitions: Vec::new(),
                edge: EdgeId::new(id),
                effects: Vec::new(),
                target: position,
                parameters: Vec::new(),
                bindings: Vec::new(),
            })
            .collect();
        graph.validate_invocation_owners().is_some()
    };
    assert!(check(graph, &[0, 1, 0, high]));
    assert!(check(graph, &[high, 0, 1, 0]));
    assert!(!check(graph, &[1, high, 1]));
    assert!(!check(graph, &[1, 2, 3]));
    assert!(check(graph, &[1, 2, 3, 4, 5, 6, 7, 8, high]));
    assert!(check(graph, &[high, 8, 7, 6, 5, 4, 3, 2, 1]));
    assert!(!check(graph, &[high, 8, 7, 6, 5, 4, 3, 8, 1]));
}

#[test]
fn cleanup_calls_keep_exact_edges_action_order_and_unique_owners() {
    let body = machine(1);
    let mut module = TerminalModule::declarations();
    module.machines.push(body);
    let mut graphs = terminal_borrowed_storage_graph(&module);
    let graph = &mut graphs[0];
    let position = (module.machines[0].entry, 0);
    for (edge, action_ordinal) in [(1, 0), (1, 2), (2, 0), (2, 2)] {
        let owner = DescriptorInvocationOwner::Cleanup {
            edge: edge_id(edge),
            action_ordinal,
        };
        let call = || cleanup_invocation(edge, action_ordinal, 2);
        assert!(graph.insert_call(position, call()).is_some());
        assert!(graph.insert_call(position, call()).is_none());
        assert_eq!(graph.invocation(position, owner).unwrap().owner, owner);
    }
    let owners: Vec<_> = graph
        .calls_at(position)
        .iter()
        .map(|call| call.owner)
        .collect();
    assert_eq!(owners.len(), 4);
    assert!(owners.windows(2).all(|rows| rows[0] < rows[1]));
    assert!(graph.direct_call(position).is_none());
    assert!(
        graph
            .invocation(
                position,
                DescriptorInvocationOwner::Cleanup {
                    edge: edge_id(1),
                    action_ordinal: 1,
                }
            )
            .is_none()
    );
    // One normal exit cannot secretly select two cleanup edges.
    assert!(graph.validate_invocation_owners().is_none());
    graph.calls.get_mut(&position).unwrap().as_mut().unwrap().retain(|call| {
        matches!(call.owner, DescriptorInvocationOwner::Cleanup { edge, .. } if edge == edge_id(1))
    });
    assert!(graph.validate_invocation_owners().is_some());
    let second = graph.calls_at(position)[1].owner;
    let calls = graph.calls.get_mut(&position).unwrap().as_mut().unwrap();
    calls[1].owner = calls[0].owner;
    let duplicate = calls[0].owner;
    assert!(graph.invocation(position, duplicate).is_none());
    assert!(graph.validate_invocation_owners().is_none());
    let calls = graph.calls.get_mut(&position).unwrap().as_mut().unwrap();
    calls[1].owner = second;
    calls.swap(0, 1);
    assert!(
        graph.validate_invocation_owners().is_none(),
        "an unsorted raw roster cannot enter prepared dataflow"
    );
}

#[test]
fn decomposition_observes_contained_descriptors_without_consuming_them() {
    let view = type_id(1);
    let carrier = type_id(2);
    let source = place_id(1);
    let field = field_id(1);
    let mut body = machine(1);
    body.parameter_order = vec![terminal_psi::BoundaryParameterKind::Structural];
    body.structural_parameters.push(structural_parameter(
        source,
        0,
        carrier,
        StructuralMultiplicity::Affine,
        StructuralAccess::Owned,
    ));
    body.structural_places.push(parameter_place(source, 0));
    body.blocks[0].operations.push(unit_operation(
        1,
        OperationKind::DecomposeStructuralValue {
            subject: whole_argument(source, StructuralAccess::Owned),
        },
    ));
    let declaration = |id, shape| StructuralTypeDeclaration {
        declaration_identity: TerminalIdentityIndex(1),
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        ..crate::fixtures::structural_type(id, TerminalIdentityIndex(1), shape)
    };
    let mut nominal = declaration(
        carrier,
        StructuralTypeShape::Record {
            fields: vec![terminal_psi::StructuralFieldDeclaration {
                id: field,
                identity: TerminalIdentityIndex(2),
                declaration_identity: TerminalIdentityIndex(2),
                relevance: terminal_psi::BindingRelevance::Relevant,
                storage: None,
                field_type: terminal_psi::StructuralFieldType::Structural(view),
                inline_carrier: None,
            }],
            storage: terminal_psi::StructuralRecordStorage::Packed,
        },
    );
    nominal.nominal_cleanup = Some(terminal_psi::NominalCleanupSelection {
        declaration: terminal_psi::NominalDeclarationIdentity::new(nominal.identity),
        cleanup_machine: Some(body.id),
        authorized_consumers: vec![body.id],
    });
    let mut module = TerminalModule::declarations();
    module.types.structural_types = vec![
        declaration(
            view,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
        ),
        nominal,
    ];
    module.machines = vec![body.clone()];
    let graphs = terminal_borrowed_storage_graph(&module);
    assert_eq!(graphs.len(), 1);
    let position = (body.entry, 0);
    let step = &graphs[0].flow[&position];
    assert_eq!(
        step.observed_inputs().cloned().collect::<Vec<_>>(),
        [DescriptorLocation::whole(source)]
    );
    assert!(step.definitions.is_empty());
    assert!(step.derivations.is_empty());
    assert!(!step.may_escape);
    assert!(!graphs[0].payload_invalidations.contains_key(&position));
    let next = &graphs[0].flow[&(body.entry, 1)];
    assert!(next.definitions.is_empty());
}

// Moving a borrowed sequence value retires its descriptor, not
// its elements. A real element write still needs a known backing
// and cannot publish an empty or descriptor-only write frame.
#[test]
fn moving_sequence_values_does_not_write_their_backing() {
    let element = type_id(1);
    let sequence = type_id(2);
    let source = place_id(1);
    let destination = place_id(2);
    let operation = operation_id(1);
    let declaration =
        |id, shape| crate::fixtures::structural_type(id, TerminalIdentityIndex::ABSENT, shape);
    for shape in [
        StructuralTypeShape::ElementView {
            element,
            access: None,
        },
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None }),
    ] {
        let mut module = TerminalModule::declarations();
        module.types.structural_types = vec![
            declaration(
                element,
                StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
            ),
            declaration(sequence, shape),
        ];
        let mut body = machine(1);
        body.parameter_order = vec![terminal_psi::BoundaryParameterKind::Structural];
        body.structural_parameters.push(structural_parameter(
            source,
            0,
            sequence,
            StructuralMultiplicity::Unrestricted,
            StructuralAccess::Owned,
        ));
        body.structural_places = vec![
            parameter_place(source, 0),
            result_place(destination, operation, sequence),
        ]
        .into();
        for kind in [
            OperationKind::MoveStructuralValue {
                source: whole_argument(source, StructuralAccess::Owned),
            },
            OperationKind::MoveStructuralField {
                source,
                path: Vec::new(),
                field: None,
            },
        ] {
            body.blocks[0].operations = vec![sequence_result(1, 2, sequence, kind)].into();
            module.machines = vec![body.clone()];
            let graph = terminal_borrowed_storage_graph(&module);
            assert_eq!(graph.len(), 1);
            let position = (body.entry, 0);
            assert!(
                graph[0].flow[&position]
                    .inputs
                    .iter()
                    .all(|(_, access)| access.is_none()),
                "moving a whole descriptor does not read its backing"
            );
            if matches!(
                module.types.structural_types[1].shape,
                StructuralTypeShape::ByteSequence(_)
            ) {
                let length = OperationKind::ByteSequenceLength {
                    source: whole_argument(source, StructuralAccess::SharedBorrow),
                };
                let uses = length.storage_uses();
                assert!(
                    matches!(
                        crate::descriptor_results::descriptor_storage_use_source(
                            &module.types.structural_types, graph[0].place_types.get(&source).copied(), &length, uses[0].0, |_| None,
                        ),
                        crate::descriptor_lifetimes::DescriptorFlowSource::Contents(query) if query.exact_location() == Some(DescriptorLocation::whole(source))
                    ),
                    "the length read identifies its displayed view for a separate backing check"
                );
            }
            assert_eq!(
                graph[0].payload_invalidations[&position],
                [Some(DescriptorContentsQuery::from_location(
                    &DescriptorLocation::whole(source)
                ))]
            );
            let mut analysis =
                crate::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
                    &module.types.structural_types,
                    &graph,
                );
            assert_eq!(
                analysis.storage_writes(body.id, position).unwrap(),
                Some(vec![
                    DescriptorLocation::whole(source),
                    DescriptorLocation::whole(destination),
                ])
            );
            let frames = crate::borrowed_storage::inferred_write_frames(&module).unwrap();
            assert_eq!(frames.get(body.id), Some(&Some(Vec::new())));
        }

        // Move a real field rather than the whole source root.
        // The sibling's entry contents must survive the same cut,
        // while the moved field cannot retain its former value.
        let record = type_id(3);
        let moved = field_id(1);
        let sibling = field_id(2);
        let field = |id, identity, field_type| terminal_psi::StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id,
            identity: TerminalIdentityIndex(identity),
            inline_carrier: None,
            relevance: terminal_psi::BindingRelevance::Relevant,
            field_type,
            storage: None,
        };
        module.types.structural_types.push(declaration(
            record,
            StructuralTypeShape::Record {
                fields: vec![
                    field(
                        moved,
                        1,
                        terminal_psi::StructuralFieldType::Structural(sequence),
                    ),
                    field(
                        sibling,
                        2,
                        terminal_psi::StructuralFieldType::Scalar(ScalarType::Boolean),
                    ),
                ],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
        ));
        if let StructuralTypeShape::ByteSequence(bytes) = module.types.structural_types[1].shape {
            let mut inline = module.types.structural_types.clone();
            let StructuralTypeShape::Record { fields, .. } = &mut inline[2].shape else {
                unreachable!("the record was just declared");
            };
            fields[0].field_type = terminal_psi::StructuralFieldType::ByteSequence(bytes);
            let query = DescriptorContentsQuery::from_location(&field_location(source, moved));
            assert_eq!(
                query.access_byte_carrier(&inline, record),
                Some(Some(bytes))
            );
        }
        let mut field_body = body.clone();
        field_body.structural_parameters[0].structural_type = record;
        field_body.blocks[0].operations[0].kind = OperationKind::MoveStructuralField {
            source,
            path: Vec::new(),
            field: Some(moved),
        };
        module.machines = vec![field_body.clone()];
        let graph = terminal_borrowed_storage_graph(&module);
        assert_eq!(graph.len(), 1);
        let accesses: Vec<_> = graph[0].flow[&(field_body.entry, 0)]
            .inputs
            .iter()
            .filter(|(_, access)| access.is_some())
            .collect();
        assert_eq!(accesses.len(), 1);
        let (location, Some((access_vocabulary::AccessOperation::Take, access))) = accesses[0]
        else {
            panic!("the projected move retains its take operation");
        };
        assert!(
            location.is_none(),
            "the event is not another old-content observation"
        );
        assert_eq!(
            graph[0].flow[&(field_body.entry, 0)]
                .observed_inputs()
                .collect::<Vec<_>>(),
            vec![&field_location(source, moved)],
            "the moved field cannot become its disjoint sibling"
        );
        if matches!(
            module.types.structural_types[1].shape,
            StructuralTypeShape::ByteSequence(_)
        ) {
            assert!(
                matches!(access, crate::descriptor_lifetimes::DescriptorFlowSource::Unavailable(root) if *root == source),
                "the byte-payload footprint remains unavailable"
            );
        } else {
            assert!(
                matches!(access, crate::descriptor_lifetimes::DescriptorFlowSource::Contents(query)
                if query.root == source && query.steps == [DescriptorContentsStep::Address(
                    crate::descriptor_lifetimes::DescriptorPathSegment::Field(moved))]),
                "the element descriptor keeps its actual typed field query"
            );
        }
        let frames = crate::borrowed_storage::inferred_write_frames(&module).unwrap();
        assert_eq!(frames.get(field_body.id), Some(&Some(Vec::new())));
        let mut analysis =
            crate::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
                &module.types.structural_types,
                &graph,
            );
        assert_eq!(
            analysis
                .storage_writes(field_body.id, (field_body.entry, 0))
                .unwrap(),
            Some(vec![
                field_location(source, moved),
                DescriptorLocation::whole(destination),
            ])
        );
        for (field, survives) in [(sibling, true), (moved, false)] {
            let payload = crate::descriptor_results::DescriptorPayloadTarget::current(
                field_location(source, field),
            );
            assert_eq!(
                crate::descriptor_results::require_unchanged_entry_storage(
                    &module.types.structural_types,
                    &graph,
                    &mut analysis,
                    field_body.id,
                    (field_body.entry, 1),
                    &payload,
                )
                .is_ok(),
                survives,
            );
        }

        // An unknown caller-supplied backing is still unknown.
        // Use the real element-write operation, not a forged
        // summary, to retain the conservative effect boundary.
        body.structural_places.retain(|place| place.id == source);
        module.types.structural_types[1].shape = StructuralTypeShape::ElementView {
            element,
            access: Some(StructuralAccess::MutableBorrow),
        };
        let index = value_id(1);
        let value = value_id(2);
        let length = value_id(3);
        let integer = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        body.parameters = vec![
            ValueDeclaration {
                id: index,
                scalar_type: integer,
                qualifications: ScalarQualificationSetId::ZERO,
            },
            ValueDeclaration {
                id: value,
                scalar_type: ScalarType::Boolean,
                qualifications: ScalarQualificationSetId::ZERO,
            },
            ValueDeclaration {
                id: length,
                scalar_type: integer,
                qualifications: ScalarQualificationSetId::ZERO,
            },
        ];
        body.parameter_order = vec![
            terminal_psi::BoundaryParameterKind::Structural,
            terminal_psi::BoundaryParameterKind::Scalar,
            terminal_psi::BoundaryParameterKind::Scalar,
            terminal_psi::BoundaryParameterKind::Scalar,
        ];
        body.blocks[0].operations = vec![Operation::unsuspended(
            operation,
            OperationResult::Unit,
            OperationKind::ElementViewWrite {
                destination: whole_argument(source, StructuralAccess::MutableBorrow),
                path: Vec::new(),
                index,
                value,
                length,
                obligation: obligation_id(1),
            },
        )]
        .into();
        module.machines = vec![body.clone()];
        let graph = terminal_borrowed_storage_graph(&module);
        assert_eq!(graph.len(), 1);
        assert!(matches!(
            &graph[0].payload_invalidations[&(body.entry, 0)],
            [Some(DescriptorContentsQuery { steps, .. })]
                if matches!(steps.as_slice(), [DescriptorContentsStep::Element { .. }])
        ));
        let accesses: Vec<_> = graph[0].flow[&(body.entry, 0)]
            .inputs
            .iter()
            .filter_map(|(_, access)| access.as_ref())
            .collect();
        assert!(
            matches!(accesses.as_slice(),
            [(access_vocabulary::AccessOperation::Write, crate::descriptor_lifetimes::DescriptorFlowSource::Contents(query))]
                if query.root == source && matches!(query.steps.as_slice(),
                    [DescriptorContentsStep::Element { selector: Some(selector), .. }]
                        if **selector == semantic_vocabulary::ScalarTerm::value(index, integer))),
            "the backing write retains its evaluated index at the input cut"
        );
        assert_eq!(
            crate::borrowed_storage::inferred_write_frames(&module)
                .unwrap()
                .get(body.id),
            Some(&None)
        );
        // A variable array selection must not hide the later
        // view-backing write when it is widened to the array.
        let array = type_id(4);
        module.types.structural_types.push(declaration(
            array,
            StructuralTypeShape::FixedArray {
                element: sequence,
                length: terminal_psi::ArrayExtent::Literal(1),
            },
        ));
        body.structural_parameters[0].structural_type = array;
        let OperationKind::ElementViewWrite { destination, .. } =
            &mut body.blocks[0].operations[0].kind
        else {
            unreachable!("the same backing-write control")
        };
        destination.path = vec![StructuralPathSegment::RuntimeIndex {
            index,
            obligation: obligation_id(2),
        }]
        .into();
        module.machines = vec![body.clone()];
        let graph = terminal_borrowed_storage_graph(&module);
        assert_eq!(graph.len(), 1);
        assert!(matches!(
            &graph[0].payload_invalidations[&(body.entry, 0)],
            [Some(DescriptorContentsQuery { steps, .. })]
                if matches!(steps.as_slice(), [DescriptorContentsStep::Element { .. }, DescriptorContentsStep::Element { .. }])
        ));
        assert_eq!(
            crate::borrowed_storage::inferred_write_frames(&module)
                .unwrap()
                .get(body.id),
            Some(&None)
        );
    }
}

#[test]
fn stored_and_forwarded_scalars_keep_evaluated_binders_and_both_edge_cuts() {
    let mut module = TerminalModule::declarations();
    let carrier = type_id(1);
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            descriptor_cleanup: true,
            ..crate::fixtures::structural_type(
                carrier,
                TerminalIdentityIndex(1),
                StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
            )
        });
    let scalar = |id| value_declaration(id, ScalarType::Boolean);
    let mut machine = machine(1);
    let original = scalar(1);
    let saved = scalar(2);
    let formal = scalar(3);
    let home = place_id(1);
    machine.parameters.push(original);
    machine.parameter_order = vec![
        terminal_psi::BoundaryParameterKind::Scalar,
        terminal_psi::BoundaryParameterKind::Structural,
    ];
    machine.structural_parameters.push(structural_parameter(
        home,
        0,
        carrier,
        StructuralMultiplicity::Unrestricted,
        StructuralAccess::WriteOnlyBorrow,
    ));
    machine.structural_places.push(parameter_place(home, 0));
    machine.blocks[0].operations = vec![
        scalar_operation(
            1,
            saved,
            OperationKind::BooleanNot {
                operand: original.id,
            },
        ),
        unit_operation(
            2,
            OperationKind::WriteOnlyPrimitiveStore {
                destination: home,
                path: Vec::new(),
                value: saved.id,
                range_obligation: None,
            },
        ),
    ]
    .into();
    let target = block_id(2);
    let edge = |id, actual| plain_edge(id, target, vec![actual]);
    machine.blocks[0].terminator = Terminator::Conditional {
        condition: original.id,
        when_true: edge(1, saved.id).into(),
        when_false: edge(2, original.id).into(),
    };
    machine.blocks.push(Block::plain(
        target,
        vec![formal],
        Terminator::ReturnUnit {
            edge: edge_id(3),
            cleanup_actions: Vec::new().into(),
        },
    ));
    let captures = TerminalScalarCaptures::new(&module, &machine).unwrap();
    let entry = machine.entry;
    assert_eq!(
        captures.writes_at((entry, 1)).unwrap().as_ref().unwrap(),
        &vec![(
            DescriptorLocation::whole(home),
            ScalarTerm::value(saved.id, ScalarType::Boolean)
        )]
    );
    let edges = captures.arrivals_at((entry, 2)).unwrap();
    assert_eq!(edges.len(), 2);
    assert_eq!(edges[0][0].0, formal.id);
    assert_eq!(
        edges[0][0].1.value_term(),
        Some(ScalarTerm::value(saved.id, ScalarType::Boolean))
    );
    assert_eq!(
        edges[1][0].1.value_term(),
        Some(ScalarTerm::value(original.id, ScalarType::Boolean))
    );
    assert_ne!(
        edges[0][0].1.value_term(),
        Some(ScalarTerm::BooleanNot {
            operand: Box::new(ScalarTerm::value(original.id, ScalarType::Boolean))
        })
    );
    machine.blocks[0].operations[1].kind = OperationKind::WriteOnlyPrimitiveStore {
        destination: place_id(99),
        path: Vec::new(),
        value: saved.id,
        range_obligation: None,
    };
    let incomplete = TerminalScalarCaptures::new(&module, &machine).unwrap();
    assert!(incomplete.writes_at((entry, 1)).unwrap().is_err());
    machine.structural_places[0].kind = StructuralPlaceKind::ProviderAttachment {
        attachment: carrier,
        field: field_id(1),
        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
    };
    assert!(matches!(
        TerminalScalarCaptures::new(&module, &machine),
        Err("scalar capture parameter changes its declared storage kind")
    ));
}

#[test]
fn scalar_process_exit_external_completion_keeps_access_frame_resolved() {
    use crate::descriptors::dataflow::DescriptorAnalysis;
    let boundary_id = semantic_vocabulary::BoundaryMachineId::new(1).unwrap();
    let i32_type = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 32)
            .unwrap(),
    );
    let address_type =
        ScalarType::Integer(semantic_vocabulary::IntegerType::supported_address_representation());
    let build_module = |scalar_type: ScalarType, with_structural_arg: bool| {
        let mut module = TerminalModule::declarations();
        let unit_type = type_id(1);
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                descriptor_cleanup: true,
                ..crate::fixtures::structural_type(
                    unit_type,
                    TerminalIdentityIndex::ABSENT,
                    StructuralTypeShape::Record {
                        fields: Vec::new(),
                        storage: terminal_psi::StructuralRecordStorage::Packed,
                    },
                )
            });
        module
            .interfaces
            .boundary_machines
            .push(terminal_psi::BoundaryMachineDeclaration {
                id: boundary_id,
                declaration: None,
                numeric_intrinsic: None,
                role: terminal_psi::BoundaryDeclarationRole::Callable,
                kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
                completion: semantic_vocabulary::BoundaryCompletion::External(
                    semantic_vocabulary::ExternalCompletionKind::ProcessExit,
                ),
                unconditional_termination: false,
                service_reach_is_installation_bound: false,
                identity: TerminalIdentityIndex(1),
                owner: terminal_psi::NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
                attachment: None,
                parameter_order: vec![terminal_psi::BoundaryParameterKind::Scalar],
                scalar_parameters: vec![scalar_type],
                crash_routes: Vec::new(),
                structural_parameters: Vec::new(),
                result: terminal_psi::BoundaryMachineResult::Unit,
                result_reference_regions: Vec::new(),
                result_lifetimes: Some(Vec::new()),
                requires: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
                fixed_service_reach: Vec::new(),
                owning_service: None,
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
            });
        let mut done = machine(1);
        let code = ValueDeclaration {
            id: value_id(1),
            scalar_type,
            qualifications: ScalarQualificationSetId::ZERO,
        };
        done.parameters.push(code);
        done.parameter_order
            .push(terminal_psi::BoundaryParameterKind::Scalar);
        done.contract.parameters.push(code);
        done.contract
            .parameter_order
            .push(terminal_psi::BoundaryParameterKind::Scalar);
        let structural_arguments = if with_structural_arg {
            let place = place_id(1);
            done.parameter_order
                .push(terminal_psi::BoundaryParameterKind::Structural);
            done.structural_places.push(parameter_place(place, 0));
            done.structural_parameters
                .push(StructuralParameterDeclaration {
                    place,
                    position: 0,
                    structural_type: unit_type,
                    access: StructuralAccess::SharedBorrow,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                });
            vec![whole_argument(place, StructuralAccess::SharedBorrow)]
        } else {
            Vec::new()
        };
        done.blocks[0].terminator = Terminator::ExternalCompletion {
            edge: edge_id(1),
            boundary: boundary_id,
            kind: semantic_vocabulary::ExternalCompletionKind::ProcessExit,
            arguments: vec![code.id].into(),
            structural_arguments: structural_arguments.into(),
            requirement_obligations: Vec::new().into(),
            frontier_lower_bound: Vec::new().into(),
        };
        let done_id = done.id;
        module.machines.push(done);
        (module, done_id)
    };

    // Positive: canonical scalar i32 ProcessExit leaves no opaque call or
    // unresolved write, so its helper access frame stays resolved.
    let (positive, done_id) = build_module(i32_type, false);
    let graph = terminal_borrowed_storage_graph(&positive);
    let cut = (block_id(1), 0);
    let body = graph.iter().find(|row| row.id == done_id).unwrap();
    assert!(!body.calls.contains_key(&cut));
    assert!(!body.unresolved_contents_writes.contains(&cut));
    let mut analysis =
        DescriptorAnalysis::with_borrowed_storage_slots(&positive.types.structural_types, &graph);
    assert_eq!(
        analysis.storage_access_frame(done_id).unwrap(),
        Some([].as_slice())
    );

    // Negative twins: an address-sized integer parameter or a structural
    // argument stays conservative.
    for (scalar_type, with_structural) in [(address_type, false), (i32_type, true)] {
        let (candidate, done_id) = build_module(scalar_type, with_structural);
        let graph = terminal_borrowed_storage_graph(&candidate);
        let body = graph.iter().find(|row| row.id == done_id).unwrap();
        assert!(matches!(body.calls.get(&cut), Some(None)));
        assert!(body.unresolved_contents_writes.contains(&cut));
        let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(
            &candidate.types.structural_types,
            &graph,
        );
        assert_eq!(analysis.storage_access_frame(done_id).unwrap(), None);
    }
}

/// Every machine's borrowed-storage rows, or none when the module has no
/// complete set.
fn terminal_borrowed_storage_graph(
    module: &terminal_psi::TerminalModule,
) -> Vec<crate::descriptor_results::DescriptorMachine> {
    crate::descriptor_results::terminal_graph_for(
        module,
        crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
        &[],
    )
    .unwrap_or_default()
}
