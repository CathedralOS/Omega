// Tests case-condition retention across forwarded/negated branches, runtime-indexed dispatches, and intervening mutations.

use abstract_operations::{
    AbstractBlock, AbstractFunction, AbstractFunctionResult, AbstractOperation as Operation,
    AbstractParameter, AbstractResult, AbstractStructuralCallResult, AbstractSuccessor,
    ValueBinding,
};
use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, OperationId, PlaceId, ScalarType, StructuralCaseId,
    StructuralTypeId, ValueId,
};
use std::borrow::Cow;
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralCaseDeclaration, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralStoreDisposition, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalIdentityIndex,
};
use terminal_semantics::descriptor_lifetimes::DescriptorLocation;
use terminal_semantics::descriptor_results::{DescriptorCasePredicate, DescriptorMachine};

fn parameter(
    place: u64,
    position: u32,
    access: StructuralAccess,
) -> StructuralParameterDeclaration {
    StructuralParameterDeclaration {
        place: PlaceId::new(place).unwrap(),
        position,
        structural_type: StructuralTypeId::new(1).unwrap(),
        multiplicity: StructuralMultiplicity::Unrestricted,
        access,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }
}

fn replacement(destination: u64, source: u64) -> Operation {
    Operation::StoreStructuralField {
        streaming: false,
        disposition: StructuralStoreDisposition::ReplaceDiscardable,
        psi_operation: OperationId::new(2).unwrap(),
        destination: parameter(destination, 0, StructuralAccess::MutableBorrow).into(),
        path: Vec::new(),
        field: None,
        opened_value_type: None,
        value: StructuralArgument {
            place: PlaceId::new(source).unwrap(),
            path: Vec::new().into(),
            access: StructuralAccess::Owned,
        },
    }
}

fn function(
    machine: u64,
    parameters: Vec<StructuralParameterDeclaration>,
    blocks: Vec<AbstractBlock>,
) -> AbstractFunction {
    AbstractFunction {
        machine: MachineId::new(machine).unwrap(),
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

fn forwarded_graph(intervening: Vec<Operation>, forwarded: u64) -> DescriptorMachine {
    let block = |number| BlockId::new(number).unwrap();
    let successor = |number| AbstractSuccessor {
        psi_edge: EdgeId::new(number).unwrap(),
        target: block(number + 1),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        cleanup_actions: Vec::new(),
    };
    let mut operations = vec![Operation::StructuralCaseMembership {
        psi_operation: OperationId::new(1).unwrap(),
        result: AbstractResult {
            value: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        },
        source: PlaceId::new(1).unwrap(),
        path: Vec::new(),
        case: StructuralCaseId::new(1).unwrap(),
    }];
    operations.extend(intervening);
    operations.push(Operation::Jump {
        psi_edge: EdgeId::new(1).unwrap(),
        target: block(2),
        bindings: vec![ValueBinding {
            parameter: ValueId::new(2).unwrap(),
            argument: ValueId::new(forwarded).unwrap(),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        }],
        structural_bindings: Vec::new(),
        cleanup_actions: Vec::new(),
    });
    let entries = vec![
        AbstractBlock {
            block: block(1),
            structural_parameters: Vec::new(),
            parameters: Vec::new(),
            operations,
        },
        AbstractBlock {
            block: block(2),
            structural_parameters: Vec::new(),
            parameters: vec![AbstractParameter {
                value: ValueId::new(2).unwrap(),
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            }],
            operations: vec![Operation::Conditional {
                condition: ValueId::new(2).unwrap(),
                when_true: successor(2),
                when_false: successor(3),
            }],
        },
        AbstractBlock {
            block: block(3),
            structural_parameters: Vec::new(),
            parameters: Vec::new(),
            operations: vec![Operation::ReturnUnit {
                psi_edge: EdgeId::new(4).unwrap(),
                cleanup_actions: Vec::new(),
            }],
        },
        AbstractBlock {
            block: block(4),
            structural_parameters: Vec::new(),
            parameters: Vec::new(),
            operations: vec![Operation::ReturnUnit {
                psi_edge: EdgeId::new(5).unwrap(),
                cleanup_actions: Vec::new(),
            }],
        },
    ];
    let caller = function(
        1,
        vec![
            parameter(1, 0, StructuralAccess::MutableBorrow),
            parameter(2, 1, StructuralAccess::Owned),
        ],
        entries,
    );
    let callee = function(
        2,
        vec![
            parameter(3, 0, StructuralAccess::MutableBorrow),
            parameter(4, 1, StructuralAccess::Owned),
        ],
        vec![AbstractBlock {
            block: block(5),
            structural_parameters: Vec::new(),
            parameters: Vec::new(),
            operations: vec![
                replacement(3, 4),
                Operation::ReturnUnit {
                    psi_edge: EdgeId::new(6).unwrap(),
                    cleanup_actions: Vec::new(),
                },
            ],
        }],
    );
    let functions = [caller, callee]
        .iter()
        .map(optimization_unit::reconstruct_psi_optimization_function_seed)
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    let types = [StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        id: StructuralTypeId::new(1).unwrap(),
        identity: TerminalIdentityIndex(1),
        shape: StructuralTypeShape::Sum {
            cases: [1, 2]
                .map(|number| StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(number).unwrap(),
                    identity: TerminalIdentityIndex(number as u32 + 1),
                    fields: Vec::new(),
                })
                .to_vec(),
        },
        quotient_carrier: None,
        owns_linear_claim: false,
        has_erased_lifetimes: false,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        nominal_cleanup: None,
        scalar_restriction: None,
    }];
    crate::descriptor_results::optimized_reference_catalog_graph(
        &functions,
        [],
        &types,
        &Default::default(),
        |_, node| Some(Cow::Borrowed(node.operation)),
    )
    .unwrap()
    .remove(0)
}

fn expected_polarities(truth: bool) -> Vec<(DescriptorCasePredicate, bool)> {
    let predicate = DescriptorCasePredicate {
        subject: DescriptorLocation::whole(PlaceId::new(1).unwrap()).into(),
        case: StructuralCaseId::new(1).unwrap(),
    };
    vec![(predicate.clone(), truth), (predicate, !truth)]
}

#[test]
fn runtime_index_case_dispatch_retains_the_captured_selector() {
    use semantic_vocabulary::{IntegerSign, IntegerType, ObligationId, ScalarTerm};
    use terminal_psi::{ArrayExtent, StructuralPathSegment};
    use terminal_semantics::descriptor_lifetimes::{DescriptorContentsStep, DescriptorFlowSource};

    let sum = StructuralTypeId::new(1).unwrap();
    let array = StructuralTypeId::new(2).unwrap();
    let index = ValueId::new(1).unwrap();
    let index_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let cases = [1, 2]
        .map(|number| StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id: StructuralCaseId::new(number).unwrap(),
            identity: TerminalIdentityIndex(number as u32),
            fields: Vec::new(),
        })
        .to_vec();
    let mut declaration = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        id: sum,
        identity: TerminalIdentityIndex(1),
        shape: StructuralTypeShape::Sum { cases },
        quotient_carrier: None,
        owns_linear_claim: false,
        has_erased_lifetimes: false,
        no_code_affine_cleanup: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        nominal_cleanup: None,
        scalar_restriction: None,
    };
    let mut types = vec![declaration.clone()];
    declaration.id = array;
    declaration.identity = TerminalIdentityIndex(2);
    declaration.shape = StructuralTypeShape::FixedArray {
        element: sum,
        length: ArrayExtent::Literal(2),
    };
    types.push(declaration);
    let mut input = parameter(1, 0, StructuralAccess::Owned);
    input.structural_type = array;
    let blocks = (1..=3)
        .map(|number| AbstractBlock {
            block: BlockId::new(number).unwrap(),
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            operations: if number == 1 {
                vec![Operation::StructuralCase {
                    psi_block: BlockId::new(1).unwrap(),
                    source: input.place,
                    path: vec![StructuralPathSegment::RuntimeIndex {
                        index,
                        obligation: ObligationId::new(1).unwrap(),
                    }],
                    cases: [1, 2]
                        .map(
                            |case| abstract_operations::AbstractStructuralCaseSuccessor {
                                psi_edge: EdgeId::new(case).unwrap(),
                                target: BlockId::new(case + 1).unwrap(),
                                case: StructuralCaseId::new(case).unwrap(),
                                payloads: Vec::new(),
                                structural_bindings: Vec::new(),
                                cleanup_actions: Vec::new(),
                            },
                        )
                        .to_vec(),
                }]
            } else {
                vec![Operation::ReturnUnit {
                    psi_edge: EdgeId::new(number + 1).unwrap(),
                    cleanup_actions: Vec::new(),
                }]
            },
        })
        .collect();
    let mut source = function(1, vec![input], blocks);
    source.parameters = std::sync::Arc::from([AbstractParameter {
        value: index,
        scalar_type: index_type,
    }]);
    let functions =
        vec![optimization_unit::reconstruct_psi_optimization_function_seed(&source).unwrap()];
    let graph = crate::descriptor_results::optimized_reference_catalog_graph(
        &functions,
        [],
        &types,
        &Default::default(),
        |_, node| Some(Cow::Borrowed(node.operation)),
    )
    .unwrap();
    let predicates = graph[0].case_successors.get(&(source.entry, 0)).unwrap();
    assert_eq!(predicates.len(), 2);
    for ((predicate, truth), case) in predicates.iter().zip([1, 2]) {
        assert!(*truth);
        assert_eq!(predicate.case, StructuralCaseId::new(case).unwrap());
        let DescriptorFlowSource::Contents(query) = &predicate.subject else {
            panic!("runtime index became a fixed cell");
        };
        assert_eq!(query.root, PlaceId::new(1).unwrap());
        assert_eq!(
            query.steps,
            vec![DescriptorContentsStep::Element {
                element: sum,
                selector: Some(std::sync::Arc::new(ScalarTerm::value(index, index_type))),
            }]
        );
    }
}

#[test]
fn forwarded_case_membership_preserves_both_edge_polarities() {
    let graph = forwarded_graph(Vec::new(), 1);
    assert_eq!(
        graph.case_successors.get(&(BlockId::new(2).unwrap(), 0)),
        Some(expected_polarities(true).as_slice()),
    );
}

#[test]
fn forwarded_negated_case_membership_reverses_edge_polarities() {
    let graph = forwarded_graph(
        vec![Operation::BooleanNot {
            result_type: semantic_vocabulary::ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ),
            psi_operation: OperationId::new(2).unwrap(),
            result: ValueId::new(3).unwrap(),
            operand: ValueId::new(1).unwrap(),
        }],
        3,
    );
    assert_eq!(
        graph.case_successors.get(&(BlockId::new(2).unwrap(), 0)),
        Some(expected_polarities(false).as_slice()),
    );
}

#[test]
fn saved_case_membership_does_not_survive_replacement_or_call() {
    let call = Operation::CallStructural {
        psi_operation: OperationId::new(2).unwrap(),
        suspension_crossing: None,
        callee: MachineId::new(2).unwrap().into(),
        arguments: Vec::new(),
        structural_arguments: vec![
            StructuralArgument {
                place: PlaceId::new(1).unwrap(),
                path: Vec::new().into(),
                access: StructuralAccess::MutableBorrow,
            },
            StructuralArgument {
                place: PlaceId::new(2).unwrap(),
                path: Vec::new().into(),
                access: StructuralAccess::Owned,
            },
        ],
        opening: None,
        claim_transfers: Vec::new(),
        result: AbstractStructuralCallResult::Unit,
        requirement_obligations: Vec::new(),
        crash_continuations: Vec::new(),
    };
    for (operation, intervening) in [("replacement", replacement(1, 2)), ("call", call)] {
        let graph = forwarded_graph(vec![intervening], 1);
        assert!(
            !graph
                .case_successors
                .contains_key(&(BlockId::new(2).unwrap(), 0)),
            "saved membership survived an intervening {operation}",
        );
    }
}
