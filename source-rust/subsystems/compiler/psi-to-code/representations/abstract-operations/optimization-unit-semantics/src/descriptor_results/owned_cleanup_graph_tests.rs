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
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
        additional_input_qualifications: Vec::new(),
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
        parameters: Vec::new(),
        structural_parameters: parameters,
        result: AbstractFunctionResult::Unit,
        entry_claims: Vec::new(),
        block_entry_claims: Vec::new(),
        published_service_ceiling: Vec::new(),
        blocks,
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
        cleanup_machine: machine(2),
    });
    vec![
        declaration(
            1,
            StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Boolean),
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
