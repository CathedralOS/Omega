use super::*;
use crate::source_state::callable_values::RuntimeCallableContract;
use crate::source_state::expression::{ExpressionHandle, NamePath};
use crate::source_state::name::Identifier;
use crate::source_state::proposition::PropositionDefinition;
use crate::source_state::signature::StateParameter;
use crate::source_state::types::TypeReferenceNode;
use crate::source_symbols::SymbolTableBuilder;
use symbols::{SymbolKind, SymbolNameRef};

fn name_expression(program: &mut TypedTrees, symbol: SymbolHandle) -> ExpressionHandle {
    program
        .expression_table
        .insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("operand")],
            symbol,
            symbol,
        ))
}

fn application(
    program: &mut TypedTrees,
    proposition: SymbolHandle,
    symbols: &[SymbolHandle],
) -> PropositionApplication {
    let expressions = symbols
        .iter()
        .map(|symbol| name_expression(program, *symbol))
        .collect::<Vec<_>>();
    PropositionApplication {
        proposition,
        name: Identifier::generated("application"),
        binder_arguments: Box::new([]),
        arguments: program
            .expression_table
            .insert_expression_handles(expressions),
    }
}

struct PropositionFixture {
    program: TypedTrees,
    contracts: [RuntimeCallableContractHandle; 2],
    subjects: [Vec<SymbolHandle>; 2],
    base: SymbolHandle,
    other: SymbolHandle,
    missing_trait: SymbolHandle,
    type_binder: SymbolHandle,
}

fn proposition_fixture() -> PropositionFixture {
    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("test"));
    let declarations = symbols
        .insert_children(
            root,
            [
                (SymbolKind::Proposition, SymbolNameRef::Static("Base")),
                (SymbolKind::Proposition, SymbolNameRef::Static("Other")),
                (SymbolKind::Trait, SymbolNameRef::Static("Missing")),
                (SymbolKind::CallableContract, SymbolNameRef::Static("first")),
                (
                    SymbolKind::CallableContract,
                    SymbolNameRef::Static("second"),
                ),
            ],
        )
        .handles()
        .collect::<Vec<_>>();
    // A declaration owns one child range, including both its type
    // binder and value parameters.
    let base_children = symbols.insert_children(
        declarations[0],
        [
            (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
            (SymbolKind::Parameter, SymbolNameRef::Static("left")),
            (SymbolKind::Parameter, SymbolNameRef::Static("right")),
        ],
    );
    let type_binder = base_children.handle_at(0);
    let mut parameters = vec![vec![base_children.handle_at(1), base_children.handle_at(2)]];
    for owner in [declarations[1], declarations[3], declarations[4]] {
        parameters.push(
            symbols
                .insert_children(
                    owner,
                    [
                        (SymbolKind::Parameter, SymbolNameRef::Static("left")),
                        (SymbolKind::Parameter, SymbolNameRef::Static("right")),
                    ],
                )
                .handles()
                .collect::<Vec<_>>(),
        );
    }
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
    let mut spans = Vec::new();
    for subjects in &parameters {
        spans.push(
            program
                .state_parameters
                .insert_many(subjects.iter().map(|symbol| StateParameter {
                    symbol: *symbol,
                    name: Identifier::generated("parameter"),
                    type_reference: unit,
                    ..Default::default()
                })),
        );
    }
    let base = PropositionDefinition {
        symbol: declarations[0],
        name: Identifier::generated("Base"),
        parameters: spans[0],
        body: crate::source_state::proposition::PropositionBody::Primitive,
        ..Default::default()
    };
    let propositions = program.propositions.insert_many([
        base,
        PropositionDefinition {
            symbol: declarations[1],
            name: Identifier::generated("Other"),
            parameters: spans[1],
            body: crate::source_state::proposition::PropositionBody::Primitive,
            ..Default::default()
        },
    ]);
    program.roots.propositions = propositions;
    let contracts = [0, 1].map(|index| {
        program
            .runtime_callable_contracts
            .insert(RuntimeCallableContract {
                signature: StateSignature {
                    symbol: declarations[index + 3],
                    parameters: spans[index + 2],
                    return_type: unit,
                    ..Default::default()
                },
                lexical_owner: root,
                resolved_source: None,
            })
    });
    PropositionFixture {
        program,
        contracts,
        subjects: [parameters[2].clone(), parameters[3].clone()],
        base: declarations[0],
        other: declarations[1],
        missing_trait: declarations[2],
        type_binder,
    }
}

#[test]
fn primitive_proposition_projection_preserves_operand_order_and_alpha_renaming() {
    let mut fixture = proposition_fixture();
    let first = application(&mut fixture.program, fixture.base, &fixture.subjects[0]);
    let second = application(&mut fixture.program, fixture.base, &fixture.subjects[1]);
    let direct = application(
        &mut fixture.program,
        fixture.base,
        &[fixture.subjects[0][1], fixture.subjects[0][0]],
    );
    let a = fixture
        .program
        .runtime_callable_proposition_application(fixture.contracts[0], &first, &[])
        .unwrap();
    let b = fixture
        .program
        .runtime_callable_proposition_application(fixture.contracts[1], &second, &[])
        .unwrap();
    let direct = fixture
        .program
        .runtime_callable_proposition_application(fixture.contracts[0], &direct, &[])
        .unwrap();
    assert_eq!(a, b);
    assert_ne!(a, direct);
    let other = application(&mut fixture.program, fixture.other, &fixture.subjects[0]);
    let other = fixture
        .program
        .runtime_callable_proposition_application(fixture.contracts[0], &other, &[])
        .unwrap();
    assert_ne!(a, other);
    assert_ne!(a.arguments[0], a.arguments[1]);
    let missing = application(
        &mut fixture.program,
        fixture.base,
        &[fixture.subjects[0][0]],
    );
    assert_eq!(
        fixture.program.runtime_callable_proposition_application(
            fixture.contracts[0],
            &missing,
            &[]
        ),
        Err(RuntimeCallableIdentityError::UnresolvedContractFact)
    );

    // Equal region spellings do not merge an owned binder with a captured
    // outer declaration. Alpha-renaming the owned binder preserves identity.
    let first = fixture.contracts[0];
    let outer = fixture.contracts[1];
    let first_symbol = fixture
        .program
        .runtime_callable_contract(first)
        .signature
        .symbol;
    let outer_symbol = fixture
        .program
        .runtime_callable_contract(outer)
        .signature
        .symbol;
    fixture
        .program
        .runtime_callable_contracts
        .get_mut(first)
        .signature
        .lifetime_parameters = vec![Identifier::generated("same")];
    fixture
        .program
        .runtime_callable_contracts
        .get_mut(outer)
        .signature
        .lifetime_parameters = vec![Identifier::generated("same")];
    let own_region = LifetimeParameterIdentity {
        declaration: first_symbol,
        ordinal: 0,
    };
    let outer_region = LifetimeParameterIdentity {
        declaration: outer_symbol,
        ordinal: 0,
    };
    let unit = fixture
        .program
        .runtime_callable_contract(first)
        .signature
        .return_type;
    let parameter = fixture
        .program
        .runtime_callable_contract(first)
        .signature
        .parameters
        .handle_at(0);
    let reference =
        |program: &mut TypedTrees, region: LifetimeParameterIdentity, spelling: &str| {
            let reference = program
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee: unit,
                    access: language_core::ReferenceAccess::Shared,
                    lifetime: Some(Identifier::generated(spelling)),
                });
            program
                .type_reference_table
                .retain_operand_lifetime_owner(reference, region.declaration)
                .unwrap();
            program
                .type_reference_table
                .retain_operand_lifetimes(reference, [region])
                .unwrap();
            reference
        };
    let own_reference = reference(&mut fixture.program, own_region, "same");
    let outer_reference = reference(&mut fixture.program, outer_region, "same");
    fixture
        .program
        .state_parameters
        .get_mut(parameter)
        .type_reference = own_reference;
    let callable = fixture
        .program
        .type_reference_table
        .insert(TypeReferenceNode::Callable { contract: first });
    let lexical_owner = fixture
        .program
        .runtime_callable_contract(first)
        .lexical_owner;
    let identity = |program: &TypedTrees| {
        program
            .runtime_callable_type_identity_in_region_scope(
                TypeIdentityRequest::ordinary(callable),
                lexical_owner,
                &[(outer_region, 0)],
                &[],
                &[],
            )
            .unwrap()
    };
    let own_identity = identity(&fixture.program);
    fixture
        .program
        .state_parameters
        .get_mut(parameter)
        .type_reference = outer_reference;
    assert_ne!(own_identity, identity(&fixture.program));
    fixture
        .program
        .runtime_callable_contracts
        .get_mut(first)
        .signature
        .lifetime_parameters = vec![Identifier::generated("renamed")];
    let renamed = reference(&mut fixture.program, own_region, "renamed");
    fixture
        .program
        .state_parameters
        .get_mut(parameter)
        .type_reference = renamed;
    assert_eq!(own_identity, identity(&fixture.program));
}

#[test]
fn primitive_proposition_projection_refuses_wrong_static_roles() {
    use crate::source_state::proposition::{
        PropositionBinder, PropositionBinderArgument, PropositionBinderArgumentKind,
    };
    let mut fixture = proposition_fixture();
    let mut call = application(&mut fixture.program, fixture.base, &fixture.subjects[0]);
    let binders = fixture
        .program
        .proposition_binders
        .insert_many([PropositionBinder {
            symbol: fixture.type_binder,
            name: Identifier::generated("T"),
            ..Default::default()
        }]);
    let base = fixture
        .program
        .propositions
        .iter()
        .find(|(_, row)| row.symbol == fixture.base)
        .unwrap()
        .0;
    fixture.program.propositions.get_mut(base).binders = binders;
    call.binder_arguments = vec![PropositionBinderArgument {
        kind: PropositionBinderArgumentKind::Machine,
        path: Box::new([]),
        const_literal: None,
        evidence_projection: None,
        symbol: fixture.missing_trait,
    }]
    .into_boxed_slice();
    assert_eq!(
        fixture
            .program
            .runtime_callable_proposition_application(fixture.contracts[0], &call, &[]),
        Err(RuntimeCallableIdentityError::UnresolvedStaticContract)
    );
}
