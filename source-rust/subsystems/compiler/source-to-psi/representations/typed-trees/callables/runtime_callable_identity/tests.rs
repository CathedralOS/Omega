use super::*;
use crate::source_state::callable_values::RuntimeCallableContract;
use crate::source_state::expression::{ExpressionHandle, NamePath};
use crate::source_state::name::Identifier;
use crate::source_state::proposition::{PropositionDefinition, PropositionEvidenceClassification};
use crate::source_state::signature::StateParameter;
use crate::source_state::trait_definition::{TraitDefinition, TraitRequirement};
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

struct AliasFixture {
    program: TypedTrees,
    contracts: [RuntimeCallableContractHandle; 2],
    subjects: [Vec<SymbolHandle>; 2],
    base: SymbolHandle,
    alias: SymbolHandle,
    witness: arena::Handle<TraitDefinition>,
    missing_trait: SymbolHandle,
    type_binder: SymbolHandle,
}

fn alias_fixture() -> AliasFixture {
    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("test"));
    let declarations = symbols
        .insert_children(
            root,
            [
                (SymbolKind::Proposition, SymbolNameRef::Static("Base")),
                (SymbolKind::Proposition, SymbolNameRef::Static("Flip")),
                (SymbolKind::Trait, SymbolNameRef::Static("Witness")),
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
    let witness_parameter = symbols
        .insert_children(
            declarations[2],
            [(SymbolKind::TypeParameter, SymbolNameRef::Static("T"))],
        )
        .handles()
        .next()
        .unwrap();
    let mut parameters = vec![vec![base_children.handle_at(1), base_children.handle_at(2)]];
    for owner in [declarations[1], declarations[4], declarations[5]] {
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
    let witness_arguments = program
        .type_reference_table
        .insert_type_reference_handles([unit]);
    let witness_type = program
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: declarations[2],
            base_name: Identifier::generated("Witness"),
            arguments: witness_arguments,
            lifetime_arguments: Vec::new(),
        });
    let witness_parameters =
        program
            .data_type_parameters
            .insert_many([crate::source_state::data::TypeParameter {
                symbol: witness_parameter,
                name: Identifier::generated("T"),
                ..Default::default()
            }]);
    let witnesses = program.traits.insert_many([TraitDefinition {
        symbol: declarations[2],
        name: Identifier::generated("Witness"),
        type_parameters: witness_parameters,
        ..Default::default()
    }]);
    program.roots.traits = witnesses;
    let witness = witnesses.handle_at(0);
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
        body: PropositionBody::Witness {
            evidence: witness_type,
        },
        ..Default::default()
    };
    let expansion = application(
        &mut program,
        declarations[0],
        &[parameters[1][1], parameters[1][0]],
    );
    let propositions = program.propositions.insert_many([
        base,
        PropositionDefinition {
            symbol: declarations[1],
            name: Identifier::generated("Flip"),
            parameters: spans[1],
            body: PropositionBody::Transparent {
                proposition: PropositionFormula::Application(expansion),
            },
            ..Default::default()
        },
    ]);
    program.roots.propositions = propositions;
    let contracts = [0, 1].map(|index| {
        program
            .runtime_callable_contracts
            .insert(RuntimeCallableContract {
                signature: StateSignature {
                    symbol: declarations[index + 4],
                    parameters: spans[index + 2],
                    return_type: unit,
                    ..Default::default()
                },
                lexical_owner: root,
                resolved_source: None,
            })
    });
    AliasFixture {
        program,
        contracts,
        subjects: [parameters[2].clone(), parameters[3].clone()],
        base: declarations[0],
        alias: declarations[1],
        witness,
        missing_trait: declarations[3],
        type_binder,
    }
}

#[test]
fn callable_alias_projection_preserves_reordered_operands_under_alpha_renaming() {
    let mut fixture = alias_fixture();
    let first = application(&mut fixture.program, fixture.alias, &fixture.subjects[0]);
    let second = application(&mut fixture.program, fixture.alias, &fixture.subjects[1]);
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
    assert_eq!(a, direct);
    assert_ne!(a.arguments[0], a.arguments[1]);
    let PropositionEvidenceClassification::Witness {
        interface: Some(interface),
        ..
    } = a.classification
    else {
        panic!("the alias must retain its witness interface");
    };
    assert_eq!(interface.arguments.len(), 1);
    let missing = application(
        &mut fixture.program,
        fixture.alias,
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
fn callable_alias_projection_refuses_unresolved_inherited_witness_contracts() {
    let mut fixture = alias_fixture();
    let call = application(&mut fixture.program, fixture.alias, &fixture.subjects[0]);

    let requires = fixture
        .program
        .trait_requirements
        .insert_many([TraitRequirement {
            symbol: fixture.missing_trait,
            name: Identifier::generated("Missing"),
            ..Default::default()
        }]);
    fixture.program.traits.get_mut(fixture.witness).requires = requires;
    assert_eq!(
        fixture
            .program
            .runtime_callable_proposition_application(fixture.contracts[0], &call, &[]),
        Err(RuntimeCallableIdentityError::UnresolvedContractFact)
    );
}
#[test]
fn callable_alias_projection_refuses_wrong_static_roles_and_cycles() {
    use crate::source_state::proposition::{
        PropositionBinder, PropositionBinderArgument, PropositionBinderArgumentKind,
    };
    let mut fixture = alias_fixture();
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
    let call = application(&mut fixture.program, fixture.alias, &fixture.subjects[0]);
    let alias = fixture
        .program
        .propositions
        .iter()
        .find(|(_, row)| row.symbol == fixture.alias)
        .unwrap()
        .0;
    let parameters = fixture
        .program
        .proposition_parameters(fixture.program.propositions.get(alias))
        .iter()
        .map(|parameter| parameter.symbol)
        .collect::<Vec<_>>();
    let expansion = application(&mut fixture.program, fixture.alias, &parameters);
    fixture.program.propositions.get_mut(alias).body = PropositionBody::Transparent {
        proposition: PropositionFormula::Application(expansion),
    };
    assert_eq!(
        fixture
            .program
            .runtime_callable_proposition_application(fixture.contracts[0], &call, &[]),
        Err(RuntimeCallableIdentityError::UnresolvedContractFact)
    );
}
