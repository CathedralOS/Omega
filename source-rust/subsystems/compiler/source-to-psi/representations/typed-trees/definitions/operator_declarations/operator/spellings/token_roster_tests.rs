use super::*;
use crate::source_state::OperatorDeclarationTable;
use crate::source_state::domain::DomainDefinition;
use crate::source_state::name::Identifier;
use crate::source_state::signature::StateParameter;
use crate::source_symbols::SymbolTableBuilder;
use arena::{Arena, Handle, HandleSpan};
use symbols::{SymbolKind, SymbolNameRef};

fn rows<T: Default>(values: Vec<T>, generation: u32) -> Arena<T> {
    Arena::from_storage(T::default(), values, None, generation, true).unwrap()
}
fn span<T>(start: u32, count: u32, generation: u32) -> HandleSpan<T> {
    HandleSpan::from_parts(Handle::from_parts(start, generation), count)
}
fn rebase<T>(old: HandleSpan<T>, generation: u32) -> HandleSpan<T> {
    if old.is_empty() {
        old
    } else {
        span(old.start().arena_index(), old.count(), generation)
    }
}

fn fixture() -> (TypedTrees, TypeReferenceHandle, TypeReferenceHandle) {
    let mut builder = SymbolTableBuilder::default();
    let u64_symbol = builder.insert_root(SymbolKind::BuiltinType, SymbolNameRef::Static("u64"));
    let i64_symbol = builder.insert_root(SymbolKind::BuiltinType, SymbolNameRef::Static("i64"));
    let domains = [
        builder.insert_root(SymbolKind::Domain, SymbolNameRef::Static("First")),
        builder.insert_root(SymbolKind::Domain, SymbolNameRef::Static("Second")),
    ];
    let names = [
        "RootAdd",
        "RootMultiply",
        "NoToken",
        "MachineAdd",
        "DomainAdd",
        "DomainSubtract",
        "DomainI64",
    ];
    let symbols =
        names.map(|name| builder.insert_root(SymbolKind::Machine, SymbolNameRef::Static(name)));
    let mut program = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let u64_type = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: u64_symbol,
            name: Identifier::from("u64"),
        });
    let i64_type = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: i64_symbol,
            name: Identifier::from("i64"),
        });
    let mut parameters = |reference| {
        program.state_parameters.insert_many([
            StateParameter {
                type_reference: reference,
                ..Default::default()
            },
            StateParameter {
                type_reference: reference,
                ..Default::default()
            },
        ])
    };
    let unsigned_parameters = parameters(u64_type);
    let signed_parameters = parameters(i64_type);
    let spellings = [
        Some(OperatorSpelling::Add),
        Some(OperatorSpelling::Multiply),
        None,
        Some(OperatorSpelling::Add),
        Some(OperatorSpelling::Add),
        Some(OperatorSpelling::Subtract),
        Some(OperatorSpelling::Add),
    ];
    let operators = symbols
        .into_iter()
        .enumerate()
        .map(|(position, symbol)| OperatorDefinition {
            symbol,
            spelling: spellings[position],
            parameters: if position == 6 {
                signed_parameters
            } else {
                unsigned_parameters
            },
            home_domain: if position == 3 {
                domains[0]
            } else {
                SymbolHandle::invalid()
            },
            return_type: u64_type,
            ..Default::default()
        })
        .collect();
    program.tables.operators = rows(operators, 1).into();
    program.roots.operators = span(1, 3, 1);
    program.roots.machine_token_bindings = span(4, 1, 1);
    program.tables.domain_definitions = rows(
        vec![
            DomainDefinition {
                symbol: domains[0],
                name: Identifier::from("First"),
                target_type: u64_type,
                operators: span(5, 2, 1),
                ..Default::default()
            },
            DomainDefinition {
                symbol: domains[1],
                name: Identifier::from("Second"),
                target_type: i64_type,
                operators: span(7, 1, 1),
                ..Default::default()
            },
        ],
        1,
    )
    .into();
    program.roots.domain_definitions = span(1, 2, 1);
    program.tables.machines = rows(
        vec![crate::source_state::machine::Machine {
            symbol: symbols[3],
            name: Identifier::from("MachineAdd"),
            spelling: Some(OperatorSpelling::Add),
            ..Default::default()
        }],
        1,
    )
    .into();
    program.roots.machines = span(1, 1, 1);
    (program, u64_type, i64_type)
}

fn original<'a>(
    program: &'a TypedTrees,
    spelling: OperatorSpelling,
    receiver: Option<TypeReferenceHandle>,
    use_site: source_text::SourceSpan,
) -> Vec<SpelledOperator<'a>> {
    let root = program
        .operators()
        .iter()
        .chain(program.machine_token_bindings())
        .filter(|operator| operator.spelling == Some(spelling))
        .map(|operator| SpelledOperator {
            operator,
            domain: operator
                .home_domain
                .is_valid()
                .then(|| {
                    crate::source_state::domain::domain_by_symbol(program, operator.home_domain)
                })
                .flatten(),
        });
    let domains = program.domain_definitions().iter().flat_map(|domain| {
        program
            .domain_operators(domain)
            .iter()
            .filter(move |operator| operator.spelling == Some(spelling))
            .map(move |operator| SpelledOperator {
                operator,
                domain: Some(domain),
            })
    });
    root.chain(domains)
        .filter(|candidate| {
            program
                .symbols
                .source_reference_may_select_symbol(use_site, candidate.operator.symbol)
                || (program
                    .symbols
                    .source_reference_can_see_symbol(use_site, candidate.operator.symbol)
                    && super::super::primitive_float::is_default_primitive_operator(
                        program,
                        candidate.operator,
                    ))
        })
        .filter(|candidate| {
            receiver.is_none_or(|receiver| {
                operator_matches_receiver(program, candidate.operator, receiver)
            })
        })
        .collect()
}
#[test]
fn qualification_matching_keeps_nominal_declarations_not_diagnostic_aliases() {
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        crate::source_symbols::builtin_type_symbols()
            .into_iter()
            .chain([
                (SymbolKind::Domain, SymbolNameRef::Static("First")),
                (SymbolKind::Domain, SymbolNameRef::Static("Second")),
            ]),
    );
    let first = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32);
    let second = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 1);
    let mut program = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let carrier_symbol = program
        .symbols
        .builtin_atom_symbol(symbols::BuiltinTypeAtom::Integer(
            numerics::integer_carrier::FixedInteger::unsigned(64),
        ))
        .unwrap();
    let carrier = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: carrier_symbol,
            name: Identifier::generated("u64"),
        });
    for (symbol, label) in [(first, "First"), (second, "Second")] {
        program.push_domain_definition(DomainDefinition {
            symbol,
            name: Identifier::generated(label),
            target_type: carrier,
            ..Default::default()
        });
    }
    let qualify = |program: &mut TypedTrees, symbol, label, identity| {
        let constraints = program.type_reference_table.insert_constraints([
            crate::source_state::types::TypeConstraintNode::Domain(
                crate::source_state::types::DomainConstraint {
                    symbol,
                    semantic_id: identity,
                    name: Identifier::generated(label),
                    ..Default::default()
                },
            ),
        ]);
        program
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: carrier,
                constraints,
            })
    };
    let selected = qualify(&mut program, first, "Alias", Default::default());
    let renamed = qualify(&mut program, first, "AnotherAlias", Default::default());
    let unrelated = qualify(&mut program, second, "Alias", Default::default());
    assert!(super::qualifications_match(
        &program,
        selected,
        renamed,
        &[],
        &[]
    ));
    assert!(!super::qualifications_match(
        &program,
        selected,
        unrelated,
        &[],
        &[]
    ));
    let meaning = program.semantic_domains.intern("SharedMeaning");
    let shared_first = qualify(&mut program, first, "Alias", meaning);
    let shared_other = qualify(&mut program, second, "Alias", meaning);
    assert!(!super::qualifications_match(
        &program,
        shared_first,
        shared_other,
        &[],
        &[]
    ));
}

fn identities(rows: &[SpelledOperator<'_>]) -> Vec<(usize, Option<usize>)> {
    rows.iter()
        .map(|row| {
            (
                std::ptr::from_ref(row.operator).addr(),
                row.domain.map(|domain| std::ptr::from_ref(domain).addr()),
            )
        })
        .collect()
}
fn compare(program: &TypedTrees, unsigned: TypeReferenceHandle, signed: TypeReferenceHandle) {
    let site = source_text::SourceSpan::default();
    for symbol in program
        .domain_definitions()
        .iter()
        .map(|domain| domain.symbol)
        .chain(
            program
                .machine_token_bindings()
                .iter()
                .map(|row| row.home_domain),
        )
    {
        let expected = symbol
            .is_valid()
            .then(|| {
                program
                    .domain_definitions()
                    .iter()
                    .position(|row| row.symbol == symbol)
            })
            .flatten();
        assert_eq!(program.domain_position_by_symbol(symbol), expected);
    }
    for (position, row) in program.domain_definitions().iter().enumerate() {
        assert!(
            program
                .domain_positions_for_relative_spelling(row.name.as_str())
                .contains(&position)
        );
        if row.symbol.is_valid() {
            assert!(
                program
                    .domain_positions_for_symbol(row.symbol)
                    .contains(&position)
            );
        }
    }
    for spelling in OperatorSpelling::ALL {
        for receiver in [None, Some(unsigned), Some(signed)] {
            assert_eq!(
                identities(&resolve_spelling(program, spelling, receiver, site)),
                identities(&original(program, spelling, receiver, site))
            );
        }
        for operands in [
            [OperandType::Unknown, OperandType::Unknown],
            [
                OperandType::Reference(unsigned),
                OperandType::Reference(unsigned),
            ],
            [
                OperandType::Reference(signed),
                OperandType::Reference(signed),
            ],
            [
                OperandType::Primitive(crate::source_state::types::PrimitiveType::U64),
                OperandType::Unknown,
            ],
        ] {
            let expected = original(program, spelling, None, site)
                .into_iter()
                .filter(|candidate| {
                    operator_matches_operands(program, candidate.operator, &operands)
                })
                .collect::<Vec<_>>();
            let actual = resolve_spelling_for_operand_types(program, spelling, &operands, site);
            assert_eq!(identities(&actual), identities(&expected));
            assert_eq!(
                spelling_for_operands_exists(program, spelling, &operands, site),
                !expected.is_empty()
            );
        }
    }
}

#[test]
fn token_rosters_match_original_discovery_across_owned_mutations_and_recovery() {
    let (mut program, unsigned, signed) = fixture();
    compare(&program, unsigned, signed);
    assert_eq!(
        program.operator_spelling_rows(OperatorSpelling::Add).len(),
        4
    );
    let roots = program.roots.operators;
    program.roots.operators = HandleSpan::empty();
    compare(&program, unsigned, signed);
    program.roots.operators = roots;
    compare(&program, unsigned, signed);
    let domains = program.roots.domain_definitions;
    program.roots.domain_definitions = span(2, 1, 1);
    compare(&program, unsigned, signed);
    program.roots.domain_definitions = domains;
    compare(&program, unsigned, signed);
    let site = source_text::SourceSpan::default();
    assert_ne!(
        identities(&resolve_spelling_for_operand_types(
            &program,
            OperatorSpelling::Add,
            &[OperandType::Unknown; 2],
            site
        )),
        identities(&resolve_spelling_for_operand_types(
            &program,
            OperatorSpelling::Add,
            &[OperandType::Reference(unsigned); 2],
            site
        ))
    );

    let mut machine = program.machines()[0].clone();
    machine.name = Identifier::from("DifferentBodyOwner");
    machine.spelling = Some(OperatorSpelling::Divide);
    program.tables.machines = rows(vec![machine], 1).into();
    compare(&program, unsigned, signed);
    let name = program
        .operator_path_members
        .insert_many([Identifier::from("RenamedView")]);
    program
        .tables
        .operators
        .get_mut(Handle::from_parts(4, 1))
        .name = name;
    compare(&program, unsigned, signed);

    program.roots.machine_token_bindings = program.roots.operators;
    compare(&program, unsigned, signed);
    assert_eq!(
        program.operator_spelling_rows(OperatorSpelling::Add).len(),
        4
    );
    let domain = program.roots.domain_definitions.start();
    program.tables.domain_definitions.get_mut(domain).operators = span(5, 1, 1);
    compare(&program, unsigned, signed);

    let mut branch = program.clone();
    branch
        .tables
        .operators
        .get_mut(Handle::from_parts(1, 1))
        .spelling = Some(OperatorSpelling::Divide);
    compare(&branch, unsigned, signed);
    compare(&program, unsigned, signed);
    assert_ne!(
        branch.operator_spelling_rows(OperatorSpelling::Add).len(),
        program.operator_spelling_rows(OperatorSpelling::Add).len()
    );

    let mut values = program
        .tables
        .operators
        .stored_values()
        .cloned()
        .collect::<Vec<_>>();
    values[0].spelling = Some(OperatorSpelling::Divide);
    program.tables.operators = rows(values, 1).into();
    compare(&program, unsigned, signed);
    let revision = program.tables.operators.revision();
    let mut replacement = program
        .tables
        .operators
        .stored_values()
        .cloned()
        .collect::<Vec<_>>();
    replacement[0].spelling = Some(OperatorSpelling::Add);
    program.tables.operators = rows(replacement, 1).into();
    assert_ne!(program.tables.operators.revision(), revision);
    compare(&program, unsigned, signed);
    let mut domains = program
        .tables
        .domain_definitions
        .stored_values()
        .cloned()
        .collect::<Vec<_>>();
    domains[0].symbol = domains[1].symbol;
    domains[0].name = Identifier::from("Replacement");
    program.tables.domain_definitions = rows(domains, 1).into();
    compare(&program, unsigned, signed);
    let revision = program.tables.domain_definitions.revision();
    let mut replacement = program
        .tables
        .domain_definitions
        .stored_values()
        .cloned()
        .collect::<Vec<_>>();
    replacement[0].operators = span(6, 1, 1);
    replacement[0].name = Identifier::from("AnotherReplacement");
    program.tables.domain_definitions = rows(replacement, 1).into();
    assert_ne!(program.tables.domain_definitions.revision(), revision);
    compare(&program, unsigned, signed);
    let machine = program.tables.operators.get(Handle::from_parts(4, 1));
    assert!(
        crate::source_state::domain::domain_by_symbol(&program, machine.home_domain).is_none(),
        "another row at the old position cannot become that owner"
    );

    let values = program
        .tables
        .operators
        .stored_values()
        .cloned()
        .collect::<Vec<_>>();
    let arena = rows(values, 2);
    program.tables.operators = arena.clone().into();
    program.roots.operators = rebase(program.roots.operators, 2);
    program.roots.machine_token_bindings = rebase(program.roots.machine_token_bindings, 2);
    let root = program.roots.domain_definitions;
    for handle in root.handles() {
        let mut domain = program.tables.domain_definitions.get_mut(handle);
        domain.operators = rebase(domain.operators, 2);
    }
    compare(&program, unsigned, signed);
    assert!(!resolve_spelling(&program, OperatorSpelling::Add, None, site).is_empty());
    let values = program
        .tables
        .domain_definitions
        .stored_values()
        .cloned()
        .collect::<Vec<_>>();
    let domain_arena = rows(values, 2);
    program.tables.domain_definitions = domain_arena.clone().into();
    program.roots.domain_definitions = rebase(program.roots.domain_definitions, 2);
    compare(&program, unsigned, signed);

    let bytes = record_storage::encode(&arena, record_storage::RecordLimits::default()).unwrap();
    assert_eq!(
        bytes,
        record_storage::encode(
            &program.tables.operators,
            record_storage::RecordLimits::default()
        )
        .unwrap()
    );
    let restored: OperatorDeclarationTable =
        record_storage::decode(&bytes, record_storage::RecordLimits::default()).unwrap();
    assert_eq!(restored, program.tables.operators);
    let domain_bytes =
        record_storage::encode(&domain_arena, record_storage::RecordLimits::default()).unwrap();
    assert_eq!(
        domain_bytes,
        record_storage::encode(
            &program.tables.domain_definitions,
            record_storage::RecordLimits::default()
        )
        .unwrap()
    );
    let domain_restored: crate::source_state::DomainDeclarationTable =
        record_storage::decode(&domain_bytes, record_storage::RecordLimits::default()).unwrap();
    assert_eq!(domain_restored, program.tables.domain_definitions);
    let cold_program = program.clone();
    let cold =
        record_storage::encode(&cold_program, record_storage::RecordLimits::default()).unwrap();
    compare(&cold_program, unsigned, signed);
    assert_eq!(
        cold,
        record_storage::encode(&cold_program, record_storage::RecordLimits::default()).unwrap()
    );
    let recovered: TypedTrees =
        record_storage::decode(&cold, record_storage::RecordLimits::default()).unwrap();
    compare(&recovered, unsigned, signed);
}

#[test]
fn operator_symbol_index_tracks_precedence_and_mutation() {
    let mut builder = SymbolTableBuilder::new();
    let root_sym = builder.insert_root(SymbolKind::Machine, SymbolNameRef::Static("op_root"));
    let domain_sym = builder.insert_root(SymbolKind::Machine, SymbolNameRef::Static("op_domain"));
    let binding_sym = builder.insert_root(SymbolKind::Machine, SymbolNameRef::Static("op_binding"));
    let moved_sym = builder.insert_root(SymbolKind::Machine, SymbolNameRef::Static("op_moved"));
    let domain_decl_sym = builder.insert_root(SymbolKind::Domain, SymbolNameRef::Static("Math"));

    let mut program = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    program.push_operator(OperatorDefinition {
        symbol: root_sym,
        token_count: 1,
        ..Default::default()
    });
    let mut domain = DomainDefinition {
        symbol: domain_decl_sym,
        name: Identifier::from("Math"),
        ..Default::default()
    };
    program.push_domain_operator(
        &mut domain,
        OperatorDefinition {
            symbol: domain_sym,
            token_count: 2,
            ..Default::default()
        },
    );
    program.push_domain_definition(domain);
    program.push_machine_token_binding(OperatorDefinition {
        symbol: binding_sym,
        token_count: 3,
        ..Default::default()
    });

    assert_eq!(
        crate::source_state::operator::declaration_by_symbol(&program, root_sym)
            .map(|op| op.token_count),
        Some(1)
    );
    assert_eq!(
        crate::source_state::operator::declaration_by_symbol(&program, domain_sym)
            .map(|op| op.token_count),
        Some(2)
    );
    assert_eq!(
        crate::source_state::operator::declaration_by_symbol(&program, binding_sym)
            .map(|op| op.token_count),
        Some(3)
    );
    assert!(crate::source_state::operator::declaration_by_symbol(&program, moved_sym).is_none());

    // Mutate symbol through OperatorMut and verify reindexing.
    let root_handle = program.roots.operators.handle_at(0);
    program.tables.operators.get_mut(root_handle).symbol = moved_sym;
    assert!(program.operator_definition_by_symbol(root_sym).is_none());
    assert_eq!(
        program
            .operator_definition_by_symbol(moved_sym)
            .map(|op| op.token_count),
        Some(1)
    );
}
