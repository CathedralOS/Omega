use super::*;
use crate::source_state::expression::StaticSymbolApplication;
use crate::source_state::name::Identifier;
use crate::source_state::types::TypeReferenceNode;
use crate::source_symbols::SymbolTableBuilder;
use symbols::{SymbolKind, SymbolNameRef};

#[derive(Default)]
struct ReferenceEvents {
    declarations: Vec<SymbolHandle>,
    descriptions: Vec<SymbolHandle>,
    types: Vec<TypeReferenceHandle>,
}

impl Extend<SymbolHandle> for ReferenceEvents {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        self.declarations.extend(symbols);
    }
}

impl TypedReferences for ReferenceEvents {
    fn declaration_description_dependency(&mut self, symbol: SymbolHandle) {
        self.descriptions.push(symbol);
    }

    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        self.types.push(reference);
        true
    }
}

#[test]
fn checked_integer_type_arguments_keep_origins_without_inventing_declarations() {
    let mut symbols = SymbolTableBuilder::default();
    let origin = symbols.insert_root(SymbolKind::Const, SymbolNameRef::Static("LIMIT"));
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    for spelling in ["0", "-7", "0xff"] {
        let reference = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: SymbolHandle::invalid(),
                name: Identifier::generated(spelling),
            });
        program
            .type_reference_table
            .attach_constant_origins(
                reference,
                [crate::source_state::types::TypeConstantOrigin {
                    declaration: origin,
                    reference: Default::default(),
                }],
            )
            .unwrap();
        let mut events = ReferenceEvents::default();
        visit_type_reference(&program, &mut events, reference);
        assert_eq!(events.declarations, [origin], "{spelling}");
        assert_eq!(events.types, [reference]);
    }
    let malformed = SymbolHandle::from_parts(0, 1);
    let stale = SymbolHandle::from_parts(origin.arena_index(), origin.generation() + 1);
    for (symbol, spelling) in [
        (SymbolHandle::invalid(), "MissingType"),
        (malformed, "7"),
        (stale, "7"),
        (origin, "7"),
    ] {
        let reference = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol,
                name: Identifier::generated(spelling),
            });
        let mut events = ReferenceEvents::default();
        visit_type_reference(&program, &mut events, reference);
        assert_eq!(events.declarations, [symbol]);
    }
}

#[test]
fn a_file_alias_selects_a_declaration_and_keeps_each_required_member() {
    let head = SymbolHandle::from_parts(1, 1);
    let member = SymbolHandle::from_parts(2, 1);
    let absent = SymbolHandle::invalid();
    let observe = |slots: [SymbolHandle; 3]| {
        let mut program = TypedTrees::default();
        let mut names = Default::default();
        let mut symbols = Default::default();
        for (name, symbol) in ["|provider|", "Reading", "total"].into_iter().zip(slots) {
            program
                .expression_table
                .push_name_path_member(&mut names, Identifier::generated(name));
            program
                .expression_table
                .push_name_path_member_symbol(&mut symbols, symbol);
        }
        let path = TableNamePath::new(names, symbols, head, member);
        let mut events = ReferenceEvents::default();
        visit_name_path(&program, &mut events, &path);
        events.declarations
    };
    assert_eq!(
        observe([absent, head, member]),
        [head, member, head, member]
    );
    assert!(observe([absent, head, absent]).contains(&absent));
    assert!(observe([absent, absent, member]).contains(&absent));
    let stale = SymbolHandle::from_parts(1, 2);
    assert!(observe([stale, head, member]).contains(&stale));
}

#[test]
fn reserved_results_retain_the_owner_without_inventing_a_name_binding() {
    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = symbols.insert_children(
        root,
        [
            (SymbolKind::State, SymbolNameRef::Static("contract")),
            (SymbolKind::Local, SymbolNameRef::Static("result")),
            (SymbolKind::Field, SymbolNameRef::Static("field")),
        ],
    );
    let owner = declarations.handle_at(0);
    let local = declarations.handle_at(1);
    let field = declarations.handle_at(2);
    let symbols = symbols.finish();
    let collect = |result_owner, head_symbol, symbol, member_symbols: &[SymbolHandle]| {
        let mut program = TypedTrees {
            symbols: symbols.clone(),
            ..Default::default()
        };
        let mut members = Default::default();
        program
            .expression_table
            .push_name_path_member(&mut members, Identifier::generated("result"));
        let mut member_span = Default::default();
        for (index, member) in member_symbols.iter().enumerate() {
            if index != 0 {
                program
                    .expression_table
                    .push_name_path_member(&mut members, Identifier::generated("field"));
            }
            program
                .expression_table
                .push_name_path_member_symbol(&mut member_span, *member);
        }
        let expression = program
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                reserved_result_of: result_owner,
                ..TableNamePath::new(members, member_span, head_symbol, symbol)
            }));
        let copy = program.expression_table.insert_copy(expression);
        let mut retained = ReferenceCollector::default();
        visit_expression(&program, &mut retained, copy);
        finish_references(retained).symbols
    };
    let absent = SymbolHandle::invalid();
    let reserved = collect(owner, absent, absent, &[absent]);
    assert!(reserved.contains(&owner));
    assert!(!reserved.contains(&absent));
    let mut authored = TypedTrees {
        symbols: symbols.clone(),
        ..Default::default()
    };
    let expression = authored.expression_table.insert_name_path(
        &crate::source_state::expression::NamePath::unresolved(vec![Identifier::generated(
            "result",
        )])
        .denoting_reserved_result_of(owner),
    );
    let copy = authored.expression_table.insert_copy(expression);
    let mut retained = ReferenceCollector::default();
    visit_expression(&authored, &mut retained, copy);
    assert_eq!(finish_references(retained).symbols, reserved);
    let plain = collect(absent, local, local, &[local]);
    assert!(plain.contains(&local));
    assert!(!plain.contains(&owner));
    assert!(collect(absent, absent, local, &[local]).contains(&absent));
    assert!(collect(absent, local, absent, &[local]).contains(&absent));
    assert!(collect(absent, local, local, &[absent]).contains(&absent));
    let stale = SymbolHandle::from_parts(owner.arena_index(), owner.generation() + 1);
    assert!(!symbols.symbols().nodes().is_valid(stale));
    assert!(collect(stale, absent, absent, &[absent]).contains(&stale));
    let malformed = SymbolHandle::from_parts(0, 1);
    assert_ne!(malformed, absent);
    assert!(collect(malformed, absent, absent, &[absent]).contains(&malformed));
    for present in [local, stale, malformed] {
        assert!(collect(owner, present, absent, &[absent]).contains(&present));
        assert!(collect(owner, absent, present, &[absent]).contains(&present));
        assert!(collect(owner, absent, absent, &[present]).contains(&present));
    }
    assert!(collect(owner, absent, absent, &[absent, field]).contains(&field));
    assert!(collect(owner, absent, absent, &[absent, absent]).contains(&absent));
}

#[test]
fn named_transitions_keep_required_and_present_receiver_coordinates() {
    use crate::source_state::statement::{TableNamePath, TableTransition, TransitionTargetNode};

    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = symbols.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("invoke")),
            (SymbolKind::Data, SymbolNameRef::Static("Service")),
            (SymbolKind::Parameter, SymbolNameRef::Static("receiver")),
        ],
    );
    let callee = declarations.handle_at(0);
    let head = declarations.handle_at(1);
    let receiver = declarations.handle_at(2);
    let symbols = symbols.finish();
    let stale = SymbolHandle::from_parts(receiver.arena_index(), receiver.generation() + 1);
    assert!(stale.is_valid());
    assert!(!symbols.symbols().nodes().is_valid(stale));
    let collect = |callee, head, receiver| {
        let mut program = TypedTrees {
            symbols: symbols.clone(),
            ..Default::default()
        };
        let target =
            program
                .statement_table
                .insert_transition_target(TransitionTargetNode::Named {
                    path: TableNamePath {
                        symbol: callee,
                        head_symbol: head,
                        receiver_symbol: receiver,
                        ..Default::default()
                    },
                    static_machine_parameter: Default::default(),
                    arguments: Default::default(),
                    evidence_arguments: Box::default(),
                    source_span: Default::default(),
                    authored_call_selection: None,
                    operational_acknowledgement: Default::default(),
                });
        let mut retained = ReferenceCollector::default();
        visit_statement(
            &program,
            &mut retained,
            &StatementNode::Transition(TableTransition {
                target,
                ..Default::default()
            }),
        );
        finish_references(retained).symbols
    };
    let absent = SymbolHandle::invalid();
    let without_receiver = collect(callee, head, absent);
    assert!(without_receiver.contains(&callee) && without_receiver.contains(&head));
    assert!(!without_receiver.contains(&absent));
    assert!(collect(callee, head, receiver).contains(&receiver));
    assert!(collect(callee, head, stale).contains(&stale));
    let malformed = SymbolHandle::from_parts(0, 1);
    assert_ne!(malformed, absent);
    assert!(collect(callee, head, malformed).contains(&malformed));
    assert!(collect(absent, head, absent).contains(&absent));
    assert!(collect(callee, absent, absent).contains(&absent));
}

#[test]
fn applied_description_retains_real_dependencies_without_executable_or_invalid_roots() {
    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = symbols.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("select")),
            (SymbolKind::Data, SymbolNameRef::Static("Word")),
        ],
    );
    let declaration = children.handle_at(0);
    let word = children.handle_at(1);
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let word_type = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: word,
            name: Identifier::generated("Word"),
        });
    let selection = program
        .expression_table
        .insert_static_member(StaticMachineArgument {
            symbol: declaration,
            application: Some(Box::new(StaticSymbolApplication {
                member: Default::default(),
                lifetime_arguments: Box::default(),
                arguments: Box::new([
                    StaticMachineArgument {
                        const_literal: Some(numeric_literals::IntegerLiteral::from_value(7)),
                        ..Default::default()
                    },
                    StaticMachineArgument {
                        type_reference: word_type,
                        ..Default::default()
                    },
                ]),
            })),
            ..Default::default()
        });
    let expression = program
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath {
            static_application: selection,
            ..TableNamePath::new(
                Default::default(),
                Default::default(),
                declaration,
                declaration,
            )
        }));
    let mut events = ReferenceEvents::default();
    visit_expression(&program, &mut events, expression);
    assert_eq!(events.descriptions, [declaration]);
    assert!(events.declarations.contains(&word));
    assert!(!events.declarations.contains(&SymbolHandle::invalid()));
    assert!(events.types.contains(&word_type));
    let malformed = SymbolHandle::from_parts(0, 1);
    let mut malformed_events = ReferenceEvents::default();
    visit_described_argument(
        &program,
        &mut malformed_events,
        &StaticMachineArgument {
            symbol: malformed,
            type_reference: word_type,
            ..Default::default()
        },
    );
    assert_eq!(malformed_events.descriptions, [malformed]);
    assert_eq!(malformed_events.declarations, [word]);

    let mut collector = ReferenceCollector::default();
    visit_expression(&program, &mut collector, expression);
    let references = finish_references(collector);
    assert!(references.descriptor_symbols.contains(&declaration));
    assert!(references.symbols.contains(&word));
    assert!(references.type_references.contains(&word_type));
    assert!(
        references.callable_uses.is_empty(),
        "describing a declaration does not invoke it"
    );
    assert!(
        !references
            .descriptor_symbols
            .contains(&SymbolHandle::invalid())
    );
    assert!(!references.symbols.contains(&SymbolHandle::invalid()));
}

#[test]
fn authored_cleanup_selections_reach_their_cleanup_machines_without_derived_duplication() {
    use crate::source_state::data::DataDefinition;
    use crate::source_state::domain::{
        AppliedDataCleanupSelection, CleanupSelection, DomainDefinition,
    };

    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let names = symbols.insert_children(
        root,
        [
            (SymbolKind::Data, SymbolNameRef::Static("Keeper")),
            (SymbolKind::Domain, SymbolNameRef::Static("Guarded")),
            (SymbolKind::Machine, SymbolNameRef::Static("release_keeper")),
            (
                SymbolKind::Machine,
                SymbolNameRef::Static("release_guarded"),
            ),
            (SymbolKind::Data, SymbolNameRef::Static("Tag")),
            (
                SymbolKind::Machine,
                SymbolNameRef::Static("derived_release"),
            ),
            (SymbolKind::Machine, SymbolNameRef::Static("unused_release")),
        ],
    );
    let keeper = names.handle_at(0);
    let guarded = names.handle_at(1);
    let release_keeper = names.handle_at(2);
    let release_guarded = names.handle_at(3);
    let tag = names.handle_at(4);
    let derived_release = names.handle_at(5);
    let unused_release = names.handle_at(6);

    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let tag_type = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: tag,
            name: Identifier::generated("Tag"),
        });
    let synthesized_subject = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: keeper,
            name: Identifier::generated("Keeper"),
        });
    let derived_subject = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: keeper,
            name: Identifier::generated("Keeper"),
        });

    let data_cleanup_app = program.expression_table.retain_static_machine_application(
        release_keeper,
        Identifier::generated("release_keeper"),
        &[StaticMachineArgument {
            symbol: tag,
            type_reference: tag_type,
            ..Default::default()
        }],
    );
    let domain_cleanup_app = program.expression_table.retain_static_machine_application(
        release_guarded,
        Identifier::generated("release_guarded"),
        &[],
    );
    let derived_cleanup_app = program.expression_table.retain_static_machine_application(
        derived_release,
        Identifier::generated("derived_release"),
        &[],
    );

    program.push_data_definition(DataDefinition {
        symbol: keeper,
        name: Identifier::generated("Keeper"),
        cleanup_selection: Some(CleanupSelection {
            application: data_cleanup_app,
            authorization: None,
            subject: synthesized_subject,
        }),
        ..Default::default()
    });
    program.push_domain_definition(DomainDefinition {
        symbol: guarded,
        name: Identifier::generated("Guarded"),
        cleanup_selection: Some(CleanupSelection {
            application: domain_cleanup_app,
            authorization: None,
            subject: TypeReferenceHandle::invalid(),
        }),
        ..Default::default()
    });
    program
        .applied_data_cleanup_selections
        .push(AppliedDataCleanupSelection {
            declaration: keeper,
            selection: CleanupSelection {
                application: derived_cleanup_app,
                authorization: None,
                subject: derived_subject,
            },
        });

    let dependencies = ComputationDependencyRows::of(&program);
    let keeper_rows = dependencies
        .rows()
        .iter()
        .filter(|(owner, _)| *owner == keeper)
        .count();
    assert_eq!(
        keeper_rows, 1,
        "derived applied_data_cleanup_selections must not add a duplicate computation row"
    );

    let from_keeper =
        DeclarationSelection::from_computation_roots(&program, &dependencies, [keeper]).unwrap();
    assert!(from_keeper.contains(release_keeper));
    assert!(from_keeper.contains(tag));
    assert!(!from_keeper.contains(derived_release));
    assert!(!from_keeper.contains(unused_release));

    let from_guarded =
        DeclarationSelection::from_computation_roots(&program, &dependencies, [guarded]).unwrap();
    assert!(from_guarded.contains(release_guarded));
    assert!(!from_guarded.contains(unused_release));

    let authored_types = authored_type_occurrences(&program, &[keeper]);
    assert!(authored_types.contains(&TypeOccurrence {
        lexical_owner: keeper,
        reference: tag_type,
    }));
    assert!(!authored_types.contains(&TypeOccurrence {
        lexical_owner: keeper,
        reference: synthesized_subject,
    }));
    assert!(!authored_types.contains(&TypeOccurrence {
        lexical_owner: keeper,
        reference: derived_subject,
    }));

    let derived = collect_selected_program_references(
        &program,
        &DeclarationSelection::from_symbols([keeper]),
    );
    assert!(derived.symbols.contains(&release_keeper));
    assert!(derived.symbols.contains(&derived_release));
    assert!(derived.type_references.contains(&synthesized_subject));
    assert!(derived.type_references.contains(&derived_subject));
}
