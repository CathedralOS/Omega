#[test]
fn match_arms_keep_the_declared_numeric_carrier_across_long_anonymous_runs() {
    use crate::source_state::closed_numeric::has_anonymous_numeric_results;
    use crate::source_state::expression::{TableMatchArm, TableMatchExpression};
    use numeric_literals::{FloatLiteral, IntegerLiteral, IntegerRadix};

    let source = crate::resolve_fixture(
        "machine choose(enabled: bool, amount: u32) -> u32 {
             match enabled { true -> amount, false -> 1 }
         }",
    );
    let mut program = crate::lower_symbol_resolved_trees(&source).unwrap();
    let owner = program.machines()[0].symbol;
    let (selection, amount, literal) = program
        .expression_table
        .iter_expressions()
        .find_map(|(handle, expression)| {
            let ExpressionNode::Match(dispatch) = expression else {
                return None;
            };
            let arms = program.expression_table.match_arms(dispatch.arms);
            Some((handle, arms[0].value, arms[1].value))
        })
        .expect("match expression");
    let declared = declared_expression_type(&program, owner, selection).unwrap();
    let state = &program.machine_states(&program.machines()[0])[0];
    assert_eq!(declared, program.state_parameters(state)[1].type_reference);
    assert!(!has_anonymous_numeric_results(&program, amount));
    assert!(has_anonymous_numeric_results(&program, literal));
    let wide = program.expression_table.insert(ExpressionNode::Integer(
        IntegerLiteral::from_parts(false, IntegerRadix::Decimal, "18446744073709551616").unwrap(),
    ));
    let decimal = program
        .expression_table
        .insert(ExpressionNode::Float(FloatLiteral::parse("1.25").unwrap()));
    let fixed_float = program.expression_table.insert(ExpressionNode::Float(
        FloatLiteral::parse("1.25f32").unwrap(),
    ));
    assert!(has_anonymous_numeric_results(&program, wide));
    assert!(has_anonymous_numeric_results(&program, decimal));
    assert!(!has_anonymous_numeric_results(&program, fixed_float));

    let make_match = |program: &mut TypedTrees, count: usize, last| {
        let expressions = &mut program.expression_table;
        let arms = expressions.insert_match_arms(
            std::iter::repeat_n(literal, count - 1)
                .chain([last])
                .map(|value| TableMatchArm {
                    value,
                    ..Default::default()
                }),
        );
        expressions.insert(ExpressionNode::Match(TableMatchExpression {
            arms,
            ..Default::default()
        }))
    };
    for count in [64, 65] {
        let typed = make_match(&mut program, count, amount);
        assert_eq!(
            declared_expression_type(&program, owner, typed),
            Some(declared)
        );
        let anonymous = make_match(&mut program, count, wide);
        assert!(has_anonymous_numeric_results(&program, anonymous));
        assert_eq!(declared_expression_type(&program, owner, anonymous), None);
    }
}

#[test]
fn inferred_operand_captures_in_nested_blocks_keep_their_integer_carrier() {
    use crate::source_state::{
        expression::ExpressionNode, statement::StatementNode, types::PrimitiveType,
    };
    let resolved = crate::resolve_fixture(
        "machine store(view: @mutable [u32], i: u64) -> u32 {
             match i +% 1u64 < view.length {
                 true -> match view[i +% 1u64] == 0u32 {
                     true -> { view[i +% 1u64] = 47u32; 47u32 }, false -> 0u32,
                 }, false -> 0u32,
             }
         }",
    );
    let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let state = &program.machine_states(&program.machines()[0])[0];
    let indices = program
        .body_statement_handles(state.statement_nodes)
        .filter_map(|handle| {
            let StatementNode::LocalData(local) = program.statement_table.statement(handle) else {
                return None;
            };
            (local.is_operand_capture
                && matches!(
                    program.expression_table.expression(local.initial_value),
                    ExpressionNode::Binary(_)
                ))
            .then_some(program.primitive_type_reference(local.type_reference))
        })
        .collect::<Vec<_>>();
    assert!(!indices.is_empty());
    assert!(
        indices.iter().all(|ty| *ty == Some(PrimitiveType::U64)),
        "{indices:?}"
    );
}

#[test]
fn a_computed_array_index_keeps_the_const_parameters_integer_type() {
    use crate::source_state::{expression::ExpressionNode, statement::StatementNode};
    let resolved = crate::resolve_fixture(
        "machine last<const Count: u64>(bytes: @[u8; Count]) -> u8 requires Count > 0 { bytes[Count - 1] }",
    );
    let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let state = &program.machine_states(&program.machines()[0])[0];
    let indices = program
        .statement_table
        .statements(state.statement_nodes)
        .iter()
        .filter_map(|statement| {
            let StatementNode::LocalData(local) = statement else {
                return None;
            };
            (local.is_operand_capture
                && matches!(
                    program.expression_table.expression(local.initial_value),
                    ExpressionNode::Binary(_)
                ))
            .then_some(local.type_reference)
        })
        .collect::<Vec<_>>();
    let [reference] = indices.as_slice() else {
        panic!("expected one computed index")
    };
    assert_eq!(
        program.primitive_type_reference(*reference),
        Some(crate::source_state::types::PrimitiveType::U64)
    );
}

#[test]
fn exact_constructor_fields_keep_case_and_constructor_owners() {
    use crate::source_state::data::{DataDefinition, DataField, DataMember, DataVariant};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::SymbolNameRef;
    let mut symbols = SymbolTableBuilder::default();
    let owner = symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static("Choice"));
    let foreign = symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static("Foreign"));
    let cases = symbols.insert_children(
        owner,
        [
            (SymbolKind::Variant, SymbolNameRef::Static("First")),
            (SymbolKind::Variant, SymbolNameRef::Static("Second")),
        ],
    );
    let field = symbols
        .insert_children(
            cases.start(),
            [(SymbolKind::Field, SymbolNameRef::Static("value"))],
        )
        .start();
    let foreign_field = symbols
        .insert_children(
            foreign,
            [(SymbolKind::Field, SymbolNameRef::Static("value"))],
        )
        .start();
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let reference = program.type_reference_table.insert(TypeReferenceNode::Unit);
    let payload = program.data_payload_fields.insert_many([DataField {
        symbol: field,
        type_reference: reference,
        ..Default::default()
    }]);
    let members = program.data_members.insert_many([
        DataMember::Variant(DataVariant {
            symbol: cases.start(),
            payload,
            ..Default::default()
        }),
        DataMember::Variant(DataVariant {
            symbol: cases.handle_at(1),
            ..Default::default()
        }),
    ]);
    program.push_data_definition(DataDefinition {
        symbol: owner,
        members,
        ..Default::default()
    });
    let members = program
        .data_members
        .insert_many([DataMember::Field(DataField {
            symbol: foreign_field,
            type_reference: reference,
            ..Default::default()
        })]);
    program.push_data_definition(DataDefinition {
        symbol: foreign,
        members,
        ..Default::default()
    });
    let mut literal = TableStructLiteral {
        type_symbol: owner,
        case_symbol: Some(cases.start()),
        ..Default::default()
    };
    let expression = program
        .expression_table
        .insert(ExpressionNode::StructLiteral(literal.clone()));
    assert_eq!(
        selected_construction_field_type(&program, expression, &literal, field).unwrap(),
        reference
    );
    assert!(
        selected_construction_field_type(&program, expression, &literal, foreign_field)
            .unwrap_err()
            .message
            .contains("constructor field owner")
    );
    literal.case_symbol = Some(cases.handle_at(1));
    assert!(
        selected_construction_field_type(&program, expression, &literal, field)
            .unwrap_err()
            .message
            .contains("constructor case identity")
    );
    literal.case_symbol = Some(cases.start());
    let snapshot = program.clone();
    program.data_payload_fields.get_mut(payload.start()).symbol = foreign_field;
    assert!(exact_declared_field(&program, field).is_none());
    assert!(exact_declared_field(&program, foreign_field).is_none());
    assert_eq!(
        selected_construction_field_type(&snapshot, expression, &literal, field).unwrap(),
        reference
    );
}

#[test]
fn assignment_places_keep_applied_fields_and_refuse_foreign_or_duplicate_binders() {
    use crate::source_state::{
        data::{DataDefinition, DataField, DataMember, TypeParameter},
        expression::{TableIndexedExpression, TableMemberExpression, TableNamePath},
        machine::Machine,
        name::Identifier,
        state::State,
        types::FixedArrayLength,
    };
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::SymbolNameRef;
    let mut builder = SymbolTableBuilder::default();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let owners = builder.insert_children(
        root,
        [
            (SymbolKind::Data, SymbolNameRef::Static("Cell")),
            (SymbolKind::Data, SymbolNameRef::Static("OtherCell")),
            (SymbolKind::Data, SymbolNameRef::Static("Row")),
            (SymbolKind::Machine, SymbolNameRef::Static("caller")),
        ],
    );
    let [cell, other, row, caller] = [0, 1, 2, 3].map(|index| owners.handle_at(index));
    let row_members = builder.insert_children(
        row,
        [
            (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
            (SymbolKind::Field, SymbolNameRef::Static("items")),
        ],
    );
    let foreign_field = builder
        .insert_children(other, [(SymbolKind::Field, SymbolNameRef::Static("items"))])
        .start();
    let state = builder
        .insert_children(
            caller,
            [(SymbolKind::State, SymbolNameRef::Static("entry"))],
        )
        .start();
    let bindings = builder.insert_children(
        state,
        [
            (SymbolKind::Parameter, SymbolNameRef::Static("left")),
            (SymbolKind::Parameter, SymbolNameRef::Static("right")),
        ],
    );
    let mut program = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let mut named = |symbol, name| {
        program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol,
                name: Identifier::generated(name),
            })
    };
    let cell_type = named(cell, "Cell");
    let other_type = named(other, "OtherCell");
    let parameter_type = named(row_members.handle_at(0), "T");
    program.push_data_definition(DataDefinition {
        symbol: cell,
        name: Identifier::generated("Cell"),
        ..Default::default()
    });
    let members = program
        .data_members
        .insert_many([DataMember::Field(DataField {
            symbol: foreign_field,
            name: Identifier::generated("items"),
            type_reference: cell_type,
            ..Default::default()
        })]);
    program.push_data_definition(DataDefinition {
        symbol: other,
        name: Identifier::generated("OtherCell"),
        members,
        ..Default::default()
    });
    let element_array = program
        .type_reference_table
        .insert(TypeReferenceNode::FixedArray {
            element_type: parameter_type,
            length: FixedArrayLength::Literal(2),
        });
    let type_parameters = program.data_type_parameters.insert_many([TypeParameter {
        symbol: row_members.handle_at(0),
        name: Identifier::generated("T"),
        ..Default::default()
    }]);
    let members = program
        .data_members
        .insert_many([DataMember::Field(DataField {
            symbol: row_members.handle_at(1),
            name: Identifier::generated("items"),
            type_reference: element_array,
            ..Default::default()
        })]);
    program.push_data_definition(DataDefinition {
        symbol: row,
        name: Identifier::generated("Row"),
        type_parameters,
        members,
        ..Default::default()
    });
    let applications = [cell_type, other_type].map(|argument| {
        let arguments = program
            .type_reference_table
            .insert_type_reference_handles([argument]);
        program
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: row,
                base_name: Identifier::generated("Row"),
                arguments,
                lifetime_arguments: Vec::new(),
            })
    });
    typed_trees::data_applications::prepare_from(&mut program, 0)
        .expect("actual closed applications");
    let parameters = program
        .state_parameters
        .insert_many([0, 1].map(|index| StateParameter {
            symbol: bindings.handle_at(index),
            name: Identifier::generated(if index == 0 { "left" } else { "right" }),
            type_reference: applications[index as usize],
            ..Default::default()
        }));
    let states = program.machine_states.insert_many([State {
        symbol: state,
        parameters,
        ..Default::default()
    }]);
    program.push_machine(Machine {
        symbol: caller,
        states,
        ..Default::default()
    });
    let mut targets = Vec::new();
    let mut members = Vec::new();
    for index in [0, 1] {
        let mut names = Default::default();
        program.expression_table.push_name_path_member(
            &mut names,
            Identifier::generated(if index == 0 { "left" } else { "right" }),
        );
        let binder = bindings.handle_at(index);
        let receiver = program
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members: names,
                head_symbol: binder,
                symbol: binder,
                ..Default::default()
            }));
        let member =
            program
                .expression_table
                .insert(ExpressionNode::Member(TableMemberExpression {
                    receiver,
                    selection: crate::source_state::expression::MemberSelection::Field(
                        row_members.handle_at(1),
                    ),
                    member: Identifier::generated("items"),
                    case_variant: None,
                }));
        let selector = program.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(1),
        ));
        targets.push(program.expression_table.insert(ExpressionNode::Indexed(
            TableIndexedExpression {
                collection: member,
                index: selector,
            },
        )));
        members.push(member);
    }
    assert_eq!(
        declared_place_type(
            &program,
            &program.machine_states(&program.machines()[0])[0],
            targets[0]
        )
        .unwrap(),
        cell_type
    );
    assert_eq!(
        declared_place_type(
            &program,
            &program.machine_states(&program.machines()[0])[0],
            targets[1]
        )
        .unwrap(),
        other_type
    );
    let mut foreign_state = program.machine_states(&program.machines()[0])[0].clone();
    foreign_state.parameters = Default::default();
    assert!(declared_place_type(&program, &foreign_state, targets[0]).is_err());
    let ExpressionNode::Member(member) = program.expression_table.expression_mut(members[0]) else {
        panic!("member")
    };
    member.selection = crate::source_state::expression::MemberSelection::Field(foreign_field);
    assert!(
        declared_place_type(
            &program,
            &program.machine_states(&program.machines()[0])[0],
            targets[0]
        )
        .unwrap_err()
        .message
        .contains("assignment field identity")
    );
    let stale = SymbolHandle::from_parts(foreign_field.arena_index(), u32::MAX);
    assert!(!program.symbols.symbols().nodes().is_valid(stale));
    member_reset(&mut program, members[0], stale);
    assert!(
        declared_place_type(
            &program,
            &program.machine_states(&program.machines()[0])[0],
            targets[0]
        )
        .unwrap_err()
        .message
        .contains("assignment field identity")
    );
    member_reset(&mut program, members[0], row_members.handle_at(1));
    let applied_field = program
        .data_application_definition(applications[0])
        .expect("retained actual application")
        .members
        .start();
    let original = {
        let mut member = program.data_members.get_mut(applied_field);
        let DataMember::Field(field) = &mut *member else {
            panic!("field")
        };
        let original = field.type_reference;
        field.type_reference =
            TypeReferenceHandle::from_parts(original.arena_index(), original.generation() + 1);
        original
    };
    let error = declared_place_type(
        &program,
        &program.machine_states(&program.machines()[0])[0],
        targets[0],
    )
    .unwrap_err();
    assert_eq!(
        error.message,
        "typing could not complete the check (assignment field identity)"
    );
    {
        let mut member = program.data_members.get_mut(applied_field);
        let DataMember::Field(field) = &mut *member else {
            panic!("field")
        };
        field.type_reference = original;
    }
    let array = program
        .type_reference_table
        .type_reference(original)
        .clone();
    let TypeReferenceNode::FixedArray {
        element_type,
        length,
    } = array
    else {
        panic!("array")
    };
    program.type_reference_table.substitute_node(
        original,
        TypeReferenceNode::FixedArray {
            element_type: TypeReferenceHandle::from_parts(
                element_type.arena_index(),
                element_type.generation() + 1,
            ),
            length: length.clone(),
        },
    );
    let error = declared_place_type(
        &program,
        &program.machine_states(&program.machines()[0])[0],
        targets[0],
    )
    .unwrap_err();
    assert!(
        error
            .message
            .contains("assignment selected type occurrence"),
        "{error:?}"
    );
    program.type_reference_table.substitute_node(
        original,
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        },
    );
    let mut duplicates = program
        .state_parameters(
            program
                .machine_states(&program.machines()[0])
                .first()
                .unwrap(),
        )
        .to_vec();
    duplicates.push(duplicates[0].clone());
    let parameters = program.state_parameters.insert_many(duplicates);
    let machine = program.machines()[0].clone();
    program
        .machine_states
        .get_mut(machine.states.handle_at(0))
        .parameters = parameters;
    assert!(
        declared_place_type(
            &program,
            &program.machine_states(&program.machines()[0])[0],
            targets[0]
        )
        .unwrap_err()
        .message
        .contains("unique assignment storage declaration")
    );
    assert_eq!(
        declared_place_type(
            &program,
            &program.machine_states(&program.machines()[0])[0],
            targets[1]
        )
        .unwrap(),
        other_type
    );
}

fn member_reset(program: &mut TypedTrees, expression: ExpressionHandle, symbol: SymbolHandle) {
    let ExpressionNode::Member(member) = program.expression_table.expression_mut(expression) else {
        panic!("member")
    };
    member.selection = crate::source_state::expression::MemberSelection::Field(symbol);
}

use super::*;

/// The rows the gate records on a copy of `program`.
fn deferred(program: &TypedTrees) -> Result<Vec<(SymbolHandle, DeferredRequest)>, Diagnostic> {
    let mut program = program.clone();
    defer_unbound_calls(&mut program, 0, &[])?;
    Ok(program
        .deferred_refusals
        .iter()
        .map(|row| (row.declaration, row.request))
        .collect())
}

#[test]
fn applied_projection_accepts_only_its_original_or_actual_field() {
    let program = crate::qualified_operator_home_tests::checked(&[(
        "main.omg",
        r#"
        data Buffer<T> { storage: [T; 4]; }
        data Foreign { storage: [u8; 4]; }
        machine bytes(buffer: @Buffer<u8>) -> u8 { buffer.storage[0u64] }
    "#,
    )])
    .unwrap();
    let declaration = program
        .machines()
        .iter()
        .find(|row| row.name.as_str() == "bytes")
        .unwrap();
    let state = program.machine_states(declaration).first().unwrap();
    let reference = program.state_parameters(state)[0].type_reference;
    let carrier = program
        .type_reference_table
        .peeled_type_reference(reference);
    let applied = program.closed_data_field_definition(carrier).unwrap();
    let field = |data| {
        program
            .data_members(data)
            .iter()
            .filter_map(crate::source_state::data::DataMember::as_field)
            .next()
            .unwrap()
    };
    let actual = field(applied);
    let template = program
        .data_definitions()
        .iter()
        .find(|row| row.name.as_str() == "Buffer" && row.generic_instance.is_none())
        .unwrap();
    let original = field(template);
    let TypeReferenceNode::FixedArray {
        element_type,
        length,
    } = program
        .type_reference_table
        .type_reference(actual.type_reference)
    else {
        panic!("the actual generic field has a closed array carrier");
    };
    assert_eq!(
        program.primitive_type_reference(*element_type),
        Some(PrimitiveType::U8)
    );
    assert_eq!(
        *length,
        crate::source_state::types::FixedArrayLength::Literal(4)
    );
    for selected in [original.symbol, actual.symbol, SymbolHandle::invalid()] {
        assert_eq!(
            declared_field_type(&program, reference, "storage", selected).unwrap(),
            actual.type_reference
        );
    }
    let foreign = program
        .data_definitions()
        .iter()
        .find(|row| row.name.as_str() == "Foreign")
        .unwrap();
    for selected in [
        field(foreign).symbol,
        SymbolHandle::from_parts(1, 0),
        SymbolHandle::from_parts(0, 1),
        SymbolHandle::from_parts(actual.symbol.arena_index(), actual.symbol.generation() + 1),
    ] {
        assert!(
            declared_field_type(&program, reference, "storage", selected).is_err(),
            "an unrelated or malformed field cannot supply the applied projection"
        );
    }
}

#[test]
fn primitive_byte_domain_calls_keep_their_exact_builtin_meaning() {
    use crate::source_state::byte_predicates::{
        ByteSequencePredicate, primitive_byte_slice_domain,
    };
    use crate::source_state::domain::ProofFact;
    use crate::source_state::expression::TableCallExpression;

    fn typed(text: &str, core: bool) -> TypedTrees {
        let mut sources = crate::source_inputs::SourceMap::default();
        let source = sources
            .add_with_metadata(
                "package/main.omg".into(),
                text.to_owned(),
                "package".into(),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let mut syntax =
            crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
        let mut bindings = Vec::new();
        if core {
            let text = include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/collections/byte_observation.omg"
            ));
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../../../../../../source/library/core");
            let declaration = sources
                .add_with_metadata(
                    root.join("collections/byte_observation.omg"),
                    text.to_owned(),
                    root,
                    None,
                    source_admission::SourceOrigin::Toolchain,
                )
                .source_id;
            let tokens = crate::frontend_fixture::Lexer::new(text)
                .tokenize()
                .unwrap();
            crate::frontend_fixture::parse(&mut syntax, declaration, &tokens).unwrap();
            bindings.push(
                crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                    source,
                    declaration,
                    "byte_observation",
                ),
            );
        }
        let mut request = crate::resolution::ResolutionRequest::new(syntax);
        request.sources = Some(std::sync::Arc::new(sources));
        request.top_level_bindings = bindings;
        let resolved = crate::resolution::test_support::resolve_complete(request).unwrap();
        crate::lower_symbol_resolved_trees(&resolved).unwrap()
    }

    fn call_mut(
        program: &mut TypedTrees,
        expression: ExpressionHandle,
    ) -> &mut TableCallExpression {
        let ExpressionNode::Call(call) = program.expression_table.expression_mut(expression) else {
            panic!("the domain retains its actual call")
        };
        call
    }

    let program = typed(
        "use {omega}/language/core/collections/byte_observation.omg;\npublic domain [u8]::Path requires |byte_observation|::no_nul(@self[..]);\ndomain [u8]::Ascii requires |byte_observation|::ascii_only(@self[..]);",
        true,
    );
    let domain = &program.domain_definitions()[0];
    let symbol = domain.symbol;
    let Some([ProofFact::Expression(expression)]) =
        program.proof_facts.span_or_empty(domain.facts).as_array()
    else {
        panic!("one authored predicate")
    };
    let expression = *expression;
    assert_eq!(
        primitive_byte_slice_domain(&program, symbol),
        Some(ByteSequencePredicate::NoNul)
    );
    let original = program
        .expression_table
        .call_node(expression)
        .unwrap()
        .clone();
    let occurrence = original
        .authored_call_selection
        .expect("actual authored Call");
    let selected = program
        .authored_declaration_selections()
        .get(occurrence)
        .unwrap()
        .target();
    assert!(matches!(
        selected,
        crate::source_state::AuthoredDeclarationSelectionTarget::Resolved(_)
    ));
    assert!(deferred(&program).unwrap().is_empty());
    let completed = program.clone();
    complete_byte_domain_selection(&completed, expression, ByteSequencePredicate::NoNul).unwrap();
    assert_eq!(
        completed
            .authored_declaration_selections()
            .get(occurrence)
            .unwrap()
            .target(),
        selected,
        "a genuine declaration keeps its ordinary resolved custody"
    );
    assert!(
        complete_byte_domain_selection(&completed, expression, ByteSequencePredicate::AsciiOnly)
            .is_err(),
        "the authenticated no-nul observation cannot become ASCII"
    );

    let other_domain = &program.domain_definitions()[1];
    let Some([ProofFact::Expression(other_expression)]) = program
        .proof_facts
        .span_or_empty(other_domain.facts)
        .as_array()
    else {
        panic!("one sibling predicate")
    };
    let other = program
        .expression_table
        .call_node(*other_expression)
        .unwrap();
    let mut wrong = program.clone();
    call_mut(&mut wrong, expression).target_symbol = other.target_symbol;
    assert_eq!(primitive_byte_slice_domain(&wrong, symbol), None);
    assert!(
        complete_byte_domain_selection(&wrong, expression, ByteSequencePredicate::NoNul).is_err()
    );
    for attached in [None, other.authored_call_selection] {
        let mut wrong = program.clone();
        call_mut(&mut wrong, expression).authored_call_selection = attached;
        assert!(
            complete_byte_domain_selection(&wrong, expression, ByteSequencePredicate::NoNul)
                .unwrap_err()
                .message
                .contains("own attached Call occurrence")
        );
    }

    for (index, generation) in [(0, 1), (1, 0)] {
        for (case, malformed) in [
            TableCallExpression {
                target_symbol: SymbolHandle::from_parts(index, generation),
                ..original.clone()
            },
            TableCallExpression {
                receiver: ExpressionHandle::from_parts(index, generation),
                ..original.clone()
            },
            TableCallExpression {
                build_selection: arena::Handle::from_parts(index, generation),
                ..original.clone()
            },
            TableCallExpression {
                authored_machine_application: arena::Handle::from_parts(index, generation),
                ..original.clone()
            },
            TableCallExpression {
                exact_coercion_target: TypeReferenceHandle::from_parts(index, generation),
                ..original.clone()
            },
            TableCallExpression {
                requirement_application: TypeReferenceHandle::from_parts(index, generation),
                ..original.clone()
            },
            TableCallExpression {
                static_machine_parameter: SymbolHandle::from_parts(index, generation),
                ..original.clone()
            },
        ]
        .into_iter()
        .enumerate()
        {
            let mut wrong = program.clone();
            *call_mut(&mut wrong, expression) = malformed;
            assert_eq!(
                primitive_byte_slice_domain(&wrong, symbol),
                None,
                "present malformed metadata is not exact absence: handle=({index},{generation}), field={case}"
            );
            assert!(
                complete_byte_domain_selection(&wrong, expression, ByteSequencePredicate::NoNul)
                    .is_err()
            );
        }
    }
    let mut computed = program.clone();
    let callee = computed
        .expression_table
        .insert(ExpressionNode::Boolean(true));
    call_mut(&mut computed, expression).runtime_call =
        Some(crate::source_state::callable_values::RuntimeCallBinding {
            callee,
            contract: Default::default(),
        });
    assert_eq!(primitive_byte_slice_domain(&computed, symbol), None);
    assert!(
        complete_byte_domain_selection(&computed, expression, ByteSequencePredicate::NoNul)
            .is_err()
    );

    let mut malformed = program.clone();
    call_mut(&mut malformed, expression).arguments = Default::default();
    assert_eq!(primitive_byte_slice_domain(&malformed, symbol), None);
    assert!(
        complete_byte_domain_selection(&malformed, expression, ByteSequencePredicate::NoNul)
            .is_err()
    );
    let mut malformed = program.clone();
    call_mut(&mut malformed, expression).machine_arguments =
        Box::new([crate::source_state::expression::StaticMachineArgument {
            type_reference: domain.target_type,
            ..Default::default()
        }]);
    assert_eq!(primitive_byte_slice_domain(&malformed, symbol), None);
    let mut malformed = program.clone();
    let (_, argument) =
        crate::source_state::byte_predicates::byte_predicate_call(&program, expression).unwrap();
    let arguments =
        malformed
            .expression_table
            .insert_expression_handles([ExpressionHandle::from_parts(
                argument.arena_index(),
                argument.generation() + 1,
            )]);
    call_mut(&mut malformed, expression).arguments = arguments;
    assert_eq!(primitive_byte_slice_domain(&malformed, symbol), None);
    let mut wrong_carrier = program.clone();
    let slice = wrong_carrier.type_reference_table.insert(
        program
            .type_reference_table
            .type_reference(domain.target_type)
            .clone(),
    );
    wrong_carrier.type_reference_table.substitute_node(
        domain.target_type,
        TypeReferenceNode::Reference {
            referee: slice,
            access: language_core::ReferenceAccess::WriteOnly,
            lifetime: None,
        },
    );
    assert_eq!(primitive_byte_slice_domain(&wrong_carrier, symbol), None);

    let bare = typed("domain [u8]::Path requires no_nul(self);", false);
    let bare_domain = bare.domain_definitions()[0].symbol;
    assert_eq!(
        primitive_byte_slice_domain(&bare, bare_domain),
        None,
        "an undeclared spelling has no primitive privilege"
    );
    assert_eq!(
        deferred(&bare).unwrap(),
        vec![(bare_domain, DeferredRequest::UndeclaredCallName)]
    );
    let ordinary = typed(
        "machine no_nul(value: @[u8]) -> bool { true }\ndomain [u8]::Path requires no_nul(@self[..]);",
        false,
    );
    let ordinary_domain = ordinary.domain_definitions()[0].symbol;
    assert_eq!(
        primitive_byte_slice_domain(&ordinary, ordinary_domain),
        None,
        "a same-spelled ordinary body does not become a Core observation"
    );
    assert!(deferred(&ordinary).unwrap().is_empty());
}

fn call(
    receiver: ExpressionHandle,
    target_symbol: SymbolHandle,
) -> crate::source_state::expression::TableCallExpression {
    crate::source_state::expression::TableCallExpression {
        authored_operator: None,
        runtime_call: None,
        authored_call_selection: None,
        authored_call_binding: None,
        build_selection: Default::default(),
        authored_machine_application: Default::default(),
        exact_coercion_target: Default::default(),
        requirement_application: Default::default(),
        receiver,
        target_symbol,
        static_machine_parameter: SymbolHandle::invalid(),
        callback_result_relation: SymbolHandle::invalid(),
        target: crate::source_state::name::Identifier::generated("call"),
        static_requirement_dispatch: None,
        machine_arguments: Box::new([]),
        quotient_operation: None,
        private_layout_operation: None,
        installed_interrupt_operation: None,
        layout_query: None,
        native_code_layout: None,
        arguments: Default::default(),
        evidence_arguments: Box::new([]),
        operational_acknowledgement: Default::default(),
    }
}

#[test]
fn empty_call_and_transition_rosters_record_nothing() {
    let mut program = TypedTrees::default();
    let cohort = crate::lowerer::TypingCohort::for_machines(0, &[]);
    let mut owners = crate::expressions::operand_owners::CohortOperandOwners::deferred();
    defer_unbound_calls_in_cohort(&mut program, &cohort, &mut owners).unwrap();
    assert!(!owners.is_built());
    assert!(program.deferred_refusals.is_empty());
}

#[test]
fn an_unbound_call_refuses_its_own_machine_and_leaves_the_others_served() {
    use crate::source_state::expression::TableNamePath;
    use crate::source_state::machine::{Machine, MachineBodyStatus};
    use crate::source_state::state::State;
    use crate::source_state::statement::StatementNode;
    let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, symbols::SymbolNameRef::Static("root"));
    let machines = symbols.insert_children(
        root,
        [
            (
                SymbolKind::Machine,
                symbols::SymbolNameRef::Static("served"),
            ),
            (
                SymbolKind::Machine,
                symbols::SymbolNameRef::Static("holder"),
            ),
            (
                SymbolKind::Machine,
                symbols::SymbolNameRef::Static("callee"),
            ),
        ],
    );
    let [served, holder, callee] = [0, 1, 2].map(|position| machines.handle_at(position));
    let states = [served, holder, callee].map(|machine| {
        symbols
            .insert_children(
                machine,
                [(SymbolKind::State, symbols::SymbolNameRef::Static("run"))],
            )
            .handle_at(0)
    });
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    // `served` calls `callee` by name; `holder` calls a method on a value
    // typing resolved to no declaration.
    let value = program
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath::default()));
    let bound = program
        .expression_table
        .insert(ExpressionNode::Call(Box::new(call(
            Default::default(),
            states[2],
        ))));
    let unbound = program
        .expression_table
        .insert(ExpressionNode::Call(Box::new(call(
            value,
            SymbolHandle::invalid(),
        ))));
    for ((symbol, state), body) in
        [served, holder, callee]
            .into_iter()
            .zip(states)
            .zip([Some(bound), Some(unbound), None])
    {
        let statement_nodes = program
            .statement_table
            .insert_statements(body.map(StatementNode::Expression));
        let states = program.machine_states.insert_many([State {
            symbol: state,
            statement_nodes,
            ..Default::default()
        }]);
        program.push_machine(Machine {
            symbol,
            states,
            body_is_present: true,
            body_status: MachineBodyStatus::Complete,
            ..Default::default()
        });
    }
    assert_eq!(
        deferred(&program).unwrap(),
        vec![(holder, DeferredRequest::ReceiverCallSelection)]
    );
    // The same call with no receiver is a name that resolves to nothing,
    // and nothing in the program is named `call`: an error wherever it
    // is written.
    let ExpressionNode::Call(node) = program.expression_table.expression_mut(unbound) else {
        panic!("call expression")
    };
    node.receiver = Default::default();
    program.expression_table.set_unresolved_name(
        unbound,
        crate::source_symbols::UnresolvedName::NoVisibleDeclaration,
    );
    assert_eq!(
        deferred(&program).unwrap(),
        vec![(holder, DeferredRequest::UndeclaredCallName)]
    );
    // A spelling alone grants no compiler meaning. This synthetic table
    // has no installed declaration for the query, so it still names nothing.
    let ExpressionNode::Call(node) = program.expression_table.expression_mut(unbound) else {
        panic!("call expression")
    };
    node.target = crate::source_state::name::Identifier::generated("address_of");
    assert_eq!(
        deferred(&program).unwrap(),
        vec![(holder, DeferredRequest::UndeclaredCallName)]
    );
    // A layout query typing recognized is served by the compiler and
    // records no row; the same spelling without that recognition is
    // still a name that resolves to nothing.
    let ExpressionNode::Call(node) = program.expression_table.expression_mut(unbound) else {
        panic!("call expression")
    };
    node.target = crate::source_state::name::Identifier::generated("size_of");
    node.layout_query = Some(Box::new(
        crate::source_state::expression::DataLayoutQueryRequest::Type {
            kind: language_core::data_layout_queries::DataLayoutQueryKind::Size,
            operand: Default::default(),
        },
    ));
    assert_eq!(deferred(&program).unwrap(), Vec::new());
    let ExpressionNode::Call(node) = program.expression_table.expression_mut(unbound) else {
        panic!("call expression")
    };
    node.layout_query = None;
    assert_eq!(
        deferred(&program).unwrap(),
        vec![(holder, DeferredRequest::UndeclaredCallName)]
    );
    // The later package diagnostic consumes the exact path kept by typing.
    let mut qualified = program.clone();
    let ExpressionNode::Call(call) = qualified.expression_table.expression_mut(unbound) else {
        panic!("call expression")
    };
    call.target = crate::source_state::name::Identifier::generated("kit::value");
    defer_unbound_calls(&mut qualified, 0, &[]).unwrap();
    let row = qualified.deferred_refusal(holder).unwrap();
    assert_eq!(row.unresolved_call_path.as_deref(), Some("kit::value"));
    assert_eq!(
        row.source_span,
        qualified.expression_table.source_span(unbound)
    );

    // An ambiguous source lookup stays unserved, regardless of which
    // declarations elsewhere happen to carry its spelling.
    let ExpressionNode::Call(node) = program.expression_table.expression_mut(unbound) else {
        panic!("call expression")
    };
    node.target = crate::source_state::name::Identifier::generated("run");
    program
        .expression_table
        .set_unresolved_name(unbound, crate::source_symbols::UnresolvedName::Ambiguous);
    assert_eq!(
        deferred(&program).unwrap(),
        vec![(holder, DeferredRequest::UnresolvedCallTarget)]
    );
    // The twin: once the call names a declared machine nothing is recorded.
    let ExpressionNode::Call(node) = program.expression_table.expression_mut(unbound) else {
        panic!("call expression")
    };
    node.target_symbol = states[2];
    assert_eq!(deferred(&program).unwrap(), Vec::new());
}

#[test]
fn a_call_names_each_kind_of_declaration_only_in_its_own_call_form() {
    use crate::source_symbols::{
        builtin_function_symbols, builtin_type_symbols, fixed_core_declaration_symbols,
    };
    use symbols::{BuiltinFunction, FixedCoreDeclaration};
    let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, symbols::SymbolNameRef::Static("root"));
    let children = symbols.insert_children(
        root,
        builtin_type_symbols()
            .into_iter()
            .chain(builtin_function_symbols())
            .chain(fixed_core_declaration_symbols())
            .chain([
                (
                    SymbolKind::MathematicalDefinition,
                    symbols::SymbolNameRef::Static("Identity"),
                ),
                (
                    SymbolKind::MathematicalDefinition,
                    symbols::SymbolNameRef::Static("core::Identity"),
                ),
                (
                    SymbolKind::MachineParameter,
                    symbols::SymbolNameRef::Static("Step"),
                ),
                (SymbolKind::Module, symbols::SymbolNameRef::Static("core")),
                (SymbolKind::Local, symbols::SymbolNameRef::Static("value")),
            ]),
    );
    let declared =
        symbols::BUILTIN_TYPE_COUNT + BuiltinFunction::COUNT + FixedCoreDeclaration::COUNT;
    let [identity, undeclared, step, module, value] =
        [0, 1, 2, 3, 4].map(|offset| children.handles().nth(declared + offset).unwrap());
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    program.push_mathematical_definition(
        crate::source_state::mathematical::MathematicalDefinition {
            symbol: identity,
            ..Default::default()
        },
    );
    let embed = program
        .symbols
        .builtin_function_symbol(BuiltinFunction::IntegerEmbed)
        .unwrap();
    let targets = DeclaredCallTargets::new(&program);
    assert!(
        call_target_parameters(&program, embed).unwrap().is_none(),
        "a builtin has no authored parameter telescope to substitute"
    );
    // A mathematical definition is applied by name, bare or qualified by
    // a module, and only where the program declares it.
    assert!(targets.declares(identity, None));
    assert!(targets.declares(identity, Some(module)));
    assert!(!targets.declares(identity, Some(value)));
    // An unrelated same-spelling symbol is not the sealed declaration or
    // an authored definition merely because its label is core::Identity.
    assert!(!targets.declares(undeclared, None));
    let sealed_identity = program
        .symbols
        .fixed_core_declaration_symbol(FixedCoreDeclaration::Identity)
        .unwrap();
    assert!(targets.declares(sealed_identity, None));
    assert!(targets.declares(sealed_identity, Some(module)));
    assert!(!targets.declares(sealed_identity, Some(value)));
    assert_eq!(
        targets.unserved(sealed_identity, CallReceiver::Absent),
        None
    );
    assert_eq!(
        targets.unserved(sealed_identity, CallReceiver::Named(value)),
        Some(DeferredRequest::ReceiverCallSelection)
    );
    for declaration in FixedCoreDeclaration::ALL {
        if declaration == FixedCoreDeclaration::Identity {
            continue;
        }
        let symbol = program
            .symbols
            .fixed_core_declaration_symbol(declaration)
            .unwrap();
        assert!(!targets.declares(symbol, None));
        assert!(!targets.declares(symbol, Some(module)));
    }
    // A compiler operation has only its bare name.
    assert!(targets.declares(embed, None));
    assert!(!targets.declares(embed, Some(module)));
    // A callable parameter with no written contract is not yet callable.
    assert!(!targets.declares(step, None));
    assert_eq!(
        targets.unserved(step, CallReceiver::Absent),
        Some(DeferredRequest::UncallableCallTarget)
    );
    assert_eq!(
        targets.unserved(identity, CallReceiver::Named(value)),
        Some(DeferredRequest::ReceiverCallSelection)
    );
    assert_eq!(
        targets.unserved(identity, CallReceiver::Value),
        Some(DeferredRequest::ReceiverCallSelection)
    );
    assert_eq!(targets.unserved(embed, CallReceiver::Absent), None);
}

#[test]
fn an_unbound_call_outside_every_declaration_still_refuses_the_program() {
    let mut program = TypedTrees::default();
    program
        .expression_table
        .insert(ExpressionNode::Call(Box::new(call(
            Default::default(),
            SymbolHandle::invalid(),
        ))));
    let error = deferred(&program).unwrap_err();
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            diagnostics::TypingRefusalKind::NoProductRoute,
        )),
        "{}",
        error.message
    );
}

#[test]
fn a_retained_requirement_needs_its_exact_signature_and_a_namespace_receiver() {
    use crate::source_state::expression::TableNamePath;
    use crate::source_state::signature::StateSignature;
    use crate::source_state::trait_definition::TraitDefinition;

    let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, symbols::SymbolNameRef::Static("root"));
    let owners = symbols.insert_children(
        root,
        [
            (SymbolKind::Trait, symbols::SymbolNameRef::Static("Api")),
            (
                SymbolKind::Machine,
                symbols::SymbolNameRef::Static("caller"),
            ),
        ],
    );
    let owner = owners.handle_at(0);
    let caller = owners.handle_at(1);
    let members = symbols.insert_children(
        owner,
        [
            (SymbolKind::State, symbols::SymbolNameRef::Static("call")),
            (SymbolKind::State, symbols::SymbolNameRef::Static("missing")),
        ],
    );
    let requirement = members.handle_at(0);
    let missing = members.handle_at(1);
    let receivers = symbols.insert_children(
        caller,
        [
            (SymbolKind::Local, symbols::SymbolNameRef::Static("value")),
            (
                SymbolKind::TypeParameter,
                symbols::SymbolNameRef::Static("Selected"),
            ),
        ],
    );
    let receiver_value = receivers.handle_at(0);
    let record_receiver = receivers.handle_at(1);
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let signatures = program
        .trait_machine_signatures
        .insert_many([StateSignature {
            symbol: requirement,
            ..Default::default()
        }]);
    program.push_trait_definition(TraitDefinition {
        symbol: owner,
        is_boundary: true,
        machines: signatures,
        ..Default::default()
    });
    let record_type = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: owner,
            name: crate::source_state::name::Identifier::generated("Api"),
        });
    let parameters =
        program
            .data_type_parameters
            .insert_many([crate::source_state::data::TypeParameter {
                symbol: record_receiver,
                name: crate::source_state::name::Identifier::generated("Selected"),
                kind: crate::source_state::data::TypeParameterKind::Const {
                    type_reference: record_type,
                },
                ..Default::default()
            }]);
    program.push_machine(crate::source_state::machine::Machine {
        symbol: caller,
        type_parameters: parameters,
        ..Default::default()
    });
    assert!(
        DeclaredCallTargets::new(&program).declares(requirement, Some(record_receiver)),
        "the exact Const schema member is not unsupported runtime receiver dispatch"
    );
    assert!(
        !DeclaredCallTargets::new(&program).declares(missing, Some(record_receiver)),
        "an absent member does not acquire the schema's authority"
    );
    let receiver = program
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath::new(
            Default::default(),
            Default::default(),
            owner,
            owner,
        )));
    let expression = program
        .expression_table
        .insert(ExpressionNode::Call(Box::new(call(receiver, requirement))));
    assert_eq!(
        deferred(&program).unwrap(),
        Vec::new(),
        "the retained requirement is a declared target"
    );
    assert!(
        call_target_parameters(&program, requirement)
            .unwrap()
            .unwrap()
            .is_empty()
    );
    assert!(call_target_parameters(&program, missing).unwrap().is_none());
    let ExpressionNode::Call(call) = program.expression_table.expression_mut(expression) else {
        panic!("call expression")
    };
    call.target_symbol = missing;
    assert!(deferred(&program).is_err());
    let ExpressionNode::Call(call) = program.expression_table.expression_mut(expression) else {
        panic!("call expression")
    };
    call.target_symbol = requirement;
    let ExpressionNode::Name(path) = program.expression_table.expression_mut(receiver) else {
        panic!("receiver name")
    };
    path.symbol = receiver_value;
    path.head_symbol = receiver_value;
    assert!(deferred(&program).is_err());
}
#[test]
fn bound_terminal_calls_keep_their_target_and_unbound_ones_refuse_their_machine() {
    use crate::source_state::statement::{
        StatementNode, TableNamePath, TableTransition, TransitionTargetNode,
    };
    use crate::source_state::{
        machine::{Machine, MachineBodyStatus},
        state::State,
    };
    let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, symbols::SymbolNameRef::Static("root"));
    let machines = symbols.insert_children(
        root,
        [
            (
                SymbolKind::Machine,
                symbols::SymbolNameRef::Static("caller"),
            ),
            (
                SymbolKind::Machine,
                symbols::SymbolNameRef::Static("callee"),
            ),
        ],
    );
    let caller = machines.handle_at(0);
    let callee = machines.handle_at(1);
    let caller_children = symbols.insert_children(
        caller,
        [
            (SymbolKind::State, symbols::SymbolNameRef::Static("entry")),
            (SymbolKind::Local, symbols::SymbolNameRef::Static("context")),
        ],
    );
    let state = caller_children.handle_at(0);
    let receiver = caller_children.handle_at(1);
    let target_state = symbols
        .insert_children(
            callee,
            [(SymbolKind::State, symbols::SymbolNameRef::Static("entry"))],
        )
        .handle_at(0);
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let mut members = Default::default();
    program.statement_table.push_name_path_member(
        &mut members,
        crate::source_state::name::Identifier::generated("callee"),
    );
    let target = program
        .statement_table
        .insert_transition_target(TransitionTargetNode::Named {
            path: TableNamePath {
                symbol: callee,
                head_symbol: callee,
                members,
                ..Default::default()
            },
            arguments: Default::default(),
            evidence_arguments: Box::new([]),
            source_span: Default::default(),
            authored_call_selection: None,
            operational_acknowledgement: Default::default(),
            static_machine_parameter: Default::default(),
        });
    let statements = program
        .statement_table
        .insert_statements([StatementNode::Transition(TableTransition {
            target,
            ..Default::default()
        })]);
    let states = program.machine_states.insert_many([State {
        symbol: state,
        statement_nodes: statements,
        ..Default::default()
    }]);
    let target_states = program.machine_states.insert_many([State {
        symbol: target_state,
        ..Default::default()
    }]);
    for (symbol, states) in [(caller, states), (callee, target_states)] {
        program.push_machine(Machine {
            symbol,
            states,
            body_is_present: true,
            body_status: MachineBodyStatus::Complete,
            ..Default::default()
        });
    }
    assert_eq!(
        deferred(&program).unwrap(),
        Vec::new(),
        "an exact declared terminal call is retained for judgment"
    );
    let mut unbound = program.clone();
    let TransitionTargetNode::Named { path, .. } =
        unbound.statement_table.transition_target_mut(target)
    else {
        panic!("named target")
    };
    path.symbol = SymbolHandle::invalid();
    assert_eq!(
        deferred(&unbound).unwrap(),
        vec![(caller, DeferredRequest::UnresolvedCallTarget)]
    );
    // A machine typed before this cohort is not examined again.
    let mut earlier = unbound.clone();
    defer_unbound_calls(&mut earlier, 2, &[]).unwrap();
    assert!(earlier.deferred_refusals.is_empty());
    let TransitionTargetNode::Named { path, .. } =
        program.statement_table.transition_target_mut(target)
    else {
        panic!("named target")
    };
    path.receiver_symbol = receiver;
    assert_eq!(
        deferred(&program).unwrap(),
        vec![(caller, DeferredRequest::ReceiverCallSelection)]
    );
}

#[test]
fn mathematical_definition_parameter_types_resolve_quotient_and_record_members() {
    let base = "
        data Key [copy] { value: i32; }
        data Tagged<T [copy]> [copy] { key: Key; payload: T; }
        let same_key<T [copy]>(a: Tagged<T>, b: Tagged<T>): bool = a.key.value == b.key.value;
        trait EqRel<T> {}
        SameKey<T [copy]> satisfies EqRel<Tagged<T>> {}
        data ByKey<T [copy]> [copy] = Tagged<T> % same_key<T>;
    ";
    let valid_source =
        format!("{base}\nlet read_key<T [copy]>(value: Tagged<T>): i32 = value.key.value;");
    let resolved = crate::resolve_fixture(&valid_source);
    crate::lower_symbol_resolved_trees(&resolved)
        .expect("ordinary field projection in generic MathematicalDefinition must type");

    for bad_definition in [
        "let bad_concrete(value: ByKey<u8>): i32 = value.key.value;",
        "let bad_generic<T [copy]>(value: ByKey<T>): i32 = value.key.value;",
    ] {
        let source = format!("{base}\n{bad_definition}");
        let resolved = crate::resolve_fixture(&source);
        let diagnostic = crate::lower_symbol_resolved_trees(&resolved)
            .expect_err("opaque quotient field projection in MathematicalDefinition must refuse");
        assert_eq!(
            diagnostic.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::QuotientOperationInvalid
            )),
            "{diagnostic:?}"
        );
        assert!(
            diagnostic
                .message
                .contains("cannot access field `key` of opaque quotient `ByKey`"),
            "{diagnostic:?}"
        );
    }
}

#[test]
fn late_bound_struct_literals_with_missing_type_or_case_refuse_cleanly_in_stage_03() {
    use crate::source_resolved::expression::ExpressionNode;
    use crate::source_resolved::name::DiagnosticName;
    use crate::source_state::deferred_refusals::DeferredRequest;

    let base = "
        data Sum { case Present(value: i32); }
        machine entry() -> Sum { Sum::Present { value: 1i32 } }
    ";
    let resolved = crate::resolve_fixture(base);
    let sum_symbol = resolved
        .data_definitions
        .iter()
        .find(|data| resolved.symbols.name(data.symbol) == "Sum")
        .unwrap()
        .symbol;
    let entry_symbol = resolved
        .machines
        .iter()
        .find(|machine| resolved.symbols.name(machine.symbol) == "entry")
        .unwrap()
        .symbol;
    let literal_handle = resolved
        .tables
        .bodies
        .expressions
        .iter_expressions()
        .find_map(|(handle, node)| {
            matches!(node, ExpressionNode::StructLiteral(_)).then_some(handle)
        })
        .expect("fixture contains a struct literal");

    let mut missing_type = resolved.clone();
    if let ExpressionNode::StructLiteral(literal) = missing_type
        .tables
        .bodies
        .expressions
        .expression_mut(literal_handle)
    {
        literal.type_symbol = SymbolHandle::invalid();
        literal.case_name = None;
        literal.case_symbol = None;
        literal.type_name = DiagnosticName::new("Missing", Default::default());
    }
    let typed_missing_type = crate::lower_symbol_resolved_trees(&missing_type)
        .expect("missing struct literal type symbol records per-declaration violation");
    let refusal = typed_missing_type
        .deferred_refusal(entry_symbol)
        .expect("entry holds UndeclaredTypeName violation");
    assert_eq!(refusal.request, DeferredRequest::UndeclaredTypeName);
    assert!(refusal.request.is_violation());
    assert_eq!(refusal.detail, "`Missing`");

    let mut missing_case = resolved;
    if let ExpressionNode::StructLiteral(literal) = missing_case
        .tables
        .bodies
        .expressions
        .expression_mut(literal_handle)
    {
        literal.type_symbol = sum_symbol;
        literal.case_name = Some(DiagnosticName::new("Executable", Default::default()));
        literal.case_symbol = Some(SymbolHandle::invalid());
    }
    let typed_missing_case = crate::lower_symbol_resolved_trees(&missing_case)
        .expect("missing struct literal case symbol records per-declaration violation");
    let refusal = typed_missing_case
        .deferred_refusal(entry_symbol)
        .expect("entry holds UndeclaredTypeName violation");
    assert_eq!(refusal.request, DeferredRequest::UndeclaredTypeName);
    assert!(refusal.request.is_violation());
    assert_eq!(refusal.detail, "`Sum::Executable`");

    // End-to-end Stage 02 -> Stage 03 check for `Sum::Executable { ... }`.
    let e2e = "
        data Sum { case Present(value: i32); }
        machine entry() -> Sum { Sum::Executable { value: 1i32 } }
    ";
    let e2e_resolved = crate::resolve_fixture(e2e);
    let e2e_entry = e2e_resolved
        .machines
        .iter()
        .find(|machine| e2e_resolved.symbols.name(machine.symbol) == "entry")
        .unwrap()
        .symbol;
    let e2e_typed = crate::lower_symbol_resolved_trees(&e2e_resolved)
        .expect("unknown case in struct literal records per-declaration violation");
    let e2e_refusal = e2e_typed
        .deferred_refusal(e2e_entry)
        .expect("entry holds UndeclaredTypeName violation");
    assert_eq!(e2e_refusal.request, DeferredRequest::UndeclaredTypeName);
    assert_eq!(e2e_refusal.detail, "`Sum::Executable`");
    let span = e2e_refusal.source_span.span;
    assert_eq!(&e2e[span.start..span.end], "Executable");
}
