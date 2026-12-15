use super::*;

#[test]
fn call_arguments_keep_their_parameter_positions() {
    let resolved = crate::resolve_fixture(
        r#"machine accept(enabled: bool, bytes: [u8; 3]) -> bool { enabled }
           machine sample() -> bool { accept(true, "abc") }"#,
    );
    let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let expressions = &program.expression_table;
    let arguments = expressions
        .iter_expressions()
        .find_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str() == "accept" => {
                Some(expressions.expression_handles(call.arguments))
            }
            _ => None,
        })
        .expect("call to accept");
    assert_eq!(arguments.len(), 2);
    assert!(
        !expressions
            .construction_required_type_reference(arguments[0])
            .is_valid()
    );
    assert!(matches!(
        expressions.expression(arguments[1]),
        ExpressionNode::ArrayLiteral(elements) if elements.count() == 3
    ));
}

#[test]
fn fixed_byte_literals_keep_decoded_order_and_only_mutate_after_validation() {
    use crate::source_state::types::FixedArrayLength;

    let source = crate::resolve_fixture("machine accept(bytes: [u8; 3]) {}");
    let mut program = crate::lower_symbol_resolved_trees(&source).unwrap();
    let (array, element_type) = program
        .type_reference_table
        .type_reference_rows()
        .find_map(|(handle, node)| match node {
            TypeReferenceNode::FixedArray { element_type, .. } => Some((handle, *element_type)),
            _ => None,
        })
        .expect("fixed byte array parameter");
    let empty_array = program
        .type_reference_table
        .insert(TypeReferenceNode::FixedArray {
            element_type,
            length: FixedArrayLength::Literal(0),
        });
    let mut destination = array;
    for _ in 0..40 {
        destination = program
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: destination,
                constraints: Default::default(),
            });
    }
    let bytes = b"\xff\0A";
    let literal = program
        .expression_table
        .insert(ExpressionNode::String(bytes.into()));
    let empty = program
        .expression_table
        .insert(ExpressionNode::String(Default::default()));
    let owners = CohortOperandOwners::full(&program);
    let mut receiving = DestinationPreparation::new(&source, &owners);
    let original_count = program.expression_table.expression_count();
    let error = receiving
        .land_one(&mut program, literal, empty_array, SymbolHandle::invalid())
        .unwrap_err();
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            diagnostics::TypingRefusalKind::InvalidByteArrayLiteral
        ))
    );
    assert_eq!(program.expression_table.expression_count(), original_count);
    assert!(receiving.mutated_expressions.is_empty());
    assert!(matches!(
        program.expression_table.expression(literal),
        ExpressionNode::String(_)
    ));

    assert!(
        receiving
            .land_one(&mut program, literal, destination, SymbolHandle::invalid())
            .unwrap()
    );
    assert!(
        receiving
            .land_one(&mut program, empty, empty_array, SymbolHandle::invalid())
            .unwrap()
    );
    assert_eq!(receiving.mutated_expressions, [literal, empty]);
    let expressions = &program.expression_table;
    assert_eq!(expressions.constructed_value_type_reference(literal), array);
    assert_eq!(expressions.expression_count(), original_count + bytes.len());
    assert!(
        matches!(expressions.expression(empty), ExpressionNode::ArrayLiteral(elements) if elements.is_empty())
    );
    let ExpressionNode::ArrayLiteral(elements) = expressions.expression(literal) else {
        panic!("expected a fixed byte array")
    };
    let elements = expressions.expression_handles(*elements);
    assert_eq!(elements.len(), bytes.len());
    for (&element, &byte) in elements.iter().zip(bytes) {
        assert_eq!(
            expressions.expression(element),
            &ExpressionNode::Integer(numeric_literals::IntegerLiteral::from_value(i64::from(
                byte
            )))
        );
    }
}

#[test]
fn mathematical_arguments_keep_the_bindings_of_their_own_call() {
    let resolved = crate::resolve_fixture(
        "data Reading { amount: u32; }
         data Count { total: u64; }
         let select_first<Value>(first: Value, second: Value): Value = first;
         let sample_reading(): Reading = select_first::<Reading>(Reading { amount: 1u32 }, Reading { amount: 2u32 });
         let sample_count(): Count = select_first::<Count>(Count { total: 3u64 }, Count { total: 4u64 });",
    );
    let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let expressions = &program.expression_table;
    let mut calls = 0;
    for (_, expression) in expressions.iter_expressions() {
        let ExpressionNode::Call(call) = expression else {
            continue;
        };
        if call.target.as_str() != "select_first" {
            continue;
        }
        calls += 1;
        let expected = program
            .type_reference_table
            .type_reference(call.machine_arguments[0].type_reference);
        let arguments = expressions.expression_handles(call.arguments);
        assert_eq!(arguments.len(), 2);
        for &argument in arguments {
            let destination = expressions.construction_required_type_reference(argument);
            assert!(program.contains_type_reference(destination));
            assert_eq!(
                program.type_reference_table.type_reference(destination),
                expected
            );
        }
    }
    assert_eq!(calls, 2);
}

#[test]
fn mathematical_bindings_only_omit_installed_universe_levels() {
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_symbols::{
        SymbolTableBuilder, builtin_function_symbols, builtin_type_symbols,
        fixed_core_declaration_symbols,
    };
    use symbols::{FixedCoreDeclaration, SymbolKind, SymbolNameRef};

    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = symbols.insert_children(
        root,
        builtin_type_symbols()
            .into_iter()
            .chain(builtin_function_symbols())
            .chain(fixed_core_declaration_symbols())
            .chain([
                (SymbolKind::Data, SymbolNameRef::Static("Level")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("Element")),
            ]),
    );
    let mut declarations = declarations.handles().rev();
    let element = declarations.next().unwrap();
    let local_level = declarations.next().unwrap();
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let level = program
        .symbols
        .fixed_core_declaration_symbol(FixedCoreDeclaration::Level)
        .unwrap();
    let [installed, local] = [level, local_level].map(|symbol| {
        program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol,
                name: "Level".into(),
            })
    });
    let actual = program.type_reference_table.insert(TypeReferenceNode::Unit);
    let written = [StaticMachineArgument {
        type_reference: actual,
        ..Default::default()
    }];
    let mut bindings = MathematicalBindings::default();
    let mut retained = arena::HandleSpan::empty();
    for (kind, can_omit) in [
        (
            TypeParameterKind::Value {
                type_reference: installed,
            },
            true,
        ),
        (
            TypeParameterKind::Const {
                type_reference: installed,
            },
            true,
        ),
        (
            TypeParameterKind::Value {
                type_reference: local,
            },
            false,
        ),
        (TypeParameterKind::Type, false),
    ] {
        let definition = MathematicalDefinition {
            binders: program.data_type_parameters.insert_many([
                TypeParameter {
                    kind,
                    ..Default::default()
                },
                TypeParameter {
                    symbol: element,
                    ..Default::default()
                },
            ]),
            ..Default::default()
        };
        let span = bindings.collect_call(&program, &definition, &written);
        if can_omit {
            assert_eq!(bindings.symbols, [element]);
            assert_eq!(
                bindings.substitutions.span_or_empty(span),
                &[(element, actual)]
            );
            retained = span;
        } else {
            assert!(span.is_empty());
            assert!(bindings.symbols.is_empty());
        }
    }
    assert_eq!(
        bindings.substitutions.span_or_empty(retained),
        &[(element, actual)]
    );
    assert!(
        bindings
            .collect_call(&program, &MathematicalDefinition::default(), &written)
            .is_empty()
    );
}

#[test]
fn ordinary_named_call_arguments_need_no_constructor_signature() {
    use crate::source_state::expression::{TableCallExpression, TableNamePath};
    use crate::source_symbols::{SymbolTableBuilder, builtin_function_symbols};
    use symbols::{BuiltinFunction, SymbolKind, SymbolNameRef};

    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = symbols.insert_children(
        root,
        builtin_function_symbols().into_iter().chain([
            (SymbolKind::Parameter, SymbolNameRef::Static("parameter")),
            (SymbolKind::Local, SymbolNameRef::Static("local")),
            (SymbolKind::Field, SymbolNameRef::Static("field")),
            (SymbolKind::Machine, SymbolNameRef::Static("needs_type")),
        ]),
    );
    let contextual = declarations.handles().next_back().unwrap();
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let intrinsic = program
        .symbols
        .builtin_function_symbol(BuiltinFunction::IntegerEmbed)
        .unwrap();
    let mut arguments = Vec::new();
    for (symbol, name) in
        declarations
            .handles()
            .skip(BuiltinFunction::COUNT)
            .zip(["parameter", "local", "field"])
    {
        let mut members = Default::default();
        program
            .expression_table
            .push_name_path_member(&mut members, name.into());
        let value = program
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members,
                symbol,
                head_symbol: symbol,
                ..Default::default()
            }));
        arguments.push(value);
        let operands = program.expression_table.insert_expression_handles([value]);
        program
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                target_symbol: intrinsic,
                arguments: operands,
                ..Default::default()
            })));
    }
    prepare(
        &crate::source_resolved::SymbolResolvedTrees::default(),
        &mut program,
        0,
        0,
        &[],
    )
    .expect("ordinary values keep their identity without a constructor destination");
    for argument in arguments {
        assert!(matches!(
            program.expression_table.expression(argument),
            ExpressionNode::Name(_)
        ));
        assert!(
            !program
                .expression_table
                .construction_required_type_reference(argument)
                .is_valid()
        );
    }
    // A contextual production passed to an ordinary callable still
    // needs its authored telescope. Builtins use their own operand
    // rules, so they do not exercise a missing callable signature.
    let literal = program
        .expression_table
        .insert(ExpressionNode::String(b"value".to_vec().into()));
    let operands = program
        .expression_table
        .insert_expression_handles([literal]);
    program
        .expression_table
        .insert(ExpressionNode::Call(Box::new(TableCallExpression {
            target_symbol: contextual,
            arguments: operands,
            ..Default::default()
        })));
    let error = prepare(
        &crate::source_resolved::SymbolResolvedTrees::default(),
        &mut program,
        0,
        0,
        &[],
    )
    .unwrap_err();
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            diagnostics::TypingRefusalKind::NoProductRoute,
        )),
        "{error:?}"
    );
}

#[test]
fn a_named_machine_argument_keeps_its_exact_callable_destination() {
    use crate::source_state::{
        callable_values::RuntimeCallableContract,
        expression::{TableCallExpression, TableNamePath},
        machine::Machine,
        signature::{StateParameter, StateSignature},
        state::State,
    };
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let machines = symbols.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("accept")),
            (SymbolKind::Machine, SymbolNameRef::Static("selected")),
        ],
    );
    let (accept, selected) = (machines.handle_at(0), machines.handle_at(1));
    let accept_children = symbols.insert_children(
        accept,
        [
            (SymbolKind::State, SymbolNameRef::Static("entry")),
            (SymbolKind::State, SymbolNameRef::Static("contract")),
        ],
    );
    let selected_state = symbols
        .insert_children(
            selected,
            [(SymbolKind::State, SymbolNameRef::Static("entry"))],
        )
        .handle_at(0);
    let states = [accept_children.handle_at(0), selected_state];
    let contract_symbol = accept_children.handle_at(1);
    let parameter = symbols
        .insert_children(
            states[0],
            [(SymbolKind::Parameter, SymbolNameRef::Static("step"))],
        )
        .handle_at(0);
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
    let contract = program
        .runtime_callable_contracts
        .insert(RuntimeCallableContract {
            lexical_owner: accept,
            signature: StateSignature {
                symbol: contract_symbol,
                name: "contract".into(),
                return_type: unit,
                ..Default::default()
            },
            ..Default::default()
        });
    let expected = program
        .type_reference_table
        .insert(TypeReferenceNode::Callable { contract });
    let parameters = program.state_parameters.insert_many([StateParameter {
        symbol: parameter,
        name: "step".into(),
        type_reference: expected,
        ..Default::default()
    }]);
    for (position, machine) in [accept, selected].into_iter().enumerate() {
        let state = program.machine_states.insert_many([State {
            symbol: states[position],
            name: "entry".into(),
            parameters: if position == 0 {
                parameters
            } else {
                Default::default()
            },
            return_type: unit,
            ..Default::default()
        }]);
        program.push_machine(Machine {
            symbol: machine,
            name: if position == 0 {
                "accept".into()
            } else {
                "selected".into()
            },
            states: state,
            ..Default::default()
        });
    }
    let mut members = Default::default();
    program
        .expression_table
        .push_name_path_member(&mut members, "selected".into());
    let argument = program
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath {
            members,
            symbol: selected,
            head_symbol: selected,
            ..Default::default()
        }));
    let operands = program
        .expression_table
        .insert_expression_handles([argument]);
    program
        .expression_table
        .insert(ExpressionNode::Call(Box::new(TableCallExpression {
            target_symbol: accept,
            arguments: operands,
            ..Default::default()
        })));
    prepare(
        &crate::source_resolved::SymbolResolvedTrees::default(),
        &mut program,
        0,
        0,
        &[],
    )
    .unwrap();
    let ExpressionNode::MachineValue(value) = program.expression_table.expression(argument) else {
        panic!("named code lost its contextual callable construction");
    };
    assert_eq!(value.type_reference, expected);
    assert_eq!(value.selected.symbol, states[1]);
    assert_eq!(
        program
            .expression_table
            .static_machine_application(value.application)
            .registration_operation,
        selected
    );
    assert_eq!(
        program
            .expression_table
            .construction_required_type_reference(argument),
        expected
    );
    assert_eq!(
        program
            .runtime_callable_contracts
            .get(contract)
            .signature
            .symbol,
        contract_symbol
    );
}

#[test]
fn destination_demand_follows_block_tails_without_recursing() {
    use crate::source_state::expression::TableBlockExpression;

    let mut program = TypedTrees::default();
    let block = |tail| {
        ExpressionNode::Block(TableBlockExpression {
            statements: Default::default(),
            tail,
        })
    };
    let literal = program
        .expression_table
        .insert(ExpressionNode::ArrayLiteral(Default::default()));
    let mut outer = literal;
    for _ in 0..1024 {
        outer = program.expression_table.insert(block(outer));
    }
    assert!(needs_destination(&program, outer));
    *program.expression_table.expression_mut(literal) = block(outer);
    assert!(!needs_destination(&program, outer));
    let stale = ExpressionHandle::from_parts(literal.arena_index(), literal.generation() + 1);
    *program.expression_table.expression_mut(outer) = block(stale);
    assert!(!needs_destination(&program, outer));
}

#[test]
fn receiving_types_keep_constrained_referents_and_slice_descriptors() {
    use crate::source_state::types::FixedArrayLength;

    let mut program = TypedTrees::default();
    let literal = program
        .expression_table
        .insert(ExpressionNode::ArrayLiteral(Default::default()));
    let types = &mut program.type_reference_table;
    let element_type = types.insert(TypeReferenceNode::Unit);
    let array = types.insert(TypeReferenceNode::FixedArray {
        element_type,
        length: FixedArrayLength::Literal(0),
    });
    let slice = types.insert(TypeReferenceNode::Slice { element_type });
    for carrier in [array, slice] {
        let types = &mut program.type_reference_table;
        let referent = types.insert(TypeReferenceNode::Constrained {
            base_type: carrier,
            constraints: Default::default(),
        });
        let reference = types.insert(TypeReferenceNode::Reference {
            referee: referent,
            access: language_core::ReferenceAccess::Mutable,
            lifetime: None,
        });
        let declared = types.insert(TypeReferenceNode::Constrained {
            base_type: reference,
            constraints: Default::default(),
        });
        let receiving = if carrier == slice { declared } else { referent };
        assert_eq!(
            classify_assigned_place_receiving_type(&program, declared, true),
            Some(receiving)
        );
        assert_eq!(
            classify_assigned_place_receiving_type(&program, declared, false),
            Some(declared)
        );
        assert_eq!(
            array_literal_destination(&program, literal, referent),
            Some((carrier, element_type))
        );
        assert_eq!(array_literal_destination(&program, literal, declared), None);
    }
}

#[test]
fn receiving_types_refuse_stale_rows_and_constraint_cycles() {
    let mut program = TypedTrees::default();
    let literal = program
        .expression_table
        .insert(ExpressionNode::ArrayLiteral(Default::default()));
    let types = &mut program.type_reference_table;
    let constrained = |base_type| TypeReferenceNode::Constrained {
        base_type,
        constraints: Default::default(),
    };
    let first = types.insert(constrained(TypeReferenceHandle::invalid()));
    let second = types.insert(constrained(first));
    types.replace_type_reference(first, constrained(second));
    let stale = TypeReferenceHandle::from_parts(first.arena_index(), first.generation() + 1);
    let missing_base = types.insert(constrained(stale));
    let stale_element = types.insert(TypeReferenceNode::Slice {
        element_type: stale,
    });
    let bytes = program
        .expression_table
        .insert(ExpressionNode::String(Default::default()));
    let source = crate::source_resolved::SymbolResolvedTrees::default();
    let owners = CohortOperandOwners::full(&program);
    let mut receiving = DestinationPreparation::new(&source, &owners);
    for destination in [first, missing_base] {
        let error = receiving
            .land_one(&mut program, bytes, destination, SymbolHandle::invalid())
            .unwrap_err();
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::RuntimeCallableInvalid
            ))
        );
    }
    assert!(receiving.mutated_expressions.is_empty());
    assert_eq!(
        array_literal_destination(&program, literal, stale_element),
        None
    );
    for invalid in [first, stale, TypeReferenceHandle::invalid()] {
        let reference = program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: invalid,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: None,
            });
        assert_eq!(
            classify_assigned_place_receiving_type(&program, invalid, true),
            None
        );
        assert_eq!(
            classify_assigned_place_receiving_type(&program, invalid, false),
            None
        );
        assert_eq!(
            classify_assigned_place_receiving_type(&program, reference, true),
            None
        );
        assert_eq!(array_literal_destination(&program, literal, invalid), None);
    }
}

#[test]
fn assignment_receivers_preserve_declared_types_without_inventing_unknown_types() {
    use crate::source_state::{
        data::DataDefinition,
        expression::{TableNamePath, TableStructLiteral},
        machine::Machine,
        signature::StateParameter,
        state::State,
        statement::TableAssignment,
    };
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    let mut symbols = SymbolTableBuilder::default();
    let data = symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static("Record"));
    let owner = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("owner"));
    let state = symbols
        .insert_children(owner, [(SymbolKind::State, SymbolNameRef::Static("entry"))])
        .handles()
        .next()
        .unwrap();
    let formal = symbols
        .insert_children(
            state,
            [(SymbolKind::Parameter, SymbolNameRef::Static("target"))],
        )
        .handles()
        .next()
        .unwrap();
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    program.push_data_definition(DataDefinition {
        symbol: data,
        name: "Record".into(),
        ..Default::default()
    });
    let declared = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: data,
            name: "Record".into(),
        });
    program
        .type_reference_table
        .retain_operand_lifetime_owner(declared, state)
        .expect("the formal's declared type retains its actual state scope");
    let parameters = program.state_parameters.insert_many([StateParameter {
        symbol: formal,
        name: "target".into(),
        type_reference: declared,
        is_mutable: true,
        ..Default::default()
    }]);
    let mut names = Default::default();
    program
        .expression_table
        .push_name_path_member(&mut names, "target".into());
    let target = program
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath {
            members: names,
            head_symbol: formal,
            symbol: formal,
            ..Default::default()
        }));
    let mut missing_names = Default::default();
    program
        .expression_table
        .push_name_path_member(&mut missing_names, "missing".into());
    let missing = program
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath {
            members: missing_names,
            ..Default::default()
        }));
    let mut literal = || {
        program
            .expression_table
            .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                type_symbol: data,
                type_name: "Record".into(),
                ..Default::default()
            }))
    };
    let value = literal();
    let unknown_value = literal();
    let body = program.statement_table.insert_statements([
        StatementNode::Assignment(TableAssignment { target, value }),
        StatementNode::Assignment(TableAssignment {
            target: missing,
            value: unknown_value,
        }),
    ]);
    let states = program.machine_states.insert_many([State {
        symbol: state,
        name: "entry".into(),
        parameters,
        statement_nodes: body,
        ..Default::default()
    }]);
    program.push_machine(Machine {
        symbol: owner,
        name: "owner".into(),
        states,
        ..Default::default()
    });

    prepare(
        &crate::source_resolved::SymbolResolvedTrees::default(),
        &mut program,
        0,
        0,
        &[],
    )
    .expect("retaining source destinations grants no assignment verdict");
    let statements = program.statement_table.statements(body);
    let StatementNode::Assignment(known) = statements[0] else {
        panic!("known assignment changed kind");
    };
    let StatementNode::Assignment(unknown) = statements[1] else {
        panic!("unknown assignment changed kind");
    };
    assert_eq!((known.target, known.value), (target, value));
    assert_eq!(
        crate::types::typing_queries::declared_place_type(
            &program,
            &program.machine_states(&program.machines()[0])[0],
            target
        )
        .unwrap(),
        declared
    );
    assert_eq!((unknown.target, unknown.value), (missing, unknown_value));
    assert!(
        !program
            .expression_table
            .construction_required_type_reference(unknown.value)
            .is_valid(),
        "an unresolved destination must not invent its constructor application"
    );
    assert_eq!(
        program
            .deferred_refusal(owner)
            .map(|refusal| refusal.request),
        Some(crate::source_state::deferred_refusals::DeferredRequest::AssignmentLiteralDestination),
        "the unresolved destination remains its owner's unserved request"
    );
    let ExpressionNode::StructLiteral(literal) = program.expression_table.expression(value) else {
        panic!("source constructor changed kind");
    };
    assert_eq!(literal.application_type, declared);
    assert_eq!(
        program
            .type_reference_table
            .operand_lifetime_owner(literal.application_type),
        state,
        "constructor landing preserves the supplying formal's lifetime scope"
    );
    assert_eq!(
        program
            .expression_table
            .construction_required_type_reference(value),
        declared
    );
}

#[test]
fn an_assigned_literal_lands_on_its_binding_or_refuses_its_own_machine() {
    use crate::source_state::deferred_refusals::DeferredRequest;
    use crate::source_state::expression::{TableNamePath, TableStructLiteral};
    use crate::source_state::machine::{Machine, MachineBodyStatus};
    use crate::source_state::statement::{TableAssignment, TableLocalData};
    use crate::source_state::{
        data::{DataDefinition, DataField, DataMember},
        state::State,
    };
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = symbols.insert_children(
        root,
        [
            (SymbolKind::Data, SymbolNameRef::Static("Record")),
            (SymbolKind::Machine, SymbolNameRef::Static("writer")),
        ],
    );
    let (data, writer) = (declarations.handle_at(0), declarations.handle_at(1));
    let field = symbols
        .insert_children(
            data,
            [(SymbolKind::Field, SymbolNameRef::Static("reference"))],
        )
        .handle_at(0);
    let inner = symbols.insert_children(
        writer,
        [
            (SymbolKind::State, SymbolNameRef::Static("run")),
            (SymbolKind::Local, SymbolNameRef::Static("owned")),
            (SymbolKind::Local, SymbolNameRef::Static("borrowed")),
        ],
    );
    let [state, owned, borrowed] = [0, 1, 2].map(|position| inner.handle_at(position));
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let record = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: data,
            name: "Record".into(),
        });
    let reference = program
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: record,
            access: language_core::ReferenceAccess::Mutable,
            lifetime: None,
        });
    let members = program
        .data_members
        .insert_many([DataMember::Field(DataField {
            symbol: field,
            name: "reference".into(),
            type_reference: reference,
            ..Default::default()
        })]);
    program.push_data_definition(DataDefinition {
        symbol: data,
        name: "Record".into(),
        members,
        ..Default::default()
    });
    let name = |program: &mut TypedTrees, symbol, spelled: &[&'static str]| {
        let mut members = Default::default();
        for member in spelled {
            program.expression_table.push_name_path_member(
                &mut members,
                crate::source_state::name::Identifier::generated(*member),
            );
        }
        program
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members,
                symbol,
                head_symbol: symbol,
                ..Default::default()
            }))
    };
    let literal = |program: &mut TypedTrees| {
        program
            .expression_table
            .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                type_symbol: data,
                type_name: "Record".into(),
                ..Default::default()
            }))
    };
    let local = |symbol, type_reference| {
        StatementNode::LocalData(TableLocalData {
            symbol,
            type_reference,
            ..Default::default()
        })
    };
    let target = name(&mut program, owned, &["owned"]);
    let value = literal(&mut program);
    let statement_nodes = program.statement_table.insert_statements([
        local(owned, record),
        local(borrowed, reference),
        StatementNode::Assignment(TableAssignment { target, value }),
    ]);
    let states = program.machine_states.insert_many([State {
        symbol: state,
        statement_nodes,
        ..Default::default()
    }]);
    program.push_machine(Machine {
        symbol: writer,
        states,
        body_is_present: true,
        body_status: MachineBodyStatus::Complete,
        ..Default::default()
    });

    // Both the owned binding and the reference's referent receive a
    // Record. Landing retains the writer's lifetime scope on the
    // literal's own type occurrence.
    for place in [target, name(&mut program, borrowed, &["borrowed"])] {
        let mut landed = program.clone();
        let handle = statement_nodes.handles().next_back().unwrap();
        {
            let mut stmt = landed.statement_table.statement_mut(handle);
            let StatementNode::Assignment(assignment) = &mut *stmt else {
                panic!("assignment")
            };
            assignment.target = place;
        }
        prepare(
            &crate::source_resolved::SymbolResolvedTrees::default(),
            &mut landed,
            0,
            0,
            &[],
        )
        .unwrap();
        assert!(landed.deferred_refusals.is_empty());
        let required = landed
            .expression_table
            .construction_required_type_reference(value);
        assert!(required.is_valid());
        assert_eq!(
            landed.type_reference_table.type_reference(required),
            landed.type_reference_table.type_reference(record)
        );
        assert_eq!(
            landed.type_reference_table.operand_lifetime_owner(required),
            writer
        );
    }

    // A field holding a reference receives that descriptor, rather
    // than a Record written through it. The plain binding above is
    // the operation that crosses the reference.
    let field = name(&mut program, owned, &["owned", "reference"]);
    assert_eq!(
        assigned_place_type(
            &program,
            &program.machine_states(&program.machines()[0])[0],
            field
        ),
        Some(reference)
    );

    // An unknown field still has no receiving type. Refuse only
    // the declaration holding that assignment.
    let place = name(&mut program, owned, &["owned", "field"]);
    let mut unlanded = program.clone();
    let handle = statement_nodes.handles().next_back().unwrap();
    {
        let mut stmt = unlanded.statement_table.statement_mut(handle);
        let StatementNode::Assignment(assignment) = &mut *stmt else {
            panic!("assignment")
        };
        assignment.target = place;
    }
    prepare(
        &crate::source_resolved::SymbolResolvedTrees::default(),
        &mut unlanded,
        0,
        0,
        &[],
    )
    .unwrap();
    assert_eq!(
        unlanded
            .deferred_refusal(writer)
            .map(|refusal| refusal.request),
        Some(DeferredRequest::AssignmentLiteralDestination)
    );
    assert!(
        !unlanded
            .expression_table
            .construction_required_type_reference(value)
            .is_valid()
    );
}

#[test]
fn a_constructor_with_an_unselected_field_refuses_its_own_machine() {
    use crate::source_state::data::{DataDefinition, DataField, DataMember};
    use crate::source_state::deferred_refusals::DeferredRequest;
    use crate::source_state::expression::{TableStructLiteral, TableStructLiteralField};
    use crate::source_state::machine::{Machine, MachineBodyStatus};
    use crate::source_state::state::State;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = symbols.insert_children(
        root,
        [
            (SymbolKind::Data, SymbolNameRef::Static("Record")),
            (SymbolKind::Data, SymbolNameRef::Static("Other")),
            (SymbolKind::Machine, SymbolNameRef::Static("builder")),
        ],
    );
    let [record, other, builder] = [0, 1, 2].map(|position| declarations.handle_at(position));
    let [own_field, foreign_field] = [record, other].map(|data| {
        symbols
            .insert_children(data, [(SymbolKind::Field, SymbolNameRef::Static("a"))])
            .handle_at(0)
    });
    let state = symbols
        .insert_children(builder, [(SymbolKind::State, SymbolNameRef::Static("run"))])
        .handle_at(0);
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    for (symbol, name, field) in [
        (record, "Record", own_field),
        (other, "Other", foreign_field),
    ] {
        let members = program
            .tables
            .data_members
            .insert_many([DataMember::Field(DataField {
                symbol: field,
                name: "a".into(),
                ..Default::default()
            })]);
        program.push_data_definition(DataDefinition {
            symbol,
            name: name.into(),
            members,
            ..Default::default()
        });
    }
    let payload = program
        .expression_table
        .insert(ExpressionNode::Boolean(true));
    let constructor = |program: &mut TypedTrees, field_symbol| {
        let fields = program
            .expression_table
            .insert_struct_fields([TableStructLiteralField {
                name: "a".into(),
                field_symbol,
                value: payload,
            }]);
        program
            .expression_table
            .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                type_symbol: record,
                type_name: "Record".into(),
                fields,
                ..Default::default()
            }))
    };
    let build = |program: &TypedTrees, field_symbol| {
        let mut program = program.clone();
        let value = constructor(&mut program, field_symbol);
        let statement_nodes = program
            .statement_table
            .insert_statements([StatementNode::Expression(value)]);
        let states = program.machine_states.insert_many([State {
            symbol: state,
            statement_nodes,
            ..Default::default()
        }]);
        program.push_machine(Machine {
            symbol: builder,
            states,
            body_is_present: true,
            body_status: MachineBodyStatus::Complete,
            ..Default::default()
        });
        prepare(
            &crate::source_resolved::SymbolResolvedTrees::default(),
            &mut program,
            0,
            0,
            &[],
        )
        .unwrap();
        program
    };
    // `Record { a: true }` names a field of the record it builds.
    assert!(build(&program, own_field).deferred_refusals.is_empty());
    // The twin names a field typing cannot place in that record. The
    // machine holding the constructor is refused, not the program.
    let refused = build(&program, foreign_field);
    assert_eq!(
        refused
            .deferred_refusal(builder)
            .map(|refusal| refusal.request),
        Some(DeferredRequest::ConstructorFieldSelection)
    );
    assert_eq!(refused.deferred_refusals.len(), 1);
}

#[test]
fn a_call_typing_cannot_build_an_argument_for_refuses_its_own_machine() {
    use crate::source_state::expression::TableCallExpression;
    use crate::source_state::machine::{Machine, MachineBodyStatus};
    use crate::source_state::mathematical::MathematicalDefinition;
    use crate::source_state::state::State;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = symbols.insert_children(
        root,
        crate::source_symbols::builtin_type_symbols()
            .into_iter()
            .chain(crate::source_symbols::builtin_function_symbols())
            .chain([
                (SymbolKind::Machine, SymbolNameRef::Static("caller")),
                (SymbolKind::Machine, SymbolNameRef::Static("callee")),
                (SymbolKind::Machine, SymbolNameRef::Static("bystander")),
                (
                    SymbolKind::MathematicalDefinition,
                    SymbolNameRef::Static("measure"),
                ),
                (SymbolKind::Module, SymbolNameRef::Static("foreign")),
            ]),
    );
    let offset = symbols::BUILTIN_TYPE_COUNT + symbols::BuiltinFunction::COUNT;
    let [caller, callee, bystander, measure, foreign] = [0, 1, 2, 3, 4]
        .map(|position| declarations.handle_at(u32::try_from(offset + position).unwrap()));
    let same_spelling = symbols
        .insert_children(
            foreign,
            [(SymbolKind::Machine, SymbolNameRef::Static("embed"))],
        )
        .start();
    let [run, entry, idle] =
        [(caller, "run"), (callee, "entry"), (bystander, "idle")].map(|(machine, name)| {
            symbols
                .insert_children(machine, [(SymbolKind::State, SymbolNameRef::Static(name))])
                .handle_at(0)
        });
    let mut base = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    base.push_mathematical_definition(MathematicalDefinition {
        symbol: measure,
        ..Default::default()
    });
    let idle_states = base.machine_states.insert_many([State {
        symbol: idle,
        ..Default::default()
    }]);
    base.push_machine(Machine {
        symbol: bystander,
        states: idle_states,
        body_is_present: true,
        body_status: MachineBodyStatus::Complete,
        ..Default::default()
    });

    // `caller` evaluates `target(argument)`; `callee` has its entry
    // state only when `callee_has_state`.
    let build = |target: SymbolHandle, argument: ExpressionNode, callee_has_state| {
        let mut program = base.clone();
        let argument = program.expression_table.insert(argument);
        let arguments = program
            .expression_table
            .insert_expression_handles([argument]);
        let call = program
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                authored_operator: None,
                runtime_call: None,
                authored_call_selection: None,
                authored_call_binding: None,
                build_selection: Default::default(),
                authored_machine_application: Default::default(),
                exact_coercion_target: Default::default(),
                requirement_application: Default::default(),
                receiver: Default::default(),
                target_symbol: target,
                static_machine_parameter: Default::default(),
                callback_result_relation: Default::default(),
                target: Default::default(),
                static_requirement_dispatch: None,
                machine_arguments: Box::default(),
                quotient_operation: None,
                private_layout_operation: None,
                installed_interrupt_operation: None,
                layout_query: None,
                native_code_layout: None,
                arguments,
                evidence_arguments: Box::default(),
                operational_acknowledgement: Default::default(),
            })));
        let statement_nodes = program
            .statement_table
            .insert_statements([StatementNode::Expression(call)]);
        let states = program.machine_states.insert_many([State {
            symbol: run,
            statement_nodes,
            ..Default::default()
        }]);
        program.push_machine(Machine {
            symbol: caller,
            states,
            body_is_present: true,
            body_status: MachineBodyStatus::Complete,
            ..Default::default()
        });
        let callee_states = if callee_has_state {
            program.machine_states.insert_many([State {
                symbol: entry,
                ..Default::default()
            }])
        } else {
            Default::default()
        };
        program.push_machine(Machine {
            symbol: callee,
            states: callee_states,
            body_is_present: true,
            body_status: MachineBodyStatus::Complete,
            ..Default::default()
        });
        prepare(
            &crate::source_resolved::SymbolResolvedTrees::default(),
            &mut program,
            0,
            0,
            &[],
        )
        .expect("an unlanded argument refuses its declaration, not the program");
        program
    };
    let array = || ExpressionNode::ArrayLiteral(Default::default());
    // This pass does not invent a machine signature for a compiler
    // operation. Its own reader still decides operand type and arity;
    // an ordinary callee without a state remains refused below.
    let embed = base
        .symbols
        .builtin_function_symbol(symbols::BuiltinFunction::IntegerEmbed)
        .unwrap();
    assert!(build(embed, array(), false).deferred_refusals.is_empty());
    assert_eq!(
        build(same_spelling, array(), false)
            .deferred_refusal(caller)
            .map(|refusal| refusal.request),
        Some(DeferredRequest::CallParameterSelection),
        "a same-spelled ordinary declaration still needs its actual parameters",
    );

    // The callee's entry state selects its parameters: nothing is
    // deferred. The twin's callee has no state to select them from,
    // so the machine holding the call carries the refusal and no
    // other declaration does.
    assert!(build(callee, array(), true).deferred_refusals.is_empty());
    let unselected = build(callee, array(), false);
    assert_eq!(
        unselected
            .deferred_refusal(caller)
            .map(|refusal| refusal.request),
        Some(DeferredRequest::CallParameterSelection)
    );
    assert_eq!(unselected.deferred_refusals.len(), 1);
    assert!(unselected.deferred_refusal(bystander).is_none());

    // A mathematical call with a scalar argument needs no receiving
    // type; the twin passes an array literal, which no pass builds
    // at a mathematical parameter.
    assert!(
        build(measure, ExpressionNode::Boolean(true), true)
            .deferred_refusals
            .is_empty()
    );
    let mathematical = build(measure, array(), true);
    assert_eq!(
        mathematical
            .deferred_refusal(caller)
            .map(|refusal| refusal.request),
        Some(DeferredRequest::MathematicalCallDestination)
    );
    assert_eq!(mathematical.deferred_refusals.len(), 1);
}

#[test]
fn pending_call_result_context_waits_for_the_actual_receiving_type() {
    use crate::source_state::deferred_refusals::DeferredRequest;
    let mut program = crate::qualified_operator_home_tests::checked(&[
            (
                "kit/only.omg",
                "use {omega}/language/core/numeric/numeric_policy.omg; public machine only() -> u32 in |numeric_policy|::Saturating { 0u32 }",
            ),
            (
                "client.omg",
                "use {omega}/language/core/numeric/numeric_policy.omg; use kit/only.omg as kit; machine pending() { let selected: u32 in |numeric_policy|::Saturating = |kit|::only(); }",
            ),
        ]).unwrap();
    let (value, target) = program
        .expression_table
        .expression_entries()
        .find_map(|(value, node)| {
            let ExpressionNode::Call(call) = node else {
                return None;
            };
            call.target
                .as_str()
                .ends_with("only")
                .then_some((value, call.target_symbol))
        })
        .unwrap();
    let machine = program.machine_by_own_or_state_symbol(target).unwrap();
    let expected = program.machine_states(machine)[0].return_type;
    let owner = program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "pending")
        .unwrap()
        .symbol;
    let source = crate::source_resolved::SymbolResolvedTrees::default();
    assert_eq!(
        program.normalized_result_dispatch_set(expected).identity(),
        "declared:declared-domain(name(nominal\\(toolchain-owner\\,path\\(Saturating\\)\\)),named(name(u32)))"
    );
    let mut absent = program.clone();
    let absent_owners = crate::expressions::operand_owners::CohortOperandOwners::full(&absent);
    let mut absent_context = DestinationPreparation::new(&source, &absent_owners);
    absent_context
        .complete_unreceived_calls(&mut absent, &[value])
        .unwrap();
    assert!(
        absent
            .deferred_refusals
            .iter()
            .any(|row| row.request == DeferredRequest::CallResultDomainMismatch),
        "call {:?}; selected {:?}; owners {:?}",
        program.expression_table.call_node(value),
        program.symbols.get(target),
        crate::source_state::references::collect_program_operand_owners(&program)
            .expression_owners(value)
            .collect::<Vec<_>>()
    );
    let owners = crate::expressions::operand_owners::CohortOperandOwners::full(&program);
    let mut receiving = DestinationPreparation::new(&source, &owners);
    receiving.mark_pending(&program, &[value]);
    receiving
        .complete_unreceived_calls(&mut program, &[value])
        .unwrap();
    receiving
        .land_one(&mut program, value, expected, owner)
        .unwrap();
    assert!(
        !program
            .deferred_refusals
            .iter()
            .any(|row| row.request == DeferredRequest::CallResultDomainMismatch)
    );
}

#[test]
fn deferred_destinations_do_not_complete_or_hide_expression_identity() {
    use crate::source_state::{data::DataDefinition, expression::TableStructLiteral};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    let mut symbols = SymbolTableBuilder::default();
    let data = symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static("Record"));
    let owner = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("owner"));
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    program.push_data_definition(DataDefinition {
        symbol: data,
        name: "Record".into(),
        ..Default::default()
    });
    let value = program
        .expression_table
        .insert(ExpressionNode::StructLiteral(TableStructLiteral {
            type_symbol: data,
            type_name: "Record".into(),
            ..Default::default()
        }));
    let unrelated = program.type_reference_table.insert(TypeReferenceNode::Unit);
    let exact = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: data,
            name: "Record".into(),
        });
    let source = crate::source_resolved::SymbolResolvedTrees::default();
    let owners = crate::expressions::operand_owners::CohortOperandOwners::full(&program);
    let mut receiving = DestinationPreparation::new(&source, &owners);
    assert!(
        !receiving
            .land_one(&mut program, value, unrelated, owner,)
            .unwrap()
    );
    assert!(
        receiving.contexts.is_empty(),
        "a deferred constructor stays eligible for the census"
    );
    assert!(
        receiving
            .land_one(&mut program, value, exact, owner,)
            .unwrap()
    );
    assert!(
        receiving
            .land_one(&mut program, value, exact, owner,)
            .unwrap()
    );
    assert_eq!(
        receiving.contexts.get(value).unwrap().known,
        [(exact, owner)]
    );
    assert!(
        receiving
            .land_one(&mut program, value, exact, data,)
            .unwrap()
    );
    assert_eq!(
        receiving.contexts.get(value).unwrap().known,
        [(exact, owner), (exact, data)]
    );

    let stale = ExpressionHandle::from_parts(value.arena_index(), value.generation() + 1);
    let error = receiving
        .land_one(&mut program, stale, exact, owner)
        .unwrap_err();
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            diagnostics::TypingRefusalKind::TypingStateDefect,
        )),
        "{error:?}"
    );
    let stale_type = TypeReferenceHandle::from_parts(exact.arena_index(), exact.generation() + 1);
    let error = receiving
        .land_one(&mut program, value, stale_type, owner)
        .unwrap_err();
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            diagnostics::TypingRefusalKind::TypingStateDefect,
        )),
        "{error:?}"
    );
}

#[test]
fn unreceived_domain_cast_selects_call_result_domains() {
    use crate::source_state::deferred_refusals::DeferredRequest;

    let with_removal = crate::qualified_operator_home_tests::checked(&[(
        "main.omg",
        "domain u32::Tag requires self == 0;\n\
         machine tagged() -> u32 in Tag { 0u32 as +Tag }\n\
         machine check() -> bool { (tagged() as -Tag) == 0u32 }\n",
    )])
    .unwrap();
    assert!(
        !with_removal
            .deferred_refusals
            .iter()
            .any(|row| row.request == DeferredRequest::CallResultDomainMismatch),
        "unexpected refusal: {:?}",
        with_removal.deferred_refusals
    );

    let overloaded = crate::qualified_operator_home_tests::checked(&[(
        "main.omg",
        "domain u32::Tag requires self == 0;\n\
         machine pick() -> u32 { 1u32 }\n\
         machine pick() -> u32 in Tag { 0u32 as +Tag }\n\
         machine check() -> bool { (pick() as -Tag) == 0u32 }\n",
    )])
    .unwrap();
    assert!(
        !overloaded
            .deferred_refusals
            .iter()
            .any(|row| row.request == DeferredRequest::CallResultDomainMismatch),
        "unexpected refusal: {:?}",
        overloaded.deferred_refusals
    );
    let selected_target = overloaded
        .expression_table
        .expression_entries()
        .find_map(|(_, node)| match node {
            ExpressionNode::Call(call) if call.target.as_str() == "pick" => {
                Some(call.target_symbol)
            }
            _ => None,
        })
        .unwrap();
    let selected_machine = overloaded
        .machine_by_own_or_state_symbol(selected_target)
        .unwrap();
    let selected_return = overloaded.machine_states(selected_machine)[0].return_type;
    assert!(
        overloaded
            .normalized_result_dispatch_set(selected_return)
            .identity()
            .ends_with("::Tag"),
        "expected Tag overload, got {}",
        overloaded
            .normalized_result_dispatch_set(selected_return)
            .identity()
    );

    let without_cast = crate::qualified_operator_home_tests::checked(&[(
        "main.omg",
        "domain u32::Tag requires self == 0;\n\
         machine tagged() -> u32 in Tag { 0u32 as +Tag }\n\
         machine check() { _ = tagged(); }\n",
    )])
    .unwrap();
    assert!(
        without_cast
            .deferred_refusals
            .iter()
            .any(|row| row.request == DeferredRequest::CallResultDomainMismatch),
        "bare unreceived call with result domain must still refuse"
    );

    let missing_removal = crate::qualified_operator_home_tests::checked(&[(
        "main.omg",
        "domain u32::Tag requires self == 0;\n\
         domain u32::Other requires self == 0;\n\
         machine tagged() -> u32 in Tag { 0u32 as +Tag }\n\
         machine check() -> bool { (tagged() as +Other) == 0u32 }\n",
    )]);
    assert!(
        missing_removal.is_err()
            || missing_removal
                .as_ref()
                .unwrap()
                .deferred_refusals
                .iter()
                .any(|row| row.request == DeferredRequest::CallResultDomainMismatch),
        "domain cast omitting -Tag/=Tag must still refuse"
    );
}

#[test]
fn sparse_expression_table_scales_with_touched_entries_across_spill() {
    let mut table = SparseExpressionTable::<u32>::default();
    assert!(table.is_empty());

    let high_base = 120_000u32;
    for offset in 0..64u32 {
        let handle = ExpressionHandle::from_arena_index(high_base + offset * 7);
        table.insert(handle, offset * 10);
    }
    // Re-inserting an existing key updates in place without growing storage.
    let updated = ExpressionHandle::from_arena_index(high_base + 5 * 7);
    table.insert(updated, 999);
    *table.entry_or_default(ExpressionHandle::from_arena_index(high_base + 100 * 7)) = 42;

    assert_eq!(table.entries.len(), 65);
    assert!(
        table.buckets.len() <= 256,
        "buckets must scale with touched entries, not highest arena index: {}",
        table.buckets.len()
    );
    for offset in 0..64u32 {
        let handle = ExpressionHandle::from_arena_index(high_base + offset * 7);
        let expected = if offset == 5 { 999 } else { offset * 10 };
        assert_eq!(table.get(handle), Some(&expected));
    }
    assert_eq!(
        table.get(ExpressionHandle::from_arena_index(high_base + 100 * 7)),
        Some(&42)
    );
    assert_eq!(
        table.get(ExpressionHandle::from_arena_index(high_base + 1)),
        None
    );
}
