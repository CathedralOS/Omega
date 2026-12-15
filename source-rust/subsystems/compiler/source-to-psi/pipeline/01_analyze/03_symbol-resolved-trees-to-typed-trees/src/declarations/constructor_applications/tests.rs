use super::*;
use crate::qualified_operator_home_tests::checked;
use crate::source_selections::AuthoredDeclarationSelectionOccurrenceId;
use crate::source_state::statement::{StatementNode, TransitionTargetNode};

/// `path[0..0]` on a `Marked` slice view selects the `[..]` declared over
/// that exact type, so typing replaces the range with a call of
/// `alternative` over the collection and both endpoints, and no builtin
/// range meaning remains for that occurrence.
#[test]
fn a_declared_qualified_range_keeps_its_exact_operand_selection() {
    let program = checked(&[(
        "main.omg",
        r#"
            domain [u8]::Marked;
            machine [..] alternative(path: @[u8] in Marked, start: u64, end: u64) -> @[u8] {
                "selected"
            }
            machine build_entry(path: @[u8] in Marked) {
                let prefix: @[u8] = path[0..0];
            }
        "#,
    )])
    .unwrap();
    assert!(
        !program
            .expression_table
            .expression_entries()
            .any(|(_, node)| matches!(node, ExpressionNode::Indexed(_)))
    );
    let calls = program
        .expression_table
        .expression_entries()
        .filter_map(|(_, node)| match node {
            ExpressionNode::Call(call) => Some(call),
            _ => None,
        })
        .filter(|call| {
            program
                .machine_by_symbol(call.target_symbol)
                .is_some_and(|machine| machine.name.as_str() == "alternative")
        })
        .collect::<Vec<_>>();
    let [call] = calls[..] else {
        panic!("the range is one call of `alternative`: {calls:?}")
    };
    let arguments = program.expression_table.expression_handles(call.arguments);
    let written = arguments
        .iter()
        .map(|argument| program.expression_table.display_name(*argument))
        .collect::<Vec<_>>();
    assert_eq!(written, ["path", "0", "0"]);
}

#[test]
fn indexed_operands_keep_qualified_field_and_borrowed_formal_types() {
    let program = checked(&[(
        "main.omg",
        r#"
            domain [u8; 4]::Marked;
            data Buffer { storage: [u8; 4] in Marked; }
            machine ranged(buffer: @Buffer) {
                let view: @[u8] = @buffer.storage[..];
            }
            machine indexed(buffer: @Buffer) -> u8 { buffer.storage[0u64] }
            machine direct(items: @mutable [u8; 4] in Marked) {
                let view: @[u8] = @items[..];
            }
        "#,
    )])
    .unwrap();
    let owners = crate::expressions::operand_owners::CohortOperandOwners::full(&program);
    let buffer = program
        .data_definitions()
        .iter()
        .find(|data| data.name.as_str() == "Buffer")
        .unwrap();
    let field = program
        .data_members(buffer)
        .iter()
        .filter_map(crate::source_state::data::DataMember::as_field)
        .next()
        .unwrap();
    let mut observed = Vec::new();
    for (expression, node) in program.expression_table.expression_entries() {
        let ExpressionNode::Indexed(indexed) = node else {
            continue;
        };
        let owner = expression_owner(&program, &owners, expression).unwrap();
        let declaration = program
            .machine_by_symbol(owner)
            .or_else(|| program.machine_holding_state(owner))
            .unwrap();
        let actual = program
            .expression_table
            .constructed_value_type_reference(indexed.collection);
        assert!(
            program.type_reference_table.contains_type_reference(actual),
            "the actual indexed operand retains a declared reference"
        );
        if declaration.name.as_str() == "direct" {
            let state = program.machine_states(declaration).first().unwrap();
            let expected = program.state_parameters(state)[0].type_reference;
            assert_eq!(
                actual, expected,
                "a borrowed formal keeps its original full reference"
            );
            assert!(matches!(
                program.type_reference_table.type_reference(actual),
                TypeReferenceNode::Reference {
                    access: language_core::ReferenceAccess::Mutable,
                    ..
                }
            ));
        } else {
            assert_eq!(
                program.normalized_type_identity(actual),
                program.normalized_type_identity(field.type_reference)
            );
            assert!(
                matches!(
                    program.type_reference_table.type_reference(actual),
                    TypeReferenceNode::Constrained { .. }
                ),
                "the field's Marked domain remains in operator lookup"
            );
        }
        observed.push(declaration.name.as_str());
    }
    observed.sort_unstable();
    assert_eq!(observed, ["direct", "indexed", "ranged"]);
}

#[test]
fn indexed_operands_keep_applied_field_carriers_distinct() {
    use crate::source_state::types::PrimitiveType;
    let program = checked(&[(
        "main.omg",
        r#"
            data Buffer<T> { storage: [T; 4]; }
            machine bytes(buffer: @Buffer<u8>) -> u8 { buffer.storage[0u64] }
            machine words(buffer: @Buffer<u16>) -> u16 { buffer.storage[0u64] }
        "#,
    )])
    .unwrap();
    let owners = crate::expressions::operand_owners::CohortOperandOwners::full(&program);
    let mut observed = Vec::new();
    for (expression, node) in program.expression_table.expression_entries() {
        let ExpressionNode::Indexed(indexed) = node else {
            continue;
        };
        let owner = expression_owner(&program, &owners, expression).unwrap();
        let declaration = program
            .machine_by_symbol(owner)
            .or_else(|| program.machine_holding_state(owner))
            .unwrap();
        let state = program.machine_states(declaration).first().unwrap();
        let parameter = program.state_parameters(state)[0].type_reference;
        let data = program
            .closed_data_field_definition(
                program
                    .type_reference_table
                    .peeled_type_reference(parameter),
            )
            .unwrap();
        let field = program
            .data_members(data)
            .iter()
            .filter_map(crate::source_state::data::DataMember::as_field)
            .next()
            .unwrap();
        let expected =
            crate::source_state::type_system::source_projections::SourceTypeCursor::new(parameter)
                .field(&program, field.symbol)
                .unwrap();
        let actual = program
            .expression_table
            .constructed_value_type_reference(indexed.collection);
        assert!(program.type_reference_table.contains_type_reference(actual));
        assert_eq!(
            program.normalized_type_identity(actual),
            program.normalized_type_identity(expected),
            "the actual source field application supplies its retained type"
        );
        let TypeReferenceNode::FixedArray { element_type, .. } =
            program.type_reference_table.type_reference(actual)
        else {
            panic!("a closed applied fixed array")
        };
        let wanted = if declaration.name.as_str() == "bytes" {
            PrimitiveType::U8
        } else {
            PrimitiveType::Integer(
                numerics::integer_carrier::FixedInteger::new(
                    numerics::integer_carrier::IntegerSign::Unsigned,
                    16,
                )
                .unwrap(),
            )
        };
        assert_eq!(
            program.primitive_type_reference(*element_type),
            Some(wanted)
        );
        observed.push(declaration.name.as_str());
    }
    observed.sort_unstable();
    assert_eq!(observed, ["bytes", "words"]);
}

#[test]
fn recasts_retain_their_written_reference_type_and_lifetime_owner() {
    let program = checked(&[(
        "main.omg",
        "machine observe(items: @[u32]) { let bytes: @[u8] = items as @[u8]; }",
    )])
    .expect("a recast has an exact written destination");
    let (expression, cast) = program
        .expression_table
        .expression_entries()
        .find_map(|(expression, node)| match node {
            ExpressionNode::Cast(cast) if cast.form.is_recast() => Some((expression, cast)),
            _ => None,
        })
        .unwrap();
    let reference = program
        .expression_table
        .constructed_value_type_reference(expression);
    assert!(matches!(
        program.type_reference_table.type_reference(reference),
        TypeReferenceNode::Reference {
            referee,
            access: language_core::ReferenceAccess::Shared,
            ..
        } if *referee == cast.target_type
    ));
    let owner = program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "observe")
        .unwrap()
        .symbol;
    assert_eq!(
        program
            .type_reference_table
            .operand_lifetime_owner(reference),
        owner
    );
}

#[test]
fn a_bodyless_call_infers_its_header_without_inventing_an_unused_argument() {
    let source = r#"
            boundary machine exchange<Field, Value>(field: @mutable Field) -> Value;
            machine caller(field: @mutable u8) -> u32 {
                let value: u32 = exchange(field);
                value
            }
        "#;
    let arguments = |text: &str| {
        let program = checked(&[("main.omg", text)]).unwrap();
        let call = program
            .expression_table
            .expression_entries()
            .find_map(|(_, node)| match node {
                ExpressionNode::Call(call) if call.target.as_str() == "exchange" => Some(call),
                _ => None,
            })
            .unwrap();
        program
            .expression_table
            .static_machine_application_arguments(call.authored_machine_application)
            .iter()
            .map(|argument| program.display_type_reference(argument.type_reference))
            .collect::<Vec<_>>()
    };
    assert_eq!(arguments(source), ["u8", "u32"]);
    let missing = source.replace("exchange<Field, Value>", "exchange<Field, Value, Missing>");
    assert!(arguments(&missing).is_empty());
}

#[test]
fn ordinary_call_infers_the_type_of_an_indexed_operand() {
    let source = r#"
            data Pair { words: [u16; 2]; }
            data Lookup { answer: bool; }
            machine [] at(table: @Lookup, index: u64) -> bool { table.answer }
            data Table<T [copy]> { value: T; }
            machine [] read<T [copy]>(table: @Table<T>, index: u64) -> T { table.value }
            data Page<const N: u64> { items: [u16; N]; }
            machine [] words<const N: u64>(page: @Page<N>, index: u64) -> [u16; N] { page.items }
            machine take<T>(value: T) {}
            machine use_indices(pair: Pair, table: Lookup, other: Table<i8>, page: Page<2>, index: u64) {
                take(pair.words[0]);
                take(pair.words[index]);
                take(table[index]);
                take(other[index]);
                take(page[index]);
            }
        "#;
    let program = checked(&[("main.omg", source)]).unwrap();
    let machine = program
        .machines()
        .iter()
        .find(|m| m.name.as_str() == "use_indices")
        .unwrap();
    let state = &program.machine_states(machine)[0];
    let mut types = Vec::new();
    for statement in program.statement_table.statements(state.statement_nodes) {
        if let StatementNode::Call(call) = statement {
            let arguments = program
                .expression_table
                .static_machine_application_arguments(call.authored_machine_application);
            let [element] = arguments else {
                panic!("expected one inferred argument, got {arguments:?}")
            };
            types.push(program.display_type_reference(element.type_reference));
        }
    }
    assert_eq!(types, ["u16", "u16", "bool", "i8", "[u16; 2]"]);

    let conflicting = source
        .replace(
            "machine take<T>",
            "machine both<T>(left: T, right: T) {} machine take<T>",
        )
        .replace("take(table[index]);", "both(pair.words[0], table[index]);");
    assert!(
        checked(&[("main.omg", &conflicting)])
            .unwrap_err()
            .contains("conflicting generic arguments")
    );
}

#[test]
fn ordinary_call_inference_completes_the_existing_application() {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/generics/run/inferred_static_call_types/main.omg"
    ));
    let program = checked(&[("main.omg", source)]).expect("the fixture types");
    let expressions = &program.expression_table;
    let mut completed = 0;
    for (_, node) in expressions.expression_entries() {
        let ExpressionNode::Call(call) = node else {
            continue;
        };
        let [written] = call.machine_arguments.as_ref() else {
            continue;
        };
        if call.target.as_str() != "apply" {
            continue;
        }
        let [selected, inferred] =
            expressions.static_machine_application_arguments(call.authored_machine_application)
        else {
            panic!("the source application needs the written callback and its inferred type");
        };
        assert_eq!(selected, written);
        let inferred_type = program
            .type_reference_table
            .type_reference(inferred.type_reference);
        assert!(matches!(
            inferred_type,
            TypeReferenceNode::Named { symbol, .. }
                if program.symbols.builtin_type_atom(*symbol) == Some(BuiltinTypeAtom::Bool)
        ));
        completed += 1;
    }
    assert!(completed >= 3, "constant and runtime applications");
}

#[test]
fn a_requirement_call_keeps_its_explicit_count_and_infers_the_element_type() {
    let source = r#"
            boundary trait Bytes {
                machine last<const Count: u64, Element [copy]>(values: @[Element; Count]) -> Element reaches none;
            }
            machine read(values: @[u8; 3]) -> u8 { Bytes::last::<3u64>(values) }
        "#;
    let mut program =
        checked(&[("main.omg", source)]).expect("the array supplies its element type");
    let (expression, call, written) = program
        .expression_table
        .expression_entries()
        .find_map(|(expression, node)| {
            let ExpressionNode::Call(call) = node else {
                return None;
            };
            let [written] = call.machine_arguments.as_ref() else {
                return None;
            };
            Some((expression, call, written))
        })
        .expect("the method call has a written count");
    let [count, element] = program
        .expression_table
        .static_machine_application_arguments(call.authored_machine_application)
    else {
        panic!("the method needs the explicit count and the inferred element");
    };
    assert_eq!(count, written);
    assert!(matches!(
        program.type_reference_table.type_reference(element.type_reference),
        TypeReferenceNode::Named { symbol, .. }
            if program.symbols.builtin_type_atom(*symbol) == Some(BuiltinTypeAtom::U8)
    ));
    let target = call.target_symbol;
    let application = call.authored_machine_application;
    let element_type = element.type_reference;
    assert_eq!(
        inference::call_result(&mut program, expression, target).unwrap(),
        Some(element_type)
    );

    // A retained type alone cannot supply the constant count.
    program
        .expression_table
        .static_machine_application_arguments_mut(application)[0]
        .type_reference = element_type;
    assert_eq!(
        inference::call_result(&mut program, expression, target).unwrap(),
        None
    );

    // The written count alone leaves the element binder unfilled.
    let ExpressionNode::Call(call) = program.expression_table.expression_mut(expression) else {
        unreachable!()
    };
    call.authored_machine_application = Default::default();
    assert_eq!(
        inference::call_result(&mut program, expression, target).unwrap(),
        None
    );
}

#[test]
fn wide_call_result_uses_the_last_written_type_argument() {
    let source = r#"
        machine select_last<First, Second, Third, Fourth, Fifth, Sixth, Seventh, Eighth, Last>(value: Last) -> Last { value }
        machine read(value: u64) -> u64 {
            select_last::<u8, u8, u8, u8, u8, u8, u8, u8, u64>(value)
        }
    "#;
    let mut program = checked(&[("main.omg", source)]).expect("all nine arguments are written");
    let expression = program
        .expression_table
        .expression_entries()
        .find_map(|(expression, node)| {
            matches!(node, ExpressionNode::Call(call) if call.target.as_str() == "select_last")
                .then_some(expression)
        })
        .expect("the wide call");
    let ExpressionNode::Call(call) = program.expression_table.expression_mut(expression) else {
        unreachable!()
    };
    call.authored_machine_application = Default::default();
    let target = call.target_symbol;
    let result = inference::call_result(&mut program, expression, target)
        .unwrap()
        .expect("the final type argument");
    assert!(matches!(
        program.type_reference_table.type_reference(result),
        TypeReferenceNode::Named { symbol, .. }
            if program.symbols.builtin_type_atom(*symbol) == Some(BuiltinTypeAtom::U64)
    ));
}

#[test]
fn ordinary_call_inference_recovers_a_repeated_const_array_extent() {
    let source = r#"
            machine extent<const N: u64>(left: @[u8; N], right: @[u8; N]) -> u64 { N }
            machine use_it(left: @[u8; 3], right: @[u8; 3]) -> u64 { extent(left, right) }
        "#;
    let program = checked(&[("main.omg", source)]).expect("the array shape determines N");
    let call = program
        .expression_table
        .expression_entries()
        .find_map(|(_, node)| match node {
            ExpressionNode::Call(call) if call.target.as_str() == "extent" => Some(call),
            _ => None,
        })
        .unwrap();
    let [argument] = program
        .expression_table
        .static_machine_application_arguments(call.authored_machine_application)
    else {
        panic!("the inferred application must retain its one const argument")
    };
    let ExpressionNode::Integer(literal) = program
        .prepare_callable_scalar_argument(crate::source_state::types::PrimitiveType::U64, argument)
        .unwrap()
    else {
        panic!("N has its declared integer carrier")
    };
    assert_eq!(literal.value_bignum().unwrap().to_string(), "3");
    let conflicting = source.replace("right: @[u8; 3]", "right: @[u8; 4]");
    let refusal =
        crate::qualified_operator_home_tests::checked_diagnostic(&[("main.omg", &conflicting)])
            .unwrap_err();
    assert_eq!(
        refusal.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            diagnostics::TypingRefusalKind::ConflictingGenericArguments
        )),
        "{refusal:?}"
    );
}

#[test]
fn array_literals_use_only_present_and_valid_destinations() {
    let mut program = TypedTrees::default();
    let types = &mut program.type_reference_table;
    let element_type = types.insert(TypeReferenceNode::Unit);
    let slice = types.insert(TypeReferenceNode::Slice { element_type });
    let unresolved_slice = types.insert(TypeReferenceNode::Slice {
        element_type: TypeReferenceHandle::default(),
    });
    let empty_array = types.insert(TypeReferenceNode::FixedArray {
        element_type,
        length: FixedArrayLength::Literal(0),
    });
    let expressions = &mut program.expression_table;
    let empty = expressions.insert(ExpressionNode::ArrayLiteral(Default::default()));
    let element = expressions.insert(ExpressionNode::ZeroValue(element_type));
    let elements = expressions.insert_expression_handles([element, element]);
    let pair = expressions.insert(ExpressionNode::ArrayLiteral(elements));
    let mut active = Vec::new();
    let mut infer_literal = |literal, destination| {
        inference::infer_array(&mut program, literal, destination, &mut active, None)
            .unwrap()
            .map(|reference| {
                program
                    .type_reference_table
                    .type_reference(reference)
                    .clone()
            })
    };
    assert_eq!(infer_literal(empty, None), None);
    for literal in [empty, pair] {
        assert_eq!(infer_literal(literal, Some(unresolved_slice)), None);
        assert_eq!(infer_literal(literal, Some(element_type)), None);
        assert_eq!(
            infer_literal(literal, Some(slice)),
            Some(TypeReferenceNode::Slice { element_type })
        );
    }
    assert_eq!(
        infer_literal(empty, Some(empty_array)),
        Some(TypeReferenceNode::FixedArray {
            element_type,
            length: FixedArrayLength::Literal(0),
        })
    );
    assert_eq!(
        infer_literal(pair, None),
        Some(TypeReferenceNode::FixedArray {
            element_type,
            length: FixedArrayLength::Literal(2),
        })
    );
}

#[test]
fn explicit_array_views_infer_slice_element_type_without_coercing_array_borrows() {
    let source = r#"
            machine length<T>(items: @[T]) -> u64 { items.length }
            machine from_view(bytes: @[u8; 4]) -> u64 { length(@bytes[..]) }
            machine from_array(bytes: @[u8; 4]) -> u64 { length(@bytes) }
        "#;
    let program = checked(&[("main.omg", source)]).expect("both machines type");
    let mut inferred_view = false;
    let mut uninferred_array = false;
    for (handle, node) in program.expression_table.expression_entries() {
        let ExpressionNode::Call(call) = node else {
            continue;
        };
        if call.target.as_str() != "length" {
            continue;
        }
        let args = program
            .expression_table
            .static_machine_application_arguments(call.authored_machine_application);
        let call_args = program.expression_table.expression_handles(call.arguments);
        let is_range = program
            .expression_table
            .borrow_expression(call_args[0])
            .and_then(|borrow| program.expression_table.indexed_node(borrow.target))
            .is_some_and(|indexed| program.expression_table.range_node(indexed.index).is_some());
        if is_range {
            let [element] = args else {
                panic!("@bytes[..] must infer T = u8 at {handle:?}");
            };
            assert!(matches!(
                program.type_reference_table.type_reference(element.type_reference),
                TypeReferenceNode::Named { symbol, .. }
                    if program.symbols.builtin_type_atom(*symbol) == Some(BuiltinTypeAtom::U8)
            ));
            inferred_view = true;
        } else {
            assert!(
                args.is_empty(),
                "@bytes must not infer a slice element type: {args:?}"
            );
            uninferred_array = true;
        }
    }
    assert!(inferred_view && uninferred_array);
}

#[test]
fn locator_inference_shares_only_the_inactive_lengths() {
    use crate::qualified_operator_home_tests::{numeric_policy_core_sources, packages};

    let source = r#"
        use {omega}/language/core/process/external_binding.omg;
        machine length<const ObjectLength: u64, const SymbolLength: u64, const VersionLength: u64>(
            locator: |external_binding|::DllImport<ObjectLength, SymbolLength, VersionLength>
        ) -> u64 { ObjectLength }
        machine measure() -> u64 {
            length(|external_binding|::DllImport::PeByOrdinal { library: "core", ordinal: 7u16 })
        }
    "#;
    // Vocabulary recognition checks the installed file's exact source bytes.
    let core = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../../source/library/core");
    let locator_sources = [
        "process/external_binding.omg",
        "types/reflect.omg",
        "types/option.omg",
    ]
    .map(|path| (path, std::fs::read_to_string(core.join(path)).unwrap()));
    let mut units = numeric_policy_core_sources()
        .iter()
        .map(|(path, text)| (0, path.as_str(), text.as_str()))
        .collect::<Vec<_>>();
    units.extend(
        locator_sources
            .iter()
            .map(|(path, text)| (0, *path, text.as_str())),
    );
    units.push((31, "main.omg", source));
    let mut program =
        packages(&units, &[]).expect("the ordinal case supplies only the library length");
    let literal = program
        .expression_table
        .expression_entries()
        .find_map(|(_, node)| {
            let ExpressionNode::StructLiteral(literal) = node else {
                return None;
            };
            (literal.case_name.as_ref()?.as_str() == "PeByOrdinal").then_some(literal)
        })
        .expect("the locator construction");
    let application = literal.application_type;
    assert!(application.is_valid(), "expected a completed locator");
    let types = &program.type_reference_table;
    let TypeReferenceNode::Generic { arguments, .. } = types.type_reference(application) else {
        panic!(
            "the locator needs its inferred length arguments, found {:?}",
            types.type_reference(application)
        )
    };
    let [object_length, symbol_length, version_length] = types.type_reference_handles(*arguments)
    else {
        panic!("the locator has three length coordinates")
    };
    let length = |reference| {
        program
            .static_const_literal_from_type_reference(reference)
            .unwrap()
            .value_u64()
    };
    assert_eq!(length(*object_length), Some(4));
    assert_eq!(length(*symbol_length), Some(0));
    assert_eq!(symbol_length, version_length);

    // No case selection means there is no basis for declaring a width unused.
    let mut unselected = literal.clone();
    unselected.case_symbol = None;
    unselected.application_type = TypeReferenceHandle::default();
    let expression = program
        .expression_table
        .insert(ExpressionNode::StructLiteral(unselected));
    assert_eq!(
        inference::infer(&mut program, expression, &mut Vec::new(), None).unwrap(),
        None
    );
}

#[test]
fn quoted_fields_infer_the_same_owned_extent_from_their_encoded_bytes() {
    let source = r#"
            data Pair<const N: u64> { left: [u8; N]; right: [u8; N]; }
            machine width<const N: u64>(value: Pair<N>) -> u64 { N }
            machine measure() -> u64 { width(Pair { left: "é", right: "ab" }) }
        "#;
    let program = checked(&[("main.omg", source)]).expect("both payloads contain two bytes");
    let application = program
        .expression_table
        .expression_entries()
        .find_map(|(_, node)| {
            let ExpressionNode::Call(call) = node else {
                return None;
            };
            (call.target.as_str() == "width").then_some(call.authored_machine_application)
        })
        .unwrap();
    let [argument] = program
        .expression_table
        .static_machine_application_arguments(application)
    else {
        panic!("the result needs one inferred byte count");
    };
    let ExpressionNode::Integer(length) = program
        .prepare_callable_scalar_argument(crate::source_state::types::PrimitiveType::U64, argument)
        .unwrap()
    else {
        panic!("the count must be an integer")
    };
    assert_eq!(length.value_bignum().unwrap().to_string(), "2");
    let unequal = source.replace(r#""ab""#, r#""a""#);
    let refusal =
        crate::qualified_operator_home_tests::checked_diagnostic(&[("main.omg", &unequal)])
            .unwrap_err();
    assert_eq!(
        refusal.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            diagnostics::TypingRefusalKind::ConflictingGenericArguments
        )),
        "{refusal:?}"
    );
}

#[test]
fn prepared_statement_calls_keep_retained_body_storage_shared() {
    let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
    let caller = symbols.insert_root(
        symbols::SymbolKind::Machine,
        symbols::SymbolNameRef::Static("caller"),
    );
    let target = symbols.insert_root(
        symbols::SymbolKind::Machine,
        symbols::SymbolNameRef::Static("target"),
    );
    let symbols = symbols.finish();
    let source = crate::source_resolved::SymbolResolvedTrees {
        symbols: symbols.clone(),
        ..Default::default()
    };
    let mut program = TypedTrees {
        symbols,
        ..Default::default()
    };
    let statements = program
        .statement_table
        .insert_statements([StatementNode::Call(Box::new(
            crate::source_state::statement::TableCall {
                target_symbol: target,
                ..Default::default()
            },
        ))]);
    let states = program
        .tables
        .machine_states
        .insert_many([crate::source_state::state::State {
            statement_nodes: statements,
            ..Default::default()
        }]);
    program.push_machine(crate::source_state::machine::Machine {
        symbol: caller,
        states,
        ..Default::default()
    });
    let retained = program.clone();
    prepare(&source, &mut program, 0).unwrap();
    assert_eq!(program, retained);
    assert!(std::ptr::eq(
        program.statement_table.statement(statements.start()),
        retained.statement_table.statement(statements.start())
    ));
}

fn owned_call(
    program: &TypedTrees,
    owner: &str,
) -> (
    SymbolHandle,
    Option<AuthoredDeclarationSelectionOccurrenceId>,
) {
    let machine = program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == owner)
        .expect("the actual caller declaration");
    let owners = crate::source_state::references::collect_program_operand_owners(program);
    let mut calls = program
        .expression_table
        .expression_entries()
        .filter_map(|(value, node)| {
            let ExpressionNode::Call(call) = node else {
                return None;
            };
            owners
                .expression_owners(value)
                .any(|owner| owner == machine.symbol)
                .then_some((call.target_symbol, call.authored_call_selection))
        })
        .collect::<Vec<_>>();
    for state in program.machine_states(machine) {
        for statement in program.statement_table.statements(state.statement_nodes) {
            match statement {
                StatementNode::Call(call) => {
                    calls.push((call.target_symbol, call.authored_call_selection))
                }
                StatementNode::Transition(transition) => {
                    for target in transition.targets() {
                        if let TransitionTargetNode::Named {
                            path,
                            authored_call_selection,
                            ..
                        } = program.statement_table.transition_target(target)
                        {
                            calls.push((path.symbol, *authored_call_selection));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let [call] = calls.as_slice() else {
        panic!("one authored call in {owner}; found {}", calls.len())
    };
    *call
}

#[test]
fn a_generic_sibling_with_another_arity_cannot_block_a_file_qualified_call() {
    let program = checked(&[
        (
            "kit.omg",
            "public machine read(value: u32) -> u32 { value } \
                 public machine read<T>(value: T, other: u32) -> u32 { other }",
        ),
        (
            "main.omg",
            "use kit.omg; machine matching(value: u32) -> u32 { |kit|::read(value) } \
                 machine wrong(value: bool) -> u32 { |kit|::read(value) }",
        ),
    ])
    .unwrap();
    let (target, occurrence) = owned_call(&program, "matching");
    let machine = program.machine_by_own_or_state_symbol(target).unwrap();
    assert!(program.machine_type_parameters(machine).is_empty());
    let choice = program
        .authored_declaration_selections()
        .get(occurrence.unwrap())
        .unwrap();
    assert_eq!(
        choice.target().as_resolved().unwrap().selected_symbol(),
        target
    );
    assert!(!owned_call(&program, "wrong").0.is_valid());
}

#[test]
fn qualified_constant_supplies_its_declared_type_to_overload_selection() {
    let program = checked(&[(
        "main.omg",
        r#"
                public data Format [copy] { bits: u32; }
                public const Format::BINARY: Format = Format { bits: 64u32 };
                machine Meaning::read(format: Format, value: u16) -> u32 { 16u32 }
                machine Meaning::read(format: Format, value: u32) -> u32 { value }
                machine matching(value: u32) -> u32 { Meaning::read(Format::BINARY, value) }
                machine incompatible(value: bool) -> u32 { Meaning::read(Format::BINARY, value) }
            "#,
    )])
    .unwrap();
    let (target, occurrence) = owned_call(&program, "matching");
    let machine = program.machine_by_own_or_state_symbol(target).unwrap();
    let state = &program.machine_states(machine)[0];
    let formal = &program.state_parameters(state)[1];
    assert_eq!(
        program.normalized_type_identity(formal.type_reference),
        program.normalized_type_identity(state.return_type),
        "the u32 operand selects the u32 overload"
    );
    let choice = |occurrence| {
        program
            .authored_declaration_selections()
            .get(occurrence)
            .unwrap()
            .target()
    };
    assert_eq!(
        choice(occurrence.unwrap())
            .as_resolved()
            .unwrap()
            .selected_symbol(),
        target
    );
    let (target, occurrence) = owned_call(&program, "incompatible");
    assert!(!target.is_valid());
    assert!(choice(occurrence.unwrap()).as_resolved().is_none());
}

// These are real source calls, including their original selection rows.
// The same declared argument types must choose the same public header in
// value, discarded-result and terminal positions, without a body guess.
#[test]
fn ranges_retain_view_types_before_calls_and_exclusive_formations() {
    let program = checked(&[
            (
                "kit/overloads.omg",
                "public machine pick(value: u8) {} \
                 public machine pick(value: @[u8]) {}",
            ),
            (
                "client.omg",
                "use kit/overloads.omg as kit; machine ordinary(bytes: @mutable [u8; 3]) { |kit|::pick(bytes[..]); } \
                 machine exclusive(bytes: @mutable [u8; 3]) { sink(@mutable bytes[..]); } \
                 data Batch<const Count: u64> { storage: [u8; Count]; } \
                 machine consume_closed(row: @mutable Batch<2>) { sink(@mutable row.storage[..]); } \
                 machine consume_family<const N: u64>(row: @mutable Batch<N>) { sink(@mutable row.storage[..]); } \
                 machine sink(value: @mutable [u8]) {}",
            ),
        ])
        .expect("the source retains its range and written borrow");
    let view_access = |reference| {
        let TypeReferenceNode::Reference {
            referee, access, ..
        } = program.type_reference_table.type_reference(reference)
        else {
            panic!("the actual range result is a view")
        };
        let TypeReferenceNode::Slice { element_type } =
            program.type_reference_table.type_reference(*referee)
        else {
            panic!("the view observes the actual element slice")
        };
        let TypeReferenceNode::Named { symbol, .. } =
            program.type_reference_table.type_reference(*element_type)
        else {
            panic!("the byte element keeps its declared carrier")
        };
        assert_eq!(
            program.symbols.builtin_type_atom(*symbol),
            Some(BuiltinTypeAtom::U8)
        );
        *access
    };
    let mut ranges = 0;
    let mut formations = 0;
    for (expression, node) in program.expression_table.expression_entries() {
        let expected = match node {
            ExpressionNode::Indexed(indexed)
                if program.expression_table.range_node(indexed.index).is_some() =>
            {
                ranges += 1;
                language_core::ReferenceAccess::Shared
            }
            ExpressionNode::Borrow(_) => {
                formations += 1;
                language_core::ReferenceAccess::Mutable
            }
            _ => continue,
        };
        assert_eq!(
            view_access(
                program
                    .expression_table
                    .constructed_value_type_reference(expression)
            ),
            expected
        );
    }
    assert_eq!((ranges, formations), (4, 3));
    let (target, _) = owned_call(&program, "ordinary");
    let callee = program
        .machine_by_symbol(target)
        .expect("the selected view overload");
    let state = program.machine_states(callee).first().unwrap();
    assert_eq!(
        view_access(program.state_parameters(state)[0].type_reference),
        language_core::ReferenceAccess::Shared
    );
}

#[test]
fn fields_select_overloads_by_their_declared_type() {
    let library = "public machine pick(value: u32) -> u32 { value } public machine pick(value: u64) -> u64 { value }";
    let client = r#"
            use choices.omg;
            data Fields { small: u32; large: u64; }
            data Outer { fields: Fields; }
            machine small(input: @mutable Outer) -> u32 { |choices|::pick(input.fields.small) }
            machine large(input: @Outer) -> u64 { |choices|::pick(input.fields.large) }
        "#;
    let program = checked(&[("choices.omg", library), ("main.omg", client)]).unwrap();
    for (owner, expected) in [
        (
            "small",
            BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(32)),
        ),
        ("large", BuiltinTypeAtom::U64),
    ] {
        let (symbol, _) = owned_call(&program, owner);
        let declaration = program
            .machine_by_symbol(symbol)
            .expect("selected overload");
        let state = &program.machine_states(declaration)[0];
        let formal = program.state_parameters(state)[0].type_reference;
        let TypeReferenceNode::Named { symbol, .. } =
            program.type_reference_table.type_reference(formal)
        else {
            panic!("expected the selected integer carrier");
        };
        assert_eq!(program.symbols.builtin_type_atom(*symbol), Some(expected));
    }
}

#[test]
fn closed_call_families_bind_complete_operands_in_every_call_position() {
    let library = r#"
            public machine pick(value: u32) -> u32 { value }
            public machine pick(value: u64) -> u64 { value }
            public machine borrow(value: @u32) {}
            public machine borrow(value: @mutable u32) {}
            public machine array(values: [u32]) {}
            public machine array(values: [u64]) {}
            public machine view(values: @[u32]) {}
            public machine view(values: @[u64]) {}
        "#;
    let client = r#"
            use kit/overloads.omg as kit;
            machine expression(value: u32) -> u32 { |kit|::pick(value) }
            machine statement(value: u64) { |kit|::pick(value); }
            machine terminal(value: u32) -> u32 { transition { _ -> |kit|::pick(value) } }
            machine shared(value: @u32) { |kit|::borrow(value); }
            machine exclusive(value: @mutable u32) { |kit|::borrow(value); }
            machine array_value(value: u64) { |kit|::array([value]); }
            machine slice_view(value: @[u32]) { |kit|::view(value); }
            machine before_local(value: u32) { |kit|::pick(value); let kit: u32 = 0; }
            machine expression_before_local(value: u32) -> u32 {
                let result_value: u32 = |kit|::pick(value);
                let kit: u32 = 0;
                result_value
            }
            machine pick(value: u64) -> u64 { 0u64 }
            machine nested_precedence(value: u64) -> u64 {
                pick(value)
                machine pick(inner: u32) -> u32 { inner }
                machine pick(inner: u64) -> u64 { inner }
            }
        "#;
    let program = checked(&[("kit/overloads.omg", library), ("client.omg", client)])
        .expect("type actual source families");
    let u32_atom = BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(32));
    for (owner, atom, access) in [
        ("expression", u32_atom, None),
        ("before_local", u32_atom, None),
        ("expression_before_local", u32_atom, None),
        ("statement", BuiltinTypeAtom::U64, None),
        ("terminal", u32_atom, None),
        (
            "shared",
            u32_atom,
            Some(language_core::ReferenceAccess::Shared),
        ),
        (
            "exclusive",
            u32_atom,
            Some(language_core::ReferenceAccess::Mutable),
        ),
        ("array_value", BuiltinTypeAtom::U64, None),
        (
            "slice_view",
            u32_atom,
            Some(language_core::ReferenceAccess::Shared),
        ),
    ] {
        let (target, occurrence) = owned_call(&program, owner);
        let declaration = program
            .machine_by_own_or_state_symbol(target)
            .expect("one selected ordinary public declaration");
        assert!(declaration.is_public);
        let entry = &program.machine_states(declaration)[0];
        let Some([parameter]) = program.state_parameters(entry).as_array() else {
            panic!("one actual formal")
        };
        let mut reference = parameter.type_reference;
        if let Some(access) = access {
            let TypeReferenceNode::Reference {
                referee,
                access: actual,
                ..
            } = program.type_reference_table.type_reference(reference)
            else {
                panic!("reference formal")
            };
            assert_eq!(*actual, access);
            reference = *referee;
        }
        if matches!(owner, "array_value" | "slice_view") {
            let TypeReferenceNode::Slice { element_type } =
                program.type_reference_table.type_reference(reference)
            else {
                panic!("collection formal")
            };
            reference = *element_type;
        }
        let TypeReferenceNode::Named { symbol, .. } =
            program.type_reference_table.type_reference(reference)
        else {
            panic!("the selected declared carrier")
        };
        assert_eq!(
            program.symbols.builtin_type_atom(*symbol),
            Some(atom),
            "{owner}"
        );
        let selection = program
            .authored_declaration_selections()
            .get(occurrence.expect("authored call row"))
            .expect("same retained occurrence");
        assert_eq!(
            selection.target().as_resolved().unwrap().selected_symbol(),
            target
        );
    }
    let (target, _) = owned_call(&program, "nested_precedence");
    let owner = program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "nested_precedence")
        .unwrap();
    assert_eq!(
        program.symbols.get(target).parent,
        owner.symbol,
        "the nearest nested family cannot be replaced by a root helper"
    );
}

#[test]
fn result_domain_families_use_the_complete_receiving_set_and_cast_input() {
    let library = r#"
            use {omega}/language/core/numeric/numeric_policy.omg;
            public domain u32::Tagged;
            public domain u32::OtherTagged;
            public machine pick(value: u32) -> u32 { value }
            public machine pick(value: u32) -> u32 in |numeric_policy|::Saturating { value }
            public machine pick(value: u32) -> u32 in Tagged { value }
            public machine only() -> u32 in Tagged { 0u32 }
        "#;
    let client = r#"
            machine policy(value: u32) { let selected: u32 in |numeric_policy|::Saturating = pick(value); }
            machine plain(value: u32) { pick(value); }
            machine absent(value: u32) -> bool { pick(value) == value }
            machine tagged(value: u32) -> u32 in Tagged { pick(value) }
            machine added(value: u32) -> u32 in Tagged { pick(value) as +Tagged }
            machine removed(value: u32) -> u32 { pick(value) as - |numeric_policy|::Saturating }
            machine unmatched(value: u32) -> u32 in OtherTagged { pick(value) }
            machine unique_missing_context() { only(); }
            machine unique_matching_context() -> u32 in Tagged { only() }
        "#;
    let unit = format!("{library}\n{client}");
    let program = checked(&[("kit/overloads.omg", &unit)])
        .expect("retain source selections without claiming their body proofs");
    const SATURATING_U32: &str = "declared:declared-domain(name(nominal\\(toolchain-owner\\,path\\(Saturating\\)\\)),named(name(u32)))";
    for (owner, expected) in [
        ("policy", SATURATING_U32),
        ("removed", SATURATING_U32),
        ("plain", ""),
        ("absent", ""),
        ("added", ""),
    ] {
        let (target, occurrence) = owned_call(&program, owner);
        let machine = program.machine_by_own_or_state_symbol(target).expect(owner);
        let entry = &program.machine_states(machine)[0];
        assert_eq!(
            program
                .normalized_result_dispatch_set(entry.return_type)
                .identity(),
            expected,
            "{owner}"
        );
        assert_eq!(
            program
                .authored_declaration_selections()
                .get(occurrence.unwrap())
                .unwrap()
                .target()
                .as_resolved()
                .unwrap()
                .selected_symbol(),
            target
        );
    }
    let (target, _) = owned_call(&program, "tagged");
    let selected = program.machine_by_own_or_state_symbol(target).unwrap();
    let caller = program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "tagged")
        .unwrap();
    assert_eq!(
        program.normalized_result_dispatch_set(program.machine_states(selected)[0].return_type),
        program.normalized_result_dispatch_set(program.machine_states(caller)[0].return_type)
    );
    for (owner, rejects) in [
        ("unique_missing_context", true),
        ("unique_matching_context", false),
    ] {
        let machine = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == owner)
            .unwrap();
        assert!(
            owned_call(&program, owner).0.is_valid(),
            "retain the resolved declaration"
        );
        assert_eq!(program.deferred_refusals.iter().any(|row| row.declaration == machine.symbol
                && row.request == crate::source_state::deferred_refusals::DeferredRequest::CallResultDomainMismatch), rejects, "{owner}");
    }
    assert!(
        !owned_call(&program, "unmatched").0.is_valid(),
        "another domain set cannot supply the result"
    );
}

/// numeric_values.md, "Literal landing and destinations": "Anonymous numeric
/// arguments land at the selected explicit parameter". A result-domain family
/// whose members share one parameter list selects by its receiving result even
/// when the argument is an unsuffixed literal; a typed argument, including an
/// operator expression typed by its selected operator, selects the same member. Two parameter lists that both admit the literal stay open.
#[test]
fn anonymous_literal_arguments_select_result_domain_overloads() {
    let library = r#"
            use {omega}/language/core/numeric/numeric_policy.omg;
            public machine convert(value: f64) -> u8 { 0u8 }
            public machine convert(value: f64) -> u8 in |numeric_policy|::Trapping { 0u8 as + |numeric_policy|::Trapping }
            public machine widen(value: u8) -> u32 { 0u32 }
            public machine widen(value: u16) -> u32 { 1u32 }
        "#;
    let client = r#"
            machine decimal() { let selected: u8 in |numeric_policy|::Trapping = convert(200.9); }
            machine integral() { let selected: u8 in |numeric_policy|::Trapping = convert(200); }
            machine typed(value: f64) { let selected: u8 in |numeric_policy|::Trapping = convert(value); }
            machine plain() { let selected: u8 = convert(2.5); }
            machine arithmetic(value: f64) { let selected: u8 in |numeric_policy|::Trapping = convert(value - 1.0); }
            machine open() -> u32 { widen(7) }
        "#;
    let unit = format!("{library}\n{client}");
    let program = checked(&[("kit/literals.omg", &unit)])
        .expect("retain source selections without claiming their body proofs");
    const TRAPPING_U8: &str = "declared:declared-domain(name(nominal\\(toolchain-owner\\,path\\(Trapping\\)\\)),named(name(u8)))";
    for (owner, expected) in [
        ("decimal", TRAPPING_U8),
        ("integral", TRAPPING_U8),
        ("typed", TRAPPING_U8),
        ("plain", ""),
        ("arithmetic", TRAPPING_U8),
    ] {
        let (target, _) = owned_call(&program, owner);
        let machine = program
            .machine_by_own_or_state_symbol(target)
            .unwrap_or_else(|| panic!("{owner} selects one member"));
        assert_eq!(
            program
                .normalized_result_dispatch_set(program.machine_states(machine)[0].return_type)
                .identity(),
            expected,
            "{owner}"
        );
    }
    assert!(
        !owned_call(&program, "open").0.is_valid(),
        "two parameter carriers admitting one literal leave the family open"
    );
}

#[test]
fn file_qualified_calls_select_ordinary_machines_and_refuse_data_ownership() {
    let program = checked(&[
        (
            "operations.omg",
            r#"
                use {omega}/language/core/numeric/numeric_policy.omg;
                public machine pick(value: u32) -> u32 { value }
                public machine pick(value: u32) -> u32 in |numeric_policy|::Saturating { value }
            "#,
        ),
        (
            "client.omg",
            r#"
                use {omega}/language/core/numeric/numeric_policy.omg;
                use operations.omg as ops;
                machine namespace_call(value: u32) {
                    let selected: u32 in |numeric_policy|::Saturating = |ops|::pick(value);
                }
            "#,
        ),
    ])
    .expect("ordinary module-qualified machines resolve and type");
    let (target, _) = owned_call(&program, "namespace_call");
    let selected = program
        .machine_by_own_or_state_symbol(target)
        .expect("module member selected");
    assert!(selected.attached_data.is_none());
    assert!(!selected.has_data_owner());
    assert_eq!(
        program
            .normalized_result_dispatch_set(program.machine_states(selected)[0].return_type)
            .identity(),
        "declared:declared-domain(name(nominal\\(toolchain-owner\\,path\\(Saturating\\)\\)),named(name(u32)))"
    );

    let error = checked(&[(
        "owned.omg",
        r#"
            public data Owned {}
            public machine Owned::pick(value: u32) -> u32 { value }
        "#,
    )])
    .expect_err("data-owned machines are refused at symbol resolution");
    assert!(
        error.contains(
            "a data declaration cannot own a machine; declare an ordinary static machine"
        ),
        "unexpected error: {error}"
    );
}

#[test]
fn closed_call_families_select_lifetime_bound_headers() {
    let library = r#"
            public data Payload<'text> [copy] { text: @'text [u8]; }
            public machine choose<'text>(value: Payload<'text>) -> u32 { 17u32 }
            public machine choose<'text>(value: @'text u32) -> u32 { 64u32 }
        "#;
    let client = r#"
            use kit/overloads.omg as kit;
            machine stored<'text>(value: |kit|::Payload<'text>) -> u32 { |kit|::choose(value) }
            machine shared(value: @u32) -> u32 { |kit|::choose(value) }
            machine incompatible(value: bool) -> u32 { |kit|::choose(value) }
            machine access_mismatch(value: @mutable u32) -> u32 { |kit|::choose(value) }
        "#;
    let program = checked(&[("kit/overloads.omg", library), ("client.omg", client)])
        .expect("select actual lifetime-bound headers from their argument carriers");
    for owner in ["stored", "shared"] {
        let (target, occurrence) = owned_call(&program, owner);
        let declaration = program
            .machine_by_own_or_state_symbol(target)
            .expect("the complete actual selects one declared header");
        assert!(declaration.is_public);
        assert_eq!(declaration.lifetime_parameters.len(), 1);
        let Some([parameter]) = program
            .state_parameters(&program.machine_states(declaration)[0])
            .as_array()
        else {
            panic!("one retained formal")
        };
        assert_eq!(
            matches!(
                program
                    .type_reference_table
                    .type_reference(parameter.type_reference),
                TypeReferenceNode::Reference { .. }
            ),
            owner == "shared"
        );
        assert_eq!(
            program
                .authored_declaration_selections()
                .get(occurrence.expect("same source call occurrence"))
                .unwrap()
                .target()
                .as_resolved()
                .unwrap()
                .selected_symbol(),
            target
        );
    }
    for owner in ["incompatible", "access_mismatch"] {
        assert!(!owned_call(&program, owner).0.is_valid(), "{owner}");
        let declaration = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == owner)
            .unwrap();
        assert_eq!(
            program
                .deferred_refusal(declaration.symbol)
                .unwrap()
                .request,
            crate::source_state::deferred_refusals::DeferredRequest::UnresolvedCallTarget
        );
    }
}

#[test]
fn closed_call_families_refuse_missing_incompatible_access_domains_and_ambiguity() {
    let library = r#"
            public domain u32::Tagged;
            public domain u32::OtherTagged;
            public machine pick(value: u32) -> u32 { value }
            public machine pick(value: u64) -> u64 { value }
            public machine borrow(value: @u32) {}
            public machine borrow(value: @mutable u32) {}
            public machine domain_value(value: u32 in Tagged) {}
            public machine domain_value(value: u32 in OtherTagged) {}
            public machine view(values: @[u32]) {}
            public machine view(values: @[u64]) {}
            public machine scoped(value: bool) -> bool { value }
            public machine scoped(value: u8) -> u8 { value }
            trait RequiredScope {
                machine scoped(value: u32) -> u32;
                machine scoped(value: u64) -> u64;
                machine forward_u64(value: u64) -> u64 { scoped(value) }
                machine forward(value: bool) -> bool { scoped(value) }
                machine broken() { undeclared_in_default(); }
            }
            ActualScope satisfies RequiredScope {
                machine scoped(value: u32) -> u32 { value }
                machine scoped(value: u64) -> u64 { value }
            }
        "#;
    let client = r#"
            use kit/overloads.omg as kit;
            machine incompatible(value: bool) -> u32 { |kit|::pick(value) }
            machine access_mismatch(value: u32) { |kit|::borrow(value); }
            machine domain_mismatch(value: u32) { |kit|::domain_value(value); }
            machine domain_match(value: u32 in |kit|::Tagged) { |kit|::domain_value(value); }
            machine array_reference(value: @[u32; 1]) { |kit|::view(value); }
            machine parameter_shadow(kit: u32) { kit.pick(7u32); }
            machine local_shadow() { let kit: u32 = 0; kit.pick(7u32); }
            machine missing(value: u32) -> u32 { |kit|::absent(value) }
            machine pick(value: bool) -> bool { value }
            machine nested_mismatch(value: bool) -> bool {
                pick(value)
                machine pick(inner: u32) -> u32 { inner }
                machine pick(inner: u64) -> u64 { inner }
            }
        "#;
    let program = checked(&[("kit/overloads.omg", library), ("client.omg", client)])
        .expect("retain real unavailable source calls");
    // Defaults enter the ordinary machine path through an actual selected
    // implementation. An unused trait template has no typed body to inspect.
    let mut required_calls = Vec::new();
    let mut unknown_call = None;
    for (handle, node) in program.expression_table.iter_expressions() {
        if let ExpressionNode::Call(call) = node {
            match call.target.as_str() {
                "scoped" => required_calls.push((handle, call.target_symbol)),
                "undeclared_in_default" => {
                    unknown_call = Some(program.expression_table.source_span(handle))
                }
                _ => {}
            }
        }
    }
    for machine in program.machines() {
        for state in program.machine_states(machine) {
            for statement in program.statement_table.statements(state.statement_nodes) {
                if let Some(call) = statement.as_call()
                    && call.target.as_str() == "undeclared_in_default"
                {
                    unknown_call = Some(call.source_span);
                }
            }
        }
    }
    assert_eq!(required_calls.len(), 2, "both trait-default scoped calls");
    let implementation = program
        .conformances()
        .iter()
        .find(|declaration| {
            declaration
                .alias
                .as_ref()
                .is_some_and(|name| name.as_str() == "ActualScope")
        })
        .expect("actual named implementation prepares the default");
    let matched_targets: Vec<_> = required_calls
        .iter()
        .filter(|(_, target)| target.is_valid())
        .copied()
        .collect();
    let unmatched_targets: Vec<_> = required_calls
        .iter()
        .filter(|(_, target)| !target.is_valid())
        .copied()
        .collect();
    assert_eq!(
        matched_targets.len(),
        1,
        "only forward_u64 matches an ActualScope::scoped overload"
    );
    assert_eq!(
        unmatched_targets.len(),
        1,
        "forward(bool) must not escape to outer scoped(bool) or pick scoped(u32)"
    );
    let required_target = matched_targets[0].1;
    let selected = implementation
        .rows
        .iter()
        .find(|row| {
            row.realization_machine == required_target || row.realization_state == required_target
        })
        .expect("the default retains its implementation's exact requirement row");
    let (owner, requirement) = program
        .trait_machine_signature(selected.requirement)
        .expect("the routed row retains its public header");
    assert_eq!(owner.symbol, implementation.trait_symbol);
    assert_eq!(selected.declaring_trait, owner.symbol);
    assert_eq!(requirement.name.as_str(), "scoped");
    assert!(
        !requirement.is_default,
        "the original scoped headers remain bodyless"
    );
    let selected_machine = program
        .machine_by_symbol(selected.realization_machine)
        .expect("selected realization machine");
    let selected_state = program
        .machine_states(selected_machine)
        .first()
        .expect("selected realization state");
    let return_symbol = program
        .type_reference_table
        .type_symbol(selected_state.return_type);
    assert_eq!(
        program.symbols.name(return_symbol),
        "u64",
        "forward_u64 must select the u64 overload, not u32"
    );
    let mismatch_span = program.expression_table.source_span(unmatched_targets[0].0);
    assert!(
        program.deferred_refusals.iter().any(|row| {
            row.source_span == mismatch_span
                && row.request
                    == crate::source_state::deferred_refusals::DeferredRequest::UnresolvedCallTarget
        }),
        "mismatched trait-default call stays unresolved without escaping to outer overloads"
    );
    let unknown = unknown_call.expect("actual unknown name in a default body");
    assert!(
        program
            .deferred_refusals
            .iter()
            .any(|row| row.source_span == unknown
                && row.request
                    == crate::source_state::deferred_refusals::DeferredRequest::UndeclaredCallName),
        "an unserved requirement scope must not hide an absolutely unknown name"
    );
    assert!(
        owned_call(&program, "domain_match").0.is_valid(),
        "an exact named domain matches its actual declaration"
    );
    for owner in [
        "incompatible",
        "access_mismatch",
        "domain_mismatch",
        "array_reference",
        "parameter_shadow",
        "local_shadow",
        "nested_mismatch",
        "missing",
    ] {
        assert!(
            !owned_call(&program, owner).0.is_valid(),
            "{owner} has no matching declaration"
        );
        let declaration = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == owner)
            .unwrap();
        let request = program
            .deferred_refusal(declaration.symbol)
            .expect("actual call remains refused")
            .request;
        assert_eq!(
            request,
            if matches!(owner, "missing" | "parameter_shadow" | "local_shadow") {
                crate::source_state::deferred_refusals::DeferredRequest::UndeclaredCallName
            } else {
                crate::source_state::deferred_refusals::DeferredRequest::UnresolvedCallTarget
            },
            "{owner}"
        );
    }
    let explicit = checked(&[
            (
                "left/pick.omg",
                "public machine pick(value: u32) -> u32 { value }",
            ),
            (
                "right/pick.omg",
                "public machine pick(value: u32) -> u32 { value }",
            ),
            (
                "client.omg",
                "use left/pick.omg as left; use right/pick.omg as right; machine from_left(value: u32) -> u32 { |left|::pick(value) } machine from_right(value: u32) -> u32 { |right|::pick(value) } machine unqualified(value: u32) -> u32 { pick(value) }",
            ),
        ]).unwrap();
    let left = owned_call(&explicit, "from_left").0;
    let right = owned_call(&explicit, "from_right").0;
    assert!(left.is_valid() && right.is_valid());
    assert_ne!(left, right);
    assert!(!owned_call(&explicit, "unqualified").0.is_valid());
}

#[test]
fn predicate_result_overloads_are_distinct_stable_across_operators_and_reject_alias_duplicates() {
    let base = r#"
        public domain u32::Positive requires self > 0;
        public domain u32::NonZero requires self >= 1;
        public domain<const N: u64> u32::Bounded<N> requires self < N;
        public machine pick(value: u32) -> u32 { value }
        public machine pick(value: u32) -> u32 in Positive
        requires value > 0
        { value as +Positive }
        public machine pick(value: u32) -> u32 in NonZero
        requires value >= 1
        { value as +NonZero }
        public machine pick(value: u32) -> u32 in Bounded<10>
        requires value < 10
        { value as +Bounded<10> }
        public machine pick(value: u32) -> u32 in Bounded<20>
        requires value < 20
        { value as +Bounded<20> }
        machine call_plain(value: u32) { pick(value); }
        machine call_positive(value: u32) -> u32 in Positive requires value > 0 { pick(value) }
        machine call_nonzero(value: u32) -> u32 in NonZero requires value >= 1 { pick(value) }
        machine call_bounded_10(value: u32) -> u32 in Bounded<10> requires value < 10 { pick(value) }
        machine call_bounded_20(value: u32) -> u32 in Bounded<20> requires value < 20 { pick(value) }
        machine call_flow_fact(value: u32) -> u32 requires value in Positive { pick(value) }
    "#;
    let with_operator = format!(
        "{base}\n\
         public machine > u32::Positive::greater(left: u32 in Positive, right: u32) -> bool \
         {{ (left as -Positive) > right }}\n"
    );

    let mut keys_without_operator = Vec::new();
    let mut keys_with_operator = Vec::new();
    for (source, keys_out) in [
        (base, &mut keys_without_operator),
        (with_operator.as_str(), &mut keys_with_operator),
    ] {
        let program = checked(&[("kit/predicates.omg", source)])
            .expect("distinct named predicate and indexed result overloads type");
        let positive = owned_call(&program, "call_positive").0;
        let nonzero = owned_call(&program, "call_nonzero").0;
        let bounded_10 = owned_call(&program, "call_bounded_10").0;
        let bounded_20 = owned_call(&program, "call_bounded_20").0;
        let plain = owned_call(&program, "call_plain").0;
        let flow_fact = owned_call(&program, "call_flow_fact").0;
        assert!(positive.is_valid() && nonzero.is_valid());
        assert!(bounded_10.is_valid() && bounded_20.is_valid());
        assert!(plain.is_valid() && flow_fact.is_valid());
        assert_ne!(
            positive, nonzero,
            "equivalent predicates keep distinct named keys"
        );
        assert_ne!(positive, plain);
        assert_ne!(
            bounded_10, bounded_20,
            "indexed result applications keep distinct keys"
        );
        assert_eq!(flow_fact, plain, "flow membership selects nothing");

        for owner in [
            "call_plain",
            "call_positive",
            "call_nonzero",
            "call_bounded_10",
            "call_bounded_20",
            "call_flow_fact",
        ] {
            let target = owned_call(&program, owner).0;
            let machine = program.machine_by_own_or_state_symbol(target).unwrap();
            let entry = &program.machine_states(machine)[0];
            keys_out.push(
                program
                    .normalized_result_dispatch_set(entry.return_type)
                    .identity(),
            );
        }
    }
    assert_eq!(
        keys_without_operator, keys_with_operator,
        "adding an operator to a predicate domain must not change result-dispatch keys"
    );

    let duplicate_alias = r#"
        public domain u32::Positive requires self > 0;
        public domain u32::Even requires self % 2 == 0;
        public domain u32::First = Positive & Even;
        public domain u32::Second = Even & Positive;
        public machine pick(value: u32) -> u32 in First
        requires value > 0 && value % 2 == 0
        { value as +Positive +Even }
        public machine pick(value: u32) -> u32 in Second
        requires value > 0 && value % 2 == 0
        { value as +Positive +Even }
    "#;
    let error = crate::qualified_operator_home_tests::checked_diagnostic(&[(
        "kit/dup.omg",
        duplicate_alias,
    )])
    .expect_err("alias-expanded duplicate result-domain keys must reject at declaration site");
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::TypingRefusalKind::DuplicateCallableOverload.into()),
        "{error:?}"
    );
}

/// A constructor of lifetime-bearing data does not name its type without
/// its lifetime tuple, so the generic payload around it takes its argument
/// from the destination instead of a bare `Decoded`.
#[test]
fn a_lifetime_bearing_payload_does_not_infer_a_bare_type_argument() {
    checked(&[(
        "main.omg",
        r#"
            data Wrap<T> { value: T; }
            data Decoded<'backing> { value: @'backing u64; }
            machine decode<'backing>(backing: @'backing u64) -> Wrap<Decoded<'backing>> {
                Wrap { value: Decoded { value: backing } }
            }
        "#,
    )])
    .unwrap();
}

/// Whether each call named `target` resolved to a declaration.
fn resolved_call_targets(program: &TypedTrees, target: &str) -> Vec<bool> {
    program
        .expression_table
        .expression_entries()
        .filter_map(|(_, node)| match node {
            ExpressionNode::Call(call) if call.target.as_str() == target => {
                Some(call.target_symbol.is_valid())
            }
            _ => None,
        })
        .collect()
}

/// A call written as another call's operand selects its overload from its
/// own operand types, as a call at the root of a statement does.
#[test]
fn a_nested_call_selects_its_overload_from_its_operands() {
    let program = checked(&[(
        "main.omg",
        r#"
            machine plain(value: u32) -> u32 { value }
            machine plain(value: u64) -> u64 { value }
            machine helper(x: u32) -> u32 {
                let a: u32 = plain(plain(x));
                a
            }
        "#,
    )])
    .unwrap();
    assert_eq!(resolved_call_targets(&program, "plain"), [true, true]);
}

/// Written type arguments do not name one member of a generic family, so
/// the operand types select it (`quiet::<f32>(value)` in the float library).
#[test]
fn written_type_arguments_select_a_generic_overload_by_its_operands() {
    let program = checked(&[(
        "main.omg",
        r#"
            machine probe<T>(value: u32) -> bool requires T == u32 { value == 0u32 }
            machine probe<T>(value: u64) -> bool requires T == u64 { value == 0u64 }
            machine helper(x: u32) -> bool {
                let q: bool = probe::<u32>(x);
                q
            }
        "#,
    )])
    .unwrap();
    assert_eq!(resolved_call_targets(&program, "probe"), [true]);
}

#[test]
fn generic_call_receives_the_field_lifetime_from_its_owner() {
    let source = r#"
        data Token<'item> { marker: u64; }
        data Boxed<'stored> { token: Token<'stored>; }
        machine consume<T>(token: T) {}
        machine release<'caller>(holder: Boxed<'caller>) { consume(holder.token); }
    "#;
    let program = checked(&[("main.omg", source)]).unwrap();
    let release = program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "release")
        .unwrap();
    let state = &program.machine_states(release)[0];
    let call = program
        .statement_table
        .statements(state.statement_nodes)
        .iter()
        .find_map(|statement| match statement {
            StatementNode::Call(call) => Some(call),
            _ => None,
        })
        .unwrap();
    let [operand] = program
        .expression_table
        .static_machine_application_arguments(call.authored_machine_application)
    else {
        panic!("the field must supply one type argument");
    };
    let TypeReferenceNode::Generic {
        lifetime_arguments, ..
    } = program
        .type_reference_table
        .type_reference(operand.type_reference)
    else {
        panic!("expected the applied Token type");
    };
    let [region] = lifetime_arguments.as_slice() else {
        panic!("expected the receiver's one lifetime");
    };
    assert_eq!(region.as_str(), "caller");
}
