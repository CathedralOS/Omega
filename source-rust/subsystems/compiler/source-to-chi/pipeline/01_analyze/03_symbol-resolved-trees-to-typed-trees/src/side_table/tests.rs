// We exercise Stage 03's additive side-table typer end-to-end with positive/negative twins covering generics, traits, lifetimes, domains, const extents, visitors, and diagnostics.

use super::{TypedSyntaxProgram, type_resolved_syntax, type_resolved_syntax_program};
use arena::HandleSpan;
use language_core::ReferenceAccess;
use numeric_literals::IntegerLiteral;
use source_text::{SourceId, SourceSpan, Span};
use symbol_resolved_trees::side_table::{ResolvedSyntaxProgram, SymbolId};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionNode, TableBinaryExpression, TableBorrowExpression,
    TableCallExpression, TableMemberExpression,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    ConstDefinition, ConstSyntax, DataDefinition, DataField, DataMember, DataProperties, Item,
    Machine, State, StateParameterNode, TypeAliasDefinition,
};
use syntax_trees::statement::{
    TableLocalData, TableTransition, TransitionGuardNode, TransitionTargetNode,
};
use typed_trees::side_table::{CoercionKind, REFERENCE_ACCESS_SHARED, TypeId, TypeRefusalKind};

#[test]
fn static_alias_calls_check_the_selected_parameter_before_the_result() {
    let source = "
        data Tagged<const Count: u64> { value: u8 }
        data Sized<const Count: u64> = Tagged<size::<u64>(Count)>;
        machine size<Item>(value: Item) -> u64 { 1u64 }
    ";
    assert_types_ok(source);
    let wrong = parse_resolve_and_type(&source.replace("::<u64>", "::<bool8>"));
    assert!(
        wrong
            .typing_diagnostics()
            .iter()
            .any(|diagnostic| diagnostic.message.contains("requires `bool8`")
                && diagnostic.message.contains("alias expansion of `Sized`")),
        "{:?}",
        wrong.typing_diagnostics()
    );
}

#[test]
fn alias_payload_mismatch_names_the_declared_parameter() {
    let source = "
        data Either<Left [copy], Right [copy]> [copy] {
            case First(value: Left);
            case Second(value: Right);
        }
        data Saved<Item [copy]> = Either<u32, Item>;
        machine read() -> Saved<u32> { Saved::Second { value: 1u32 } }
    ";
    assert_types_ok(source);
    let wrong = assert_refuses_single_kind(
        &source.replace("1u32", "true"),
        TypeRefusalKind::TypeMismatch,
    );
    let diagnostics = wrong.typing_diagnostics();
    assert!(
        diagnostics[0]
            .message
            .contains("requires `Either` with `Right = u32`, but this value carries `bool`"),
        "{diagnostics:?}"
    );
}

#[test]
fn applied_alias_extent_preserves_nested_overflow() {
    let source = "
        data Bytes<const Count: u64> = [u8; (Count + 1u64) * 2u64];
        machine read(value: Bytes<1u64>) -> [u8; 4] { value }
    ";
    assert_types_ok(source);
    let wrong =
        parse_resolve_and_type(&source.replace("Bytes<1u64>", "Bytes<18446744073709551615u64>"));
    let diagnostics = wrong.typing_diagnostics();
    assert!(
        wrong
            .refusals()
            .iter()
            .zip(&diagnostics)
            .any(
                |(refusal, diagnostic)| refusal.kind == TypeRefusalKind::InvalidArrayExtent
                    && diagnostic
                        .message
                        .contains("computed array extent: exact arithmetic may overflow `u64`")
            ),
        "{diagnostics:?}"
    );
}

#[test]
fn collection_measure_accepts_length_and_refuses_legacy_len() {
    let source = "
        machine measure_slice(items: @[u8]) -> u64 { items.length }
        machine measure_array(items: [u8; 4]) -> u64 { items.length }
        machine measure_str(text: str) -> u64 { text.length }
    ";
    assert_types_ok(source);
    for bad in [
        "machine measure_slice(items: @[u8]) -> u64 { items.len }",
        "machine measure_array(items: [u8; 4]) -> u64 { items.len }",
        "machine measure_str(text: str) -> u64 { text.len }",
    ] {
        assert_refuses_kind(bad, TypeRefusalKind::UnknownField);
    }
}

#[test]
fn saved_payload_fields_keep_their_pattern_owner() {
    let source = "
        data Pair [copy] { left: u64; right: u64; }
        data Node [copy] { case Single(item: u64); case Double(item: Pair); }
        machine read(x: Node, y: Node) -> u64 {
            let outcome: u64 = match x {
                Node::Double { item as pair } ->
                    match y {
                        Node::Single { item as number } -> pair.left,
                        _ -> pair.right
                    },
                _ -> 0
            };
            outcome
        }
    ";
    assert_types_ok(source);
    assert_refuses_kind(
        &source.replace("pair.left", "number.left"),
        TypeRefusalKind::UnknownField,
    );
}

#[test]
fn a_leading_crash_does_not_set_the_match_result_type() {
    let source = "machine run(flag: bool8) crashes? Trap {
        match flag { false -> { crash Trap; }, true -> {} };
    }";
    assert_types_ok(source);
    assert_refuses_kind(
        &source.replace("crash Trap;", "1u32"),
        TypeRefusalKind::TypeMismatch,
    );
}

#[test]
fn arithmetic_match_lands_anonymous_arms_in_either_order() {
    for arms in [
        "true -> 15.0, false -> dt * 60.0",
        "false -> dt * 60.0, true -> 15.0",
        "true -> (712.0 + 252.0 + 192.0) * 0.5, false -> dt * 60.0",
    ] {
        let source = format!(
            "machine advance(frames: f32, dt: f32) -> f32 {{
                frames + match dt > 0.25 {{ {arms} }}
            }}"
        );
        let typed = assert_types_ok(&source);
        // The guard, the constant arm, and the scaling factor all land in f32.
        assert_eq!(
            typed
                .typed
                .coercions
                .iter()
                .filter(|entry| entry.kind == CoercionKind::UntypedFloatMaterialize
                    && entry.source_type == TypeId::UNTYPED_FLOAT
                    && entry.target_type == TypeId::F32)
                .count(),
            3
        );
    }
}

#[test]
fn deferred_match_arms_keep_numeric_and_uninhabited_fallbacks() {
    let source = "
        data Never requires false {}
        machine abort_now() -> Never { abort_now() }
        machine increment(value: u32) -> u32 {
            value + match value { 0 -> abort_now(), 1 -> 2, _ -> value }
        }
        machine choose(flag: bool8, value: f32) -> f32 {
            value + match flag { true -> 1.0, false -> 2.0 }
        }
        machine stop(flag: bool8) {
            match flag { true -> abort_now(), false -> abort_now() };
        }";
    let typed = assert_types_ok(source);
    assert!(typed.typed.coercions.iter().any(
        |entry| entry.kind == CoercionKind::NeverToExpected && entry.target_type == TypeId::U32
    ));
}

#[test]
fn arithmetic_peers_land_all_anonymous_match_arms() {
    let typed = assert_types_ok(
        "
        machine glow(height:f32, brazier:bool8)->f32 {
            height + match brazier {true -> 0.0, false -> 28.0}
        }
        machine count(total:u32, first:bool8)->u32 {
            total + match first {true -> 23, false -> 34}
        }
    ",
    );
    // Both arms and the match itself must share the peer's carrier.
    for target in [TypeId::F32, TypeId::U32] {
        assert_eq!(
            typed
                .typed
                .coercions
                .iter()
                .filter(|entry| entry.target_type == target)
                .count(),
            3
        );
    }
}

#[test]
fn bitwise_chains_land_each_dynamic_match_at_the_destination() {
    let typed = assert_types_ok(
        "
        machine flags(a:bool8,b:bool8,c:bool8) -> u8 {
            match a {true -> 1, false -> 0}
            | match b {true -> 2, false -> 0}
            | match c {true -> 4, false -> 0}
        }
    ",
    );
    // Six literals, three matches and two bitwise joins.
    assert_eq!(
        typed
            .typed
            .coercions
            .iter()
            .filter(|entry| entry.target_type == TypeId::U8)
            .count(),
        11
    );
}

#[test]
fn incompatible_match_arms_report_the_offending_expression() {
    for (arms, offending, expected, found) in [
        (
            "true -> 1.5, false -> count",
            "1.5",
            TypeId::U32,
            TypeId::UNTYPED_FLOAT,
        ),
        (
            "true -> small, false -> large",
            "large",
            TypeId::F32,
            TypeId::F64,
        ),
    ] {
        let source = format!(
            "machine run(flag: bool8, count: u32, small: f32, large: f64) {{
                match flag {{ {arms} }};
            }}"
        );
        let typed = parse_resolve_and_type(&source);
        assert!(
            typed.refusals().iter().any(|refusal| {
                let span = refusal.span.span;
                refusal.kind == TypeRefusalKind::TypeMismatch
                    && refusal.expected_type == Some(expected)
                    && refusal.found_type == Some(found)
                    && &source[span.start..span.end] == offending
            }),
            "{:?}",
            typed.typing_diagnostics()
        );
    }
}

#[test]
fn operation_field_origins_disambiguate_inherited_signatures() {
    let source = "
        trait Left { machine read() -> bool8 reaches none; }
        trait Right { machine read() -> u32 reaches none; }
        trait Both: Left + Right {}
        machine read_left(ops: @Both) -> bool8 { invoke ops.Left::read() }
        machine read_right(ops: @Both) -> u32 { invoke ops.Right::read() }
    ";
    assert_types_ok(source);
    assert_refuses_kind(
        &source.replace("ops.Left::read()", "ops.read()"),
        TypeRefusalKind::NotCallable,
    );
    assert_refuses_kind(
        &source.replace("ops.Left::read()", "ops.Right::read()"),
        TypeRefusalKind::TypeMismatch,
    );
}

#[test]
fn width_arguments_determine_the_closed_parameter_and_result() {
    let source = "machine keep<const Width: u64>(value: u<Width>) -> u<Width>
        requires Width > 0u64 { value }
        machine run() -> u13 { keep::<13u64>(7u13) }";
    assert_types_ok(source);
    for invalid in [
        source.replace("7u13", "7u12"),
        source.replace("13u64", "0u64"),
        source.replace("run() -> u13", "run() -> u14"),
    ] {
        assert_refuses_kind(&invalid, TypeRefusalKind::TypeMismatch);
    }
}

#[test]
fn body_tiles_preserve_forward_calls_and_refusal_order() {
    use std::fmt::Write;
    let mut source = String::from("machine first() -> u64 { last() }\n");
    for ordinal in 1..4095 {
        writeln!(source, "machine read{ordinal}() -> u64 {{ last() }}").unwrap();
    }
    source.push_str("machine before() -> u64 { true }\nmachine after() -> u64 { false }\nmachine last() -> u64 { 1u64 }");
    let program = parse_resolve_and_type(&source);
    assert!(program.resolved.is_ok());
    let refusals = program.refusals();
    assert_eq!(refusals.len(), 2, "{:?}", program.typing_diagnostics());
    for (refusal, literal) in refusals.iter().zip(["true", "false"]) {
        assert_eq!(refusal.kind, TypeRefusalKind::TypeMismatch);
        assert_eq!(refusal.span.span.start, source.find(literal).unwrap());
    }
}

#[test]
fn domain_queries_start_fresh_for_each_use_of_an_inferred_constant() {
    let source = "domain u64::Small;
        const tagged = 4u64 as +Small;
        const alias = tagged;
        machine read() {
            let first: u64 in Small = alias;
            let second: u64 in Small = alias;
        }";
    assert_types_ok(source);
    assert_refuses_single_kind(
        &source.replace("second: u64 in Small", "second: u64"),
        TypeRefusalKind::DomainConstraint,
    );
}

#[test]
fn infers_constant_carriers_from_dependencies_and_rejects_cycles() {
    let source = "const first = second;
        const second = flag();
        const mask = 2u8 + 3;
        machine flag() -> bool8 { true }
        machine read() -> bool8 { let bits: u8 = mask; first }";
    assert_types_ok(source);
    for invalid in [
        source.replace("second = flag()", "second = first"),
        source.replace("bits: u8", "bits: u16"),
        source.replace("2u8 + 3", "2u8 + 3u16"),
    ] {
        let typed = parse_resolve_and_type(&invalid);
        assert!(!typed.refusals().is_empty(), "accepted {invalid}");
    }
}

#[test]
fn cyclic_constant_uses_keep_the_inference_diagnostic() {
    let source = "const first = second; const second: u8 = 3; machine read() -> u8 { first }";
    assert_types_ok(source);
    for invalid in [
        source.replace("first = second", "first = first"),
        source.replace("second: u8 = 3", "second = third; const third = second"),
    ] {
        let typed = parse_resolve_and_type(&invalid);
        assert!(typed.resolved.is_ok(), "{invalid}");
        assert_program_refuses_kind(&typed, TypeRefusalKind::MissingAnnotation);
    }
}

#[test]
fn constant_aliases_apply_domain_casts_from_the_inside_out() {
    let source = "domain u64::Small;
        const tagged = 4u64 as +Small;
        const plain = tagged as -Small;
        machine read() { let value: u64 = plain; }";
    assert_types_ok(source);
    assert_refuses_kind(
        &source.replace("value: u64", "value: u64 in Small"),
        TypeRefusalKind::DomainConstraint,
    );
    assert_refuses_kind(
        &source.replace("4u64", "plain"),
        TypeRefusalKind::MissingAnnotation,
    );
}

fn boolean_width(program: &TypedSyntaxProgram, carrier: Option<TypeId>) -> Option<u64> {
    program.typed.type_pool.row(carrier?)?.boolean_width()
}

#[test]
fn operation_record_calls_check_the_applied_member_signature() {
    let source = "
        trait Codec<Element> { machine encode(value: Element) -> u32 reaches none; }
        machine read(codec: @Codec<bool8>) -> u32 { invoke codec.encode(true) }
    ";
    assert_types_ok(source);
    let wrong = parse_resolve_and_type(&source.replace("encode(true)", "encode(1u32)"));
    assert!(
        wrong
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == TypeRefusalKind::TypeMismatch
                && boolean_width(&wrong, refusal.expected_type) == Some(8)),
        "{:?}",
        wrong.typing_diagnostics()
    );
    assert_refuses_kind(
        "
        data Record { value: u32; }
        machine read(record: @Record) -> u32 { record.value() }
    ",
        TypeRefusalKind::NotCallable,
    );
}

fn type_with_sensor_import(source: &str, definition: &str) -> TypedSyntaxProgram {
    use syntax_trees_to_symbol_resolved_trees::source_symbols::SourceScopedTopLevelBinding;

    let client = SourceId(1);
    let library = SourceId(2);
    let tokens = crate::frontend_fixture::Lexer::new(source)
        .tokenize()
        .unwrap();
    let mut syntax = crate::frontend_fixture::parse_syntax_trees_with_id(client, &tokens).unwrap();
    let tokens = crate::frontend_fixture::Lexer::new(definition)
        .tokenize()
        .unwrap();
    crate::frontend_fixture::parse(&mut syntax, library, &tokens).unwrap();
    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
        syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
            syntax,
            sources: None,
            top_level_bindings: vec![SourceScopedTopLevelBinding::file_import(
                client, library, "sensor",
            )],
        },
    );
    assert!(
        resolved.side_table.is_ok(),
        "{:?}",
        resolved.side_table.refusals()
    );
    type_resolved_syntax_program(resolved)
}

#[test]
fn imported_visitor_checks_the_selected_machine_even_with_a_local_namesake() {
    let source = "
        data Reading { value: u64; }
        machine inspect_record_fields<T, const Visitor: |sensor|::Inspector::read>() {}
        machine read(value: u64) requires value > 0u64 {}
        machine inspect() { inspect_record_fields::<Reading, |sensor|::read>(); }
    ";
    let unbound = type_with_sensor_import(
        source,
        "public trait Inspector { machine read(value: u64); }
         public machine read(value: u64) {}",
    );
    assert_program_refuses_kind(&unbound, TypeRefusalKind::ContractMismatch);
    let valid = type_with_sensor_import(
        source,
        "public trait Inspector { machine read(value: u64); }
         public machine read(value: u64) satisfies Inspector::read {}",
    );
    assert!(valid.is_ok(), "{:?}", valid.typing_diagnostics());
    let wrong = type_with_sensor_import(
        source,
        "public trait Inspector { machine read(value: u64); }
         public machine read(value: u64) satisfies Inspector::read requires value > 0u64 {}",
    );
    assert_program_refuses_kind(&wrong, TypeRefusalKind::InspectorPrecondition);
}

#[test]
fn qualified_patterns_bind_the_payload_of_the_selected_case() {
    let check = |source: &str| {
        type_with_sensor_import(
            source,
            "public data Reading [copy] { case Word(value: u64); case Flag(value: bool8); }",
        )
    };
    let source = "machine enabled(reading: |sensor|::Reading) -> bool8 {
        transition reading { |sensor|::Reading::Flag { value } -> value, _ -> false }
    }";
    let valid = check(source);
    assert!(valid.is_ok(), "{:?}", valid.typing_diagnostics());
    let wrong = check(&source.replace("::Flag", "::Word"));
    assert!(
        wrong
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == TypeRefusalKind::TypeMismatch
                && boolean_width(&wrong, refusal.expected_type) == Some(8)
                && refusal.found_type == Some(TypeId::U64)),
        "{:?}",
        wrong.typing_diagnostics()
    );
}

#[test]
fn applies_the_selected_trait_member_in_nested_callback_calls() {
    let source = "
        data Item { value: i32; }
        data Other { value: i32; }
        trait Get<Element> { machine read(value: @Element) -> i32; }
        machine invoke<Element, const Read: Get<Element>::read>(value: @Element) -> i32 {
            nested(value)
            machine nested(value: @Element) -> i32 { Read(value) }
        }
        machine get(value: @Item) -> i32 satisfies Get<Item>::read { value.value }
        machine run(value: @Item) -> i32 { invoke::<Item, get>(value) }
    ";
    assert_types_ok(source);
    for (invalid, expected) in [
        (
            source.replace("Read(value)", "Read(true)"),
            TypeRefusalKind::TypeMismatch,
        ),
        (
            source.replace("Read(value)", "Read()"),
            TypeRefusalKind::ArityMismatch,
        ),
        (
            source.replace("satisfies Get<Item>", "satisfies Get<Other>"),
            TypeRefusalKind::ContractMismatch,
        ),
        (
            source.replace("Get<Element>::read", "u32"),
            TypeRefusalKind::NotCallable,
        ),
    ] {
        let refused = parse_resolve_and_type(&invalid);
        assert!(
            refused
                .refusals()
                .iter()
                .any(|refusal| refusal.kind == expected),
            "expected {expected:?}, got {:?}",
            refused.refusals()
        );
    }
}

#[test]
fn types_declarations_coercions_calls_and_member_fields_zero_copy() {
    let mut ast = SyntaxTrees::new(SourceId(1));

    // data Point { x: u32, y: u32 }
    let u32_ref_x = ast
        .type_references
        .insert_named(Identifier::generated("u32"));
    let u32_ref_y = ast
        .type_references
        .insert_named(Identifier::generated("u32"));
    let field_x = ast.items.append_data_member(DataMember::Field(DataField {
        name: Identifier::generated("x"),
        type_reference: u32_ref_x,
        ..Default::default()
    }));
    let _field_y = ast.items.append_data_member(DataMember::Field(DataField {
        name: Identifier::generated("y"),
        type_reference: u32_ref_y,
        ..Default::default()
    }));
    let data_item = ast.push_root_item(Item::Data(DataDefinition {
        name: Identifier::generated("Point"),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        generic_instance: None,
        properties: DataProperties::default(),
        quotient: None,
        access_policy: None,
        requires_facts: HandleSpan::empty(),
        members: HandleSpan::from_parts(field_x, 2),
    }));

    // const LIMIT: u32 = 42;
    let limit_type_ref = ast
        .type_references
        .insert_named(Identifier::generated("u32"));
    let limit_init = ast
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(42)));
    let const_item = ast.push_root_item(Item::Const(ConstDefinition::from(ConstSyntax {
        scope: Identifier::generated(""),
        name: Identifier::generated("LIMIT"),
        is_public: true,
        type_reference: limit_type_ref,
        initializer: limit_init,
    })));

    // machine read_shared(p: @Point) -> u32
    let point_ref_shared = ast
        .type_references
        .insert_named(Identifier::generated("Point"));
    let shared_point_ref = ast
        .type_references
        .insert_reference(point_ref_shared, ReferenceAccess::Shared);
    let helper_param_node = ast.items.insert_state_parameter_node(StateParameterNode {
        name: Identifier::generated("point"),
        type_reference: shared_point_ref,
        is_const: false,
        is_mutable: false,
        relevance: Default::default(),
    });
    let helper_param_handle = ast.items.append_state_parameter_handle(helper_param_node);
    let helper_return_ref = ast
        .type_references
        .insert_named(Identifier::generated("u32"));
    let helper_param_name = ast
        .expressions
        .append_identifier_path_member(Identifier::generated("point"));
    let helper_receiver_expression = ast.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(helper_param_name, 1),
        application: None,
    });
    let helper_member_expression = ast.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: helper_receiver_expression,
            access_source_span: SourceSpan::default(),
            qualifier: None,
            member: Identifier::generated("x"),
            position: None,
            case_variant: None,
        },
        SourceSpan::default(),
    );
    let helper_target = ast
        .statements
        .insert_transition_target(TransitionTargetNode::Value(helper_member_expression));
    let helper_return_stmt = ast.statements.insert_transition_statement(TableTransition {
        target: helper_target,
        ..Default::default()
    });
    let helper_stmt_slot = ast.items.append_statement_handle(helper_return_stmt);
    let helper_state = ast.items.insert_state(&State {
        name: Identifier::generated("entry"),
        parameters: HandleSpan::from_parts(helper_param_handle, 1),
        return_type: helper_return_ref,
        statements: HandleSpan::from_parts(helper_stmt_slot, 1),
        ..Default::default()
    });
    let helper_state_slot = ast.items.append_state_handle(helper_state);
    let helper_machine_item = ast.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("read_shared"),
        states: HandleSpan::from_parts(helper_state_slot, 1),
        ..Default::default()
    }));

    // machine caller(p: @mutable Point) -> u32 { let result: u32 = read_shared(p); result }
    let point_ref_mut = ast
        .type_references
        .insert_named(Identifier::generated("Point"));
    let mut_point_ref = ast
        .type_references
        .insert_reference(point_ref_mut, ReferenceAccess::Mutable);
    let caller_param_node = ast.items.insert_state_parameter_node(StateParameterNode {
        name: Identifier::generated("mutable_point"),
        type_reference: mut_point_ref,
        is_const: false,
        is_mutable: false,
        relevance: Default::default(),
    });
    let caller_param_handle = ast.items.append_state_parameter_handle(caller_param_node);
    let caller_return_ref = ast
        .type_references
        .insert_named(Identifier::generated("u32"));

    let argument_ident = ast
        .expressions
        .append_identifier_path_member(Identifier::generated("mutable_point"));
    let argument_expression = ast.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(argument_ident, 1),
        application: None,
    });
    let call_arg_span = ast
        .expressions
        .insert_expression_handles([argument_expression]);
    let call_expression = ast.expressions.insert(ExpressionNode::Call(
        syntax_trees::expression::CallRow::new(TableCallExpression {
            callee: Default::default(),
            receiver: Default::default(),
            target: Identifier::generated("read_shared"),
            target_is_static: false,
            is_runtime_invoke: false,
            lifetime_arguments: std::sync::Arc::from([]),
            machine_arguments: std::sync::Arc::from([]),
            arguments: call_arg_span,
            evidence_arguments: HandleSpan::empty(),
            operational_acknowledgement: Default::default(),
        }),
    ));
    let local_type_ref = ast
        .type_references
        .insert_named(Identifier::generated("u32"));
    let local_stmt = ast.statements.insert_local_data_statement(TableLocalData {
        name: Identifier::generated("result"),
        type_reference: local_type_ref,
        initial_value: call_expression,
        ..Default::default()
    });
    let local_stmt_slot = ast.items.append_statement_handle(local_stmt);
    let caller_state = ast.items.insert_state(&State {
        name: Identifier::generated("entry"),
        parameters: HandleSpan::from_parts(caller_param_handle, 1),
        return_type: caller_return_ref,
        statements: HandleSpan::from_parts(local_stmt_slot, 1),
        ..Default::default()
    });
    let caller_state_slot = ast.items.append_state_handle(caller_state);
    let caller_machine_item = ast.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("caller"),
        states: HandleSpan::from_parts(caller_state_slot, 1),
        ..Default::default()
    }));

    let expected_counts = ast.table_counts();
    let mut resolved_program = ResolvedSyntaxProgram::from_syntax_trees(ast);
    let point_sym = SymbolId::from_zero_based(1);
    let limit_sym = SymbolId::from_zero_based(2);
    let helper_sym = SymbolId::from_zero_based(3);
    let caller_sym = SymbolId::from_zero_based(4);
    let local_sym = SymbolId::from_zero_based(5);

    assert!(resolved_program.bind_item_symbol(data_item, point_sym));
    assert!(resolved_program.bind_item_symbol(const_item, limit_sym));
    assert!(resolved_program.bind_item_symbol(helper_machine_item, helper_sym));
    assert!(resolved_program.bind_item_symbol(caller_machine_item, caller_sym));
    assert!(resolved_program.bind_type_symbol(point_ref_shared, point_sym));
    assert!(resolved_program.bind_type_symbol(point_ref_mut, point_sym));
    assert!(resolved_program.bind_expression_symbol(call_expression, helper_sym));
    assert!(resolved_program.bind_local_symbol(local_stmt, local_sym));

    let typed_program: TypedSyntaxProgram = type_resolved_syntax_program(resolved_program);
    assert!(
        typed_program.is_ok(),
        "refusals: {:?}",
        typed_program.refusals()
    );
    assert_eq!(typed_program.ast.table_counts(), expected_counts);

    // Const initializer untyped int 42 materializes to u32 with a coercion entry.
    assert_eq!(typed_program.item_type(const_item), Some(TypeId::U32));
    assert_eq!(typed_program.expression_type(limit_init), Some(TypeId::U32));
    let limit_coercion = typed_program
        .coercion_for_expression(limit_init)
        .expect("untyped int literal should record materialization coercion");
    assert_eq!(limit_coercion.kind, CoercionKind::UntypedIntMaterialize);
    assert_eq!(limit_coercion.source_type, TypeId::UNTYPED_INT);
    assert_eq!(limit_coercion.target_type, TypeId::U32);

    // Member access `point.x` resolves field index 0 and type u32.
    assert_eq!(
        typed_program.expression_type(helper_member_expression),
        Some(TypeId::U32)
    );
    assert_eq!(
        typed_program.member_field_for_expression(helper_member_expression),
        Some(0)
    );

    // Call `read_shared(mutable_point)` records call target, reborrow coercion, and local type.
    assert_eq!(
        typed_program.call_target_for_expression(call_expression),
        Some(helper_sym.raw())
    );
    assert_eq!(
        typed_program.expression_type(call_expression),
        Some(TypeId::U32)
    );
    assert_eq!(typed_program.local_type(local_stmt), Some(TypeId::U32));
    let reborrow = typed_program
        .coercion_for_expression(argument_expression)
        .expect("mutable ref passed to shared param should record reborrow coercion");
    assert_eq!(reborrow.kind, CoercionKind::MutableToSharedReference);
    assert_eq!(
        typed_program.type_reference_type(mut_point_ref),
        Some(reborrow.source_type)
    );
    // The argument keeps its mutable type. The reborrow records the
    // shared parameter destination separately at that same expression.
    assert_eq!(
        typed_program.expression_type(argument_expression),
        Some(reborrow.source_type)
    );
    assert_eq!(
        typed_program.type_reference_type(shared_point_ref),
        Some(reborrow.target_type)
    );
    let target_row = typed_program
        .typed
        .type_pool
        .row(reborrow.target_type)
        .expect("coercion target should exist in TypePool");
    assert_eq!(target_row.data_second, REFERENCE_ACCESS_SHARED);

    assert!(typed_program.typed.metrics.lowered_type_refs > 0);
    assert!(typed_program.typed.metrics.typed_expressions > 0);
    assert_eq!(typed_program.typed.metrics.local_bindings_indexed, 1);
}

#[test]
fn refuses_type_mismatch_non_bool_condition_and_alias_cycle_fail_closed() {
    let mut ast = SyntaxTrees::new(SourceId(2));

    // Self-referential type alias cycle: type Loop = Loop;
    let loop_ref = ast
        .type_references
        .insert_named(Identifier::generated("Loop"));
    let alias_item = ast.push_root_item(Item::TypeAlias(TypeAliasDefinition {
        name: Identifier::generated("Loop"),
        is_public: false,
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        authored_expansion: loop_ref,
        expansion: loop_ref,
        asserted_multiplicity: None,
    }));

    // Const mismatch: const BAD: bool = 1u32 + true;
    let bool_ref = ast
        .type_references
        .insert_named(Identifier::generated("bool"));
    let int_expression = ast
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let bool_expression = ast.expressions.insert(ExpressionNode::Boolean(true));
    let bad_add = ast
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: int_expression,
            operator: BinaryOperator::Add,
            right: bool_expression,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    ast.expressions
        .set_source_span(bad_add, SourceSpan::new(SourceId(2), Span::new(10, 20)));
    let bad_const = ast.push_root_item(Item::Const(ConstDefinition::from(ConstSyntax {
        scope: Identifier::generated(""),
        name: Identifier::generated("BAD"),
        is_public: false,
        type_reference: bool_ref,
        initializer: bad_add,
    })));

    // Machine with non-bool transition guard: when 7 -> ...
    let guard_expression = ast
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(7)));
    let borrowed_guard = ast
        .expressions
        .insert(ExpressionNode::Borrow(TableBorrowExpression {
            target: guard_expression,
            access: ReferenceAccess::Shared,
        }));
    let guard_stmt = ast.statements.insert_transition_statement(TableTransition {
        guard: TransitionGuardNode::When(borrowed_guard),
        ..Default::default()
    });
    let guard_stmt_slot = ast.items.append_statement_handle(guard_stmt);
    let unit_return = ast.type_references.insert_unit();
    let machine_state = ast.items.insert_state(&State {
        name: Identifier::generated("entry"),
        return_type: unit_return,
        statements: HandleSpan::from_parts(guard_stmt_slot, 1),
        ..Default::default()
    });
    let state_slot = ast.items.append_state_handle(machine_state);
    let _machine_item = ast.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("bad_guard"),
        states: HandleSpan::from_parts(state_slot, 1),
        ..Default::default()
    }));

    let mut resolved_program = ResolvedSyntaxProgram::from_syntax_trees(ast);
    let loop_sym = SymbolId::from_zero_based(1);
    let bad_const_sym = SymbolId::from_zero_based(2);
    assert!(resolved_program.bind_item_symbol(alias_item, loop_sym));
    assert!(resolved_program.bind_type_symbol(loop_ref, loop_sym));
    assert!(resolved_program.bind_item_symbol(bad_const, bad_const_sym));

    let typed = type_resolved_syntax(
        &resolved_program.ast,
        &resolved_program.dense_index,
        &resolved_program.side_table,
    );
    assert!(!typed.is_ok());

    let refusal_kinds: Vec<TypeRefusalKind> = typed.refusals().iter().map(|r| r.kind).collect();
    assert!(
        refusal_kinds.contains(&TypeRefusalKind::AliasCycle),
        "expected AliasCycle in {refusal_kinds:?}"
    );
    assert!(
        refusal_kinds.contains(&TypeRefusalKind::InvalidOperator),
        "expected InvalidOperator in {refusal_kinds:?}"
    );
    assert!(
        refusal_kinds.contains(&TypeRefusalKind::NonBoolCondition),
        "expected NonBoolCondition in {refusal_kinds:?}"
    );
}

fn parse_resolve_and_type(source: &str) -> TypedSyntaxProgram {
    type_fixture(source, false)
}

fn assert_types_ok(source: &str) -> TypedSyntaxProgram {
    let program = parse_resolve_and_type(source);
    assert!(
        program.is_ok(),
        "expected source to type cleanly; stage02={:?}, stage03={:?}, diagnostics={:?}",
        program.resolved.refusals(),
        program.refusals(),
        program.typing_diagnostics()
    );
    program
}

fn assert_typed_ok(source: &str) -> TypedSyntaxProgram {
    let program = parse_resolve_and_type(source);
    assert!(
        program.typed.is_ok(),
        "expected typed side table to succeed; stage03={:?}, messages={:?}",
        program.refusals(),
        program.refusal_messages
    );
    program
}

fn assert_program_refuses_kind(program: &TypedSyntaxProgram, expected_kind: TypeRefusalKind) {
    assert!(
        program
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == expected_kind),
        "expected refusal {expected_kind:?}, got stage02={:?}, stage03={:?}, diagnostics={:?}",
        program.resolved.refusals(),
        program.refusals(),
        program.typing_diagnostics()
    );
}

fn assert_refuses_kind(source: &str, expected_kind: TypeRefusalKind) -> TypedSyntaxProgram {
    let program = parse_resolve_and_type(source);
    assert_program_refuses_kind(&program, expected_kind);
    program
}

fn assert_refuses_single_kind(source: &str, expected_kind: TypeRefusalKind) -> TypedSyntaxProgram {
    let program = parse_resolve_and_type(source);
    assert!(
        matches!(program.refusals(), [refusal] if refusal.kind == expected_kind),
        "expected single refusal {expected_kind:?}, got {:?} ({:?})",
        program.refusals(),
        program.typing_diagnostics()
    );
    program
}

fn assert_program_diagnostic_contains(program: &TypedSyntaxProgram, fragment: &str) {
    let diagnostics = program.typing_diagnostics();
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains(fragment)),
        "expected diagnostic containing {fragment:?}, got {diagnostics:?}"
    );
}

fn assert_diagnostic_contains(source: &str, fragment: &str) -> TypedSyntaxProgram {
    let program = parse_resolve_and_type(source);
    assert_program_diagnostic_contains(&program, fragment);
    program
}

fn assert_program_refusal_message_contains(program: &TypedSyntaxProgram, fragment: &str) {
    assert!(
        program
            .refusal_messages
            .iter()
            .any(|message| message.contains(fragment)),
        "expected refusal message containing {fragment:?}, got {:?}",
        program.refusal_messages
    );
}

fn assert_refusal_message_contains(source: &str, fragment: &str) -> TypedSyntaxProgram {
    let program = parse_resolve_and_type(source);
    assert_program_refusal_message_contains(&program, fragment);
    program
}

fn assert_refuses_kind_and_diagnostic(
    source: &str,
    expected_kind: TypeRefusalKind,
    fragment: &str,
) -> TypedSyntaxProgram {
    let program = assert_refuses_kind(source, expected_kind);
    assert_program_diagnostic_contains(&program, fragment);
    program
}

fn assert_refuses_kind_and_message(
    source: &str,
    expected_kind: TypeRefusalKind,
    fragment: &str,
) -> TypedSyntaxProgram {
    let program = assert_refuses_kind(source, expected_kind);
    assert_program_refusal_message_contains(&program, fragment);
    program
}

fn assert_typing_fails(source: &str) -> TypedSyntaxProgram {
    let program = parse_resolve_and_type(source);
    assert!(
        !program.is_ok(),
        "expected source to fail typing, but it succeeded"
    );
    program
}

// Supply the admitted declarations that a real source map contributes.
// The same syntax without the bindings must have ordinary user semantics.
fn type_fixture(source: &str, layout_fixture: bool) -> TypedSyntaxProgram {
    let tokens = crate::frontend_fixture::Lexer::new(source)
        .tokenize()
        .unwrap_or_else(|err| panic!("lexing failed: {err:?}"));
    let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(SourceId(1), &tokens)
        .unwrap_or_else(|err| panic!("parsing failed: {err:?}"));
    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
        syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
            syntax,
            sources: None,
            top_level_bindings: Vec::new(),
        },
    );
    let mut resolved = resolved;
    if layout_fixture {
        use symbol_resolved_trees::side_table::IntrinsicDeclaration;
        for &item in &resolved.ast.roots.items {
            let intrinsic = match resolved.ast.items.item(item) {
                Item::Data(data) => match data.name.as_str(&resolved.ast) {
                    "LayoutStorage" => IntrinsicDeclaration::LayoutStorage,
                    name => match IntrinsicDeclaration::layout_data(name) {
                        Some(kind) => kind,
                        None => continue,
                    },
                },
                Item::Machine(machine)
                    if matches!(machine.name.as_str(&resolved.ast), "parameter" | "callable") =>
                {
                    IntrinsicDeclaration::Reflection
                }
                Item::Conformance(_)
                | Item::Const(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::Trait(_)
                | Item::TypeAlias(_) => continue,
            };
            let symbol = resolved
                .side_table
                .item_symbol(&resolved.dense_index, item)
                .unwrap();
            resolved.side_table.intrinsics.push((symbol, intrinsic));
        }
        resolved.side_table.intrinsics.sort_by_key(|entry| entry.0);
    }
    type_resolved_syntax_program(resolved)
}

#[test]
fn inline_implementation_members_keep_their_application() {
    let source = r#"
        trait Tag { machine mark(); }
        Choice<const Index: u64> satisfies Tag { machine mark() {} }
        data Holder<const Policy: Tag> [copy] { value: u64; }
        machine read(item: Holder<Choice<7u64>>) -> u64 {
            let copied: Holder<Choice<7u64>> = item;
            copied.value
        }
    "#;
    assert_types_ok(source);
    assert_diagnostic_contains(
        &source.replace("7u64>> = item", "8u64>> = item"),
        "these types select different implementations",
    );
}

#[test]
fn data_implementation_arguments_check_the_applied_trait_in_declarations() {
    let declarations = "
        trait Layout<T> {}
        boundary data Storage<T, const Policy: Layout<T>>;
    ";
    for (selection, implementation) in [
        ("Selected", "Selected satisfies Layout<u8> {}"),
        ("Selected<u8>", "Selected<T> satisfies Layout<T> {}"),
    ] {
        for usage in [
            "data View = Storage<u8, Policy>;",
            "data View { value: Storage<u8, Policy>; }",
            "machine read(value: Storage<u8, Policy>) {}",
            "machine read() { let value: Storage<u8, Policy>; }",
        ] {
            let usage = usage.replace("Policy", selection);
            for source in [
                format!("{declarations} {implementation} {usage}"),
                format!("{declarations} {usage} {implementation}"),
            ] {
                assert_types_ok(&source);
                let wrong = source.replace("Storage<u8", "Storage<i8");
                let invalid = parse_resolve_and_type(&wrong);
                let message = format!(
                    "implementation `{selection}` supplies `Layout<u8>` but this parameter requires `Layout<i8>`"
                );
                assert_program_refuses_kind(&invalid, TypeRefusalKind::ContractMismatch);
                assert_program_diagnostic_contains(&invalid, &message);
            }
        }
    }
}

#[test]
fn provider_arithmetic_is_checked_before_alias_projection() {
    for owner in ["Storage", "Pick"] {
        for carrier in ["u64", "u8"] {
            let application = |expression: &str| {
                format!(
                    "trait Layout<T> {{}}
                     boundary data Storage<T, const P: Layout<T>>;
                     data Pick<T, const P: Layout<T>> = T;
                     Local<X, const N: {carrier}, U> satisfies Layout<U> {{}}
                     data View = {owner}<u8, Local<i8, {expression}, u8>>;"
                )
            };
            for valid in ["1 + 1", "(4 - 3) * 2", "9 / 3", "7 % 5"] {
                let source = application(valid);
                assert_types_ok(&source);
            }
            let wrong = if carrier == "u8" {
                "1u64 + 1u64"
            } else {
                "1u8 + 1u8"
            };
            let overflow = if carrier == "u8" {
                "(255u8 + 1u8) - 254u8"
            } else {
                "18446744073709551615u64 + 1u64"
            };
            for invalid in ["1 / 0", "3 % (2 - 2)"] {
                let source = application(invalid);
                assert_diagnostic_contains(&source, "by zero");
            }
            if carrier == "u8" {
                assert_types_ok(&application("255"));
                assert_typing_fails(&application("256"));
            }
            for invalid in ["1 - 2", wrong, overflow] {
                let source = application(invalid);
                assert_typing_fails(&source);
            }
        }
    }
}

#[test]
fn provider_argument_kinds_are_checked_before_alias_projection() {
    let provider = "Local<X, const N: u64, U> satisfies Layout<U> {}";
    for owner in ["Storage", "Pick"] {
        for provider_first in [true, false] {
            let program = |arguments: &str| {
                let view = format!("data View = {owner}<u8, Local<{arguments}>>;");
                let (first, second) = if provider_first {
                    (provider, view.as_str())
                } else {
                    (view.as_str(), provider)
                };
                format!(
                    "trait Layout<T> {{}}
                     boundary data Storage<T, const P: Layout<T>>;
                     data Pick<T, const P: Layout<T>> = T;
                     {first}
                     {second}"
                )
            };
            let source = program("i8, 2u64, u8");
            assert_types_ok(&source);
            for bad in ["i8, i8, u8", "i8, 2u8, u8", "2u64, 2u64, u8"] {
                let source = program(bad);
                assert_refuses_single_kind(&source, TypeRefusalKind::TypeMismatch);
            }
        }
    }
}

#[test]
fn implementation_arguments_require_the_complete_provider_application() {
    let generic = "Selected<X> satisfies Layout<X> {}";
    for (bound, provider, good, bad) in [
        ("Layout<T>", generic, "Selected<u8>", "Selected"),
        ("Layout<T>", generic, "Selected<u8>", "Selected<u8, i8>"),
        (
            "Layout<T>",
            "Selected satisfies Layout<u8> {}",
            "Selected",
            "Selected<u8>",
        ),
        (
            "Marker",
            "Selected<X, const N: u64> satisfies Marker {}",
            "Selected<u8, 2u64>",
            "Selected<u8>",
        ),
    ] {
        for owner in ["Storage", "Projected", "Forward"] {
            let application = |selection: &str| {
                format!(
                    "trait Layout<T> {{}}
                 trait Marker {{}}
                 boundary data Storage<T, const P: {bound}>;
                 data Projected<T, const P: {bound}> = T;
                 data Forward<T, const P: {bound}> = Storage<T, P>;
                 data View = {owner}<u8, {selection}>;
                 {provider}"
                )
            };
            let source = application(good);
            assert_types_ok(&source);

            let wrong = application(bad);
            assert_refuses_single_kind(&wrong, TypeRefusalKind::ArityMismatch);
        }
    }
}

#[test]
fn alias_implementation_bounds_hold_even_when_the_expansion_erases_the_provider() {
    for (alias, extra) in [
        ("data Applied<X, const P: Layout<X>> = X;", ""),
        ("data Applied<X, const P: Layout<X>> = Wrap<X>;", ""),
        ("data Applied<X, const P: Layout<X>> = Storage<X, P>;", ""),
        ("data Applied<X, const P: Layout<X>> = Storage<u8, P>;", ""),
        (
            "data Applied<X, const P: Layout<X>, const N: u64> = [X; N];",
            ", 2u64",
        ),
    ] {
        for (argument, provider) in [
            ("Selected", "Selected satisfies Layout<u8> {}"),
            ("Selected<u8>", "Selected<T> satisfies Layout<T> {}"),
        ] {
            let source = format!(
                "trait Layout<T> {{}}
                 boundary data Storage<T, const P: Layout<T>>;
                 data Wrap<T> {{ value: T; }}
                 {alias}
                 data View = Applied<u8, {argument}{extra}>;
                 {provider}"
            );
            assert_types_ok(&source);

            let wrong = source.replace("Applied<u8", "Applied<i8");
            let invalid = parse_resolve_and_type(&wrong);
            let message = format!(
                "implementation `{argument}` supplies `Layout<u8>` but this parameter requires `Layout<i8>`"
            );
            let diagnostics = invalid.typing_diagnostics();
            assert_eq!(
                diagnostics
                    .iter()
                    .filter(|d| d.message.contains(&message))
                    .count(),
                1,
                "{wrong}: {diagnostics:?}"
            );
        }
    }
}

#[test]
fn applied_aliases_check_implementation_arguments_after_substitution() {
    for application in [
        "data Applied<X> = Storage<X, Selected>; data View = Applied<u8>;",
        "data Applied<X, const P: Layout<X>> = Storage<X, P>; data View = Applied<u8, Selected>;",
    ] {
        let source = format!(
            "trait Layout<T> {{}}
            boundary data Storage<T, const P: Layout<T>>;
            Selected satisfies Layout<u8> {{}}
            {application}"
        );
        assert_types_ok(&source);
        assert_refuses_kind(
            &source.replace("Applied<u8", "Applied<i8"),
            TypeRefusalKind::ContractMismatch,
        );
    }
}

#[test]
fn alias_substitution_checks_implementation_arguments_inside_composites() {
    for application in [
        "data Applied<X> = Box<Storage<X, Selected>>; data View = Applied<u8>;",
        "data Applied<X> = [Storage<X, Selected>; 2]; data View = Applied<u8>;",
        "data Applied<X> = machine(value: @Storage<X, Selected>); data View = Applied<u8>;",
        "data Applied<X> = machine() -> Storage<X, Selected>; data View = Applied<u8>;",
        "data Applied<X> = machine(value: @Storage<X, Selected>) -> Storage<X, Selected>; data View = Applied<u8>;",
        "data Inner<T> = Box<Storage<T, Selected>>; data Applied<X> = Box<Inner<X>>; data View = Applied<u8>;",
        "data Applied<X, const P: Layout<X>> = Box<[Storage<X, P>; 2]>; data View = Applied<u8, Selected>;",
        "data Applied<X, const N: u64> = [Storage<X, Selected>; N]; data View = Applied<u8, 2u64>;",
    ] {
        let source = format!(
            "trait Layout<T> {{}}
            boundary data Storage<T, const P: Layout<T>>;
            Selected satisfies Layout<u8> {{}}
            data Box<T> {{ inner: T; }}
            {application}"
        );
        assert_types_ok(&source);
        let invalid = parse_resolve_and_type(&source.replace("Applied<u8", "Applied<i8"));
        let diagnostics = invalid.typing_diagnostics();
        assert_eq!(
            diagnostics.iter().filter(|error| error.message.contains(
                "implementation `Selected` supplies `Layout<u8>` but this parameter requires `Layout<i8>`"
            )).count(),
            1,
            "{application}: {diagnostics:?}"
        );
    }
}

#[test]
fn nested_data_implementation_arguments_follow_applied_parent_traits() {
    let source = "
        trait Layout<T> {}
        trait Compact<T> : Layout<T> {}
        Selected<T> satisfies Compact<T> {}
        boundary data Storage<T, const Policy: Layout<T>>;
        data Wrap<T> { value: T; }
        data View = Wrap<Wrap<Wrap<Wrap<Storage<u8, Selected<u8>>>>>>;
    ";
    assert_types_ok(source);
    for wrong in [
        source.replace("Storage<u8", "Storage<i8"),
        source.replace(" : Layout<T>", ""),
    ] {
        assert_refuses_kind(&wrong, TypeRefusalKind::ContractMismatch);
    }
}

#[test]
fn deeply_nested_implementation_arguments_require_a_proven_match() {
    let nested = format!("{}u8{}", "Wrap<".repeat(16), ">".repeat(16));
    let source = format!(
        "
        trait Layout<T> {{}}
        data Wrap<T> {{ value: T; }}
        boundary data Storage<T, const Policy: Layout<T>>;
        Selected satisfies Layout<{nested}> {{}}
        data View = Storage<{nested}, Selected>;
    "
    );
    assert_types_ok(&source);
    assert_refuses_kind(
        &source.replacen("u8", "i8", 1),
        TypeRefusalKind::ContractMismatch,
    );
}

#[test]
fn const_implementation_arguments_preserve_identity_at_destinations() {
    let source = r#"
        trait Tag<T> {}
        First<T> satisfies Tag<T> {}
        Second satisfies Tag<u32> {}
        data Boxed<T, const Policy: Tag<T>> [copy] { value: T; }
        data Original = Boxed<u32, First<u32>>;
        machine read(item: Original) -> u32 {
            let copied: Boxed<u32, First<u32>> = item;
            copied.value
        }
    "#;
    assert_types_ok(source);
    // Empty implementations of the same schema carry no distinct selections.
    assert_types_ok(&source.replace("First<u32>> = item", "Second> = item"));

    // Each inline member has its own declaration even when the bodies match.
    let source = source
        .replace("trait Tag<T> {}", "trait Tag<T> { machine mark(); }")
        .replace(
            "satisfies Tag<T> {}",
            "satisfies Tag<T> { machine mark() {} }",
        )
        .replace(
            "satisfies Tag<u32> {}",
            "satisfies Tag<u32> { machine mark() {} }",
        );
    assert_types_ok(&source);
    let invalid = parse_resolve_and_type(&source.replace("First<u32>> = item", "Second> = item"));
    assert!(
        invalid.typing_diagnostics().iter().any(|error| {
            error.message.contains("Boxed<u32, Second>")
                && error.message.contains("Boxed<u32, First<u32>>")
                && error
                    .message
                    .contains("these types select different implementations")
        }),
        "{:?}",
        invalid.typing_diagnostics()
    );
}

#[test]
fn selected_machine_application_records_the_nested_builtin_operand() {
    let source = "
        data Callback = machine(value: u64) -> u64;
        machine selected<T, const Salt: u64>(value: T) -> T { value }
        machine invoke<const Target: Callback>() -> u64 { Target(1u64) }
        machine main() -> u64 { invoke::<selected<u64, 7>>() }
    ";
    let program = assert_types_ok(source);
    let start = source.find("u64, 7").unwrap();
    let operand = SourceSpan::new(SourceId(1), Span::new(start, start + 3));
    assert_eq!(program.typed.builtin_operand(operand), Some(TypeId::U64));
}

#[test]
fn layout_queries_follow_the_selected_declaration() {
    use language_core::data_layout_queries::DataLayoutQueryKind;
    use symbol_resolved_trees::side_table::CallRouteKind;

    for query in [DataLayoutQueryKind::Size, DataLayoutQueryKind::Alignment] {
        let name = query.target_name();
        let builtin = assert_types_ok(&format!("machine read() -> u64 {{ {name}::<u24>() }}"));
        let width = builtin
            .dense_index
            .expressions
            .handles()
            .find_map(|(_, handle)| {
                let ExpressionNode::Call(call) = builtin.ast.expressions.expression(handle) else {
                    return None;
                };
                let arguments = if call.machine_arguments.is_empty() {
                    let ExpressionNode::Name {
                        application: Some(application),
                        ..
                    } = builtin.ast.expressions.expression(call.callee)
                    else {
                        return None;
                    };
                    &application.arguments[..]
                } else {
                    &call.machine_arguments[..]
                };
                let argument = arguments.first()?;
                let operand = if argument.type_reference.is_valid() {
                    builtin.type_reference_type(argument.type_reference)?
                } else {
                    builtin
                        .typed
                        .builtin_operand(argument.path.first()?.source_span())?
                };
                Some(builtin.typed.type_pool.row(operand)?.data_second)
            });
        assert_eq!(width, Some(24));
        assert!(
            builtin
                .resolved
                .call_routes
                .iter()
                .any(|row| row.route.kind == CallRouteKind::DataLayout(query))
        );

        let requirement = assert_types_ok(&format!(
            "data Packet {{ field: u32; }} boundary trait Measure {{ machine bytes() -> u64 reaches none ensures result == {name}::<Packet>(); }}"
        ));
        let route = requirement
            .resolved
            .call_routes
            .iter()
            .find(|row| row.route.kind == CallRouteKind::DataLayout(query))
            .expect("layout query in a bodyless requirement");
        let operand = requirement
            .typed
            .applied_call_argument(route.expression_slot, 0)
            .expect("typed layout operand on the contract call");
        assert_eq!(
            requirement.typed.type_pool.kind(operand),
            Some(typed_trees::side_table::TypeKind::Data)
        );

        let local = assert_types_ok(&format!(
            "machine {name}<T>() -> bool8 {{ true }} machine read() -> bool8 {{ {name}::<u24>() }}"
        ));
        assert!(
            !local
                .resolved
                .call_routes
                .iter()
                .any(|row| matches!(row.route.kind, CallRouteKind::DataLayout(_)))
        );
    }
}

#[test]
fn types_generics_substitution_aliases_and_arbitrary_width_ints_end_to_end() {
    let source = "
        data Wrapper<T> { item: T; tag: u7; }
        data Boxed<T> = Wrapper<T>;

        machine identity<T>(value: T) -> T { value }

        machine use_generics() -> i32 {
            let boxed: Boxed<i32> = Wrapper::<i32> { item: 42, tag: 3 };
            let extracted: i32 = boxed.item;
            let explicit: i32 = identity::<i32>(extracted);
            let inferred: i32 = identity(explicit);
            inferred
        }
    ";

    let typed_program = assert_types_ok(source);

    // Verify `boxed.item` recorded a substituted `FieldApplicationEntry` with type `i32`.
    assert!(
        typed_program
            .typed
            .field_applications
            .iter()
            .any(|entry| entry.field_type == TypeId::I32),
        "expected substituted generic field type i32 in {:?}",
        typed_program.typed.field_applications
    );
}

#[test]
fn case_calls_name_the_non_callable_case_before_destination_typing() {
    assert_refusal_message_contains(
        "
        data Choice { case Ready; }
        machine make() -> Choice { Choice::Ready() }
    ",
        "a case is not a machine",
    );
}

#[test]
fn types_sum_variants_match_destructuring_and_pattern_bindings_end_to_end() {
    let source = "
        data Option<T> {
            case None;
            case Some(value: T);
        }

        machine unwrap_or(opt: Option<i32>, fallback: i32) -> i32 {
            transition opt {
                Option::Some { value as v } -> v,
                Option::None -> fallback
            }
        }

        machine make_some() -> Option<i32> {
            let constructed: Option<i32> = Option::Some { value: 99 };
            constructed
        }
    ";

    assert_types_ok(source);
}

#[test]
fn types_attached_methods_multi_state_transitions_and_overloads_end_to_end() {
    let source = "
        data Counter { value: i32; }

        trait Readable<T> {
            machine read(counter: @T) -> i32;
        }

        CounterReadable satisfies Readable<Counter> {
            machine read(counter: @Counter) -> i32 { counter.value }
        }

        machine convert(x: i32) -> i32 { x + 1 }
        machine convert(flag: bool8) -> i32 {
            transition flag {
                true -> 1,
                false -> 0
            }
        }

        machine count_down(start: i32) -> i32 {
            loop_step(start, 0)
            machine loop_step(remaining: i32, acc: i32) -> i32 {
                transition remaining > 0 {
                    true -> loop_step(remaining - 1, acc + remaining),
                    false -> acc
                }
            }
        }

        machine caller(c: @mutable Counter) -> i32 {
            let a: i32 = c.read();
            let b: i32 = convert(a);
            let d: i32 = convert(true);
            let total: i32 = count_down(3);
            b + d + total
        }
    ";

    let typed_program = assert_types_ok(source);

    // Both `convert(a)` and `convert(true)` should resolve to distinct overload targets.
    let mut convert_targets = Vec::new();
    for (_, expression_handle) in typed_program.dense_index.expressions.handles() {
        if let ExpressionNode::Call(call) =
            typed_program.ast.expressions.expression(expression_handle)
            && (call.target.as_str(&typed_program.ast) == "convert"
                || (call.callee.is_valid()
                    && matches!(
                        typed_program.ast.expressions.expression(call.callee),
                        ExpressionNode::Name { members, .. }
                            if typed_program
                                .ast
                                .expressions
                                .identifier_path_members(*members)
                                .last()
                                .is_some_and(|id| id.as_str(&typed_program.ast) == "convert")
                    )))
            && let Some(target) = typed_program.call_target_for_expression(expression_handle)
        {
            convert_targets.push(target);
        }
    }
    assert_eq!(convert_targets.len(), 2);
    assert_ne!(
        convert_targets[0], convert_targets[1],
        "same-arity overloads convert(i32) and convert(bool8) must resolve to distinct symbols"
    );
}

#[test]
fn field_typing_preserves_all_twelve_fixed_array_layers() {
    let source = "
        data Packet { bytes: [[[[[[[[[[[[u8; 1]; 1]; 1]; 1]; 1]; 1]; 1]; 1]; 1]; 1]; 1]; 1]; }
        machine first(packet: @Packet) -> u8 {
            packet.bytes[0][0][0][0][0][0][0][0][0][0][0][0]
        }
    ";
    assert_types_ok(source);

    assert_refuses_kind(
        &source.replacen("[0]", "", 1),
        TypeRefusalKind::TypeMismatch,
    );
}

#[test]
fn types_traits_conformances_domains_slices_and_arrays_end_to_end() {
    let source = "
        data Metric { raw: i32; }

        domain i32::Positive requires self > 0i32;

        trait Scorable<T> {
            machine score(metric: @T) -> i32;
        }

        MetricScorable satisfies Scorable<Metric> {
            machine score(metric: @Metric) -> i32 { metric.raw }
        }

        machine sum_first(items: [i32]) -> i32 {
            let count: u64 = items.length;
            transition count > 0 {
                true -> items[0],
                false -> 0
            }
        }

        machine driver(m: Metric) -> i32 {
            let arr: [i32; 3] = [1, 2, 3];
            let first: i32 = sum_first(arr);
            let s: i32 = m.score();
            first + s
        }
    ";

    assert_types_ok(source);
}

#[test]
fn checks_trait_coherence_missing_methods_and_signature_mismatches() {
    // Per `wiki/spec/language/conformances.md#declaration-and-selection`, distinct named
    // conformances may satisfy the same trait application with different machines.
    let distinct_named_conformances = "
        data Item { value: i32; }
        trait Measure<T> {
            machine score(item: @T) -> i32;
        }
        First satisfies Measure<Item> {
            machine score(item: @Item) -> i32 { item.value }
        }
        Second satisfies Measure<Item> {
            machine score(item: @Item) -> i32 { item.value + 1 }
        }
    ";
    assert_types_ok(distinct_named_conformances);

    let missing_method = "
        data Item { value: i32; }
        trait Measure<T> {
            machine score(item: @T) -> i32;
        }
        Missing satisfies Measure<Item> {}
    ";
    assert_refuses_kind(missing_method, TypeRefusalKind::ContractMismatch);

    let wrong_signature = "
        data Item { value: i32; }
        trait Measure<T> {
            machine score(item: @T) -> i32;
        }
        WrongSig satisfies Measure<Item> {
            machine score(item: @Item) -> bool8 { true }
        }
    ";
    assert_refuses_kind(wrong_signature, TypeRefusalKind::ContractMismatch);
}

#[test]
fn validates_lifetime_declarations_outlives_and_dangling_local_borrows() {
    let valid_lifetime = "
        machine pick<'a>(value: @'a i32) -> @'a i32 { value }
    ";
    let ok_program = assert_types_ok(valid_lifetime);
    assert!(ok_program.typed.metrics.borrow_checks >= 1);

    let undeclared_lifetime = "
        machine bad(value: @'missing i32) -> i32 { 0 }
    ";
    assert_refuses_kind(
        undeclared_lifetime,
        TypeRefusalKind::InvalidLifetimeArgument,
    );

    let outlives_mismatch = "
        machine wrong_return<'a, 'b>(first: @'a i32, second: @'b i32) -> @'a i32 {
            second
        }
    ";
    assert_refuses_kind(outlives_mismatch, TypeRefusalKind::InvalidLifetimeArgument);

    let dangling_local = "
        machine escape<'a>() -> @'a i32 {
            let local_value: i32 = 7;
            @local_value
        }
    ";
    assert_refuses_kind(dangling_local, TypeRefusalKind::BorrowTarget);
}

#[test]
fn folds_const_array_extents_and_substitutes_const_generic_buffers() {
    let valid_const_extents = "
        const BASE: u64 = 2u64;
        const TOTAL: u64 = BASE + 1u64;

        data Buffer<const N: u64> {
            bytes: [u8; N];
        }

        machine use_arrays(buf: Buffer<4u64>) -> u8 {
            let nums: [i32; TOTAL] = [10, 20, 30];
            let sized: [u8; 4] = buf.bytes;
            let _check: i32 = nums[0];
            sized[0]
        }
    ";
    assert_types_ok(valid_const_extents);

    let mismatched_const_extent = "
        const BASE: u64 = 2u64;
        const TOTAL: u64 = BASE + 1u64;

        machine bad_array() -> i32 {
            let nums: [i32; TOTAL] = [10, 20];
            nums[0]
        }
    ";
    assert_refuses_kind(mismatched_const_extent, TypeRefusalKind::TypeMismatch);
}

#[test]
fn resolves_and_types_data_requires_self_and_callable_data_alias_invokes() {
    let source = "
        data Outcome [copy]
            requires (self in Outcome::Empty) || ((self in Outcome::Ready) && (self.value <= 50))
        {
            case Empty;
            case Ready(value: u64);
        }

        data Counter [copy] requires self.value <= 60 {
            value: i32;
        }

        data CombineOperation = machine(left: u64, right: u64) -> u64
            reaches none
            requires left <= 60u64
            ensures result <= 100u64;

        machine probe(selected: CombineOperation, a: u64, b: u64) -> u64
        invokes selected
        {
            invoke selected(a, b)
        }
    ";
    assert_types_ok(source);
}

#[test]
fn scalar_binding_arithmetic_requires_a_declared_operator() {
    let addition = "
        machine + Small::add(left: u64 in Small, right: u64 in Small) -> u64 in Small {
            ((left as -Small) +% (right as -Small)) as +Small
        }";
    for body in [
        "let y: u64 in Small = n + n;",
        "mutable y: u64 in Small = n; y = y + n;",
    ] {
        let source = format!(
            "domain u64::Small; domain u64::Other; machine read(n: u64 in Small) {{ {body} }}"
        );
        assert_types_ok(&format!("{source} {addition}"));
        for invalid in [
            source.clone(),
            format!("{source} {}", addition.replace("Small", "Other")),
        ] {
            let typed = parse_resolve_and_type(&invalid);
            assert!(typed.resolved.is_ok(), "{invalid}");
            assert_program_diagnostic_contains(&typed, "no declared `+` overload");
        }
    }
}

#[test]
fn domain_arithmetic_keeps_the_selected_operator_result() {
    let source = "
        domain u32::Small;
        machine + Small::wide(left: u32 in Small, right: u32 in Small) -> u64 {
            ((left as -Small) as u64) + ((right as -Small) as u64)
        }
        machine read(left: u32 in Small, right: u32 in Small) -> u64 { left + right }
    ";
    assert_types_ok(source);
    let narrow = parse_resolve_and_type(&source.replace("-> u64 { left", "-> u32 { left"));
    assert!(
        narrow.refusals().iter().any(|refusal| {
            refusal.kind == TypeRefusalKind::TypeMismatch
                && refusal.expected_type == Some(TypeId::U32)
                && refusal.found_type == Some(TypeId::U64)
        }),
        "{:?}",
        narrow.typing_diagnostics()
    );
}

#[test]
fn structural_literals_need_the_field_domain_at_the_initializer() {
    let literal = "Cell { count: 42 }";
    for (result, constructor) in [("Line", "Line"), ("Rows", "Rows::Filled")] {
        let source = format!(
            "data Cell {{ count: u64; }}
             domain Cell::Recorded;
             data Line {{ cell: Cell in Recorded; }}
             data Rows {{ case Filled(cell: Cell in Recorded); case Empty; }}
             machine make() -> {result} {{ {constructor} {{ cell: {literal} }} }}"
        );
        let typed = parse_resolve_and_type(&source);
        assert!(typed.resolved.is_ok(), "{:?}", typed.resolved.refusals());
        assert!(
            matches!(typed.refusals(), [refusal]
                if refusal.kind == TypeRefusalKind::DomainConstraint
                    && &source[refusal.span.span.start..refusal.span.span.end] == literal),
            "{:?}",
            typed.typing_diagnostics()
        );
        let qualified = source.replace(literal, &format!("{literal} as Cell + Recorded"));
        assert_types_ok(&qualified);
    }
}

#[test]
fn destructured_fields_retain_their_declared_domain() {
    for (qualification, valid) in [("in Item::Live", true), ("", false)] {
        let source = format!(
            "data Item {{ count: u64; }}
             domain Item::Live;
             data Input {{ item: Item {qualification}; }}
             data Output {{ item: Item in Item::Live; }}
             machine transfer(input: Input) -> Output {{
                 let {{ item }} = move input;
                 Output {{ item: item }}
             }}"
        );
        let typed = parse_resolve_and_type(&source);
        assert!(typed.resolved.is_ok(), "{:?}", typed.resolved.refusals());
        assert_eq!(typed.is_ok(), valid, "{:?}", typed.refusals());
        if !valid {
            assert_program_refuses_kind(&typed, TypeRefusalKind::DomainConstraint);
        }
    }
}

#[test]
fn scalar_bindings_require_the_selected_domain_at_each_write() {
    for (body, valid) in [
        ("let x: u64 in Small = 4u64;", false),
        ("let x: u64 in Small = 4u64 as +Other;", false),
        (
            "let x: u64 in Small = 4u64 as +Small; let y: u64 = x;",
            false,
        ),
        ("mutable x: u64 in Small; x = 4u64;", false),
        ("mutable x: u64 in Small; x = n;", true),
        ("let x: u64 = n;", false),
        ("let x: u64 = n as -Small;", true),
        (
            "let x: u64 in Small = 4u64 as +Small; let y: u64 in Small = x;",
            true,
        ),
        ("let ok: bool8 = 4u64 in Small;", true),
    ] {
        let source = format!(
            "domain u64::Small; domain u64::Other; machine read(n: u64 in Small) {{ {body} }}"
        );
        let typed = parse_resolve_and_type(&source);
        assert!(
            typed.resolved.is_ok(),
            "{body}: {:?}",
            typed.resolved.refusals()
        );
        if valid {
            assert!(typed.is_ok(), "{body}: {:?}", typed.refusals());
        } else {
            assert_program_refuses_kind(&typed, TypeRefusalKind::DomainConstraint);
        }
    }
}

#[test]
fn domain_errors_name_the_declaration_and_the_receiving_write() {
    for (body, mismatch, context) in [
        (
            "let x: u64 in Small = 4u64;",
            "no domain and the local it initializes declares `u64::Small`",
            "the local binding of `read::entry::x`",
        ),
        (
            "let x: u64 in Small = 4u64 as +Other;",
            "`u64::Other` and the local it initializes declares `u64::Small`",
            "the local binding of `read::entry::x`",
        ),
        (
            "let y: u64 = n;",
            "`u64::Small` and the local it initializes declares no domain",
            "the local binding of `read::entry::y`",
        ),
        (
            "mutable x: u64 in Small = n; x = 4u64;",
            "no domain and the place it is assigned to declares `u64::Small`",
            "supplied while reading the body of `read`",
        ),
    ] {
        let source = format!(
            "domain u64::Small; domain u64::Other; machine read(n: u64 in Small) {{ {body} }}"
        );
        let typed = parse_resolve_and_type(&source);
        let diagnostics = typed.typing_diagnostics();
        assert_eq!(diagnostics.len(), 1, "{body}: {diagnostics:?}");
        let message = &diagnostics[0].message;
        assert!(
            message.contains(mismatch) && message.contains(context),
            "{body}: {message}"
        );
        assert_eq!(diagnostics[0].source_span, Some(typed.refusals()[0].span));
    }
}

#[test]
fn cast_uses_the_declared_collection_carrier() {
    let source = r#"
        domain [u8; 2]::Pair requires self.length == 2;
        domain [u8; 4]::Pair requires self.length == 4;

        domain [u8]::Pair requires self.length == 2;

        machine assign(bytes: @[u8]) {
            let view: @[u8] in Pair = bytes as +Pair;
            let a: [u8; 2] in Pair = "ab" as +Pair;
            let b: [u8; 4] in Pair = [1u8, 2u8, 3u8, 4u8] as +Pair;
            let raw: [u8; 2] = a as -Pair;
        }
    "#;
    assert_types_ok(source);
    assert_refuses_kind(
        &source.replace("\"ab\"", "\"abc\""),
        TypeRefusalKind::TypeMismatch,
    );
    for invalid in [
        source.replace("[u8; 2]::Pair", "[u8; 3]::Pair"),
        source.replace("[u8; 4]::Pair", "[u16; 4]::Pair"),
        source.replace("[u8]::Pair", "[u16]::Pair"),
        source.replace("as +Pair", "as +Unknown"),
    ] {
        assert_refuses_kind(&invalid, TypeRefusalKind::InvalidCast);
    }
}

#[test]
fn types_collection_length_and_domain_entry_exit_casts() {
    let source = "
        domain u64::Small requires self >= 0 && self <= 5;

        machine read_len(items: @[u64], arr: [u64; 2]) -> u64
        ensures result == items.length
        {
            let _a: u64 = arr.length;
            items.length
        }

        machine bounded() -> u64 {
            mutable value: u64 in Small = 0u64 as +Small;
            value = 3u64 as +Small;
            5u64 - (value as -Small)
        }
    ";
    assert_types_ok(source);
}

#[test]
fn types_named_conformance_coherence_and_member_selectors() {
    let source = "
        data CombineOperation = machine(left: u64, right: u64) -> u64;

        trait WeightedCombine {
            machine combine(left: u64, right: u64) -> u64;
        }

        UnitCombine satisfies WeightedCombine {
            machine combine(left: u64, right: u64) -> u64 {
                left + right
            }
        }

        OtherCombine satisfies WeightedCombine {
            machine combine(left: u64, right: u64) -> u64 {
                right + left
            }
        }

        machine main() -> u64 {
            let first: CombineOperation = UnitCombine::combine;
            let second: CombineOperation = OtherCombine::combine;
            invoke first(60u64, 40u64) + invoke second(60u64, 40u64)
        }
    ";
    assert_types_ok(source);
}

#[test]
fn types_range_slicing_generic_index_bounds_and_discard_assignments() {
    let source = "
        data Record { key: u64; }

        public machine read_array<'backing, Element [copy], const Extent: u64, Index>(
            items: @'backing [Element; Extent], index: Index
        ) -> Element
        reaches none
        requires 0 <= index && index < Extent;

        machine count(records: @[Record]) -> u64 {
            records.length
        }

        machine main() -> u64 {
            let records: [Record; 2] = [Record { key: 1 }, Record { key: 2 }];
            _ = count(@records[..]);
            let prefix: u64 = count(records[..1]);
            let suffix: u64 = count(records[1..]);
            prefix + suffix
        }
    ";
    assert_types_ok(source);
}

fn parse_resolve_and_type_with_bundled_core(
    user_source: &str,
    core_files: &[&str],
) -> TypedSyntaxProgram {
    parse_resolve_and_type_with_core_text(user_source, core_files, std::convert::identity)
}

fn parse_resolve_and_type_with_core_text(
    user_source: &str,
    core_files: &[&str],
    transform: impl Fn(String) -> String,
) -> TypedSyntaxProgram {
    let core_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../../source/library/core");
    let mut sources = crate::source_inputs::SourceMap::default();
    let user_id = sources
        .add_checked_instance(
            "observation/user.omg".into(),
            user_source,
            "observation".into(),
            Some(semantic_vocabulary::PackageKeyIdentity::from_digest([0x75; 32]).unwrap()),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let user_tokens = crate::frontend_fixture::Lexer::new(user_source)
        .tokenize()
        .expect("lex user source");
    let mut syntax =
        crate::frontend_fixture::parse_syntax_trees_with_id(user_id, &user_tokens).unwrap();

    for relative in core_files {
        let path = core_root.join(relative);
        let text = std::fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("read core file {relative}: {error}"));
        let text = transform(text);
        let source_id = sources
            .add_checked_instance(
                path,
                text.as_str(),
                core_root.clone(),
                None,
                source_admission::SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(&text)
            .tokenize()
            .unwrap_or_else(|error| panic!("lex core file {relative}: {error:?}"));
        crate::frontend_fixture::parse(&mut syntax, source_id, &tokens)
            .unwrap_or_else(|error| panic!("parse core file {relative}: {error:?}"));
    }

    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
        syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
        },
    );
    type_resolved_syntax_program(resolved)
}

#[test]
fn assembly_effects_require_the_authenticated_module() {
    let source = "
        use {omega}/language/core/hardware/assembly_model.omg as assembly_model;
        machine check<Cell, Value>(cell: @Cell, value: Value)
            requires |assembly_model|::port_written(1u16, 2u8)
            requires |assembly_model|::model_specific_written(3u32, 4u64)
            requires |assembly_model|::atomic_release_written(cell, value)
        {}
    ";
    let valid = parse_resolve_and_type_with_bundled_core(source, &["hardware/assembly_model.omg"]);
    assert!(valid.resolved.is_ok(), "{:?}", valid.resolved.refusals());
    assert!(valid.is_ok(), "{:?}", valid.typing_diagnostics());
    let altered =
        parse_resolve_and_type_with_core_text(source, &["hardware/assembly_model.omg"], |_| {
            "// modified".to_owned()
        });
    assert!(!altered.resolved.is_ok());
}

#[test]
fn qualified_cases_keep_their_declaring_package_across_import_aliases() {
    let source = "
        use {omega}/language/core/math/nat.omg as numbers;
        use {omega}/language/core/math/nat.omg as values;
        use {omega}/language/core/proof/foundation.omg as proof;
        data Nat { case Zero; case Succ(prev: Nat); }
        machine check(value: |numbers|::Nat)
            requires |proof|::Identity::<|numbers|::Nat>(
                value, |values|::Nat::Succ { prev: |numbers|::add(value, value) })
        {}
    ";
    let check = |source: &str| {
        parse_resolve_and_type_with_bundled_core(
            source,
            &["proof/foundation.omg", "proof/algebra.omg", "math/nat.omg"],
        )
    };
    let valid = check(source);
    assert!(valid.resolved.is_ok(), "{:?}", valid.resolved.refusals());
    assert!(valid.is_ok(), "{:?}", valid.typing_diagnostics());
    let wrong = check(&source.replace("|values|::Nat::Succ", "Nat::Succ"));
    assert!(wrong.resolved.is_ok(), "{:?}", wrong.resolved.refusals());
    assert_program_refuses_kind(&wrong, TypeRefusalKind::TypeMismatch);
}

#[test]
fn expected_type_cannot_retarget_a_namesake_case() {
    let definition = "public data Reading { case Empty; case Sample(value: u64); }";
    for constructor in ["Reading::Empty", "Reading::Sample { value: 3u64 }"] {
        let source =
            format!("{definition} machine read() -> Reading {{ |sensor|::{constructor} }}");
        let wrong = type_with_sensor_import(&source, definition);
        assert_program_refuses_kind(&wrong, TypeRefusalKind::TypeMismatch);
    }
}

#[test]
fn a_destructure_cannot_select_another_packages_case() {
    let definition = "public data Reading { case Sample(value: u64); }";
    let source = format!(
        "{definition} machine read(input: Reading) -> u64 {{
            transition input {{ Reading::Sample {{ value }} -> value }}
        }}"
    );
    let valid = type_with_sensor_import(&source, definition);
    assert!(valid.is_ok(), "{:?}", valid.typing_diagnostics());
    let wrong = type_with_sensor_import(
        &source.replace("Reading::Sample", "|sensor|::Reading::Sample"),
        definition,
    );
    assert_program_refuses_kind(&wrong, TypeRefusalKind::TypeMismatch);
}

#[test]
fn qualified_constructor_argument_keeps_the_imported_type_over_a_local_namesake() {
    let source = "
        use {omega}/language/core/concurrency/fence_ordering.omg as order;
        data FenceOrdering [copy] { case Local; }
        data Setting<T> { case Empty; case Set(feature: T); }
        machine fill(table: @mutable [Setting<|order|::FenceOrdering>; 1]) {
            table[0] = Setting::<|order|::FenceOrdering>::Set {
                feature: |order|::FenceOrdering::Receive
            };
        }
    ";
    let check = |source: &str| {
        parse_resolve_and_type_with_bundled_core(source, &["concurrency/fence_ordering.omg"])
    };
    let typed = check(source);
    assert!(typed.resolved.is_ok(), "{:?}", typed.resolved.refusals());
    assert!(typed.is_ok(), "{:?}", typed.refusals());

    for wrong in [
        source.replace("|order|::FenceOrdering::Receive", "FenceOrdering::Local"),
        source.replace(
            "Setting::<|order|::FenceOrdering>",
            "Setting::<FenceOrdering>",
        ),
    ] {
        let rejected = check(&wrong);
        assert!(
            rejected.resolved.is_ok(),
            "{:?}",
            rejected.resolved.refusals()
        );
        assert_program_refuses_kind(&rejected, TypeRefusalKind::TypeMismatch);
    }
}

#[test]
fn types_bundled_core_byte_observation_and_indexing() {
    let source = "
        use {omega}/language/core/collections/byte_observation.omg;

        machine check_ascii(bytes: @[u8]) -> bool8
        requires |byte_observation|::ascii_only(bytes)
        {
            |byte_observation|::non_empty(bytes)
        }
    ";
    let typed = parse_resolve_and_type_with_bundled_core(
        source,
        &[
            "collections/byte_observation.omg",
            "collections/indexing.omg",
        ],
    );
    assert!(
        typed.is_ok(),
        "bundled byte_observation.omg and indexing.omg should resolve and type cleanly; stage02={:?}, stage03={:?}",
        typed.resolved.refusals(),
        typed.refusals()
    );
}

#[test]
fn types_bundled_core_float_operations_stack() {
    let source = "
        use {omega}/language/core/float/float_operations.omg;

        machine entry(value: f64) -> bool8 {
            |float_operations|::F64::is_finite(value)
        }
    ";
    let typed = parse_resolve_and_type_with_bundled_core(
        source,
        &[
            "proof/foundation.omg",
            "proof/relation.omg",
            "proof/algebra.omg",
            "math/nat.omg",
            "math/nat_metric.omg",
            "math/int.omg",
            "math/rat.omg",
            "float/float_format.omg",
            "float/float_meaning.omg",
            "numeric/integer.omg",
            "numeric/numeric_policy.omg",
            "float/float_operations.omg",
        ],
    );
    assert!(
        typed.is_ok(),
        "bundled float_operations.omg core stack should resolve and type cleanly; stage02={:?}, stage03={:?}",
        typed.resolved.refusals(),
        typed.refusals()
    );
}

#[test]
fn refuses_domain_membership_on_mismatched_carrier_type() {
    let invalid = "
        domain u16::Small requires self <= 10;

        machine main() -> bool8 {
            let narrow: u8 = 7;
            narrow in Small
        }
    ";
    let typed_invalid = assert_refuses_kind(invalid, TypeRefusalKind::TypeMismatch);
    let diagnostics = typed_invalid.typing_diagnostics();
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic
                .message
                .contains("this value has carrier `u8` but the domain classifies `u16` values")
                && diagnostic
                    .message
                    .contains("while reading the body of `main`")
        }),
        "expected domain carrier mismatch diagnostic, got {diagnostics:?}"
    );
    let value_offset = invalid.find("narrow in Small").unwrap();
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic
                .source_span
                .is_some_and(|span| span.span.start == value_offset)
        }),
        "expected refusal span at `narrow` (offset {value_offset}), got {diagnostics:?}"
    );

    let valid = "
        domain u16::Small requires self <= 10;

        machine main() -> bool8 {
            let exact: u16 = 7;
            exact in Small
        }
    ";
    assert_types_ok(valid);
}

#[test]
fn types_const_generic_callables_and_boundary_trait_static_calls() {
    let source = "
        data Step = machine(value: u32) -> u32 requires value <= 42 reaches none;
        machine apply<const F: Step>(value: u32) -> u32 requires value <= 42 { F(value) }
        machine done_step(value: u32) -> u32 requires value <= 42 { value }

        public boundary trait Mark {
            machine read() -> u64 reaches Mark;
            machine record<T>(value: @T, hits: @mutable u64) reaches none;
        }
        MarkerMark satisfies Mark {
            machine read() -> u64 { 7 }
            machine record<Value>(value: @Value, hits: @mutable u64) { $hits = 1; }
        }

        boundary trait Identity<Value> {
            machine identity(value: u64) -> u64 reaches none;
        }
        Provider satisfies Identity<u64> {
            machine identity(value: u64) -> u64 { value }
        }

        machine main() -> u64 reaches Mark {
            let a: u32 = apply::<done_step>(42);
            let b: u64 = Mark::read();
            let c: u64 = Identity::<u64>::identity(b);
            c
        }
    ";
    assert_types_ok(source);
}

#[test]
fn types_const_generic_array_extents_and_cross_width_integer_comparisons() {
    let source = "
        boundary trait CText {
            machine length<const Count: u64>(text: @[u8; Count]) -> u64
            requires Count > 0
            reaches none;
        }
        machine read_at<Index: u32>(items: @[u8]) -> u8
        requires Index < items.length
        {
            items[Index]
        }
    ";
    assert_types_ok(source);
    let signed = parse_resolve_and_type(
        "
        boundary trait CText {
            machine length<const Count: i64>(text: @[u8; Count]) -> u64 reaches none;
        }
    ",
    );
    assert!(signed.resolved.is_ok(), "{:?}", signed.resolved.refusals());
    assert_program_refuses_kind(&signed, TypeRefusalKind::InvalidArrayExtent);
}

#[test]
fn string_literal_coerces_to_byte_slice_and_refuses_anonymous_borrow_lifetime_leak() {
    let valid = r#"
        machine label<'name>(ignored: @u32) -> @'name [u8] {
            transition $ignored == 1 {
                true -> "ok",
                false -> "ok"
            }
        }
        machine main() -> u8 {
            let bytes: @[u8] = "omega";
            bytes[0]
        }
    "#;
    assert_types_ok(valid);

    let invalid = r#"
        machine leak<'name>(text: @[u8]) -> @'name [u8] { text }
        machine main() {
            let s: @[u8] = "hi";
            _ = leak(s);
        }
    "#;
    assert_refuses_kind(invalid, TypeRefusalKind::InvalidLifetimeArgument);
}

#[test]
fn returned_call_borrows_follow_the_actual_arguments() {
    for access in ["", "mutable "] {
        let pick = format!(
            "machine pick<'a, 'b>(x: @'a {access}u32, y: @'b {access}u32) -> @'a {access}u32 {{ x }}"
        );
        for (lifetime, accepted) in [("y", true), ("x", false)] {
            let source = format!(
                "{pick} machine swap<'x, 'y>(x: @'x {access}u32, y: @'y {access}u32) -> @'{lifetime} {access}u32 {{ pick(y, x) }}"
            );
            let typed = parse_resolve_and_type(&source);
            assert_eq!(typed.is_ok(), accepted, "{source} {:?}", typed.refusals());
            if !accepted {
                assert_program_refuses_kind(&typed, TypeRefusalKind::InvalidLifetimeArgument);
            }
        }
    }
}

#[test]
fn forward_calls_check_the_selected_overloads_shared_lifetime() {
    let source = "
        machine forward<'input, 'other>(first: @'input u32, second: @'other u32) -> @'input u32 {
            pick(first, first)
        }
        machine pick(value: bool8) -> bool8 { value }
        machine pick<'shared>(first: @'shared u32, second: @'shared u32) -> @'shared u32 { first }
    ";
    assert_types_ok(source);
    let invalid =
        parse_resolve_and_type(&source.replace("pick(first, first)", "pick(first, second)"));
    assert!(invalid.resolved.is_ok());
    assert_program_refuses_kind(&invalid, TypeRefusalKind::InvalidLifetimeArgument);
}

#[test]
fn all_inputs_to_a_forwarded_lifetime_must_outlive_the_result() {
    assert_refuses_kind(
        r#"
        machine keep<'a>(x: @'a u32) -> @'a u32 { x }
        machine pick<'a>(x: @'a u32, y: @'a u32) -> @'a u32 { x }
        machine leak<'a, 'b>(x: @'a u32, y: @'b u32) -> @'a u32 { keep(pick(x, y)) }
    "#,
        TypeRefusalKind::InvalidLifetimeArgument,
    );
}

#[test]
fn refined_effects_locate_the_base_operation_and_first_violated_axis() {
    for (clause, axis) in [
        ("* blocks false", "blocking"),
        ("flush suspends false", "suspension"),
        ("* suspends false blocks false", "suspension"),
        ("flush blocks false suspends false", "blocking"),
    ] {
        let source = format!(
            "trait Logger {{ machine flush() reaches none blocks? suspends?; }}
             trait LocalLogger = Logger {{ machine {clause}; }}
             Selected satisfies Logger {{ machine flush() reaches none blocks? suspends? {{}} }}
             trait RequiresLocal<const Log: LocalLogger> {{}}
             ApplicationLog satisfies RequiresLocal<Selected> {{}}"
        );
        let typed = parse_resolve_and_type(&source);
        let diagnostics = typed.typing_diagnostics();
        assert_eq!(diagnostics.len(), 1, "{clause}: {diagnostics:?}");
        let diagnostic = &diagnostics[0];
        assert!(
            diagnostic
                .message
                .ends_with(&format!("in machine `flush` ({axis})")),
            "{clause}: {diagnostics:?}"
        );
        let span = diagnostic.source_span.unwrap().span;
        assert_eq!(span.start, source.find("flush").unwrap());
        assert_eq!(&source[span.start..span.end], "flush");
    }
}

#[test]
fn refined_effects_follow_declarations_even_if_implementations_and_clauses_are_reversed() {
    let source = "
        trait Logger {
            machine read() reaches none blocks?;
            machine flush() reaches none suspends?;
        }
        trait LocalLogger = Logger {
            machine flush suspends false;
            machine read blocks false;
        }
        Selected satisfies Logger {
            machine flush() reaches none suspends? {}
            machine read() reaches none blocks? {}
        }
        trait RequiresLocal<const Log: LocalLogger> {}
        ApplicationLog satisfies RequiresLocal<Selected> {}
    ";
    let typed = parse_resolve_and_type(source);
    let diagnostics = typed.typing_diagnostics();
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(
        diagnostics[0]
            .message
            .ends_with("in machine `read` (blocking)")
    );
    assert_eq!(
        diagnostics[0].source_span.unwrap().span.start,
        source.find("read").unwrap()
    );
}

#[test]
fn refined_effects_check_only_the_written_axis_and_selected_method() {
    for (clause, accepted) in [
        ("* suspends false", false),
        ("flush suspends false", false),
        ("flush blocks false", true),
        ("read suspends false", true),
        ("read blocks false", false),
        ("other blocks false", false),
    ] {
        let source = format!(
            "
            trait Logger {{
                machine flush() reaches none suspends?;
                machine read() reaches none blocks?;
            }}
            trait LocalLogger = Logger {{ machine {clause}; }}
            Selected satisfies Logger {{
                machine flush() reaches none suspends? {{}}
                machine read() reaches none blocks? {{}}
            }}
            trait RequiresLocal<const Log: LocalLogger> {{}}
            ApplicationLog satisfies RequiresLocal<Selected> {{}}
            machine main() {{}}
        "
        );
        let typed = parse_resolve_and_type(&source);
        if accepted {
            assert!(
                typed.refusals().is_empty(),
                "{clause}: {:?}",
                typed.refusals()
            );
        } else {
            assert_program_refuses_kind(&typed, TypeRefusalKind::ContractMismatch);
        }
    }
}

#[test]
fn enforces_blocks_false_trait_refinement_and_types_atomics_and_const_trait_params() {
    let invalid_blocks = "
        trait Logger {
            machine flush() reaches none blocks?;
        }
        trait LocalLogger = Logger {
            machine * blocks false;
        }
        Selected satisfies Logger {
            machine flush() reaches none blocks? {}
        }
        trait RequiresLocal<const Log: LocalLogger> {}
        ApplicationLog satisfies RequiresLocal<Selected> {}
        machine main() {}
    ";
    assert_refuses_kind(invalid_blocks, TypeRefusalKind::ContractMismatch);

    let valid = "
        trait Logger {
            machine flush() reaches none blocks?;
        }
        trait LocalLogger = Logger {
            machine * blocks false;
        }
        Selected satisfies Logger {
            machine flush() reaches none {}
        }
        trait RequiresLocal<const Log: LocalLogger> {}
        ApplicationLog satisfies RequiresLocal<Selected> {}

        trait Reading<const Minimum: u64> {
            machine read() -> u64 ensures result >= Minimum;
        }
        machine selected<const Minimum: u64, const Implementation: Reading<Minimum>>() -> u64
        ensures result >= Minimum
        { Implementation::read() }

        data Main { cell32: AtomicU32; }
        machine exercise(main: @mutable Main) -> u32 {
            main.cell32.store(7, GlobalOrder);
            let bytes: u64 = size_of::<Main>();
            main.cell32.fetch_or(5, ReceivePublish)
        }
    ";
    assert_types_ok(valid);
}

#[test]
fn substitution_reuses_unchanged_parameter_spans_and_rebuilds_changed_children() {
    use typed_trees::side_table::TypeKind;

    let mut pool = super::TyperTables::new(Default::default()).type_pool;
    let storage = pool.intern(TypeKind::GenericParam, 2, 0, 0);
    let tag = pool.intern(TypeKind::GenericParam, 3, 0, 0);
    let bindings = [(3, TypeId::U32)];
    let receiver = pool.intern_generic_instance(1, &[TypeId::U32.raw()]);
    let signature = pool.intern_machine(&[storage], tag);
    let original = pool.row(signature).unwrap();
    let argument_count = pool.local.arguments.len();
    assert_eq!(
        super::substitute_type(&mut pool, receiver, &bindings),
        receiver
    );
    let applied = super::substitute_type(&mut pool, signature, &bindings);
    let callable = pool.row(applied).unwrap();
    assert_eq!(callable.data_third, TypeId::U32.raw());
    assert_eq!(callable.data_first, original.data_first);
    assert_eq!(pool.local.arguments.len(), argument_count);
    assert_eq!(pool.intern_machine(&[storage], TypeId::U32), applied);

    let pair = pool.intern_tuple(&[storage, tag]);
    let nested = pool.intern_generic_instance(4, &[pair.raw(), tag.raw()]);
    let method = pool.intern_machine(&[storage, nested], tag);
    let specialized = super::substitute_type(&mut pool, method, &bindings);
    let expected_pair = pool.intern_tuple(&[storage, TypeId::U32]);
    let expected_nested =
        pool.intern_generic_instance(4, &[expected_pair.raw(), TypeId::U32.raw()]);
    assert_eq!(
        specialized,
        pool.intern_machine(&[storage, expected_nested], TypeId::U32)
    );
    let specialized_count = pool.local.arguments.len();
    assert_eq!(
        super::substitute_type(&mut pool, method, &bindings),
        specialized
    );
    assert_eq!(pool.local.arguments.len(), specialized_count);
}

#[test]
fn record_destination_keeps_the_public_type_after_a_package_witness() {
    let source = r#"
        data Tagged<'source, some Storage, Tag> { state: @'source Storage; tag: Tag; }
        machine inspect(payload: @u8) -> u32 {
            let tagged: Tagged<u32> = Tagged { state: payload, tag: 42 };
            tagged.tag
        }
    "#;
    assert_types_ok(source);
    assert_refuses_kind(
        &source.replace("tag: 42", "tag: true"),
        TypeRefusalKind::TypeMismatch,
    );
}

#[test]
fn field_substitution_skips_the_package_witness_before_a_public_parameter() {
    let source = r#"
        data Tagged<'source, some Storage, Tag> { state: @'source Storage; tag: Tag; }
        machine inspect(named: @Tagged<some Payload, u32>) -> u32 { named.tag }
        machine inspect_plain(plain: @Tagged<u32>) -> u32 { plain.tag }
    "#;
    let program = assert_types_ok(source);
    let mut accesses = program
        .ast
        .expressions
        .iter_expressions()
        .filter(|(_, expression)| matches!(expression, ExpressionNode::Member(_)))
        .map(|(handle, _)| program.expression_type(handle));
    assert_eq!(accesses.next(), Some(Some(TypeId::U32)));
    assert_eq!(accesses.next(), Some(Some(TypeId::U32)));
    assert_eq!(accesses.next(), None);
    // Const binders are registered after type binders, even when written first.
    assert_types_ok(
        r#"
        data SizedTag<'source, const Count: u64, some Storage, Tag> {
            state: @'source Storage;
            bytes: [u8; Count];
            tag: Tag;
        }
        machine inspect(named: @SizedTag<4, some Payload, u32>) -> u32 { named.tag }
        "#,
    );
    assert_refuses_kind(
        &source.replace("-> u32", "-> bool8"),
        TypeRefusalKind::TypeMismatch,
    );
}

#[test]
fn undeclared_types_point_to_the_written_name_without_arguments() {
    for (reference, name) in [
        ("Missing", "Missing"),
        ("Missing<u32>", "Missing"),
        ("Container::Missing", "Container::Missing"),
        (
            "|wire|::Container::Missing<u32>",
            "|wire|::Container::Missing",
        ),
    ] {
        let source = format!("machine inspect(value: {reference}) {{}}");
        let program = parse_resolve_and_type(&source);
        let refusal = program
            .refusals()
            .iter()
            .find(|refusal| refusal.kind == TypeRefusalKind::UndeclaredType)
            .unwrap_or_else(|| panic!("{reference}: {:?}", program.refusals()));
        let span = refusal.span.span;
        assert_eq!(&source[span.start..span.end], name);
        assert_eq!((refusal.expected_type, refusal.found_type), (None, None));
    }
}

#[test]
fn named_openings_keep_the_package_type_and_bind_the_witness_separately() {
    use syntax_trees::types::TypeReferenceNode;

    let program = assert_types_ok(
        r#"
        data Reader<'source, some Storage> { state: @'source Storage; }
        data Tagged<'source, some Storage, Tag> { state: @'source Storage; tag: Tag; }
        machine inspect(
            plain: @Reader, opened: @Reader<some State>,
            tagged: @Tagged<u32>, named: @Tagged<some Payload, u32>
        ) {}
        "#,
    );
    let references = &program.ast.type_references;
    let items = &program.ast.items;
    let Item::Machine(inspect) = program
        .ast
        .root_item(*program.ast.roots.items.last().unwrap())
    else {
        panic!("expected inspect");
    };
    let entry = items.state(items.state_handles(inspect.states)[0]);
    let &[plain, opened, tagged, named] = items.state_parameters(entry.parameters) else {
        panic!("expected two pairs of parameters");
    };
    let parameter_type = |parameter| {
        program
            .type_reference_type(items.state_parameter(parameter).type_reference)
            .unwrap()
    };
    assert_eq!(parameter_type(plain), parameter_type(opened));
    assert_eq!(parameter_type(tagged), parameter_type(named));
    assert_ne!(parameter_type(plain), parameter_type(tagged));
    let mut witnesses = references
        .iter_type_references()
        .filter(|(_, node)| matches!(node, TypeReferenceNode::SomeOpening(_)))
        .map(|(handle, _)| program.type_reference_type(handle).unwrap());
    assert_ne!(witnesses.next().unwrap(), witnesses.next().unwrap());
    assert_eq!(witnesses.next(), None);

    let missing_tag = parse_resolve_and_type(
        r#"
        data Tagged<'source, some Storage, Tag> { state: @'source Storage; tag: Tag; }
        machine inspect(reader: @Tagged<some Payload>) {}
        "#,
    );
    assert!(missing_tag.resolved.refusals().is_empty());
    assert_program_refuses_kind(&missing_tag, TypeRefusalKind::ArityMismatch);
}

#[test]
fn types_generic_atomic_callable_alias_and_inherited_default_and_refuses_mismatched_generic_args() {
    let valid = "
        data Counter [copy] { value: u32; }
        data StepFn<S> = machine(state: @mutable S) -> u32 reaches none;
        data Stepper<'a, some S> {
            state: @'a mutable S;
            step: StepFn<S>;
        }
        machine run_step(s: @mutable Stepper) -> u32 { invoke s.step(s.state) }

        trait Carrier<T> {
            machine floor() -> u64 { 7 }
        }
        Chosen satisfies Carrier<u64> {}

        data Cell { value: Atomic<u32>; }
        machine mutate(cell: @Cell, mask: u32) -> u32 {
            let prior: u32 = cell.value.fetch_and(mask, NoOrdering);
            let f: u64 = Chosen::floor();
            prior
        }
    ";
    assert_types_ok(valid);

    let invalid = "
        data Box<T> { value: T; }
        machine take_u16(b: Box<u16>) -> u16 { b.value }
        machine main() -> u16 {
            let b: Box<u8> = Box { value: 1u8 };
            take_u16(b)
        }
    ";
    assert_refuses_kind(invalid, TypeRefusalKind::TypeMismatch);
}

#[test]
fn types_trait_projection_recast_unbounded_ints_width_generics_and_case_equations_fail_closed() {
    let valid = "
        data Unary = machine(value: u32) -> u32 reaches none;
        trait Increment { machine apply(value: u32) -> u32 reaches none; }
        data Step { run: Unary; }
        machine next(value: u32) -> u32 satisfies Increment::apply reaches none { value +% 1u32 }

        const SIGNED_SUM: i = -10i + 52i;
        const UNSIGNED_DIFF: u = 50u - 8u;
        const NARROW_I: i32 = SIGNED_SUM as i32;
        const NARROW_U: u32 = UNSIGNED_DIFF as u32;

        machine keep<const N: u64>(x: u<N>) -> u<N> requires N > 0 { x }

        data Value<T> [copy]
            requires ((self in Value::Integer) && T == i32)
               || ((self in Value::Boolean) && T == bool8)
        {
            case Integer(value: i32);
            case Boolean(value: bool8);
        }
        machine extract<T>(v: Value<T>) -> T {
            transition v {
                Value::Integer { value } -> value,
                Value::Boolean { value } -> value
            }
        }

        data Packet<'bytes> [copy] { bytes: @'bytes [u8]; }
        machine confirm<'bytes>(packet: Packet<'bytes>) -> Packet<'bytes> crashes? Trap {
            bad(packet)
            machine bad(packet: Packet<'bytes>) -> Packet<'bytes> crashes? Trap { crash Trap; }
        }

        machine main() -> address {
            let source: Increment = Increment { apply: next };
            let step: Step = Step { run: source.apply };
            let _sum: u32 = invoke step.run(41u32);
            let _w: u<13> = keep::<13>(17u13);
            let observed: f32 = -0.0f32;
            let _bits: @u32 = @observed as @u32;
            let number: Value<i32> = Value::Integer { value: NARROW_I };
            let flag: Value<bool8> = Value::Boolean { value: NARROW_U == 42u32 };
            let _n: i32 = extract(number);
            let _b: bool8 = extract(flag);
            address_of(@observed)
        }
    ";
    assert_types_ok(valid);

    // Negative twin: without a `requires (self in Unconstrained::Integer) && T == i32` equation,
    // returning `i32` for `-> T` must still fail closed with TypeMismatch.
    let invalid_unconstrained = "
        data Unconstrained<T> [copy] {
            case Integer(value: i32);
            case Boolean(value: bool8);
        }
        machine extract_bad<T>(v: Unconstrained<T>) -> T {
            transition v {
                Unconstrained::Integer { value } -> value,
                Unconstrained::Boolean { value } -> value
            }
        }
    ";
    assert_refuses_kind(invalid_unconstrained, TypeRefusalKind::TypeMismatch);
}

#[test]
fn types_alias_variants_float_from_int_slice_str_eq_borrow_literals_and_requires_type_dispatch() {
    let valid = "
        data Choice<T> [copy] { case Some(value: T); case Empty; }
        data Chosen<T> = Choice<T>;

        const ZERO_F32: f32 = -0;

        data Transform<T, U> = machine(value: T) -> U;
        machine apply_transform<T, U, const F: Transform<T, U>>(x: T) -> U {
            F(x)
        }
        machine inc(x: u64) -> u64 { x + 1 }

        machine take_u64(v: @u64) -> u64 { $v }
        machine take_bytes(v: @[u8; 2]) -> u8 { v[0] }
        machine cmp_slice(view: @[u8]) -> bool8 { view == \"ok\" }

        machine inc32(v: @mutable u32) { $v = $v + 1u32; }
        machine inc64(v: @mutable u64) { $v = $v + 1u64; }
        machine dispatch_inc<Kind>(v: @mutable Kind)
        requires Kind == u32 || Kind == u64
        {
            transition { Kind == u32 -> inc32(v), _ -> inc64(v) }
        }

        machine main() -> u64 {
            let picked: Chosen<u64> = Chosen::Some { value: 7u64 };
            let _empty: Chosen<u64> = Chosen::Empty;
            let _f: f32 = ZERO_F32;
            let _a: u64 = take_u64(@42);
            let _b: u8 = take_bytes(@[1, 2]);
            let _mapped: u64 = apply_transform::<inc>(5u64);
            mutable val: u64 = 10u64;
            dispatch_inc(@mutable val);
            transition picked {
                Chosen::Some { value } -> value,
                Chosen::Empty -> 0u64
            }
        }
    ";
    assert_types_ok(valid);

    // Negative twin: without `requires Kind == u32`, passing `@mutable Kind` to `@mutable u32`
    // must fail closed with TypeMismatch.
    let invalid = "
        machine inc32(v: @mutable u32) { $v = $v + 1u32; }
        machine bad_inc<Kind>(v: @mutable Kind) { inc32(v); }
    ";
    assert_refuses_kind(invalid, TypeRefusalKind::TypeMismatch);
}

#[test]
fn address_distance_preserves_operands_and_bound_is_proof_only() {
    let source = "
        machine distance(end: address, start: address) -> u64
            requires address::Bound == 18446744073709551616
        { end - start }
    ";
    assert_types_ok(source);
    for (wrong, expected) in [
        (
            source.replace("-> u64", "-> address"),
            TypeRefusalKind::TypeMismatch,
        ),
        (
            source.replace("end - start", "end + start"),
            TypeRefusalKind::InvalidOperator,
        ),
        (
            source.replace("end - start", "address::Bound"),
            TypeRefusalKind::UnresolvedSymbol,
        ),
    ] {
        let rejected = parse_resolve_and_type(&wrong);
        assert!(
            rejected
                .refusals()
                .iter()
                .any(|refusal| refusal.kind == expected),
            "{wrong}: {:?}",
            rejected.refusals()
        );
    }
}

#[test]
fn atomic_result_comes_from_the_callers_dependency_scope() {
    use symbol_resolved_trees::side_table::IntrinsicDeclaration;
    let source = "
        data AtomicCompareExchangeOutcome<T> { case Exchanged; }
        machine attempt(cell: @AtomicU64) -> AtomicCompareExchangeOutcome<u64> {
            cell.compare_exchange(0u64, 1u64, Receive, NoOrdering)
        }
    ";
    let tokens = crate::frontend_fixture::Lexer::new(source)
        .tokenize()
        .unwrap();
    let mut syntax =
        crate::frontend_fixture::parse_syntax_trees_with_id(SourceId(1), &tokens).unwrap();
    let tokens = crate::frontend_fixture::Lexer::new(
        "data AtomicCompareExchangeOutcome<T> { case Exchanged; }",
    )
    .tokenize()
    .unwrap();
    crate::frontend_fixture::parse(&mut syntax, SourceId(2), &tokens).unwrap();
    let mut resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
        syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
            syntax,
            sources: None,
            top_level_bindings: Vec::new(),
        },
    );
    for &item in &resolved.ast.roots.items {
        if let Item::Data(data) = resolved.ast.items.item(item) {
            let symbol = resolved
                .side_table
                .item_symbol(&resolved.dense_index, item)
                .unwrap();
            let kind = IntrinsicDeclaration::layout_data(data.name.as_str(&resolved.ast)).unwrap();
            resolved.side_table.intrinsics.push((symbol, kind));
        }
    }
    let ambiguous = type_resolved_syntax_program(resolved.clone());
    assert_program_refuses_kind(&ambiguous, TypeRefusalKind::UndeclaredType);
    resolved.side_table.build_sources.push(SourceId(2));
    let typed = type_resolved_syntax_program(resolved);
    assert!(typed.is_ok(), "{:?}", typed.typing_diagnostics());
}

#[test]
fn atomic_exchange_results_follow_installed_declarations() {
    use language_core::atomic::AtomicCompareExchangeOutcomeIdentity as Outcome;
    for method in [
        "compare_exchange",
        "compare_exchange_once",
        "try_exchange",
        "try_exchange_once",
    ] {
        let result = Outcome::from_member(method).unwrap().name();
        let source = format!(
            "
            data {result}<T> {{ case Mismatched(observed: T); case Exchanged; }}
            machine attempt(cell: @AtomicU64) -> {result}<u64> {{
                cell.{method}(0u64, 1u64, Receive, NoOrdering)
            }}
        "
        );
        let typed = type_fixture(&source, true);
        assert!(typed.is_ok(), "{method}: {:?}", typed.refusals());
        let wrong = source.replace(&format!("-> {result}<u64>"), "-> bool8");
        let rejected = type_fixture(&wrong, true);
        assert_program_refuses_kind(&rejected, TypeRefusalKind::TypeMismatch);
        let uninstalled = type_fixture(&source, false);
        assert_program_refuses_kind(&uninstalled, TypeRefusalKind::UndeclaredType);
    }
}

#[test]
fn types_address_offset_old_contract_layout_storage_atomic_once_and_lexicographic_measure() {
    let valid = "
        data Progress [copy] { outer: u64; inner: u64; }
        measure Progress::Steps lexicographic { outer, inner }

        data Payload [copy] { value: i8; }
        boundary data LayoutStorage<T, const Policy: u64>;
        data Pair { packed: LayoutStorage<Payload, 1>; }

        data AtomicCompareExchangeOnceOutcome<T> [copy] {
            case Exchanged;
            case Mismatched(observed: T);
            case Uncommitted(observed: T);
        }
        data Cells { selected: AtomicU32; }

        machine advance(base: address, delta: u64) -> address
        ensures result == old(base) + delta
        {
            base + delta
        }

        machine inspect(pair: @Pair, cells: @Cells) -> i8 {
            let _outcome: AtomicCompareExchangeOnceOutcome<u32> =
                cells.selected.compare_exchange_once(10, 99, ReceivePublish, Receive);
            pair.packed.value
        }

        data CallableInfo [copy] { tag: u64; }
        machine callable(declaration: ()) -> CallableInfo { CallableInfo { tag: 0 } }
        machine accept_slice(items: [CallableInfo]) -> u64 { 0 }
        machine test_reflect_and_empty_slice() -> u64 {
            let _c: CallableInfo = callable(advance);
            accept_slice([])
        }

        machine diverging_block(flag: bool8) -> u64 {
            let outcome: u64 = match flag {
                true -> {
                    let next: u64 = 1;
                    match next == 1 {
                        true -> done(next),
                        false -> done(0)
                    }
                },
                false -> 0
            };
            outcome
            machine done(v: u64) -> u64 { v }
        }
    ";
    assert_typing_fails(valid);
    let typed_valid = type_fixture(valid, true);
    assert!(
        typed_valid.is_ok(),
        "address + u64, old(base), LayoutStorage field projection, compare_exchange_once, lexicographic measure, and diverging transition blocks must type cleanly, got stage02={:?}, stage03={:?}",
        typed_valid.resolved.refusals(),
        typed_valid.refusals()
    );

    // Negative twin: a non-diverging block without a tail expression still has type Unit,
    // so returning it where u64 is expected must fail closed with TypeMismatch.
    let invalid = "
        machine bad_block(flag: bool8) -> u64 {
            let outcome: u64 = match flag {
                true -> { let _x: u64 = 1; },
                false -> 0
            };
            outcome
        }
    ";
    assert_refuses_kind(invalid, TypeRefusalKind::TypeMismatch);
}

#[test]
fn disambiguates_lifetime_parameterized_and_distinct_arity_machine_overloads() {
    let valid = "
        data AccessPlan<'text> { tag: u64; }
        data AccessRegion<'text> { tag: u64; }
        data TypeSchema<'text> [copy] { storage: @'text [u8]; }
        data CallableInfo<'text> [copy] { tag: u64; }

        machine allow_writers<'text>(
            plan: @mutable AccessPlan<'text>,
            region: AccessRegion<'text>,
            callers: [CallableInfo<'text>]
        ) {}
        machine allow_writers<'text>(
            plan: @mutable AccessPlan<'text>,
            schema: TypeSchema<'text>,
            callers: [CallableInfo<'text>]
        ) {}

        machine emit(a: u64) -> u64 { a }
        machine emit(a: u64, b: u64) -> u64 { a + b }

        machine main(schema: TypeSchema) -> u64 {
            mutable plan: AccessPlan;
            allow_writers(@mutable plan, schema, [CallableInfo { tag: 1 }]);
            allow_writers(@mutable plan, schema, []);
            emit(1u64) + emit(2u64, 3u64)
        }
    ";
    assert_types_ok(valid);

    // Negative twin: calling an overloaded machine with an unsupported arity must still refuse.
    let invalid = "
        machine emit(a: u64) -> u64 { a }
        machine emit(a: u64, b: u64) -> u64 { a + b }
        machine main() -> u64 { emit(1u64, 2u64, 3u64) }
    ";
    assert_refuses_kind(invalid, TypeRefusalKind::ArityMismatch);
}

#[test]
fn types_str_indexing_never_data_float_literal_unification_and_nested_shadowing() {
    let valid = "
        data Never requires false {}
        data Boxed { value: u64; }

        machine abort_now() -> Never { abort_now() }
        machine open(a: u64, b: u64, c: u64) -> u64 { a + b + c }

        machine driver(flag: bool8, sample: f64) -> f64 {
            let byte: u8 = \"abc\"[0];
            let shifted: f64 = 0 - sample;
            let _unused: u64 = nested_caller(byte as u64);
            transition flag {
                true -> abort_now(),
                false -> (shifted)
            }

            machine nested_caller(seed: u64) -> u64 {
                open(seed, 1u64)

                machine open(x: u64, y: u64) -> u64 { x + y }
            }
        }
    ";
    assert_types_ok(valid);

    // Negative twin: an inhabited empty-looking struct not named Never must still fail TypeMismatch.
    let invalid = "
        data UnitLike { value: u64; }
        machine produce() -> UnitLike { UnitLike { value: 1u64 } }
        machine bad() -> f64 { produce() }
    ";
    assert_refuses_kind(invalid, TypeRefusalKind::TypeMismatch);
}

#[test]
fn types_float_type_equations_contract_separate_struct_inference_and_machine_signatures() {
    let valid = "
        data Seq<T> {
            case Empty;
            case Cons(head: T, tail: Seq<T>);
        }
        data Indexed<Limit: u32> { value: u32; }
        data RowFn = machine(limit: u32) -> Indexed<limit>;

        machine separate(a: u64, b: u64, c: u64, d: u64) -> u64 { a + b + c + d }

        machine check_sep(x: u64, y: u64) -> u64
        ensures separate(x, y) == x
        { x }

        machine quiet_val<T>() -> T { quiet_val::<T>() }
        machine canonicalize<T>(value: f32) -> f32
        requires T == f32
        {
            transition value != value {
                true -> quiet_val::<T>(),
                false -> (value)
            }
        }

        machine make_cons(head: u64, tail: Seq<u64>) -> Seq<u64> {
            Seq::Cons { head: head, tail: tail }
        }

        machine make_row(bound: u32) -> Indexed<bound> {
            Indexed { value: bound }
        }

        machine accept_row(callback: RowFn, limit: u32) -> Indexed<limit> {
            invoke callback(limit)
        }

        machine main() -> u64 {
            let _c: f32 = canonicalize::<f32>(1.0f32);
            let _s: Seq<u64> = make_cons(1u64, Seq::Empty);
            let _i: Indexed<16> = accept_row(make_row, 16u32);
            check_sep(1u64, 2u64) + separate(1u64, 2u64, 3u64, 4u64)
        }
    ";
    assert_types_ok(valid);

    // Negative twin: a machine with an incompatible parameter type must still be refused.
    let invalid = "
        data RowFn = machine(limit: u32) -> u32;
        machine wrong_row(flag: bool8) -> u32 { 0u32 }
        machine accept_row(callback: RowFn) -> u32 { callback(1u32) }
        machine main() -> u32 { accept_row(wrong_row) }
    ";
    assert_refuses_kind(invalid, TypeRefusalKind::TypeMismatch);
}

fn unescape_prelude_string_literal(raw: &str) -> String {
    let inner = raw
        .strip_prefix('"')
        .and_then(|rest| rest.strip_suffix('"'))
        .expect("expected double-quoted string literal");
    let mut output = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(character) = chars.next() {
        if character != '\\' {
            output.push(character);
            continue;
        }
        match chars.next().expect("unterminated escape") {
            'n' => output.push('\n'),
            'r' => output.push('\r'),
            't' => output.push('\t'),
            '\\' => output.push('\\'),
            '"' => output.push('"'),
            '\'' => output.push('\''),
            '0' => output.push('\0'),
            other => panic!("unexpected escape \\{other} in installed_prelude.omg"),
        }
    }
    output
}

fn load_installed_build_prelude(repo_root: &std::path::Path) -> Vec<(String, String)> {
    let prelude_path = repo_root.join(
        "source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs/installed/installed_prelude.omg",
    );
    let text = std::fs::read_to_string(&prelude_path)
        .unwrap_or_else(|error| panic!("failed reading {}: {error}", prelude_path.display()));
    let mut paths = Vec::new();
    let mut sources = Vec::new();
    let mut in_paths = false;
    let mut in_sources = false;
    let mut expect_source_line = false;
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("public machine unit_path(") {
            in_paths = true;
            in_sources = false;
            continue;
        }
        if trimmed.starts_with("public machine unit_source(") {
            in_paths = false;
            in_sources = true;
            continue;
        }
        if in_paths && let Some((_, rhs)) = trimmed.split_once("->") {
            let rhs = rhs.trim().trim_end_matches(',');
            if rhs != "\"\"" && rhs.starts_with('"') {
                paths.push(unescape_prelude_string_literal(rhs));
            }
        }
        if in_sources {
            if expect_source_line {
                let literal = trimmed.trim_end_matches(',');
                sources.push(unescape_prelude_string_literal(literal));
                expect_source_line = false;
            } else if trimmed.ends_with("->") && !trimmed.starts_with('_') {
                expect_source_line = true;
            }
        }
    }
    assert_eq!(paths.len(), 9, "expected 9 build prelude unit paths");
    assert_eq!(sources.len(), 9, "expected 9 build prelude unit sources");
    paths.into_iter().zip(sources).collect()
}

fn collect_build_omg_files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut children: Vec<std::path::PathBuf> = entries
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .collect();
    children.sort();
    for path in children {
        if path.is_dir() {
            collect_build_omg_files(&path, out);
        } else if path.file_name().and_then(|name| name.to_str()) == Some("build.omg") {
            out.push(path);
        }
    }
}

fn resolve_build_import_file(
    repo_root: &std::path::Path,
    importer_root: &std::path::Path,
    importer_origin: source_admission::SourceOrigin,
    importer_scope: source_provenance::DependencyScope,
    use_root: Option<&str>,
    components: &[String],
) -> Option<(
    std::path::PathBuf,
    std::path::PathBuf,
    source_admission::SourceOrigin,
    source_provenance::DependencyScope,
)> {
    let joined = components.join("/");
    let (base_dir, relative, origin, scope) = match use_root {
        None => (
            importer_root.to_path_buf(),
            joined.as_str(),
            importer_origin,
            importer_scope,
        ),
        Some("omega") => {
            if let Some(core_rel) = joined.strip_prefix("language/core/") {
                (
                    repo_root.join("source/library/core"),
                    core_rel,
                    source_admission::SourceOrigin::Toolchain,
                    source_provenance::DependencyScope::Build,
                )
            } else if let Some(build_rel) = joined.strip_prefix("build/") {
                (
                    repo_root.join("source/library/build"),
                    build_rel,
                    source_admission::SourceOrigin::Toolchain,
                    source_provenance::DependencyScope::Build,
                )
            } else {
                (
                    repo_root.join("source/library"),
                    joined.as_str(),
                    source_admission::SourceOrigin::Toolchain,
                    source_provenance::DependencyScope::Build,
                )
            }
        }
        Some(pkg_name) => {
            let bundled_pkg = repo_root.join("source/library").join(pkg_name);
            if bundled_pkg.is_dir() {
                (
                    bundled_pkg,
                    joined.as_str(),
                    source_admission::SourceOrigin::Toolchain,
                    source_provenance::DependencyScope::Product,
                )
            } else {
                let sibling_pkg = importer_root.join(pkg_name);
                if sibling_pkg.is_dir() {
                    (
                        sibling_pkg,
                        joined.as_str(),
                        source_admission::SourceOrigin::User,
                        source_provenance::DependencyScope::Product,
                    )
                } else {
                    return None;
                }
            }
        }
    };
    let candidates = [
        base_dir.join(relative),
        base_dir.join(format!("{relative}.omg")),
        base_dir.join(relative).join("mod.omg"),
    ];
    for candidate in candidates {
        if candidate.is_file() {
            return Some((candidate, base_dir, origin, scope));
        }
    }
    None
}

#[test]
#[ignore = "full 2,047-file samples/**/build.omg Stage 03 sweep; run with -- --ignored --nocapture"]
fn side_table_types_samples_build_omg_sweep() {
    use crate::frontend_fixture::Lexer;
    use source_symbol_table::source_inputs::SourceMap;
    use source_symbol_table::source_symbols::SourceScopedTopLevelBinding;
    use std::path::PathBuf;
    use std::sync::Arc;
    use syntax_trees::item::Item;
    use syntax_trees_to_symbol_resolved_trees::{ResolutionRequest, resolve_to_side_table};

    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../..")
        .canonicalize()
        .expect("canonical repo root");
    let prelude_units = load_installed_build_prelude(&repo_root);

    let mut base_sources = SourceMap::default();
    let mut base_syntax: Option<syntax_trees::SyntaxTrees> = None;
    let mut base_page = 1u32;
    let mut prelude_decls_source_id = source_text::SourceId(0);
    let mut prelude_modules: Vec<(String, source_text::SourceId)> = Vec::new();
    let mut loaded_paths: Vec<PathBuf> = Vec::new();

    for (unit_path, unit_source) in &prelude_units {
        let path_buf = PathBuf::from(unit_path);
        let source_id = base_sources
            .add_checked_instance(
                path_buf.clone(),
                unit_source.clone(),
                PathBuf::from("<build-prelude>"),
                None,
                source_admission::SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        if unit_path == "<build-prelude>" {
            prelude_decls_source_id = source_id;
        } else if let Some(rest) = unit_path.strip_prefix("<build-prelude>/")
            && let Some(namespace) = rest.strip_suffix("/mod.omg")
        {
            prelude_modules.push((namespace.to_owned(), source_id));
        }
        let tokens = Lexer::new(unit_source).tokenize().expect("lex prelude");
        let generation = if base_syntax.is_none() {
            base_page
        } else {
            base_page += 1;
            base_page
        };
        let mut trees = syntax_trees::SyntaxTrees::new_with_generation(source_id, generation);
        source_parser::parse_into(&mut trees, source_id, &tokens).expect("parse prelude");
        match base_syntax.as_mut() {
            None => base_syntax = Some(trees),
            Some(existing) => existing.adopt_page(trees),
        }
        loaded_paths.push(path_buf);
    }

    let enqueue_build_imports = |trees: &syntax_trees::SyntaxTrees,
                                 importer_root: &std::path::Path,
                                 origin: source_admission::SourceOrigin,
                                 scope: source_provenance::DependencyScope,
                                 queue: &mut Vec<(
        PathBuf,
        PathBuf,
        source_admission::SourceOrigin,
        source_provenance::DependencyScope,
    )>| {
        for &item_handle in trees.root_item_handles() {
            if let Item::Use(use_item) = trees.root_item(item_handle) {
                let root = use_item
                    .root
                    .as_ref()
                    .map(|root_ident| root_ident.as_str(trees));
                let components: Vec<String> = trees
                    .items
                    .identifier_path_members(use_item.components)
                    .iter()
                    .map(|component| component.as_str(trees).to_owned())
                    .collect();
                if let Some(found) = resolve_build_import_file(
                    &repo_root,
                    importer_root,
                    origin,
                    scope,
                    root,
                    &components,
                ) {
                    queue.push(found);
                }
            }
        }
    };

    let mut pending_imports = Vec::new();
    if let Some(syntax) = base_syntax.as_ref() {
        enqueue_build_imports(
            syntax,
            &repo_root,
            source_admission::SourceOrigin::Toolchain,
            source_provenance::DependencyScope::Build,
            &mut pending_imports,
        );
    }
    while let Some((file_path, pkg_root, origin, scope)) = pending_imports.pop() {
        if loaded_paths.contains(&file_path) {
            continue;
        }
        let Ok(file_text) = std::fs::read_to_string(&file_path) else {
            continue;
        };
        let source_id = base_sources
            .add_checked_instance(
                file_path.clone(),
                file_text.clone(),
                pkg_root.clone(),
                None,
                origin,
                source_admission::SourceResolutionStratum::Base,
                scope,
            )
            .source_id;
        let tokens = Lexer::new(&file_text)
            .tokenize()
            .expect("lex core prelude dep");
        base_page += 1;
        let mut trees = syntax_trees::SyntaxTrees::new_with_generation(source_id, base_page);
        source_parser::parse_into(&mut trees, source_id, &tokens).expect("parse core prelude dep");
        let importer_root = file_path
            .ancestors()
            .find(|dir| *dir == pkg_root.as_path())
            .unwrap_or(&pkg_root);
        enqueue_build_imports(&trees, importer_root, origin, scope, &mut pending_imports);
        let existing = base_syntax.as_mut().expect("base syntax");
        existing.adopt_page(trees);
        loaded_paths.push(file_path);
    }

    let mut build_files = Vec::new();
    collect_build_omg_files(&repo_root.join("samples"), &mut build_files);
    let base_syntax = base_syntax.expect("base syntax");

    let mut stage02_passed = 0usize;
    let mut stage03_passed = 0usize;
    let mut stage03_failed = 0usize;
    let mut buckets: Vec<(String, usize, String)> = Vec::new();

    for build_path in &build_files {
        let Ok(build_text) = std::fs::read_to_string(build_path) else {
            continue;
        };
        let mut sources = base_sources.clone();
        let mut syntax = base_syntax.clone();
        let mut page = base_page;
        let mut sample_loaded = loaded_paths.clone();
        let sample_dir = build_path.parent().unwrap_or(&repo_root);

        let build_source_id = sources
            .add_checked_instance(
                build_path.clone(),
                build_text.clone(),
                sample_dir.to_path_buf(),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let Ok(build_tokens) = Lexer::new(&build_text).tokenize() else {
            continue;
        };
        page += 1;
        let mut build_trees = syntax_trees::SyntaxTrees::new_with_generation(build_source_id, page);
        if source_parser::parse_into(&mut build_trees, build_source_id, &build_tokens).is_err() {
            continue;
        }
        let mut import_queue = Vec::new();
        enqueue_build_imports(
            &build_trees,
            sample_dir,
            source_admission::SourceOrigin::User,
            source_provenance::DependencyScope::Build,
            &mut import_queue,
        );
        syntax.adopt_page(build_trees);
        sample_loaded.push(build_path.clone());

        while let Some((file_path, pkg_root, origin, scope)) = import_queue.pop() {
            if sample_loaded.contains(&file_path) {
                continue;
            }
            let Ok(file_text) = std::fs::read_to_string(&file_path) else {
                continue;
            };
            let source_id = sources
                .add_checked_instance(
                    file_path.clone(),
                    file_text.clone(),
                    pkg_root.clone(),
                    None,
                    origin,
                    source_admission::SourceResolutionStratum::Base,
                    scope,
                )
                .source_id;
            let Ok(tokens) = Lexer::new(&file_text).tokenize() else {
                continue;
            };
            page += 1;
            let mut parsed_trees = syntax_trees::SyntaxTrees::new_with_generation(source_id, page);
            if source_parser::parse_into(&mut parsed_trees, source_id, &tokens).is_err() {
                continue;
            }
            enqueue_build_imports(&parsed_trees, &pkg_root, origin, scope, &mut import_queue);
            syntax.adopt_page(parsed_trees);
            sample_loaded.push(file_path);
        }

        let mut top_level_bindings = vec![SourceScopedTopLevelBinding::new(
            build_source_id,
            prelude_decls_source_id,
            "Build",
        )];
        for file in sources.selected_files() {
            if file.dependency_scope == source_provenance::DependencyScope::Build {
                for (namespace, module_source_id) in &prelude_modules {
                    top_level_bindings.push(SourceScopedTopLevelBinding::prelude_module(
                        file.source_id,
                        *module_source_id,
                        namespace,
                    ));
                }
            }
        }

        let resolved = resolve_to_side_table(ResolutionRequest {
            syntax,
            sources: Some(Arc::new(sources.clone())),
            top_level_bindings,
        });
        if !resolved.is_ok() {
            continue;
        }
        stage02_passed += 1;

        let typed = type_resolved_syntax_program(resolved);
        if typed.refusals().is_empty() {
            stage03_passed += 1;
        } else {
            stage03_failed += 1;
            let first = &typed.refusals()[0];
            let snippet = sources
                .get(first.span.source_id)
                .and_then(|file| {
                    let text = file.source.as_ref();
                    let start = first.span.span.start.min(text.len());
                    let end = first.span.span.end.min(text.len());
                    text.get(start..end).map(|s| {
                        let trimmed = s.replace('\n', " ");
                        let short = if trimmed.len() > 60 {
                            &trimmed[..60]
                        } else {
                            &trimmed
                        };
                        short.to_owned()
                    })
                })
                .unwrap_or_else(|| format!("{:?}", first.span));
            let key = format!("{:?} :: {}", first.kind, snippet);
            if let Some(entry) = buckets.iter_mut().find(|(k, _, _)| k == &key) {
                entry.1 += 1;
            } else {
                buckets.push((key, 1, build_path.display().to_string()));
            }
        }
    }

    buckets.sort_by_key(|entry| std::cmp::Reverse(entry.1));
    eprintln!("=== STAGE 03 SAMPLES/**/BUILD.OMG SWEEP ===");
    eprintln!(
        "TOTAL={} STAGE02_PASSED={} STAGE03_PASSED={} STAGE03_FAILED={}",
        build_files.len(),
        stage02_passed,
        stage03_passed,
        stage03_failed
    );
    for (key, count, example) in buckets.iter().take(25) {
        eprintln!("  {:5}  {}  (e.g. {})", count, key, example);
    }
}

#[test]
fn types_accessor_layout_storage_and_reflect_parameter_and_refuses_mismatch() {
    let valid = "
        data Accessor<T> { inner: T; }
        data LayoutStorage<T, L> {}
        data MyLayout {}
        data Envelope { payload: u8; }
        data ParamInfo { index: u64; }

        machine read_field<A, V>(field: @A) -> V { read_field::<A, V>(field) }
        machine parameter(declaration: ()) -> ParamInfo { ParamInfo { index: 0u64 } }

        trait Api {
            machine target_fn(item: u64) -> u64;
        }

        machine main() -> u64 {
            mutable env: LayoutStorage<Envelope, MyLayout> = Envelope { payload: 7u8 };
            let _observed: u8 = read_field::<Accessor<u8>, u8>(@env.payload);
            let info: ParamInfo = parameter(Api::target_fn::item);
            info.index
        }
    ";
    assert_typing_fails(valid);
    let typed_valid = type_fixture(valid, true);
    assert!(
        typed_valid.is_ok(),
        "Accessor<T> field borrow, LayoutStorage<T, L> initialization from T, and parameter(decl) must type cleanly, got stage02={:?}, stage03={:?}, rows={:?}",
        typed_valid.resolved.refusals(),
        typed_valid.refusals(),
        typed_valid
            .refusals()
            .iter()
            .map(|r| (
                r.expected_type
                    .and_then(|t| typed_valid.typed.type_pool.row(t)),
                r.found_type
                    .and_then(|t| typed_valid.typed.type_pool.row(t)),
            ))
            .collect::<Vec<_>>()
    );

    // Negative twin: borrowing a `u64` where `@Accessor<u8>` is expected must still refuse.
    let invalid = "
        data Accessor<T> { inner: T; }
        machine read_field<A, V>(field: @A) -> V { read_field::<A, V>(field) }
        machine bad(x: u64) -> u8 { read_field::<Accessor<u8>, u8>(@x) }
    ";
    let typed_invalid = type_fixture(invalid, true);
    assert_program_refuses_kind(&typed_invalid, TypeRefusalKind::TypeMismatch);
}

#[test]
fn enforces_positional_implementation_binder_and_nominal_callback_satisfies_contracts() {
    // 1. Positional implementation binder: positive (`Seven satisfies Reading`) passes,
    //    negative (`Other satisfies Loose`, not `Reading`) fails closed with `ContractMismatch`.
    let binder_valid = "
        trait Reading { machine floor() -> u64; }
        Seven satisfies Reading { machine floor() -> u64 { 7u64 } }
        trait Carrier<Mark, const Reader: Reading, Tag> {
            machine floor() -> u64 { Reading::floor::<Reader>() }
        }
        Chosen satisfies Carrier<u64, Seven, i32> {}
        machine main() -> u64 { Chosen::floor() }
    ";
    assert_types_ok(binder_valid);

    let binder_invalid = "
        trait Reading { machine floor() -> u64; }
        trait Loose { machine floor() -> u64; }
        Other satisfies Loose { machine floor() -> u64 { 6u64 } }
        trait Carrier<Mark, const Reader: Reading, Tag> {
            machine floor() -> u64 { Reading::floor::<Reader>() }
        }
        Chosen satisfies Carrier<u64, Other, i32> {}
        machine main() -> u64 { Chosen::floor() }
    ";
    assert_refuses_kind(binder_invalid, TypeRefusalKind::ContractMismatch);

    // 2. Nominal callback `satisfies`: positive (`bump satisfies StepContract::step`) passes,
    //    negative (`noise` without `satisfies`) fails closed with `ContractMismatch`.
    let callback_valid = "
        trait StepContract { machine step(value: u64) -> u64; }
        machine bump(value: u64) -> u64 satisfies StepContract::step { value }
        machine walk<const Step: StepContract::step>(value: u64) -> u64 { Step(value) }
        machine main() -> u64 { walk::<bump>(35u64) }
    ";
    assert_types_ok(callback_valid);

    let callback_invalid = "
        trait StepContract { machine step(value: u64) -> u64; }
        machine noise(value: u64) -> u64 { value }
        machine walk<const Step: StepContract::step>(value: u64) -> u64 { Step(value) }
        machine main() -> u64 { walk::<noise>(35u64) }
    ";
    assert_refuses_kind(callback_invalid, TypeRefusalKind::ContractMismatch);
}

#[test]
fn types_forward_declared_trait_conformance_and_refuses_signature_mismatch() {
    let valid = "
        data Plan { count: u64; }
        IssuedBy satisfies Policy {
            machine plan(x: u64) -> Plan { Plan { count: x } }
        }
        trait Policy {
            machine plan(x: u64) -> Plan;
        }
    ";
    assert_types_ok(valid);

    let invalid = "
        data Plan { count: u64; }
        IssuedBy satisfies Policy {
            machine plan(x: u64) -> bool8 { true }
        }
        trait Policy {
            machine plan(x: u64) -> Plan;
        }
    ";
    assert_refuses_kind(invalid, TypeRefusalKind::ContractMismatch);
}

#[test]
fn types_generic_machine_const_callable_argument_application_and_refuses_mismatch() {
    let valid_source = "
        data CompactMeasure { bytes: u64; }
        data CompactFieldMeasure<Payload> = machine(value: @Payload, steps: u64) -> CompactMeasure;
        machine compact_length_field<const Measure: CompactFieldMeasure<Payload>, Payload>(items: @Payload) -> CompactMeasure {
            Measure(items, 1u64)
        }
        machine compact_measure_packed<Element>(value: @[Element], steps: u64) -> CompactMeasure {
            CompactMeasure { bytes: steps }
        }
        machine compact_packed_field<Element>(items: @[Element]) -> CompactMeasure {
            compact_length_field::<compact_measure_packed<Element>>(items)
        }
    ";
    assert_types_ok(valid_source);

    let invalid_source = "
        data CompactMeasure { bytes: u64; }
        data CompactFieldMeasure<Payload> = machine(value: @Payload, steps: u64) -> CompactMeasure;
        machine compact_length_field<const Measure: CompactFieldMeasure<Payload>, Payload>(items: @Payload) -> CompactMeasure {
            Measure(items, 1u64)
        }
        machine compact_measure_packed<Element>(value: @[Element], steps: u64) -> CompactMeasure {
            CompactMeasure { bytes: steps }
        }
        machine compact_packed_bad(items: @[u64]) -> CompactMeasure {
            compact_length_field::<compact_measure_packed<u32>>(items)
        }
    ";
    assert_typing_fails(invalid_source);
}

#[test]
fn types_chained_generic_type_alias_before_data_and_refuses_mismatch() {
    let valid_source = "
        data PairBox { values: Pair<u64>; }
        data Pair<T> = RawPair<T>;
        data RawPair<U> = [U; 2];
        machine read_first(box_val: PairBox) -> u64 {
            box_val.values[0u64]
        }
    ";
    assert_types_ok(valid_source);

    let invalid_source = "
        data PairBox { values: Pair<u64>; }
        data Pair<T> = RawPair<T>;
        data RawPair<U> = [U; 2];
        machine read_first_bad(box_val: PairBox) -> u32 {
            box_val.values[0u64]
        }
    ";
    assert_typing_fails(invalid_source);
}

#[test]
fn types_lifetime_only_generic_and_symbolic_array_extent_and_refuses_mismatch() {
    let valid_source = "
        data Request<'buffer> {
            bytes: @'buffer [u8];
        }
        machine forward<'buffer>(req: Request<'buffer>) -> @'buffer [u8] {
            req.bytes
        }
        machine symbolic_extent<const Count: u64>(items: @[u64; Count]) -> @[u64; Count] {
            items
        }
    ";
    assert_types_ok(valid_source);

    let invalid_source = "
        machine symbolic_extent_bad<const Count: u64>(items: @[u64; Count]) -> @[u32; Count] {
            items
        }
    ";
    assert_typing_fails(invalid_source);
}

#[test]
fn refuses_signed_array_extents_bad_generic_arity_and_const_array_args_fail_closed() {
    let valid = "
        data Word { bits: u32; }
        data Pair<A, B> { first: A; second: B; }
        data Buffer<T, const N: u64> { items: [T; N]; }
        data Plain<const N: u8> = Word;
        data Loan<'r> { item: @'r u8; }
        data Keep<T> = Word;
        machine ok<'r, const N: u64>(
            a: [u8; N],
            b: [u8; N + 1],
            p: Keep<Pair<u8, u16>>,
            l: Keep<Loan<'r>>,
            c: Plain<2u8>
        ) -> Word { c }
    ";
    assert_types_ok(valid);

    for (label, invalid) in [
        (
            "signed const param array length",
            "machine f<const N: i32>(a: [u8; N]) {}",
        ),
        (
            "signed const expr array length",
            "machine f<const N: i32>(a: [u8; N + 1]) {}",
        ),
        (
            "builtin type with generic arguments",
            "data Word { bits: u32; } data Plain<T> = Word; machine f(v: Plain<u8<u16>>) -> Word { v }",
        ),
        (
            "missing generic arity in type argument",
            "data Word { bits: u32; } data Pair<A, B> { first: A; second: B; } data Plain<T> = Word; machine f(v: Plain<Pair>) -> Word { v }",
        ),
        (
            "missing lifetime arity in type argument",
            "data Word { bits: u32; } data Loan<'r> { item: @'r u8; } data Plain<T> = Word; machine f<'r>(v: Plain<Loan>) -> Word { v }",
        ),
        (
            "const value passed to type parameter",
            "data Word { bits: u32; } data Pair<A, B> { first: A; second: B; } data Plain<T> = Word; machine f(v: Plain<Pair<1, u8>>) -> Word { v }",
        ),
        (
            "wrong integer type for const alias parameter",
            "data Word { bits: u32; } data Plain<const N: u8> = Word; machine f(x: Plain<2u16>) {}",
        ),
        (
            "type passed for const alias parameter",
            "data Word { bits: u32; } data Plain<const N: u8> = Word; machine f(x: Plain<u16>) {}",
        ),
        (
            "runtime local passed for const alias parameter",
            "data Word { bits: u32; } data Plain<const N: u8> = Word; machine f(v: u8, x: Plain<v>) {}",
        ),
        (
            "mismatched const param forwarding in transparent alias",
            "data Buffer<T, const N: u64> { items: [T; N]; } data Broken<const N: u8> = Buffer<u8, N>; machine f() {}",
        ),
        (
            "const array literal generic argument refused fail-closed",
            "machine take<const A: [u7; 2]>() {} public machine probe() { take::<([5u7, 128u7])>(); }",
        ),
    ] {
        assert!(
            !parse_resolve_and_type(invalid).is_ok(),
            "expected typing refusal for {label}"
        );
    }
}

#[test]
fn derived_const_extent_respects_package_bindings() {
    use syntax_trees_to_symbol_resolved_trees::source_symbols::SourceScopedTopLevelBinding;

    let resolve_packages = |consumer_source: &str| {
        // File 1 defines `LIMIT = 32` first so pass 1 records it before File 2 folds `LIMIT`.
        let unrelated_src = "public const LIMIT: u64 = 32u64;";
        let provider_src = "public const MAX_BLOCKS: u64 = 2048u64;";
        let mut sources = crate::source_inputs::SourceMap::default();
        let mut package = |root: &str, text: &str, digest: u8| {
            let key = semantic_vocabulary::PackageKeyIdentity::from_digest([digest; 32]).unwrap();
            let source = sources.add_checked_instance(
                format!("{root}/mod.omg").into(),
                text,
                root.into(),
                Some(key),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            );
            (source.source_id, key)
        };
        let (unrelated, wire_key) = package("wire", unrelated_src, 1);
        let (consumer, _) = package("graph", consumer_source, 2);
        let (provider, ir_key) = package("ir", provider_src, 3);

        let tokens = crate::frontend_fixture::Lexer::new(unrelated_src)
            .tokenize()
            .unwrap();
        let mut syntax =
            crate::frontend_fixture::parse_syntax_trees_with_id(unrelated, &tokens).unwrap();
        let tokens = crate::frontend_fixture::Lexer::new(consumer_source)
            .tokenize()
            .unwrap();
        crate::frontend_fixture::parse(&mut syntax, consumer, &tokens).unwrap();
        let tokens = crate::frontend_fixture::Lexer::new(provider_src)
            .tokenize()
            .unwrap();
        crate::frontend_fixture::parse(&mut syntax, provider, &tokens).unwrap();

        syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
                syntax,
                sources: Some(std::sync::Arc::new(sources)),
                top_level_bindings: vec![
                    SourceScopedTopLevelBinding::file_import(consumer, provider, "ir")
                        .from_dependency(Some(("ir", ir_key))),
                    SourceScopedTopLevelBinding::file_import(consumer, unrelated, "wire")
                        .from_dependency(Some(("wire", wire_key))),
                ],
            },
        )
    };

    // Even on a refused input, partial typing must not manufacture a length
    // from a declaration visible only through the wire alias.
    let missing = resolve_packages("public const EDGES: u64 = LIMIT * 2u64;");
    assert!(!missing.side_table.is_ok());
    let mut typer = super::new_typer(&missing.ast, &missing.dense_index, &missing.side_table);
    typer.type_declarations();
    let edges = missing
        .side_table
        .item_symbol(&missing.dense_index, missing.ast.roots.items[1])
        .unwrap();
    assert_eq!(typer.const_value_for_symbol(edges), None);

    let type_three_files = |consumer_source: &str| {
        let resolved = resolve_packages(consumer_source);
        assert!(
            resolved.side_table.is_ok(),
            "stage 02 refusals: {:?}",
            resolved.side_table.refusals()
        );
        type_resolved_syntax_program(resolved)
    };

    // Positive twin: `EDGES = LIMIT * 2` must wait for `LIMIT = |ir|::MAX_BLOCKS` (2048 -> 4096)
    // and never fold against File 1's unrelated `LIMIT = 32` (which would wrongly yield 64).
    let valid_consumer = "
        public const LIMIT: u64 = |ir|::MAX_BLOCKS;
        public const EDGES: u64 = LIMIT * 2u64;
        machine accept(arr: [u8; EDGES]) -> [u8; 4096] { arr }
    ";
    let ok = type_three_files(valid_consumer);
    assert!(
        ok.is_ok(),
        "derived cross-module array extent should fold to 4096, got {:?}",
        ok.refusals()
    );

    // A signed binder cannot change the type of a qualified dependency constant.
    let qualified = type_three_files(
        "
        machine accept<const LIMIT: i64>(bytes: [u8; |wire|::LIMIT * 2u64]) -> [u8; 64] { bytes }
    ",
    );
    assert!(qualified.is_ok(), "{:?}", qualified.refusals());

    // Negative twin: `[u8; EDGES]` (4096) must refuse `[u8; 64]`.
    let wrong_consumer = "
        public const LIMIT: u64 = |ir|::MAX_BLOCKS;
        public const EDGES: u64 = LIMIT * 2u64;
        machine reject(arr: [u8; EDGES]) -> [u8; 64] { arr }
    ";
    let bad = type_three_files(wrong_consumer);
    assert_program_refuses_kind(&bad, TypeRefusalKind::TypeMismatch);
}

#[test]
fn callback_static_arity_belongs_to_the_declared_signature() {
    let source = "
        data Plain = machine(value: u64) -> u64;
        data Indexed = machine<const Limit: u64>(value: u64) -> u64;
        machine apply<const Direct: Plain, const WithLimit: Indexed>(value: u64) -> u64 {
            WithLimit::<4>(Direct(value))
        }
        machine identity(value: u64) -> u64 { value }
        machine bounded<const Limit: u64>(value: u64) -> u64 { value }
        machine read() -> u64 { apply::<identity, bounded>(42) }
    ";
    assert_types_ok(source);
    for invalid in [
        source.replace("Direct(value)", "Direct::<4>(value)"),
        source.replace("WithLimit::<4>", "WithLimit"),
    ] {
        assert_refuses_kind(&invalid, TypeRefusalKind::ArityMismatch);
    }
    for selected in ["bounded, bounded", "identity, identity"] {
        assert_refuses_kind(
            &source.replace("identity, bounded", selected),
            TypeRefusalKind::ContractMismatch,
        );
    }
}

#[test]
fn callback_alias_parameters_stay_separate_from_invocation_parameters() {
    let source = "
        data Fixed<Element> = machine(value: Element) -> Element;
        data Family<Element> = machine<Inner>(value: Inner) -> Inner;
        data Forwarded<Element> = Family<Element>;
        machine invoke<Element, const Direct: Fixed<Element>, const Visit: Forwarded<Element>>(value: Element) -> Element {
            let first: u32 = Visit::<u32>(1u32);
            Visit::<Element>(Direct(value))
        }
    ";
    assert_types_ok(source);
    for invalid in [
        source.replace("Direct(value)", "Direct::<Element>(value)"),
        source.replace("Visit::<Element>", "Visit"),
    ] {
        assert_refuses_kind(&invalid, TypeRefusalKind::ArityMismatch);
    }
}

#[test]
fn const_generic_machine_call_and_contract_diagnostics_twins() {
    // 1. Const-generic machine call reading a local buffer's fixed-array `.length`:
    //    positive (`Buffer<outer()>` where `outer()` reads `Buffer<leaf()>.slots.length`) passes,
    //    negative (`Buffer<missing()>`) fails closed with `ContractMismatch`.
    let const_call_valid = "
        data Buffer<const Capacity: u64> { slots: [u8; Capacity]; }
        data ComputedStorage { buffer: Buffer<outer()>; }
        machine leaf() -> u64 { 4 }
        machine outer() -> u64 {
            let buffer: Buffer<leaf()>;
            buffer.slots.length
        }
        machine main() -> u64 {
            let result: ComputedStorage;
            result.buffer.slots.length
        }
    ";
    assert_types_ok(const_call_valid);

    let const_call_invalid = "
        data Buffer<const Capacity: u64> { slots: [u8; Capacity]; }
        data ComputedStorage { buffer: Buffer<missing()>; }
        machine main() -> u64 { 0u64 }
    ";
    assert_refuses_kind(const_call_invalid, TypeRefusalKind::ContractMismatch);

    // 2. Positional implementation binder mismatch emits the exact trait-inheritance diagnostic.
    let binder_invalid = "
        trait Reading { machine floor() -> u64; }
        trait Loose { machine floor() -> u64; }
        Other satisfies Loose { machine floor() -> u64 { 6u64 } }
        trait Carrier<Mark, const Reader: Reading, Tag> {
            machine floor() -> u64 { Reading::floor::<Reader>() }
        }
        Chosen satisfies Carrier<u64, Other, i32> {}
        machine main() -> u64 { Chosen::floor() }
    ";
    assert_refusal_message_contains(
        binder_invalid,
        "`Other` implements `Loose<>`, which neither is nor inherits `Reading`",
    );

    // 3. Callback return guarantee mismatch emits the exact return-guarantee diagnostic;
    //    positive twin satisfying the full ensures clause passes.
    let callback_valid = "
        machine identity(value: u64) -> u64 requires value <= 64 ensures result <= 64 && result >= value { value }
        data BoundedStep = machine(input: u64) -> u64 reaches none requires input <= 64 ensures result <= 64 && result >= input;
        boundary trait CallbackApply {
            machine apply<const Selected: BoundedStep>(value: u64) -> u64
                reaches none requires value <= 64 ensures result <= 64;
        }
        machine main() -> u64 reaches CallbackApply invokes CallbackApply {
            CallbackApply::apply::<identity>(42)
        }
    ";
    assert_types_ok(callback_valid);

    let callback_invalid = "
        machine identity(value: u64) -> u64 requires value <= 64 ensures result <= 64 { value }
        data BoundedStep = machine(input: u64) -> u64 reaches none requires input <= 64 ensures result <= 64 && result >= input;
        boundary trait CallbackApply {
            machine apply<const Selected: BoundedStep>(value: u64) -> u64
                reaches none requires value <= 64 ensures result <= 64;
        }
        machine main() -> u64 reaches CallbackApply invokes CallbackApply {
            CallbackApply::apply::<identity>(42)
        }
    ";
    assert_refusal_message_contains(
        callback_invalid,
        "cannot prove the normal return guarantee of `identity`",
    );
}

#[test]
fn conformance_member_requires_violation_reports_implementation_clause() {
    let valid_source = "
        data Callback<Value> = machine(argument: @Value, count: u64) -> bool8 reaches none requires count <= 64;
        boundary trait Choosing {
            machine choose<Value, const Action: Callback<Value>>(value: @Value, number: u64) -> bool8 reaches none
            requires number <= 64;
        }
        ArmChoice satisfies Choosing {
            machine choose<Value, const Selected: Callback<Value>>(value: @Value, number: u64) -> bool8
            requires number <= 64
            { Selected(value, number) }
        }
    ";
    assert_typed_ok(valid_source);

    let invalid_source = "
        data Callback<Value> = machine(argument: @Value, count: u64) -> bool8 reaches none requires count <= 512;
        boundary trait Choosing {
            machine choose<Value, const Action: Callback<Value>>(value: @Value, number: u64) -> bool8 reaches none
            requires number <= 64;
        }
        WindowsChoice satisfies Choosing {
            machine choose<Datum, const Action: Callback<Datum>>(datum: @Datum, input: u64) -> bool8
            requires input <= 41
            { Action(datum, input) }
        }
    ";
    assert_refuses_kind_and_message(
        invalid_source,
        TypeRefusalKind::ContractMismatch,
        "cannot prove that requirement `choose` implies `input <= 41` required by implementation `WindowsChoice::choose`",
    );
}

#[test]
fn conformance_member_callback_binder_checks_invocation_lifetime_result() {
    let valid_source = "
        data ContextItemApply<Context [copy]> = machine<'fresh>(environment: Context, value: @'fresh u64) -> @'fresh u64 reaches none;
        boundary trait SelectedApply {
            machine apply<'item, Context [copy], const Selected: ContextItemApply<Context>>(context: Context, item: @'item u64) -> @'item u64
            reaches none;
        }
        LinuxX8664Apply satisfies SelectedApply {
            machine apply<'borrow, Environment [copy], const Callback: ContextItemApply<Environment>>(environment: Environment, value: @'borrow u64) -> @'borrow u64
            { Callback(environment, value) }
        }
    ";
    assert_typed_ok(valid_source);

    let invalid_source = "
        data ContextItemApplyWrong<'item, Context [copy]> = machine<'fresh>(environment: Context, value: @'fresh u64) -> @'item u64 reaches none;
        data ContextItemApply<Context [copy]> = machine<'fresh>(environment: Context, value: @'fresh u64) -> @'fresh u64 reaches none;
        boundary trait SelectedApply {
            machine apply<'item, Context [copy], const Selected: ContextItemApply<Context>>(context: Context, item: @'item u64) -> @'item u64
            reaches none;
        }
        LinuxArm64Apply satisfies SelectedApply {
            machine apply<'item, Context [copy], const Selected: ContextItemApplyWrong<'item, Context>>(context: Context, item: @'item u64) -> @'item u64
            { Selected(context, item) }
        }
    ";
    assert_refuses_kind_and_message(
        invalid_source,
        TypeRefusalKind::ContractMismatch,
        "does not satisfy the callback binder of `LinuxArm64Apply::apply::Selected`: its result type is not the binder's",
    );
}

#[test]
fn nominal_data_declaration_mismatch_reports_local_receiver() {
    let valid = "
        data Packet { value: u64; }
        data Other { value: u64; }
        machine check() -> u64 {
            let packet: Packet = Packet { value: 9 };
            packet.value
        }
    ";
    assert_types_ok(valid);

    let invalid = "
        data Packet { value: u64; }
        data Other { value: u64; }
        machine check() -> u64 {
            let packet: Packet = Other { value: 9 };
            packet.value
        }
    ";
    assert_refuses_kind_and_diagnostic(
        invalid,
        TypeRefusalKind::TypeMismatch,
        "the local it initializes expects the `Packet` data type but got `Other`, and these are incompatible data types because their declarations differ",
    );
}

#[test]
fn refined_trait_members_and_quotient_lift_resolve_and_type_and_refuse_unknown_members() {
    let positive = "
        trait Base { machine run(value: u32) -> u32 reaches none; }
        trait Refined = Base { machine * reaches none; }
        trait UseRefined<const Worker: Refined> {
            machine check(value: u32) -> u32 ensures Worker::run(value) == value;
        }
        machine rep(value: u32) -> u32 { value }
        machine rep_ok(left: u32, right: u32) {}
        machine use_quotient(input: u32) -> u32 {
            Quotient::lift::<rep, rep_ok>(input)
        }
    ";
    assert_types_ok(positive);

    let negative_refined = positive.replace("Worker::run(value)", "Worker::missing(value)");
    assert_typing_fails(&negative_refined);

    let negative_quotient = positive.replace(
        "Quotient::lift::<rep, rep_ok>(input)",
        "Quotient::unknown(input)",
    );
    assert_typing_fails(&negative_quotient);

    let negative_return = positive.replace(
        "-> u32 {
            Quotient::lift::<rep, rep_ok>(input)",
        "-> bool8 {
            Quotient::lift::<rep, rep_ok>(input)",
    );
    assert_refuses_kind(&negative_return, TypeRefusalKind::TypeMismatch);
}

#[test]
fn boundary_retained_custody_and_escaping_local_borrow_twins() {
    let prelude = "
        data ByteUnit {}
        data Quantity<U> { value: u64; }
        trait Measure<T, Q> {
            machine project(value: @T) -> Q;
        }
        data Buffer { value: u64; }
        domain Buffer::Owned;
        machine Owned::measure(buffer: @Buffer) -> Quantity<ByteUnit>
        satisfies Measure<Buffer, Quantity<ByteUnit>>::project {
            Quantity { value: 1 }
        }
        data Pending<'source> { slot: u64; }
        domain Pending::Retained;
        machine Retained::measure<'source>(pending: @Pending<'source>) -> Quantity<ByteUnit>
        satisfies Measure<Pending<'source>, Quantity<ByteUnit>>::project {
            Quantity { value: 1 }
        }
        data DebtWrapper<'source> {
            backing: Buffer in Buffer::Owned;
            debt: Pending<'source> in Pending::Retained;
        }
    ";

    // Positive: lifetime-tied result and owned-input transfer both pass.
    let valid = format!(
        "{prelude}
        boundary trait Reader {{
            machine register<'source>(buffer: @'source Buffer in Buffer::Owned) -> Pending<'source>
            reaches none
            ensures result in Pending::Retained;
            machine keep(root: Buffer in Buffer::Owned) -> Buffer
            reaches none
            ensures result in Buffer::Owned;
        }}
        machine entry_start() {{}}
        "
    );
    assert_types_ok(&valid);

    // Negative 1: call-scoped retention (missing lifetime on Pending).
    let call_scoped = format!(
        "{prelude}
        boundary trait Reader {{
            machine register<'source>(buffer: @'source Buffer in Buffer::Owned) -> Pending
            reaches none
            ensures result in Pending::Retained;
        }}
        machine entry_start() {{}}
        "
    );
    assert_refusal_message_contains(
        &call_scoped,
        "returns content-bearing custody `Pending::Retained` sourced only from borrowed parameter `buffer`",
    );

    // Negative 2: redeeming owned Buffer from loan-bearing Pending<'a>.
    let retained_redemption = format!(
        "{prelude}
        boundary trait Reader {{
            machine redeem<'a>(pending: Pending<'a> in Pending::Retained) -> Buffer
            reaches none
            ensures result in Buffer::Owned;
        }}
        machine entry_start() {{}}
        "
    );
    assert_refusal_message_contains(
        &retained_redemption,
        "callable `Reader::redeem` returns content-bearing custody `Buffer::Owned` sourced only from borrowed parameter `pending`",
    );

    // Negative 3: wrapper redemption through a structural field.
    let wrapper_redemption = format!(
        "{prelude}
        boundary trait Reader {{
            machine redeem_wrapper<'source>(pending: Pending<'source> in Pending::Retained) -> DebtWrapper<'source>
            reaches none;
        }}
        machine entry_start() {{}}
        "
    );
    let bad_wrapper = parse_resolve_and_type(&wrapper_redemption);
    assert!(
        bad_wrapper.refusal_messages.iter().any(|msg| {
            msg.contains(
                "callable `Reader::redeem_wrapper` returns content-bearing custody `Buffer::Owned`",
            ) && msg.contains(
                "sourced only from borrowed parameter `pending` through a structural field",
            )
        }),
        "expected wrapper redemption refusal, got {:?}",
        bad_wrapper.refusal_messages
    );

    // Negative 4: escaping local borrow through a lifetime-tied call.
    let retained_escape = format!(
        "{prelude}
        boundary trait Reader {{
            machine register<'source>(buffer: @'source Buffer in Buffer::Owned) -> Pending<'source>
            reaches none
            ensures result in Pending::Retained;
        }}
        machine escape<'a>() -> Pending<'a> in Pending::Retained reaches Reader {{
            let buffer: Buffer in Buffer::Owned = Buffer {{ value: 37 }} as +Buffer::Owned;
            Reader::register(@buffer) as +Pending::Retained
        }}
        "
    );
    assert_refusal_message_contains(
        &retained_escape,
        "Storage for `buffer` does not outlive the call",
    );
}

#[test]
fn explicit_borrow_adds_reference_layer_across_shared_and_mutable() {
    let source = "
        data Cell { value: i32; }
        data Message<'storage> { body: @'storage Cell; }
        machine store(target: @mutable Cell, value: i32) {
            target.value = value;
        }
        machine exercise() {
            mutable original: Cell = Cell { value: 17 };
            mutable message: Message = Message { body: @original };
            store(@mutable message.body, 41);
        }
    ";
    assert_refusal_message_contains(
        source,
        "this explicit borrow adds a reference layer beyond the destination type",
    );
}

#[test]
fn struct_literal_field_lifetime_mismatch_fails_closed() {
    let valid_source = "
        data Payload [copy] { value: u64; }
        data Readback<'held, T> [copy] { value: u64; pointer: @'held T; }
        machine update<'source, 'storage>(pointer: @'source Payload, storage: @'storage u64) -> Readback<'source, Payload> {
            let loaded: @'source Payload = pointer;
            Readback { value: 7u64, pointer: loaded }
        }
    ";
    let ok = parse_resolve_and_type(valid_source);
    assert!(
        ok.refusals().is_empty(),
        "matching struct field lifetime must type cleanly, got {:?}",
        ok.refusals()
    );

    let invalid_source = valid_source.replace(
        "-> Readback<'source, Payload>",
        "-> Readback<'storage, Payload>",
    );
    let bad = assert_refuses_kind(&invalid_source, TypeRefusalKind::InvalidLifetimeArgument);
    assert!(
        bad.refusal_messages.iter().any(|msg| {
            msg.contains("this view is of the region of another lifetime of the machine than the field it initializes names")
                && msg.contains("nothing relates two lifetimes of one machine while reading the body of `update`")
        }),
        "expected spec lifetime mismatch diagnostic, got {:?}",
        bad.refusal_messages
    );
}

#[test]
fn infers_const_array_extent_generic_parameter_from_fixed_array_argument() {
    let source = "
        machine measure<const N: u64>(bytes: @[u8; N]) -> u64 { N }
        machine main() -> u64 {
            let items: [u8; 2] = [1u8, 2u8];
            measure(@items)
        }
    ";
    assert_types_ok(source);
}

#[test]
fn enforces_const_trait_type_arguments_on_machine_calls() {
    let common = "
        data FirstFrame [copy] { bits: u8; }
        data SecondFrame [copy] { bits: u8; }
        trait TryFrom<Source, Dest> {
            machine try_from(source: Source) -> Dest;
        }
        ReadFirst satisfies TryFrom<FirstFrame, u8> {
            machine try_from(source: FirstFrame) -> u8 { source.bits }
        }
        ReadSecond satisfies TryFrom<SecondFrame, u8> {
            machine try_from(source: SecondFrame) -> u8 { source.bits }
        }
        machine observe<const Reader: TryFrom<FirstFrame, u8>>(source: FirstFrame) -> u8 {
            Reader::try_from(source)
        }
    ";
    let valid = format!(
        "{common} machine main() -> u8 {{ observe::<ReadFirst>(FirstFrame {{ bits: 7u8 }}) }}"
    );
    assert_typed_ok(&valid);

    let invalid = format!(
        "{common} machine main() -> u8 {{ observe::<ReadSecond>(FirstFrame {{ bits: 7u8 }}) }}"
    );
    assert_refuses_kind_and_message(&invalid, TypeRefusalKind::ContractMismatch, "TryFrom");
}

#[test]
fn instantiates_generic_and_projects_inherited_and_refined_conformance_trait_arguments() {
    // 1. Generic conformance with method-level generic parameters: positive/negative twin.
    let generic_common = "
        data Cell { value: u32; }
        trait Choose<Value> {
            machine choose<Left: u32, Right: u32>(first: Value, second: Value) -> Value;
        }
        Second<Value> satisfies Choose<Value> {
            machine choose<Left: u32, Right: u32>(first: Value, second: Value) -> Value { second }
        }
        machine pick<const Impl: Choose<Cell>>(first: Cell, second: Cell) -> Cell {
            Impl::choose::<1u32, 2u32>(first, second)
        }
    ";
    let generic_valid = format!(
        "{generic_common} machine main() -> Cell {{ pick::<Second<Cell>>(Cell {{ value: 1u32 }}, Cell {{ value: 2u32 }}) }}"
    );
    assert_typed_ok(&generic_valid);
    let generic_invalid = format!(
        "{generic_common} machine main() -> Cell {{ pick::<Second<u64>>(Cell {{ value: 1u32 }}, Cell {{ value: 2u32 }}) }}"
    );
    assert_refuses_kind_and_message(
        &generic_invalid,
        TypeRefusalKind::ContractMismatch,
        "Choose",
    );

    // 2. Inherited parent trait projection: positive/negative twin.
    let inherited_common = "
        data FirstFrame [copy] { bits: u8; }
        data SecondFrame [copy] { bits: u8; }
        trait TryFrom<Source, Dest> {
            machine try_from(source: Source) -> Dest;
        }
        trait FirstEncoding : TryFrom<FirstFrame, u8> {}
        trait SecondEncoding : TryFrom<SecondFrame, u8> {}
        GoodEncoder satisfies FirstEncoding {
            machine try_from(source: FirstFrame) -> u8 { source.bits }
        }
        BadEncoder satisfies SecondEncoding {
            machine try_from(source: SecondFrame) -> u8 { source.bits }
        }
        machine observe<const Reader: TryFrom<FirstFrame, u8>>(source: FirstFrame) -> u8 {
            Reader::try_from(source)
        }
    ";
    let inherited_valid = format!(
        "{inherited_common} machine main() -> u8 {{ observe::<GoodEncoder>(FirstFrame {{ bits: 7u8 }}) }}"
    );
    assert_typed_ok(&inherited_valid);
    let inherited_invalid = format!(
        "{inherited_common} machine main() -> u8 {{ observe::<BadEncoder>(FirstFrame {{ bits: 7u8 }}) }}"
    );
    assert_refuses_kind(&inherited_invalid, TypeRefusalKind::ContractMismatch);

    // 3. Trait refinement projection: positive/negative twin.
    let refined_common = "
        data FirstFrame [copy] { bits: u8; }
        data SecondFrame [copy] { bits: u8; }
        trait TryFrom<Source, Dest> {
            machine try_from(source: Source) -> Dest;
        }
        trait RefinedRead<Source, Dest> = TryFrom<Source, Dest> {}
        ReadFirst satisfies TryFrom<FirstFrame, u8> {
            machine try_from(source: FirstFrame) -> u8 { source.bits }
        }
        ReadSecond satisfies TryFrom<SecondFrame, u8> {
            machine try_from(source: SecondFrame) -> u8 { source.bits }
        }
        machine observe_refined<const Reader: RefinedRead<FirstFrame, u8>>() {}
    ";
    let refined_valid =
        format!("{refined_common} machine main() {{ observe_refined::<ReadFirst>() }}");
    assert_typed_ok(&refined_valid);
    let refined_invalid =
        format!("{refined_common} machine main() {{ observe_refined::<ReadSecond>() }}");
    assert_refuses_kind_and_message(
        &refined_invalid,
        TypeRefusalKind::ContractMismatch,
        "RefinedRead",
    );
}

#[test]
fn mathematical_definition_const_carriers_are_typed_without_direct_calls() {
    let program = assert_types_ok(
        "
        let matches<const Limit: u32>(value: u32): bool8 = value == Limit;
        let alias<const Bound: u32>(value: u32): bool8 = matches::<Bound>(value);
        machine use_alias(value: u32) requires alias::<7>(value) {}
    ",
    );
    let definitions = program.ast.root_mathematical_definition_handles();
    assert_eq!(definitions.len(), 2);
    for &handle in definitions {
        let definition = program.ast.root_mathematical_definition(handle);
        let parameters = program
            .ast
            .items
            .type_parameters(definition.type_parameters);
        let syntax_trees::item::TypeParameterKind::Const { type_reference } = parameters[0].kind
        else {
            panic!("expected const parameter");
        };
        assert_eq!(
            program.type_reference_type(type_reference),
            Some(TypeId::U32)
        );
    }
}

#[test]
fn quotient_equivalence_selection_validates_lifetime_scope_and_trait_arity() {
    let valid_source = "
        data Carrier [copy] { value: u64; }
        let same(left: Carrier, right: Carrier): bool8 = left.value == right.value;
        trait LifetimeEquivalence<'a, C, R> {}
        Laws<'a> satisfies LifetimeEquivalence<'a, Carrier, same> {}
        data Quotient<'a> [copy] = Carrier % same
            requires same satisfies LifetimeEquivalence<'a, Carrier, same> as Laws;
    ";
    assert_types_ok(valid_source);

    // Negative twin 1: undeclared lifetime argument `'missing`.
    let undeclared_lifetime = valid_source.replace(
        "requires same satisfies LifetimeEquivalence<'a, Carrier, same>",
        "requires same satisfies LifetimeEquivalence<'missing, Carrier, same>",
    );
    assert_refuses_kind(
        &undeclared_lifetime,
        TypeRefusalKind::InvalidLifetimeArgument,
    );

    // Negative twin 2: missing lifetime argument for a lifetime-parameterized trait.
    let missing_lifetime = "
        data Carrier [copy] { value: u64; }
        let same(left: Carrier, right: Carrier): bool8 = left.value == right.value;
        trait LifetimeEquivalence<'a, C, R> {}
        data Quotient<'a> [copy] = Carrier % same
            requires same satisfies LifetimeEquivalence<Carrier, same> as Laws;
    ";
    assert_refuses_kind(missing_lifetime, TypeRefusalKind::InvalidLifetimeArgument);

    // Negative twin 3: extra lifetime argument supplied to a lifetime-free trait.
    let extra_lifetime = "
        data Carrier [copy] { value: u64; }
        let same(left: Carrier, right: Carrier): bool8 = left.value == right.value;
        trait MereEquivalence<C, R> {}
        Laws satisfies MereEquivalence<Carrier, same> {}
        data Quotient<'a> [copy] = Carrier % same
            requires same satisfies MereEquivalence<'a, Carrier, same> as Laws;
    ";
    assert_refuses_kind(extra_lifetime, TypeRefusalKind::InvalidLifetimeArgument);
}

#[test]
fn quotient_operations_distinguish_observations_from_class_results() {
    let source = "
        data Record [copy] { value: i32; }
        let same(left: Record, right: Record): bool8 = left.value == right.value;
        data Class [copy] = Record % same;
        machine read(record: Record) -> i32 { record.value }
        machine keep(record: Record) -> Record { record }
        machine respects(left: Record, right: Record) {}
        machine observe(input: Class) -> i32 {
            Quotient::define::<read, respects>(input)
        }
        machine preserve(input: Class) -> Class {
            Quotient::lift::<keep, respects>(input)
        }
    ";
    assert_types_ok(source);
    for (original, wrong) in [
        (
            "observe(input: Class) -> i32",
            "observe(input: Class) -> Class",
        ),
        (
            "preserve(input: Class) -> Class",
            "preserve(input: Class) -> i32",
        ),
    ] {
        assert_refuses_kind(
            &source.replace(original, wrong),
            TypeRefusalKind::TypeMismatch,
        );
    }
}

#[test]
fn mathematical_partial_application_and_quotient_define_type_strongly() {
    let valid_source = "
        data Pair { left: u64; right: u64; }
        data UnaryFn = machine(index: u64) -> u64 reaches none;
        let added(pair: Pair, index: u64): u64 = pair.left + index;
        machine accept_fn(f: UnaryFn) -> u64 { invoke f(1u64) }
        machine use_partial(p: Pair) -> u64 { accept_fn(added(p)) }

        data Regular { value: u64; }
        let same(a: Regular, b: Regular): bool8 = a.value == b.value;
        data Real = Regular % same;
        machine sum_rep(a: Regular, b: Regular) -> Regular {
            Regular { value: a.value + b.value }
        }
        machine sum_respects(a: Regular, b: Regular) {}
        machine add_reals(a: Real, b: Real) -> Real {
            Quotient::define::<sum_rep, sum_respects>(a, b)
        }
    ";
    let ok = parse_resolve_and_type(valid_source);
    assert!(
        ok.refusals().is_empty(),
        "partial mathematical let application and Quotient::define must type cleanly, got {:?}",
        ok.refusals()
    );

    let bad_partial = valid_source.replace(
        "data UnaryFn = machine(index: u64) -> u64 reaches none;",
        "data UnaryFn = machine(index: bool8) -> u64 reaches none;",
    );
    assert_refuses_kind(&bad_partial, TypeRefusalKind::TypeMismatch);

    let bad_define = valid_source.replace(
        "machine add_reals(a: Real, b: Real) -> Real {",
        "machine add_reals(a: Real, b: Real) -> bool8 {",
    );
    assert_refuses_kind(&bad_define, TypeRefusalKind::TypeMismatch);
}

#[test]
fn unrelated_input_does_not_prove_a_result_lifetime() {
    let wrong = assert_refuses_single_kind(
        "machine expose<'view>(input: @[u8]) -> @'view [u8] { input }",
        TypeRefusalKind::InvalidLifetimeArgument,
    );
    let diagnostics = wrong.typing_diagnostics();
    assert!(
        diagnostics[0]
            .message
            .contains("a result lifetime relates the returned view to the input of that lifetime"),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics[0].message.contains("body of `expose`"),
        "{diagnostics:?}"
    );
}

#[test]
fn pattern_mismatch_preserves_constructor_and_subject_application() {
    let wrong = parse_resolve_and_type(
        "
        data Maybe<Element [copy]> [copy] { case Some(value: Element); case None; }
        data Other [copy] { case Some(value: u32); }
        machine read(input: Maybe<u32>) -> u32 {
            transition input { Other::Some { value } -> value, _ -> 0 }
        }
    ",
    );
    let diagnostics = wrong.typing_diagnostics();
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("Other::Some")
                && diagnostic.message.contains("Maybe<u32>")),
        "{diagnostics:?}"
    );
}

#[test]
fn returned_variant_checks_the_storage_backing_a_nested_slice() {
    let source = "
        data View<'backing> [copy] { bytes: @'backing [u8]; }
        data Packet<'backing> [copy] { case Full(view: View<'backing>); }
        machine pack<'backing>(input: @'backing [u8]) -> Packet<'backing> {
            let local: [u8; 2] = [1, 2];
            Packet::Full { view: View { bytes: input } }
        }
    ";
    assert_types_ok(source);
    let wrong = parse_resolve_and_type(&source.replace("bytes: input", "bytes: @local[..]"));
    let diagnostics = wrong.typing_diagnostics();
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("Storage for `local` does not outlive the call")),
        "{diagnostics:?}"
    );
}

#[test]
fn zero_width_diagnostics_preserve_signedness() {
    for family in ["i", "u"] {
        let program = parse_resolve_and_type(&format!("machine keep(value: {family}<0>) {{}}"));
        let diagnostics = program.typing_diagnostics();
        assert!(
            diagnostics.iter().any(|error| error
                .message
                .contains(&format!("`{family}<0>` has a zero width"))),
            "{diagnostics:?}"
        );
    }
}

#[test]
fn constant_initializer_names_the_required_float_type() {
    let program = parse_resolve_and_type("const Sample: f64 = 2.0f32;");
    let diagnostics = program.typing_diagnostics();
    assert!(
        diagnostics.iter().any(|error| error
            .message
            .contains("initializer is incompatible with floating-point type `f64`")),
        "{diagnostics:?}"
    );
}

#[test]
fn named_length_is_bound_before_checking_array_arguments() {
    let source = "const LENGTH: u64 = 3;
        machine accept<const Count: u64>(items: @[u8; Count]) {}
        machine main() { let items: [u8; 2] = [0u8, 0u8]; accept::<LENGTH>(@items); }";
    let wrong = parse_resolve_and_type(source);
    let diagnostics = wrong.typing_diagnostics();
    assert!(
        diagnostics
            .iter()
            .any(|error| error.message.contains("expects an array with 3 elements")),
        "{diagnostics:?}"
    );
    assert_types_ok(&source.replace("= 3;", "= 2;"));
}

#[test]
fn refinement_compares_the_substituted_parent_arguments() {
    let source = "
        trait Convert<Source, Destination> {
            machine convert(source: Source) -> Destination;
        }
        trait ToByte<Source> = Convert<Source, u8> {
            machine * reaches none;
        }
        Selected satisfies Convert<u8, u8> {
            machine convert(source: u8) -> u8 reaches none { source }
        }
        machine check<const Reader: ToByte<u8>>() {}
        machine main() { check::<Selected>(); }
    ";
    assert_types_ok(source);
    assert_refuses_kind(
        &source.replace("ToByte<u8>", "ToByte<u16>"),
        TypeRefusalKind::ContractMismatch,
    );
}

#[test]
fn specialized_width_local_compares_with_same_width_literal() {
    let source = "machine keep<const N: u64>(x: u<N>) -> u<N> requires N > 0 { x }
        machine main() crashes? Trap {
            let v: u<13> = keep::<13>(17u13);
            transition v == 17u13 { true -> done(), false -> bad() }
            machine done() {}
            machine bad() crashes Trap { crash Trap; }
        }";
    assert_types_ok(source);
    assert_types_ok(&source.replace("== 17u13", "== 17u12"));
    assert_typing_fails(&source.replace("(17u13)", "(17u12)"));
}

#[test]
fn atomic_exchange_checks_each_value_operand_once() {
    for method in [
        "compare_exchange",
        "compare_exchange_once",
        "try_exchange",
        "try_exchange_once",
    ] {
        let outcome =
            language_core::atomic::AtomicCompareExchangeOutcomeIdentity::from_member(method)
                .unwrap()
                .name();
        let source = format!(
            "data {outcome}<T> {{ case Exchanged; case Mismatched(observed: T); }}
            machine attempt(cell: @AtomicU32, operand: u32) -> {outcome}<u32> {{
                cell.{method}(operand, 1, Receive, NoOrdering)
            }}"
        );
        let valid = type_fixture(&source, true);
        assert!(valid.is_ok(), "{:?}", valid.typing_diagnostics());
        for arguments in ["operand, 1", "1, operand"] {
            let invalid = source
                .replace("operand: u32", "operand: u64")
                .replace("operand, 1", arguments);
            let errors = type_fixture(&invalid, true).typing_diagnostics();
            assert_eq!(errors.len(), 1, "{method}: {errors:?}");
            assert!(
                errors[0].message.contains("no implicit scalar conversion"),
                "{errors:?}"
            );
        }
    }
}

#[test]
fn conformance_bodies_bind_each_methods_own_parameters() {
    let source = "
        data Pair<Left, Right> { left: Left; right: Right; }
        trait Factory {
            machine first<Left, Right>(left: Left, right: Right) -> Pair<Left, Right>;
            machine second<Left, Right>(left: Left, right: Right) -> Pair<Left, Right>;
        }
        Maker satisfies Factory {
            machine first<Left, Right>(left: Left, right: Right) -> Pair<Left, Right> {
                Pair::<Left, Right> { left: move left, right: move right }
            }
            machine second<Left, Right>(left: Left, right: Right) -> Pair<Left, Right> {
                Pair::<Left, Right> { left: move left, right: move right }
            }
        }";
    assert_types_ok(source);
    assert_refuses_kind(
        &source.replace("right: move right", "right: move left"),
        TypeRefusalKind::TypeMismatch,
    );
}

#[test]
fn user_declared_unit_data_and_const_generic_shadow_builtin_unit_name() {
    let data_source = "
        data Unit {
            offset: u64;
            length: u64;
        }
        machine make_unit(offset: u64, length: u64) -> Unit {
            Unit { offset: offset, length: length }
        }
        machine read_length(unit_record: Unit) -> u64 {
            unit_record.length
        }
        machine main() -> u64 {
            let entry: Unit = make_unit(4u64, 12u64);
            read_length(entry)
        }";
    assert_types_ok(data_source);
    assert_refuses_kind(
        &data_source.replace("read_length(entry)", "read_length(0u64)"),
        TypeRefusalKind::TypeMismatch,
    );

    let const_source = "
        machine leaf<const Unit: bool8>() -> u64 {
            transition Unit { true -> 1u64, false -> 0u64 }
        }
        machine forward<const Unit: bool8>() -> u64 {
            leaf::<Unit>()
        }
        machine main() -> u64 {
            forward::<true>()
        }";
    assert_types_ok(const_source);
    assert_refuses_kind(
        &const_source.replace("forward::<true>()", "forward::<u64>()"),
        TypeRefusalKind::TypeMismatch,
    );
}

#[test]
fn static_boolean_arguments_use_the_declared_width() {
    for width in [1, 8, 16] {
        let source = format!(
            "machine select<const Flag: bool{width}>() -> bool{width} {{ Flag }}
             machine use_flag() -> bool{width} {{ select::<false>() }}"
        );
        assert_types_ok(&source);
        let applied = format!(
            "data Switch<const Enabled: bool{width}> [copy] {{ value: u8; }}
             machine take_set(value: Switch<true>) -> u8 {{ value.value }}
             machine forward(arg: Switch<true>) -> u8 {{ take_set(arg) }}"
        );
        assert_types_ok(&applied);
        let mismatch = applied.replace("arg: Switch<true>", "arg: Switch<false>");
        assert_refuses_kind(&mismatch, TypeRefusalKind::TypeMismatch);
        for wrong in ["0u8", "u64"] {
            assert_refuses_kind(
                &source.replace("false", wrong),
                TypeRefusalKind::TypeMismatch,
            );
        }
    }
}

#[test]
fn applied_evidence_preserves_the_adjacent_type_argument() {
    let source = "
        trait Read<Item> { machine read(item: @Item) -> u64 reaches none; }
        Fixed<Item> satisfies Read<Item> { machine read(item: @Item) -> u64 reaches none { 91 } }
        machine inspect<Item, const Source: Read<Item>>(item: @Item) -> u64 { Source::read(item) }
        machine main() { let number: u8 = 1; let result: u64 = inspect::<u8, Fixed<u8>>(@number); }
    ";
    assert_types_ok(source);
    assert_refuses_kind(
        &source.replace("Fixed<u8>", "Fixed<u16>"),
        TypeRefusalKind::ContractMismatch,
    );
}

#[test]
fn generic_width_integer_operators_and_literal_materialization_twins() {
    let valid = "
        machine advance<const N: u64>(value: u<N>, limit: u<N>) -> u<N>
        requires N > 0u64 && value < limit { value + 1 }
        machine local<const A: u64, const B: u64>() -> bool8
        requires A > 0u64 && B > 1u64 {
            let x: u<A> = 0;
            let y: i<B> = 0;
            let z: u<A> = ~x;
            z == ~x && x + 1 == 1 && y < 1
        }
    ";
    assert_types_ok(valid);

    let wrong = "
        machine bad<const N: u64>(value: u<N>) -> u<N> requires N > 0u64 { value + true }
    ";
    assert_refuses_kind(wrong, TypeRefusalKind::InvalidOperator);
}

#[test]
fn trait_default_body_calls_sibling_trait_methods_and_rejects_bad_operator() {
    let valid = "
        trait Metric {
            machine base() -> u32 reaches none;
            machine doubled() -> u32 reaches none { base() +% base() }
        }
    ";
    assert_types_ok(valid);

    let wrong = "
        trait Metric {
            machine flag() -> bool8 reaches none;
            machine broken() -> u32 reaches none { flag() +% flag() }
        }
    ";
    assert_refuses_kind(wrong, TypeRefusalKind::InvalidOperator);
}

#[test]
fn unknown_field_diagnostic_names_data_and_missing_field() {
    let source = "
        data Config { enabled: bool8; }
        machine check(config: @mutable Config) {
            config.freestanding = true;
        }
    ";
    assert_refuses_kind_and_diagnostic(
        source,
        TypeRefusalKind::UnknownField,
        "data `Config` has no field `freestanding`",
    );
}

#[test]
fn const_generic_call_arguments_check_return_carrier_and_accept_open_calls() {
    let valid = "
        machine width(n: u8) -> u8 { n +% 1u8 }
        machine identity(index: u64) -> u64 { index }
        machine select<const N: u64>() -> u64 { N }
        machine flag_value(enabled: bool8) -> bool8 { enabled }
        data Buffer<const N: u8> {}
        data Tagged<const N: u64, const M: u64> [copy] { value: u8; }
        data Stored<const K: u64> [copy] { item: Tagged<identity(K), select::<11u64>()>; }
        data Flag<const Enabled: bool8> [copy] { active: bool8; }
        data Holder<const Enabled: bool8> [copy] { flag: Flag<flag_value(Enabled)>; }
        machine literal(buffer: Buffer<8>) {}
        machine computed(buffer: Buffer<width(7u8)>) { literal(buffer) }
    ";
    assert_types_ok(valid);

    let wrong_return = "
        data Buffer<const Capacity: u64> { slots: [u8; Capacity]; }
        machine narrow() -> u8 { 4u8 }
        machine use_bad(buffer: Buffer<narrow()>) {}
    ";
    assert_refuses_kind_and_diagnostic(
        wrong_return,
        TypeRefusalKind::TypeMismatch,
        "const argument for `Capacity` of `Buffer` must be a `u64`, found a call that returns a `u8`",
    );
}

#[test]
fn arbitrary_width_integers_beyond_128_bits_type_and_reject_out_of_range() {
    let valid = "
        data WideSigned = i257;
        machine check() -> i257 {
            let max_i257: WideSigned =
                115792089237316195423570985008687907853269984665640564039457584007913129639935i257;
            max_i257
        }
    ";
    assert_types_ok(valid);

    let overflow = valid.replace(
        "115792089237316195423570985008687907853269984665640564039457584007913129639935i257",
        "115792089237316195423570985008687907853269984665640564039457584007913129639936i257",
    );
    assert_refuses_kind(&overflow, TypeRefusalKind::TypeMismatch);
}

#[test]
fn refined_trait_operation_record_resolves_base_fields_and_rejects_unknown() {
    let valid = "
        trait Base { machine slow() reaches none blocks?; }
        trait Refined = Base { machine slow reaches none; }
        machine selected() reaches none blocks? {}
        machine main() {
            let value: Refined = Refined { slow: (selected satisfies Base::slow) };
        }
    ";
    assert_types_ok(valid);

    let invalid = valid.replace("slow: (", "missing: (");
    assert_refuses_kind(&invalid, TypeRefusalKind::UnknownField);
}

#[test]
fn applied_nested_data_type_references_resolve_member_fields_and_reject_mismatch() {
    let valid = "
        data Envelope<T> {
            data Pair<U> [copy] { first: T; second: U; }
            data Marker [copy] { flag: bool8; }
        }
        machine marked(x: @Envelope<u32>::Marker) -> bool8 { x.flag }
        machine pair_second(x: @Envelope<u32>::Pair<bool8>) -> bool8 { x.second }
        machine main() -> bool8 {
            let pair: Envelope<u32>::Pair<bool8> = Envelope::<u32>::Pair::<bool8> { first: 7u32, second: true };
            let marker: Envelope<u32>::Marker = Envelope::<u32>::Marker { flag: true };
            marked(@marker) && pair_second(@pair)
        }
    ";
    assert_types_ok(valid);

    let wrong = valid.replace("x.second", "x.missing");
    assert_refuses_kind(&wrong, TypeRefusalKind::UnknownField);
}

#[test]
fn boundary_slot_view_consts_inherited_calls_and_runtime_record_refusal_twins() {
    let valid = "
        boundary trait TimeObservation {}
        data NoState {}
        trait ClockOps<S> {
            machine now(state: @mutable S) -> u64 reaches TimeObservation;
        }
        boundary trait WallClock: ClockOps<NoState> {}
        const RealClock: ClockOps<NoState> = WallClock;
        machine entry() -> u64 reaches TimeObservation {
            mutable none: NoState = NoState {};
            WallClock::now(@mutable none)
        }
    ";
    assert_types_ok(valid);

    let runtime_record = format!(
        "{valid}
        data Holder {{ clock: ClockOps<NoState>; }}
        machine make_direct() -> Holder {{ Holder {{ clock: WallClock }} }}
        machine make_via_const() -> Holder {{ Holder {{ clock: RealClock }} }}"
    );
    let refused = parse_resolve_and_type(&runtime_record);
    assert!(
        refused
            .typing_diagnostics()
            .iter()
            .filter(|diag| diag.message.contains("proxy"))
            .count()
            >= 2,
        "placing boundary slot view directly or via const in runtime record must refuse and name proxy route, got {:?}",
        refused.typing_diagnostics()
    );
}

#[test]
fn boolean_equality_takes_fresh_operand_width_from_its_peer() {
    for body in [
        "flag == true",
        "false != flag",
        "!flag == flag",
        "flag != (a < b)",
        "(a == b) == flag",
    ] {
        let source = format!("machine compare(flag: bool8, a: u32, b: u32) -> bool24 {{ {body} }}");
        let program = assert_types_ok(&source);
        let (handle, ExpressionNode::Binary(binary)) =
            program.ast.expressions.iter_expressions().last().unwrap()
        else {
            panic!("expected equality");
        };
        let width = |operand| {
            let ty = program.expression_type(operand).unwrap();
            program.typed.type_pool.row(ty).unwrap().boolean_width()
        };
        assert_eq!(width(binary.left), Some(8), "{source}");
        assert_eq!(width(binary.right), Some(8), "{source}");
        assert_eq!(width(handle), Some(24), "{source}");
    }
    for source in [
        "domain bool8::TrueOnly requires self == true; machine run() {}",
        "machine compare<const N: u64>(flag: bool<N>) -> bool1 requires N > 0 { true != flag }",
    ] {
        assert_types_ok(source);
    }
    for source in [
        "machine compare(a: bool8, b: bool1) -> bool24 { a == b }",
        "machine compare(a: bool8, b: bool16) -> bool24 { b != a }",
        "machine read() -> bool16 { true } machine compare(a: bool8) -> bool24 { a == read() }",
        "domain f64::Marked; machine == f64::Marked::same(left: f64 in Marked, right: f64 in Marked) -> bool16 { false } machine compare(left: f64 in Marked, right: f64 in Marked, flag: bool8) -> bool24 { flag == (left == right) }",
        "machine compare(n: u8) -> bool8 { n == true }",
    ] {
        let program = parse_resolve_and_type(source);
        assert!(program.resolved.is_ok(), "{source}");
        assert!(!program.typed.is_ok(), "{source}");
    }
}

#[test]
fn contextual_comparison_results_keep_the_operand_types() {
    for operator in ["==", "!=", "<", "<=", ">", ">="] {
        let source = format!("machine compare(a: u32, b: u32) -> bool24 {{ a {operator} b }}");
        let program = assert_types_ok(&source);
        let (handle, ExpressionNode::Binary(binary)) =
            program.ast.expressions.iter_expressions().last().unwrap()
        else {
            panic!("expected a comparison");
        };
        let result = program.expression_type(handle).unwrap();
        assert_eq!(
            program.typed.type_pool.row(result).unwrap().boolean_width(),
            Some(24)
        );
        assert_eq!(program.expression_type(binary.left), Some(TypeId::U32));
        assert_eq!(program.expression_type(binary.right), Some(TypeId::U32));
    }
}

#[test]
fn contextual_comparison_destinations_do_not_select_operands() {
    for source in [
        "machine check(a: u8) -> bool1 { let same: bool1 = a == 0u8; same }",
        "machine take(flag: bool8) -> bool8 { flag } machine go(a: u32) -> bool8 { take(a != 0u32) }",
        "machine take<T>(value: T, flag: bool8) -> bool8 { flag } machine go(a: u32) -> bool8 { take(a, a != 0u32) }",
        "data Packet { flag: bool257; } machine make(a: u32) -> Packet { Packet { flag: a >= 1u32 } }",
    ] {
        assert_types_ok(source);
    }
    for source in [
        "machine bad(a: u32) -> u8 { a < 3u32 }",
        "machine bad(a: u32, b: bool8) -> bool8 { a == b }",
        "machine bad(a: u32) -> bool8 { let flag: bool1 = a == 1u32; flag }",
    ] {
        let program = parse_resolve_and_type(source);
        assert!(program.resolved.is_ok(), "{source}");
        assert!(!program.typed.is_ok(), "{source}");
    }
}

#[test]
fn binary_operators_require_one_exact_declaration() {
    for (op, result, body) in [("+", "u32", "a as -Small"), ("==", "bool1", "false")] {
        let source = format!(
            "domain u32::Small; domain u32::Other;
             machine {op} Small::first(a: u32 in Small, b: u32 in Small) -> {result} {{ {body} }}
             machine read(n: u32 in Small) -> {result} {{ n {op} n }}"
        );
        for domain in ["Small", "Other"] {
            let source = format!(
                "{source} machine {op} Small::second(a: u32 in Small, b: u32 in {domain}) -> {result} {{ {body} }}"
            );
            let program = parse_resolve_and_type(&source);
            assert!(program.resolved.is_ok(), "{source}");
            if domain == "Other" {
                assert!(program.is_ok(), "{source}: {:?}", program.refusals());
            } else {
                assert_eq!(
                    program.refusals().len(),
                    1,
                    "{source}: {:?}",
                    program.typing_diagnostics()
                );
                assert_eq!(
                    program.refusals()[0].kind,
                    TypeRefusalKind::DomainAmbiguous,
                    "{source}: {:?}",
                    program.typing_diagnostics()
                );
            }
        }
    }
}

#[test]
fn contextual_comparison_keeps_the_selected_operator_result() {
    for (declared, destination, accepted) in [
        ("bool1", "bool1", true),
        ("bool1", "bool8", false),
        ("bool16", "bool8", false),
    ] {
        let source = format!(
            "domain f64::Marked; machine == f64::Marked::same(left: f64 in Marked, right: f64 in Marked) -> {declared} {{ false }} machine compare(left: f64 in Marked, right: f64 in Marked) -> {destination} {{ left == right }}"
        );
        let program = parse_resolve_and_type(&source);
        assert!(program.resolved.is_ok(), "{source}");
        assert_eq!(
            program.typed.is_ok(),
            accepted,
            "{source}: {:?}",
            program.typing_diagnostics()
        );
    }
}

#[test]
fn stored_membership_keeps_its_declared_width() {
    let program = parse_resolve_and_type(
        "data State { case Ready; case Done; }
         machine bad(item: State) -> bool8 { let flag: bool1 = item in State::Ready; flag }",
    );
    assert!(program.resolved.is_ok());
    assert!(
        matches!(program.refusals(), [refusal] if refusal.kind == TypeRefusalKind::TypeMismatch)
    );
}

#[test]
fn overloaded_truth_arguments_need_a_unique_width() {
    for (first, second) in [("bool1", "bool8"), ("bool8", "bool1")] {
        for value in [
            "true",
            "!flag",
            "flag && true",
            "n < 3u32",
            "n in Small",
            "item in State::Ready",
        ] {
            let source = format!(
                "data State {{ case Ready; case Done; }}
                 domain u32::Small requires self < 3u32;
                 machine pick(x: {first}) -> u8 {{ 1u8 }}
                 machine pick(x: {second}) -> u8 {{ 2u8 }}
                 machine read(item: State, n: u32, flag: bool8) -> u8 {{ pick({value}) }}"
            );
            let program = parse_resolve_and_type(&source);
            assert!(program.resolved.is_ok(), "{source}");
            assert_program_diagnostic_contains(&program, "ambiguous call");
        }
    }
}

#[test]
fn overloaded_truth_arguments_use_the_selected_parameter() {
    for value in [
        "false",
        "!flag",
        "flag || true",
        "n == 3u32",
        "n in Small",
        "item in State::Ready",
    ] {
        let source = format!(
            "data State {{ case Ready; case Done; }}
             domain u32::Small requires self < 3u32;
             machine pick(x: bool1, tag: u8) -> u8 {{ 1u8 }}
             machine pick(x: bool8, tag: u32) -> u8 {{ 2u8 }}
             machine read(item: State, n: u32, flag: bool1) -> u8 {{ pick({value}, n) }}"
        );
        let program = assert_types_ok(&source);
        let (handle, call) = program
            .ast
            .expressions
            .iter_expressions()
            .find_map(|(handle, expr)| {
                if let ExpressionNode::Call(call) = expr {
                    Some((handle, call))
                } else {
                    None
                }
            })
            .unwrap();
        assert!(
            program.call_target_for_expression(handle).is_some(),
            "{source}"
        );
        let argument = program.ast.expressions.expression_handles(call.arguments)[0];
        let value_type = program.expression_type(argument).unwrap();
        assert_eq!(
            program
                .typed
                .type_pool
                .row(value_type)
                .unwrap()
                .boolean_width(),
            Some(8),
            "{source}"
        );
    }
}

#[test]
fn registered_overloads_preserve_each_declaration_by_symbol() {
    let program = assert_types_ok(
        "machine pick(value: u32) -> u8 { 1u8 }
         machine pick(value: bool8) -> u32 { 2u32 }",
    );
    let mut typer = super::new_typer(&program.ast, &program.dense_index, &program.resolved);
    typer.type_declarations();
    for &item in &program.ast.roots.items {
        let symbol = program
            .resolved
            .item_symbol(&program.dense_index, item)
            .unwrap();
        let entry = typer.registered_machine(symbol).unwrap();
        assert_eq!(entry.symbol, Some(symbol));
        assert_eq!(Some(entry.signature), typer.symbol_type(symbol));
        assert!(std::ptr::eq(
            entry.declaration,
            typer.find_machine_for_symbol(symbol).unwrap()
        ));
    }
}

#[test]
fn typed_arguments_select_the_exact_result_domain_in_either_order() {
    let marked = "machine pick(value: u32) -> u8 in Marked { 2u8 as +Marked }";
    let plain = "machine pick(value: u32) -> u8 { 1u8 }";
    for (first, second, marked_index, plain_index) in [(marked, plain, 1, 2), (plain, marked, 2, 1)]
    {
        for (result, selected_index) in [("u8 in Marked", marked_index), ("u8", plain_index)] {
            let source = format!(
                "domain u8::Marked;
                 {first}
                 {second}
                 machine read(payload: u32) -> {result} {{ pick(payload) }}"
            );
            let program = assert_types_ok(&source);
            let call = program
                .ast
                .expressions
                .iter_expressions()
                .find_map(|(handle, node)| {
                    matches!(node, ExpressionNode::Call(_)).then_some(handle)
                })
                .unwrap();
            let expected = program
                .resolved
                .item_symbol(
                    &program.dense_index,
                    program.ast.roots.items[selected_index],
                )
                .unwrap();
            assert_eq!(
                program.call_target_for_expression(call),
                Some(expected.raw()),
                "{source}"
            );
        }
    }
}

#[test]
fn typed_arguments_reject_an_unavailable_result_domain() {
    for alternative in ["u32", "bool8"] {
        let source = format!(
            "domain u8::Marked;
             domain u8::Other;
             machine pick(value: u32) -> u8 in Marked {{ 2u8 as +Marked }}
             machine pick(value: {alternative}) -> u8 {{ 1u8 }}
             machine read(payload: u32) -> u8 in Other {{ pick(payload) }}"
        );
        let program = parse_resolve_and_type(&source);
        assert!(program.resolved.is_ok());
        assert_program_diagnostic_contains(&program, "no matching overload");
    }
}

#[test]
fn overloaded_truth_arguments_respect_result_domains() {
    for (result, width) in [("u8 in Marked", 8), ("u8", 1)] {
        let source = format!(
            "domain u8::Marked;
             machine pick(x: bool8) -> u8 in Marked {{ 2u8 as +Marked }}
             machine pick(x: bool1) -> u8 {{ 1u8 }}
             machine read() -> {result} {{ pick(true) }}"
        );
        let program = assert_types_ok(&source);
        let literal = program
            .ast
            .expressions
            .iter_expressions()
            .find_map(|(handle, node)| matches!(node, ExpressionNode::Boolean(_)).then_some(handle))
            .unwrap();
        let value_type = program.expression_type(literal).unwrap();
        assert_eq!(
            program
                .typed
                .type_pool
                .row(value_type)
                .unwrap()
                .boolean_width(),
            Some(width),
            "{source}"
        );
    }
}

#[test]
fn overloaded_truth_arguments_keep_stored_and_declared_widths() {
    for value in ["flag", "left == right"] {
        let source = format!(
            "domain f64::Marked;
             machine == Marked::same(a: f64 in Marked, b: f64 in Marked) -> bool1 {{ true }}
             machine pick(x: bool8) -> u8 {{ 2u8 }}
             machine pick(x: bool1) -> u8 {{ 1u8 }}
             machine read(flag: bool1, left: f64 in Marked, right: f64 in Marked) -> u8 {{ pick({value}) }}"
        );
        assert_types_ok(&source);
    }
}

#[test]
fn overloaded_truth_arguments_preserve_explicit_generic_parameters() {
    assert_types_ok(
        "machine pick<T>(x: T, tag: u8) -> T { x }
         machine pick(x: u32, tag: u32) -> u32 { x }
         machine read() -> bool8 { pick::<bool8>(true, 1u8) }",
    );
}

#[test]
fn contextual_boolean_literals_use_the_destination_width() {
    for (source, width) in [
        ("machine ready() -> bool24 { true }", 24),
        (
            "machine ready() -> bool1 { let flag: bool1 = false; flag }",
            1,
        ),
        (
            "machine take(flag: bool8) -> bool8 { flag } machine go() -> bool8 { take(true) }",
            8,
        ),
        (
            "data Packet { flag: bool257; } machine make() -> Packet { Packet { flag: true } }",
            257,
        ),
    ] {
        let program = assert_types_ok(source);
        let literal = program
            .ast
            .expressions
            .iter_expressions()
            .find_map(|(handle, node)| matches!(node, ExpressionNode::Boolean(_)).then_some(handle))
            .unwrap();
        let value_type = program.expression_type(literal).unwrap();
        assert_eq!(
            program
                .typed
                .type_pool
                .row(value_type)
                .unwrap()
                .boolean_width(),
            Some(width),
            "{source}"
        );
    }
}

#[test]
fn contextual_boolean_membership_uses_the_destination_width() {
    let state = "data State { case Ready; case Done; }";
    for (body, width) in [
        (
            "machine ready(value: State) -> bool8 { value in State::Ready }",
            8,
        ),
        (
            "machine ready(value: State) -> bool1 { value in State::Ready }",
            1,
        ),
        (
            "machine take(flag: bool8) -> bool8 { flag } machine ready(value: State) -> bool8 { take(value in State::Ready) }",
            8,
        ),
        (
            "machine ready(value: State, flag: bool1) -> bool8 { flag == (value in State::Ready) }",
            1,
        ),
    ] {
        let program = assert_types_ok(&format!("{state} {body}"));
        let membership = program
            .ast
            .expressions
            .iter_expressions()
            .find_map(|(handle, node)| {
                matches!(node, ExpressionNode::Membership(_)).then_some(handle)
            })
            .unwrap();
        let value_type = program.expression_type(membership).unwrap();
        assert_eq!(
            program
                .typed
                .type_pool
                .row(value_type)
                .unwrap()
                .boolean_width(),
            Some(width),
            "{body}"
        );
    }
    assert_types_ok(&format!(
        "{state} machine ready<const Width: u64>(value: State) -> bool<Width> requires Width > 0 {{ value in State::Ready }}"
    ));
}

#[test]
fn membership_constant_needs_a_boolean_width() {
    let source = "data State { case Ready; case Done; } const value: State = State::Ready; const flag = value in State::Ready;";
    let program = parse_resolve_and_type(source);
    assert!(program.resolved.is_ok());
    assert!(!program.typed.is_ok());
    let annotated = source.replace("flag =", "flag: bool8 =");
    assert_types_ok(&annotated);
}

#[test]
fn contextual_boolean_logic_preserves_stored_operand_widths() {
    let logic = assert_types_ok("machine combine(a: bool1, b: bool8) -> bool24 { !a || b && a }");
    let width = |handle| {
        logic
            .expression_type(handle)
            .and_then(|ty| logic.typed.type_pool.row(ty)?.boolean_width())
    };
    let operands: Vec<_> = logic
        .ast
        .expressions
        .iter_expressions()
        .filter(|(_, node)| matches!(node, ExpressionNode::Name { .. }))
        .map(|(handle, _)| width(handle))
        .collect();
    assert_eq!(operands, [Some(1), Some(8), Some(1)]);
    let (result, _) = logic.ast.expressions.iter_expressions().last().unwrap();
    assert_eq!(width(result), Some(24));
    assert_types_ok("machine choose(flag: bool8) -> u8 { transition { flag -> 1u8, _ -> 0u8 } }");
}

#[test]
fn inferred_constants_need_a_determined_boolean_width() {
    for value in ["true", "!false", "true && false", "1u8 < 2u8"] {
        let source = format!("const flag = {value}; machine run() {{}}");
        let program = parse_resolve_and_type(&source);
        assert!(program.resolved.is_ok(), "{source}");
        assert!(!program.typed.is_ok(), "{source}");
        let annotated = source.replace("flag =", "flag: bool8 =");
        assert_types_ok(&annotated);
    }
    let fixed = "const flag = ready(); machine ready() -> bool<8> { true } machine read() -> bool8 { flag }";
    assert_types_ok(fixed);
}

#[test]
fn contextual_boolean_truth_does_not_convert_integers_or_stored_values() {
    for source in [
        "machine bad() -> u8 { true }",
        "machine choose(flag: u8) -> u8 { transition { flag -> 1u8, _ -> 0u8 } }",
        "machine bad(flag: bool1) -> bool8 { flag }",
        "machine fetch() -> bool1 { true } machine bad() -> bool8 { fetch() }",
    ] {
        let program = parse_resolve_and_type(source);
        assert!(program.resolved.is_ok(), "{source}");
        assert!(!program.typed.is_ok(), "{source}");
    }
}

#[test]
fn machine_widths_require_static_parameters() {
    assert_types_ok("machine size<N: u64>() -> u64 requires N > 0 { N }");
    for source in [
        "machine flag<N: u64>() -> bool<N> requires N > 0 { true }",
        "machine keep<N: u64>(value: u<N>) -> u<N> requires N > 0 { value }",
        "machine keep<N: u64>(value: i<N>) -> i<N> requires 0 < N { value }",
    ] {
        assert_types_ok(&source.replace("<N: u64>", "<const N: u64>"));
        let runtime = parse_resolve_and_type(source);
        assert!(runtime.resolved.is_ok(), "{source}");
        assert_program_refuses_kind(&runtime, TypeRefusalKind::TypeMismatch);
    }
}

#[test]
fn named_boolean_width_accepts_proven_operands_and_results() {
    for source in [
        "machine below<const Width: u64>(value: u32, limit: u32) -> bool<Width> requires Width > 0 { value < limit }",
        "machine flip<const N: u64>(flag: bool<N>) -> bool<N> requires 0 < N { !flag || flag }",
        "machine choose<const N: u64>(flag: bool<N>) -> u8 requires N > 0 { transition { flag -> 1u8, _ -> 0u8 } }",
        "machine flag<const N: u64>() -> bool<N> requires N > 0 { let value: bool<N> = true; value }",
    ] {
        assert_types_ok(source);
    }
}

#[test]
fn named_boolean_width_keeps_the_binder_in_the_type_table() {
    use syntax_trees::types::TypeReferenceNode;
    use typed_trees::side_table::TypeKind;

    let program = assert_types_ok(
        "machine keep<const N: u64>(flag: bool<N>) -> bool<N> requires N > 0 { flag }",
    );
    let pool = &program.typed.type_pool;
    let mut applications = Vec::new();
    for (handle, node) in program.ast.type_references.iter_type_references() {
        if let TypeReferenceNode::Generic { arguments, .. } = node {
            let [index] = program
                .ast
                .type_references
                .type_reference_handles(*arguments)
            else {
                panic!("expected one width");
            };
            let binder = program.type_reference_type(*index).unwrap();
            assert_eq!(pool.kind(binder), Some(TypeKind::GenericParam));
            let carrier = program.type_reference_type(handle).unwrap();
            let row = pool.row(carrier).unwrap();
            assert_eq!(row.kind, TypeKind::GenericInstance);
            assert_eq!(
                pool.arguments_slice(row.data_second, row.data_third),
                &[binder.raw()]
            );
            applications.push(carrier);
        }
    }
    assert_eq!(applications.len(), 2);
    assert_eq!(applications[0], applications[1]);
}

#[test]
fn named_boolean_width_needs_the_exact_positive_const_parameter() {
    for source in [
        "machine flag<const N: u64>() -> bool<N> { true }",
        "machine flag<const N: u64>() { let value: bool<N> = true; }",
        "machine flag<const N: u64, const M: u64>() -> bool<N> requires M > 0 { true }",
        "machine flag<const N: u64>() -> bool<N> requires N >= 0 { true }",
        "machine flag<const N: u32>() -> bool<N> requires N > 0 { true }",
        "machine change<const N: u64, const M: u64>(flag: bool<N>) -> bool<M> requires N > 0 requires M > 0 { flag }",
        "machine keep<const N: u64>(flag: bool<N>) -> bool<N> { flag } machine use_flag(flag: bool8) -> bool8 { keep::<8>(flag) }",
    ] {
        let program = parse_resolve_and_type(source);
        assert!(program.resolved.is_ok(), "{source}");
        assert!(!program.typed.is_ok(), "{source}");
    }
    assert_typing_fails("machine flag(n: u64) -> bool<n> { true }");
}

#[test]
fn named_boolean_width_closes_at_an_explicit_call() {
    for width in [1, 8, 257, 4_294_967_296u64] {
        let source = format!(
            "machine keep<const N: u64>(flag: bool<N>) -> bool<N> requires N > 0 {{ flag }} machine use_flag(flag: bool{width}) -> bool<{width}> {{ keep::<{width}>(flag) }}"
        );
        let program = assert_types_ok(&source);
        let call = program
            .ast
            .expressions
            .iter_expressions()
            .find_map(|(handle, node)| matches!(node, ExpressionNode::Call(_)).then_some(handle))
            .unwrap();
        let result = program.expression_type(call).unwrap();
        assert_eq!(
            program.typed.type_pool.row(result).unwrap().boolean_width(),
            Some(width)
        );
    }
    for source in [
        "machine keep<const N: u64>(flag: bool<N>) -> bool<N> requires N > 0 { flag } machine use_flag(flag: bool1) -> bool8 { keep::<8>(flag) }",
        "machine flag<const N: u64>() -> bool<N> requires N > 0 { true } machine use_flag() -> bool1 { flag::<0>() }",
        "machine flag<const N: u64>() -> bool<N> requires N > 0 { true } machine use_flag() -> bool8 { flag::<1>() }",
    ] {
        let program = parse_resolve_and_type(source);
        assert!(program.resolved.is_ok(), "{source}");
        assert!(!program.typed.is_ok(), "{source}");
    }
}

#[test]
fn closed_boolean_indices_require_positive_static_u64_values() {
    for width in ["4 + 4", "8u64", "2u64 + 6u64"] {
        let source = format!("machine keep(flag: bool<{width}>) -> bool8 {{ flag }}");
        assert_types_ok(&source);
    }
    for width in [
        "0 + 0",
        "8u8",
        "4u8 + 4u8",
        "18446744073709551615u64 + 1u64",
    ] {
        let source = format!("machine keep(flag: bool<{width}>) {{}}");
        assert_typing_fails(&source);
    }
}

#[test]
fn closed_boolean_spellings_share_a_width_but_not_the_truth_row() {
    use syntax_trees::types::TypeReferenceNode;

    for width in [1, 8, 257, 1u64 << 32, u64::MAX] {
        let source = format!("machine keep(flag: bool<{width}>) -> bool{width} {{ flag }}");
        let program = assert_types_ok(&source);
        let mut types = program
            .ast
            .type_references
            .iter_type_references()
            .filter(|(_, node)| {
                matches!(
                    node,
                    TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. }
                )
            })
            .map(|(handle, _)| program.type_reference_type(handle).unwrap());
        let flag = types.next().unwrap();
        assert_eq!(types.next(), Some(flag));
        assert_ne!(flag, TypeId::BOOL);
        assert_ne!(flag, TypeId::U8);
        assert_eq!(
            program.typed.type_pool.row(flag).unwrap().boolean_width(),
            Some(width)
        );
    }
}

#[test]
fn closed_boolean_mismatches_name_both_carriers() {
    for wrong in ["bool1", "u8", "bool4294967304"] {
        let source = format!("machine keep(flag: {wrong}) -> bool<8> {{ flag }}");
        let program = parse_resolve_and_type(&source);
        let diagnostics = program.typing_diagnostics();
        assert!(
            diagnostics
                .iter()
                .any(|d| d.message.contains("bool8") && d.message.contains(wrong)),
            "{source}: {diagnostics:?}"
        );
    }
}

#[test]
fn closed_boolean_fields_retain_their_width_after_type_substitution() {
    let source = "
        data Packet<T> { flag: T; }
        machine read(packet: Packet<bool<24>>) -> bool24 { packet.flag }
    ";
    let program = assert_types_ok(source);
    assert!(program.typed.field_applications.iter().any(|field| {
        program
            .typed
            .type_pool
            .row(field.field_type)
            .and_then(|row| row.boolean_width())
            == Some(24)
    }));
    assert_refuses_kind(
        &source.replace("-> bool24", "-> bool8"),
        TypeRefusalKind::TypeMismatch,
    );
}

#[test]
fn domain_integer_literal_comparisons_are_read_only() {
    for operator in ["==", "!=", "<", ">", "<=", ">="] {
        for (left, right) in [("now", "100u32"), ("100u32", "now")] {
            let source = format!(
                "domain u32::Small requires self <= 100u32; machine read(now: u32 in Small) -> bool8 {{ {left} {operator} {right} }}"
            );
            assert_types_ok(&source);
        }
    }
    for expression in ["now == other", "now + 1u32 == other"] {
        let source = format!(
            "domain u32::Small; machine read(now: u32 in Small, other: u32) -> bool8 {{ {expression} }}"
        );
        assert_refuses_kind(&source, TypeRefusalKind::TypeMismatch);
    }
}

#[test]
fn parameter_qualifications_keep_distinct_domains_on_the_same_carrier() {
    let program = assert_types_ok(
        "domain u64::Small; domain u64::Other;
         machine read(first: u64 in Small, second: u64 in Other) {}",
    );
    let qualifications: Vec<_> = program
        .ast
        .type_references
        .iter_type_references()
        .filter_map(|(reference, _)| {
            let slot = program.dense_index.type_reference_slot(reference)?;
            let qualification = program.typed.qualifications.domain(slot)?;
            let domain = program
                .resolved
                .constraint_domain(&program.dense_index, reference, 0)
                .unwrap();
            assert_eq!(qualification.semantic, Some(domain.raw()));
            assert_eq!(qualification.policy, None);
            Some(domain)
        })
        .collect();
    assert_eq!(qualifications.len(), 2);
    assert_ne!(qualifications[0], qualifications[1]);
}

#[test]
fn record_literals_check_the_declared_domain_of_each_owner() {
    for (output, valid) in [("Plain", true), ("Checked", false)] {
        let source = format!(
            "data Item {{ count: u64; }}
             domain Item::Live;
             data Checked {{ item: Item in Item::Live; }}
             data Plain {{ item: Item; }}
             machine transfer(item: Item) -> {output} {{
                 {output} {{ item: item }}
             }}"
        );
        let typed = parse_resolve_and_type(&source);
        assert!(typed.resolved.is_ok(), "{:?}", typed.resolved.refusals());
        assert_eq!(typed.is_ok(), valid, "{:?}", typed.refusals());
        if !valid {
            assert_program_refuses_kind(&typed, TypeRefusalKind::DomainConstraint);
        }
        let repeated = type_resolved_syntax(&typed.ast, &typed.dense_index, &typed.resolved);
        assert_eq!(typed.typed, repeated);
    }
}

#[test]
fn mathematical_decimals_preserve_exact_unlanded_operands() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let operands = ["9007199254740993.5", "1.5f32", "1.5f64", "NaN", "inf"].map(|text| {
        syntax.expressions.insert(ExpressionNode::Float(
            syntax_trees::FloatSpelling::generated(text),
        ))
    });
    let dense = syntax.dense_index();
    let resolved = symbol_resolved_trees::side_table::ResolvedSideTable::from_dense_index(&dense);
    let typed = type_resolved_syntax(&syntax, &dense, &resolved);
    let decimal = |handle| typed.exact_decimal(dense.expression_slot(handle).unwrap());
    let (numerator, denominator) = decimal(operands[0]).unwrap();
    assert_eq!(numerator.to_u128(), Some(18014398509481987));
    assert_eq!(denominator.to_u128(), Some(2));
    for &landed in &operands[1..] {
        assert!(decimal(landed).is_none());
    }
}

#[test]
fn boolean_conditions_preserve_nested_match_carrier_widths() {
    for source in [
        "machine choose(flag: bool8, value: bool8) -> bool8 { flag && match flag { true -> value, false -> flag } }",
        "machine choose(flag: bool8, value: bool8) -> bool8 { flag || match flag { true -> value, false -> flag } }",
        "machine mixed(limit_is_length: bool8, left: u64, right: u64, flag: bool8) -> bool8 { left < right && match limit_is_length { true -> flag, false -> left == right } }",
        "machine guarded(flag: bool8, value: bool8) -> u8 requires match flag { true -> value, false -> flag } { 1u8 }",
        "machine nested_guard(flag: bool8, value: bool8) -> bool1 { let outcome: bool1 = match { match flag { true -> value, false -> flag } -> true, _ -> false }; outcome }",
    ] {
        assert_types_ok(source);
    }

    assert_refuses_kind(
        "machine bad(flag: bool8, wide: bool16) -> bool8 { flag && match flag { true -> wide, false -> flag } }",
        TypeRefusalKind::TypeMismatch,
    );

    assert_refuses_kind(
        "machine bad(flag: bool8) -> bool8 { flag && match flag { true -> 1u8, false -> 2u8 } }",
        TypeRefusalKind::NonBoolCondition,
    );
}

#[test]
fn match_defers_fresh_truth_arms_until_a_concrete_boolean_arm_arrives() {
    for source in [
        "machine f(cond: bool8, a: u64, b: u64, flag: bool8) -> bool8 { a < b && match cond { true -> { a == b }, false -> flag } }",
        "machine f(cond: bool8, a: u64, b: u64, flag: bool8) -> bool8 { a < b && match cond { true -> { a == b && flag }, false -> flag } }",
        "machine f(cond: bool8, a: u64, b: u64, flag: bool8) -> bool8 { a < b && match cond { true -> flag, false -> { let k: u64 = a; k == b } } }",
        "machine f(cond: bool8, flag: bool8) -> bool8 { cond && match cond { true -> { false }, false -> flag } }",
        "machine f(cond: bool8, a: u64, b: u64, flag: bool8) -> bool8 { a < b && match cond { true -> a == 0 && flag, false -> flag } }",
        "machine f(cond: bool8, a: u64, b: u64, flag: bool8) -> bool8 { a < b && match cond { true -> a == b, false -> flag } }",
        "machine f(cond: bool8, a: u64, b: u64, flag: bool8) -> bool8 { a < b && match cond { true -> false, false -> flag } }",
        "machine f(cond: bool8, a: u64, b: u64, flag: bool8) -> bool8 { a < b && match cond { true -> a == b, false -> false, _ -> flag } }",
        "machine f(cond: bool8, a: u64, b: u64, flag: bool1) -> bool1 { a < b && match cond { true -> a == b, false -> flag } }",
        "machine f(cond: bool8, a: u64, b: u64) -> bool8 { a < b && match cond { true -> a == b, false -> false } }",
    ] {
        let program = assert_types_ok(source);
        for (handle, node) in program.ast.expressions.iter_expressions() {
            if let ExpressionNode::Block(block) = node {
                let carrier = program.expression_type(handle).unwrap();
                assert_eq!(
                    program.expression_type(block.tail),
                    Some(carrier),
                    "{source}"
                );
                assert_eq!(
                    program
                        .typed
                        .type_pool
                        .row(carrier)
                        .unwrap()
                        .boolean_width(),
                    Some(8),
                    "{source}"
                );
            }
        }
    }

    for invalid in [
        "machine f(cond: bool8, flag8: bool8, flag16: bool16) -> bool8 {
             cond && match cond { true -> { flag16 }, false -> flag8 }
         }",
        "domain f64::Marked;
         machine == Marked::same(a: f64 in Marked, b: f64 in Marked) -> bool16 { true }
         machine f(cond: bool8, left: f64 in Marked, right: f64 in Marked, flag: bool8) -> bool8 {
             cond && match cond { true -> { left == right }, false -> flag }
         }",
        "domain f64::Marked;
         machine == Marked::same(a: f64 in Marked, b: f64 in Marked) -> bool16 { true }
         machine f(cond: bool8, left: f64 in Marked, right: f64 in Marked, flag: bool8) -> bool8 {
             cond && match cond { true -> left == right, false -> flag }
         }",
        "machine wide() -> bool16 { true }
         machine f(cond: bool8, flag: bool8) -> bool8 {
             cond && match cond { true -> wide(), false -> flag }
         }",
        "machine f(cond: bool8, a: u64, b: u64) -> bool8 {
             cond && match cond { true -> a == b, false -> 1u8 }
         }",
        "machine f(cond: bool8, flag8: bool8, flag16: bool16) -> bool8 {
             cond && match cond { true -> flag8, false -> flag16 }
         }",
    ] {
        assert_refuses_kind(invalid, TypeRefusalKind::TypeMismatch);
    }
}

#[test]
fn pinned_call_and_explicit_local_lifetimes_reject_unrelated_intersection_inputs() {
    let prelude = r#"
        data Plan<'storage> { value: u64; }
        data Pair<'storage> { first: @'storage [u8]; second: @'storage [u8]; }
        machine combine<'storage>(a: @'storage [u8], b: @'storage [u8]) -> Pair<'storage> {
            Pair { first: a, second: b }
        }
        machine borrow_use<'plan, 'view>(plan: @mutable Plan<'plan>, pair: Pair<'view>) {}
        machine retain<'storage>(plan: @mutable Plan<'storage>, pair: Pair<'storage>) {}
        machine pin<'storage>(pair: Pair<'storage>) {}
    "#;

    // Positive 1: covariant shared-view intersection passes into separate-lifetime consumer.
    let valid_borrowed = format!(
        "{prelude}
        machine ok_borrowed<'a, 'b>(plan: @mutable Plan<'a>, x: @'a [u8], y: @'b [u8]) {{
            let pair: Pair = combine(x, y);
            borrow_use(plan, pair);
        }}"
    );
    assert_types_ok(&valid_borrowed);

    // Positive 2: same caller lifetime satisfies writable-pinned callee.
    let valid_same = format!(
        "{prelude}
        machine ok_same<'a>(plan: @mutable Plan<'a>, x: @'a [u8], y: @'a [u8]) {{
            let pair: Pair = combine(x, y);
            retain(plan, pair);
        }}"
    );
    assert_types_ok(&valid_same);

    // Negative 1: passing intersection result into writable-pinned callee must fail closed.
    let invalid_retained = format!(
        "{prelude}
        machine bad_retained<'a, 'b>(plan: @mutable Plan<'a>, x: @'a [u8], y: @'b [u8]) {{
            let pair: Pair = combine(x, y);
            retain(plan, pair);
        }}"
    );
    assert_refuses_kind(&invalid_retained, TypeRefusalKind::InvalidLifetimeArgument);

    // Negative 2: annotating a local with one input's lifetime must reject intersection carrying another.
    let invalid_local = format!(
        "{prelude}
        machine bad_local<'a, 'b>(x: @'a [u8], y: @'b [u8]) {{
            let pair: Pair<'a> = combine(x, y);
            pin(pair);
        }}"
    );
    assert_refuses_kind(&invalid_local, TypeRefusalKind::InvalidLifetimeArgument);

    // Negative 3: explicit static call lifetime pinning must reject unrelated carried lifetime.
    let invalid_explicit = format!(
        "{prelude}
        machine bad_explicit<'a, 'b>(x: @'a [u8], y: @'b [u8]) {{
            let pair: Pair = combine(x, y);
            pin::<'a>(pair);
        }}"
    );
    assert_refuses_kind(&invalid_explicit, TypeRefusalKind::InvalidLifetimeArgument);
}

#[test]
fn multi_lifetime_pinned_referent_matches_slots_positionally() {
    let prelude = r#"
        data Io<'src, 'out> { src: @'src [u8]; out: @'out mutable [u8]; }
        machine forward<'x, 'y>(io: @mutable Io<'x, 'y>, flag: u64) {}
        machine conflate<'x>(io: @mutable Io<'x, 'x>, flag: u64) {}
        machine forward_with_extra<'x, 'y>(io: @mutable Io<'x, 'y>, extra: @'x [u8]) {}
    "#;

    // Positive 1: forwarding `@mutable Io<'a, 'b>` into distinct slots `<'x, 'y>` passes.
    let valid_parameter = format!(
        "{prelude}
        machine ok_param<'a, 'b>(io: @mutable Io<'a, 'b>, flag: u64) {{
            forward(io, flag);
        }}"
    );
    assert_types_ok(&valid_parameter);

    // Positive 2: borrowing a local `mutable local_io: Io<'a, 'b>` into distinct slots passes.
    let valid_local = format!(
        "{prelude}
        machine ok_local<'a, 'b>(src: @'a [u8], out: @'b mutable [u8], flag: u64) {{
            mutable local_io: Io<'a, 'b> = Io {{ src: src, out: out }};
            forward(@mutable local_io, flag);
        }}"
    );
    assert_types_ok(&valid_local);

    // Negative 1: conflating distinct slots into `<'x>` must still fail closed.
    let invalid_conflate = format!(
        "{prelude}
        machine bad_conflate<'a, 'b>(io: @mutable Io<'a, 'b>, flag: u64) {{
            conflate(io, flag);
        }}"
    );
    assert_refuses_kind(&invalid_conflate, TypeRefusalKind::InvalidLifetimeArgument);

    // Negative 2: mismatching an extra argument against the pinned slot `'x` must still fail closed.
    let invalid_extra = format!(
        "{prelude}
        machine bad_extra<'a, 'b>(io: @mutable Io<'a, 'b>, extra: @'b [u8]) {{
            forward_with_extra(io, extra);
        }}"
    );
    assert_refuses_kind(&invalid_extra, TypeRefusalKind::InvalidLifetimeArgument);
}

#[test]
fn atomic_bool_resident_carrier_is_bool8_and_matches_atomic_bool8() {
    let source = "
        machine take_generic(cell: @Atomic<bool8>) -> bool8 {
            cell.load(Receive)
        }
        machine take_shorthand(cell: @AtomicBool) -> bool8 {
            cell.store(true, Publish);
            let prev: bool8 = cell.swap(false, ReceivePublish);
            prev && take_generic(cell)
        }
    ";
    assert_types_ok(source);

    let wrong_width = "
        machine wrong(cell: @AtomicBool) -> bool16 {
            cell.load(Receive)
        }
    ";
    assert_typing_fails(wrong_width);
}

#[test]
fn multi_lifetime_struct_member_projection_isolates_field_lifetimes() {
    let prelude = "
        data Parked<'back, 'work> {
            stack: @'back u8;
            work: @'work u8;
        }
        data Permit<'permit> {
            slot: @'permit u8;
        }
        data Crossed<'back, 'work, 'permit> {
            owner: Parked<'back, 'work>;
            permit: Permit<'permit>;
            tag: u32;
        }
        data Holder<'a, 'b> {
            first: @'a u8;
            second: @'b u8;
        }
        data Wrapper<T> {
            inner: T;
            tag: u32;
        }
        machine take_parked<'back, 'work>(
            parked: Parked<'back, 'work>,
            tag: u32
        ) -> Parked<'back, 'work> {
            move parked
        }
    ";

    // Positive: projecting `crossed.owner` carries only `'left_back` and `'left`,
    // never the sibling `permit` field's `'right` lifetime.
    let valid = format!(
        "{prelude}
        machine ok<'left_back, 'left, 'right>(
            crossed: Crossed<'left_back, 'left, 'right>,
            wrapped: Wrapper<Parked<'left_back, 'left>>
        ) -> Parked<'left_back, 'left> {{
            let again: Parked<'left_back, 'left> = take_parked(move crossed.owner, crossed.tag);
            let permit: Permit<'right> = move crossed.permit;
            let from_wrapper: Parked<'left_back, 'left> = move wrapped.inner;
            move again
        }}"
    );
    assert_types_ok(&valid);

    // Negative 1: storing `crossed.permit` (carrying `'right`) under `Permit<'left>` must fail closed.
    let bad_permit = format!(
        "{prelude}
        machine bad_permit<'left_back, 'left, 'right>(
            crossed: Crossed<'left_back, 'left, 'right>
        ) {{
            let wrong: Permit<'left> = move crossed.permit;
        }}"
    );
    assert_refuses_kind(&bad_permit, TypeRefusalKind::InvalidLifetimeArgument);

    // Negative 2: storing `crossed.owner` (carrying `'left_back, 'left`) under `Parked<'left_back, 'right>` must fail closed.
    let bad_owner = format!(
        "{prelude}
        machine bad_owner<'left_back, 'left, 'right>(
            crossed: Crossed<'left_back, 'left, 'right>
        ) {{
            let wrong: Parked<'left_back, 'right> = take_parked(move crossed.owner, crossed.tag);
        }}"
    );
    assert_refuses_kind(&bad_owner, TypeRefusalKind::InvalidLifetimeArgument);

    // Negative 3: reference field `holder.first` (`@'a u8`) stored under `@'b u8` must fail closed.
    let bad_ref = format!(
        "{prelude}
        machine bad_ref<'a, 'b>(holder: Holder<'a, 'b>) {{
            let wrong: @'b u8 = holder.first;
        }}"
    );
    assert_refuses_kind(&bad_ref, TypeRefusalKind::InvalidLifetimeArgument);
}

#[test]
fn nested_owners_keep_registration_order_across_backfills() {
    let mut groups = super::RowGroups::<u32>::default();
    for owner in [3, 7, 3, 4, 7, 3] {
        groups.append(owner);
    }
    assert!(groups.indices(3).eq([0, 2, 5]));
    assert!(groups.indices(7).eq([1, 4]));
    assert!(groups.indices(4).eq([3]));
    assert_eq!(groups.indices(1).next(), None);
    let mut extended = groups.clone();
    extended.append(7);
    assert!(extended.indices(7).eq([1, 4, 6]));
    assert!(groups.indices(7).eq([1, 4]));
}

#[test]
fn parallel_body_determinism_twins() {
    use source_text::SourceId;
    use std::fmt::Write;
    use syntax_trees::SyntaxTrees;
    use syntax_trees_to_symbol_resolved_trees::{
        ResolutionRequest, resolve_to_side_table, source_inputs::SourceMap,
    };
    for invalid in [false, true] {
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let mut files = SourceMap::default();
                    let mut syntax = SyntaxTrees::new(SourceId(0));
                    for (page, (root, file)) in [
                        ("app", "main.omg"),
                        ("app", "helper.omg"),
                        ("other", "helper.omg"),
                    ]
                    .into_iter()
                    .enumerate()
                    {
                        let mut source = if page == 0 {
                            "use helper.omg as helper;".to_owned()
                        } else {
                            "public machine identity<Value>(value: Value) -> Value { value }"
                                .to_owned()
                        };
                        if page == 0 {
                            source.push_str("
                                data Item { value: i32; }
                                trait Get<Element> { machine read(value: @Element) -> i32; }
                                machine invoke<Element, const Read: Get<Element>::read>(value: @Element) -> i32 {
                                    nested(value)
                                    machine nested(value: @Element) -> i32 { Read(value) }
                                }
                                machine get(value: @Item) -> i32 satisfies Get<Item>::read { value.value }
                                machine run(value: @Item) -> i32 { invoke::<Item, get>(value) }
                            ");
                        }
                        for ordinal in 0..160 {
                            if page == 0 && ordinal % 8 == 0 {
                                write!(source, " data Record{ordinal} {{ field: @Item; }}
                                trait Reader{ordinal} {{ machine read(value: @Record{ordinal}) -> i32; }}
                                machine project{ordinal}(value: @Record{ordinal}) -> i32 {{ let local: i32 = value.field.value; local }}").unwrap();
                                if invalid {
                                    write!(source, " machine badField{ordinal}(value: @Item) -> i32 {{ value.missing }}
                                    machine badMethod{ordinal}(value: @Item) -> i32 {{ value.missing() }}
                                    machine badLocal{ordinal}() -> i32 {{ let local: i32 = true; local }}").unwrap();
                                }
                            }
                            let body = if invalid && ordinal % 5 == 0 {
                                "true"
                            } else if page == 0 {
                                "|helper|::identity::<u64>(value)"
                            } else {
                                "identity::<u64>(value)"
                            };
                            if ordinal % 8 == 1 {
                                write!(source, " machine land{ordinal}() -> u64 {{ 42 }}").unwrap();
                            }
                            write!(
                                source,
                                " machine read{ordinal}(value: u64) -> u64 {{ {body} }}"
                            )
                            .unwrap();
                        }
                        let id = files
                            .add_with_metadata(
                                std::path::Path::new(root).join(file),
                                source.clone(),
                                root.into(),
                                None,
                                source_admission::SourceOrigin::User,
                            )
                            .source_id;
                        if page > 0 {
                            syntax.begin_page(page as u32 + 1);
                        }
                        let mut scratch = tokens::TokenScratch::default();
                        let tokens = source_lexer::lex_unit_reusing(&source, &mut scratch).unwrap();
                        source_parser::parse_into(&mut syntax, id, &tokens).unwrap();
                    }
                    let program = resolve_to_side_table(ResolutionRequest {
                        syntax,
                        sources: Some(files.into()),
                        top_level_bindings: Vec::new(),
                    });
                    assert!(
                        program.side_table.is_ok(),
                        "{:?}",
                        program.side_table.refusals()
                    );
                    let program = type_resolved_syntax_program(program);
                    assert_eq!(
                        program.typed.is_ok(),
                        !invalid,
                        "{:?}",
                        program.typing_diagnostics()
                    );
                    assert!(!program.typed.coercions.is_empty());
                    if invalid {
                        let errors = &program.typed.type_refusals;
                        // 96 wrong returns, 20 wrong initializers and 40 invalid accesses.
                        assert!(errors.len() >= 156, "only {} refusals", errors.len());
                        assert!(errors.iter().any(|error|error.kind == TypeRefusalKind::UnknownField));
                        assert!(errors.iter().any(|error|error.kind == TypeRefusalKind::TypeMismatch));
                        assert_eq!(errors.len(),program.refusal_messages.len());
                    }
                    (program.typed, program.refusal_messages)
                })
        };
        let single = run(1);
        assert_eq!(single, run(4));
        let parallel = run(16);
        assert_eq!(single, parallel);
        assert_eq!(
            record_storage::encode(&single, Default::default()).unwrap(),
            record_storage::encode(&parallel, Default::default()).unwrap()
        );
    }
}

#[test]
fn math_higher_order_alias_call_typing() {
    let source = "
        let Universal<Carrier>(Claim: Carrier -> bool8): bool8 = (value: Carrier) -> Claim(value);
        let identity_prop<Claim>(evidence: Claim): Claim = evidence;
        let apply_eliminated_universal<Carrier>(
            Claim: Carrier -> bool8,
            evidence: Universal<Carrier>(Claim),
            value: Carrier
        ): Claim(value) =
            identity_prop::<Universal::<Carrier>(Claim)>(evidence)(value);
    ";
    let program = parse_resolve_and_type(source);
    assert!(
        program.typed.is_ok(),
        "refusals: {:?}\nmessages: {:?}",
        program.typed.type_refusals,
        program.typing_diagnostics()
    );
}

#[test]
fn transparent_machine_equations_typing_and_constrained_application_twins() {
    // Positive: unconstrained equation partial application, full constrained application,
    // ensures/requires/reaches none/terminates by clauses, and dependent arrows all typecheck.
    let valid = "
        machine greater_than(limit: i32, value: i32) -> bool8
            reaches none
        = value > limit;

        machine apply_pred(pred: i32 -> bool8, target: i32) -> bool8 = pred(target);

        machine check_above_ten(value: i32) -> bool8 = apply_pred(greater_than(10i32), value);

        machine square(value: u8) -> u16
            ensures result <= 65025u16
        = (value as u16) * (value as u16);

        machine get(bytes: @[u8], index: u64) -> u8
            requires index < bytes.length
        = bytes[index];

        machine read_first(bytes: @[u8]) -> u8
            requires bytes.length > 0u64
        = get(bytes, 0u64);
    ";
    let program = parse_resolve_and_type(valid);
    assert!(
        program.resolved.resolve_refusals.is_empty(),
        "unexpected resolve refusals: {:?}",
        program.resolved.resolve_refusals
    );
    assert!(
        program.typed.is_ok(),
        "unexpected type refusals: {:?}\nmessages: {:?}",
        program.typed.type_refusals,
        program.typing_diagnostics()
    );

    // Negative 1: partial application of an equation with `requires` rejects.
    let partial_constrained = "
        machine get(bytes: @[u8], index: u64) -> u8
            requires index < bytes.length
        = bytes[index];

        machine bad_partial(bytes: @[u8]) -> u64 -> u8 = get(bytes);
    ";
    assert_refuses_kind(partial_constrained, TypeRefusalKind::ContractMismatch);

    // Negative 2: bare unapplied reference to an equation with `requires` rejects.
    let bare_constrained = "
        machine get(bytes: @[u8], index: u64) -> u8
            requires index < bytes.length
        = bytes[index];

        machine bad_bare() -> @[u8] -> u64 -> u8 = get;
    ";
    assert_refuses_kind(bare_constrained, TypeRefusalKind::ContractMismatch);

    // Negative 3: a transparent equation collides with a braced machine of the same name.
    let duplicate = "
        machine collide(x: u8) -> u8 { x }
        machine collide(x: u8) -> u8 = x;
    ";
    let dup_program = parse_resolve_and_type(duplicate);
    assert!(
        !dup_program.resolved.resolve_refusals.is_empty(),
        "expected DuplicateDeclaration refusal when equation and braced machine share a name"
    );
}
