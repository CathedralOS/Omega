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
    StatementNode, TableLocalData, TableTransition, TransitionGuardNode, TransitionTargetNode,
};
use typed_trees::side_table::{CoercionKind, REFERENCE_ACCESS_SHARED, TypeId, TypeRefusalKind};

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
        conformance_bounds: Vec::new(),
        properties: DataProperties::default(),
        quotient: None,
        cleanup_selection: None,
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
    let helper_receiver_expr = ast.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(helper_param_name, 1),
        application: None,
    });
    let helper_member_expr =
        ast.expressions
            .insert(ExpressionNode::Member(TableMemberExpression {
                receiver: helper_receiver_expr,
                access_source_span: SourceSpan::default(),
                qualifier: None,
                member: Identifier::generated("x"),
                position: None,
                case_variant: None,
            }));
    let helper_target = ast
        .statements
        .insert_transition_target(TransitionTargetNode::Value(helper_member_expr));
    let helper_return_stmt = ast
        .statements
        .insert(StatementNode::Transition(TableTransition {
            target: helper_target,
            ..Default::default()
        }));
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

    let arg_ident = ast
        .expressions
        .append_identifier_path_member(Identifier::generated("mutable_point"));
    let arg_expr = ast.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(arg_ident, 1),
        application: None,
    });
    let call_arg_span = ast.expressions.insert_expression_handles([arg_expr]);
    let call_expr = ast
        .expressions
        .insert(ExpressionNode::Call(Box::new(TableCallExpression {
            callee: Default::default(),
            receiver: Default::default(),
            target: Identifier::generated("read_shared"),
            target_is_static: false,
            lifetime_arguments: Box::new([]),
            machine_arguments: Box::new([]),
            arguments: call_arg_span,
            evidence_arguments: HandleSpan::empty(),
            operational_acknowledgement: Default::default(),
        })));
    let local_type_ref = ast
        .type_references
        .insert_named(Identifier::generated("u32"));
    let local_stmt = ast
        .statements
        .insert(StatementNode::LocalData(TableLocalData {
            name: Identifier::generated("result"),
            type_reference: local_type_ref,
            initial_value: call_expr,
            ..Default::default()
        }));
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
    assert!(resolved_program.bind_expression_symbol(call_expr, helper_sym));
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
        typed_program.expression_type(helper_member_expr),
        Some(TypeId::U32)
    );
    assert_eq!(
        typed_program.member_field_for_expression(helper_member_expr),
        Some(0)
    );

    // Call `read_shared(mutable_point)` records call target, reborrow coercion, and local type.
    assert_eq!(
        typed_program.call_target_for_expression(call_expr),
        Some(helper_sym.raw())
    );
    assert_eq!(typed_program.expression_type(call_expr), Some(TypeId::U32));
    assert_eq!(typed_program.local_type(local_stmt), Some(TypeId::U32));
    let reborrow = typed_program
        .coercion_for_expression(arg_expr)
        .expect("mutable ref passed to shared param should record reborrow coercion");
    assert_eq!(reborrow.kind, CoercionKind::MutableToSharedReference);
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
        conformance_bounds: Vec::new(),
        authored_expansion: loop_ref,
        expansion: loop_ref,
        asserted_multiplicity: None,
    }));

    // Const mismatch: const BAD: bool = 1u32 + true;
    let bool_ref = ast
        .type_references
        .insert_named(Identifier::generated("bool"));
    let int_expr = ast
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let bool_expr = ast.expressions.insert(ExpressionNode::Boolean(true));
    let bad_add = ast
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: int_expr,
            operator: BinaryOperator::Add,
            right: bool_expr,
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
    let guard_expr = ast
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(7)));
    let borrowed_guard = ast
        .expressions
        .insert(ExpressionNode::Borrow(TableBorrowExpression {
            target: guard_expr,
            access: ReferenceAccess::Shared,
        }));
    let guard_stmt = ast
        .statements
        .insert(StatementNode::Transition(TableTransition {
            guard: TransitionGuardNode::When(borrowed_guard),
            ..Default::default()
        }));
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
            retained_base: None,
        },
    );
    type_resolved_syntax_program(resolved)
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

    let typed_program = parse_resolve_and_type(source);
    assert!(
        typed_program.is_ok(),
        "expected clean generic resolution & typing; stage02={:?}, stage03={:?}",
        typed_program.resolved.refusals(),
        typed_program.refusals()
    );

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
fn types_sum_variants_match_destructuring_and_pattern_bindings_end_to_end() {
    let source = "
        data Option<T> {
            case None;
            case Some(value: T);
        }

        machine unwrap_or(opt: Option<i32>, fallback: i32) -> i32 {
            match opt {
                Option::Some { value as v } -> v,
                Option::None -> fallback
            }
        }

        machine make_some() -> Option<i32> {
            let constructed: Option<i32> = Option::Some { value: 99 };
            constructed
        }
    ";

    let typed_program = parse_resolve_and_type(source);
    assert!(
        typed_program.is_ok(),
        "expected clean sum variant & match destructuring typing; stage02={:?}, stage03={:?}",
        typed_program.resolved.refusals(),
        typed_program.refusals()
    );
}

#[test]
fn types_attached_methods_multi_state_transitions_and_overloads_end_to_end() {
    let source = "
        data Counter { value: i32; }

        machine Counter::read(counter: @Counter) -> i32 { counter.value }

        machine convert(x: i32) -> i32 { x + 1 }
        machine convert(flag: bool) -> i32 {
            match flag {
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

    let typed_program = parse_resolve_and_type(source);
    assert!(
        typed_program.is_ok(),
        "expected clean attached methods, multi-state, and overload typing; stage02={:?}, stage03={:?}",
        typed_program.resolved.refusals(),
        typed_program.refusals()
    );

    // Both `convert(a)` and `convert(true)` should resolve to distinct overload targets.
    let mut convert_targets = Vec::new();
    for (_, expr_handle) in typed_program.dense_index.expressions.handles() {
        if let ExpressionNode::Call(call) = typed_program.ast.expressions.expression(expr_handle)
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
            && let Some(target) = typed_program.call_target_for_expression(expr_handle)
        {
            convert_targets.push(target);
        }
    }
    assert_eq!(convert_targets.len(), 2);
    assert_ne!(
        convert_targets[0], convert_targets[1],
        "same-arity overloads convert(i32) and convert(bool) must resolve to distinct symbols"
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
            let count: usize = items.len();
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

    let typed_program = parse_resolve_and_type(source);
    assert!(
        typed_program.is_ok(),
        "expected clean trait/conformance/domain/slice/array typing; stage02={:?}, stage03={:?}",
        typed_program.resolved.refusals(),
        typed_program.refusals()
    );
}
