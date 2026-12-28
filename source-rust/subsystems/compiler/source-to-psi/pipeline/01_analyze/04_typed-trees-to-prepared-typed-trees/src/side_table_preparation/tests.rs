// We exercise Stage 04's additive preparation pass with unit tests covering constant folding, specialization closure, provider bindings, conformance bounds, layout queries, and depth limits.

use arena::HandleSpan;
use language_core::data_layout_queries::DataLayoutQueryKind;
use numeric_literals::IntegerLiteral;
use numerics::arithmetic::ArithmeticDomain;
use prepared_source::side_table::{
    ConstEvalState, PrepareRefusalKind, PreparedCallTarget, PreparedConstValue, ProviderBindingKind,
};
use source_text::SourceId;
use symbol_resolved_trees::side_table::{
    CallRoute, CallRouteKind, ResolvedSideTable, StaticDescriptor, SymbolId,
};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, StaticMachineArgument, TableBinaryExpression,
    TableBlockExpression, TableCallExpression, TableCastExpression, TableIndexedExpression,
    TableMemberExpression, TableStructLiteral, TableStructLiteralField,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    CapabilityDefinition, ConformanceItem, ConformanceMember, ConstDefinition, ConstSyntax,
    DomainDefinition, Item, ItemHandle, Machine, ProofFact, State, StateHandle, TypeParameter,
};
use syntax_trees::statement::StatementNode;
use typed_trees::side_table::{
    CoercionEntry, CoercionKind, TypeId, TypeKind, TypedSideTable, TypedSideTableCounts,
};

use super::{
    ExplicitProviderBinding, PreparationOptions, SpecializationRequest, prepare_syntax_side_table,
    prepare_syntax_side_table_with_options,
};

fn argument_identifier(name: &str) -> Identifier {
    Identifier::new(
        name,
        source_text::SourceSpan::new(
            SourceId(0),
            source_text::Span {
                start: 1,
                end: 1 + name.len(),
            },
        ),
    )
}

fn integer(syntax: &mut SyntaxTrees, value: i64) -> ExpressionHandle {
    syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(value)))
}

fn name_reference(syntax: &mut SyntaxTrees) -> ExpressionHandle {
    syntax.expressions.insert(ExpressionNode::Name {
        members: Default::default(),
        application: None,
    })
}

fn exact_binary(
    syntax: &mut SyntaxTrees,
    left: ExpressionHandle,
    operator: BinaryOperator,
    right: ExpressionHandle,
) -> ExpressionHandle {
    syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left,
            operator,
            right,
            policy: ArithmeticDomain::Exact,
            negation: false,
        }))
}

fn push_constant(
    syntax: &mut SyntaxTrees,
    name: &str,
    initializer: ExpressionHandle,
) -> ItemHandle {
    syntax.push_root_item(Item::Const(ConstDefinition::from(ConstSyntax {
        name: Identifier::generated(name),
        initializer,
        ..Default::default()
    })))
}

fn static_argument(name: &str) -> StaticMachineArgument {
    StaticMachineArgument {
        path: std::sync::Arc::from([argument_identifier(name)]),
        ..Default::default()
    }
}

fn bare_call(target: Identifier) -> TableCallExpression {
    TableCallExpression {
        callee: ExpressionHandle::invalid(),
        receiver: ExpressionHandle::invalid(),
        target,
        target_is_static: false,
        is_runtime_invoke: false,
        lifetime_arguments: std::sync::Arc::from([]),
        machine_arguments: std::sync::Arc::from([]),
        arguments: HandleSpan::empty(),
        evidence_arguments: HandleSpan::empty(),
        operational_acknowledgement: Default::default(),
    }
}

fn insert_call(syntax: &mut SyntaxTrees, call: TableCallExpression) -> ExpressionHandle {
    syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(call)))
}

fn expression_body(
    syntax: &mut SyntaxTrees,
    name: &str,
    expression: ExpressionHandle,
) -> HandleSpan<StateHandle> {
    let statement = syntax
        .statements
        .insert(StatementNode::Expression(expression));
    let statement_handle = syntax.items.append_statement_handle(statement);
    let state = syntax.items.insert_state(&State {
        name: Identifier::generated(name),
        statements: HandleSpan::from_parts(statement_handle, 1),
        ..Default::default()
    });
    HandleSpan::from_parts(syntax.items.append_state_handle(state), 1)
}

fn build_typed_side_table(syntax: &SyntaxTrees, symbol_count: usize) -> TypedSideTable {
    let counts = syntax.table_counts();
    TypedSideTable::from_counts(TypedSideTableCounts {
        expression_count: counts.expression_count,
        type_reference_count: counts.type_reference_count,
        item_count: counts.item_count,
        statement_count: counts.statement_count,
        symbol_count,
    })
}

#[test]
fn evaluates_dependent_constants_and_refuses_cycles_and_div_by_zero() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // const A = 6;
    let lit_six = integer(&mut syntax, 6);
    let const_a_item = push_constant(&mut syntax, "A", lit_six);

    // const B = A * 7;
    let ref_a = name_reference(&mut syntax);
    let lit_seven = integer(&mut syntax, 7);
    let mul_expression = exact_binary(&mut syntax, ref_a, BinaryOperator::Multiply, lit_seven);
    let const_b_item = push_constant(&mut syntax, "B", mul_expression);

    // const DIV_ZERO = 10 / 0;
    let lit_ten = integer(&mut syntax, 10);
    let lit_zero = integer(&mut syntax, 0);
    let div_expression = exact_binary(&mut syntax, lit_ten, BinaryOperator::Divide, lit_zero);
    let const_div_item = push_constant(&mut syntax, "DIV_ZERO", div_expression);

    // const CYCLE = CYCLE;
    let ref_cycle = name_reference(&mut syntax);
    let const_cycle_item = push_constant(&mut syntax, "CYCLE", ref_cycle);

    let dense_index = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense_index);
    let sym_a = SymbolId::from_zero_based(10);
    let sym_b = SymbolId::from_zero_based(11);
    let symbol_div = SymbolId::from_zero_based(12);
    let symbol_cycle = SymbolId::from_zero_based(13);

    resolved.bind_item_symbol(&dense_index, const_a_item, sym_a);
    resolved.bind_item_symbol(&dense_index, const_b_item, sym_b);
    resolved.bind_item_symbol(&dense_index, const_div_item, symbol_div);
    resolved.bind_item_symbol(&dense_index, const_cycle_item, symbol_cycle);
    resolved.bind_expression_symbol(&dense_index, ref_a, sym_a);
    resolved.bind_expression_symbol(&dense_index, ref_cycle, symbol_cycle);

    let typed = build_typed_side_table(&syntax, 20);
    let prepared = prepare_syntax_side_table(&syntax, &dense_index, &resolved, &typed);

    assert_eq!(
        prepared.symbol_const_value(sym_a.raw()),
        Some(PreparedConstValue::Uint(6))
    );
    assert_eq!(
        prepared.symbol_const_value(sym_b.raw()),
        Some(PreparedConstValue::Uint(42))
    );
    assert_eq!(
        prepared.const_eval_state(sym_b.raw()),
        ConstEvalState::Evaluated
    );
    assert_eq!(prepared.symbol_const_value(symbol_div.raw()), None);
    assert_eq!(prepared.symbol_const_value(symbol_cycle.raw()), None);
    assert!(!prepared.is_ok());
    assert!(
        prepared
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::DivisionByZero)
    );
    assert!(
        prepared
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::ConstCycle)
    );
}

#[test]
fn specializes_generic_machine_without_cloning_syntax_trees_and_closes_calls() {
    let mut syntax = SyntaxTrees::new(SourceId(2));

    // Generic template `identity<T>(x)`: body has one expression of GenericParam(1)
    // and one coercion.
    let generic_param_handle = syntax.items.append_type_parameter(TypeParameter {
        name: Identifier::generated("T"),
        ..Default::default()
    });
    let generic_param_span = HandleSpan::from_parts(generic_param_handle, 1);
    let template_body_expression = name_reference(&mut syntax);
    let template_states = expression_body(&mut syntax, "entry", template_body_expression);
    let template_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("identity"),
        type_parameters: generic_param_span,
        states: template_states,
        ..Default::default()
    }));

    // Monomorphic caller `main` calling `identity::<u32>()`, `identity::<u64>()`,
    // a provider capability, and a selection route.
    let arg_u32_type_ref = syntax.type_references.insert_unit();
    let arg_u64_type_ref = syntax.type_references.insert_unit();

    let call_u32 = insert_call(
        &mut syntax,
        TableCallExpression {
            machine_arguments: std::sync::Arc::from([StaticMachineArgument {
                type_reference: arg_u32_type_ref,
                ..Default::default()
            }]),
            ..bare_call(Identifier::generated("identity"))
        },
    );
    let call_u64 = insert_call(
        &mut syntax,
        TableCallExpression {
            machine_arguments: std::sync::Arc::from([StaticMachineArgument {
                type_reference: arg_u64_type_ref,
                ..Default::default()
            }]),
            ..bare_call(Identifier::generated("identity"))
        },
    );
    let call_provider = insert_call(&mut syntax, bare_call(Identifier::generated("Clock")));
    let call_selection = insert_call(&mut syntax, bare_call(Identifier::generated("select")));

    let stmt_u32 = syntax
        .statements
        .insert(StatementNode::Expression(call_u32));
    let stmt_u64 = syntax
        .statements
        .insert(StatementNode::Expression(call_u64));
    let stmt_provider = syntax
        .statements
        .insert(StatementNode::Expression(call_provider));
    let stmt_selection = syntax
        .statements
        .insert(StatementNode::Expression(call_selection));
    let main_stmt_first = syntax.items.append_statement_handle(stmt_u32);
    let _ = syntax.items.append_statement_handle(stmt_u64);
    let _ = syntax.items.append_statement_handle(stmt_provider);
    let _ = syntax.items.append_statement_handle(stmt_selection);
    let main_stmts = HandleSpan::from_parts(main_stmt_first, 4);
    let main_state = syntax.items.insert_state(&State {
        name: Identifier::generated("entry"),
        statements: main_stmts,
        ..Default::default()
    });
    let main_state_handle = syntax.items.append_state_handle(main_state);
    let main_states = HandleSpan::from_parts(main_state_handle, 1);
    let main_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("main"),
        states: main_states,
        ..Default::default()
    }));

    // Capability declaration acting as provider binding.
    let capability_item = syntax.push_root_item(Item::Capability(CapabilityDefinition {
        name: Identifier::generated("Clock"),
        members: HandleSpan::empty(),
    }));

    let dense_index = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense_index);
    let symbol_template = SymbolId::from_zero_based(20);
    let symbol_main = SymbolId::from_zero_based(22);
    let symbol_clock = SymbolId::from_zero_based(23);

    resolved.bind_item_symbol(&dense_index, template_item, symbol_template);
    resolved.bind_item_symbol(&dense_index, main_item, symbol_main);
    resolved.bind_item_symbol(&dense_index, capability_item, symbol_clock);
    resolved.bind_expression_symbol(&dense_index, call_u32, symbol_template);
    resolved.bind_expression_symbol(&dense_index, call_u64, symbol_template);
    resolved.bind_expression_symbol(&dense_index, call_provider, symbol_clock);
    resolved.record_call_route(
        &dense_index,
        call_selection,
        CallRoute {
            kind: CallRouteKind::Product,
            operation: 5,
        },
    );

    let mut typed = build_typed_side_table(&syntax, 30);
    let generic_param_type = typed.type_pool.intern(TypeKind::GenericParam, 1, 0, 0);
    let template_body_slot = dense_index
        .expression_slot(template_body_expression)
        .unwrap();
    typed.bind_expression_type(template_body_slot, generic_param_type);
    typed.record_coercion(CoercionEntry {
        expression_slot: template_body_slot,
        kind: CoercionKind::UntypedIntMaterialize,
        source_type: generic_param_type,
        target_type: TypeId::U64,
    });
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(arg_u32_type_ref).unwrap(),
        TypeId::U32,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(arg_u64_type_ref).unwrap(),
        TypeId::U64,
    );

    let expression_count_before = syntax.table_counts().expression_count;
    let prepared = prepare_syntax_side_table(&syntax, &dense_index, &resolved, &typed);

    // Zero SyntaxTrees cloning occurred.
    assert_eq!(
        syntax.table_counts().expression_count,
        expression_count_before
    );
    assert!(prepared.is_ok());

    let main_spec = prepared
        .find_monomorphic_specialization(symbol_main.raw())
        .expect("monomorphic main registered");
    let spec_u32 = prepared
        .find_specialization(symbol_template.raw(), &[TypeId::U32.raw()])
        .expect("identity<u32> specialized");
    let spec_u64 = prepared
        .find_specialization(symbol_template.raw(), &[TypeId::U64.raw()])
        .expect("identity<u64> specialized");
    assert!(
        spec_u32.raw() < spec_u64.raw(),
        "applications close in source order"
    );
    assert_eq!(prepared.metrics.generic_specializations_count, 2);

    // Independent per-specialization dense slices for the exact same frozen body expression!
    let local_idx_u32 = prepared
        .local_expression_index(spec_u32, template_body_slot)
        .unwrap();
    let local_idx_u64 = prepared
        .local_expression_index(spec_u64, template_body_slot)
        .unwrap();
    assert_eq!(local_idx_u32, 0);
    assert_eq!(local_idx_u64, 0);
    assert_eq!(
        prepared.specialized_type(spec_u32, local_idx_u32),
        Some(TypeId::U32.raw())
    );
    assert_eq!(
        prepared.specialized_type(spec_u64, local_idx_u64),
        Some(TypeId::U64.raw())
    );
    assert!(
        prepared.spec_expr_coercions.is_empty(),
        "Stage 04 avoids duplicating TypedSideTable coercions per specialization"
    );

    // Closed call targets in `main`.
    let slot_u32 = prepared
        .local_expression_index(main_spec, dense_index.expression_slot(call_u32).unwrap())
        .unwrap();
    let slot_u64 = prepared
        .local_expression_index(main_spec, dense_index.expression_slot(call_u64).unwrap())
        .unwrap();
    let slot_provider = prepared
        .local_expression_index(
            main_spec,
            dense_index.expression_slot(call_provider).unwrap(),
        )
        .unwrap();
    let slot_selection = prepared
        .local_expression_index(
            main_spec,
            dense_index.expression_slot(call_selection).unwrap(),
        )
        .unwrap();

    assert_eq!(
        prepared.closed_call_target(main_spec, slot_u32),
        Some(PreparedCallTarget::Machine { spec_id: spec_u32 })
    );
    assert_eq!(
        prepared.closed_call_target(main_spec, slot_u64),
        Some(PreparedCallTarget::Machine { spec_id: spec_u64 })
    );
    assert_eq!(
        prepared.closed_call_target(main_spec, slot_provider),
        Some(PreparedCallTarget::Provider { binding_index: 0 })
    );
    assert_eq!(
        prepared.closed_call_target(main_spec, slot_selection),
        Some(PreparedCallTarget::Selection { request_id: 5 })
    );
    assert_eq!(
        prepared
            .provider_binding(symbol_clock.raw(), None)
            .map(|entry| entry.kind),
        Some(ProviderBindingKind::Capability)
    );
}

#[test]
fn explicit_specialization_request_refuses_static_arity_mismatch() {
    let mut syntax = SyntaxTrees::new(SourceId(3));
    let generic_param_handle = syntax.items.append_type_parameter(TypeParameter {
        name: Identifier::generated("T"),
        ..Default::default()
    });
    let generic_param_span = HandleSpan::from_parts(generic_param_handle, 1);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("generic_fn"),
        type_parameters: generic_param_span,
        ..Default::default()
    }));

    let dense_index = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense_index);
    let symbol_machine = SymbolId::from_zero_based(5);
    resolved.bind_item_symbol(&dense_index, machine_item, symbol_machine);
    let typed = build_typed_side_table(&syntax, 10);

    let prepared = prepare_syntax_side_table_with_options(
        &syntax,
        &dense_index,
        &resolved,
        &typed,
        PreparationOptions {
            specialization_requests: &[SpecializationRequest {
                declaration_symbol_id: symbol_machine.raw(),
                type_args: vec![TypeId::U32.raw(), TypeId::U64.raw()],
            }],
            ..Default::default()
        },
    );

    assert!(!prepared.is_ok());
    assert_eq!(prepared.refusals().len(), 1);
    assert_eq!(
        prepared.refusals()[0].kind,
        PrepareRefusalKind::StaticArityMismatch
    );
}

#[test]
fn folds_arithmetic_policies_projections_blocks_zero_values_and_narrowing_casts() {
    let mut syntax = SyntaxTrees::new(SourceId(4));

    // const WRAP_U8: u8 = 250 +w 10 == 4
    let lit_250 = integer(&mut syntax, 250);
    let lit_10 = integer(&mut syntax, 10);
    let wrap_add = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: lit_250,
            operator: BinaryOperator::Add,
            right: lit_10,
            policy: ArithmeticDomain::Wrapping,
            negation: false,
        }));
    let const_wrap = push_constant(&mut syntax, "WRAP_U8", wrap_add);

    // const SAT_U8: u8 = 250 +s 10 == 255
    let sat_add = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: lit_250,
            operator: BinaryOperator::Add,
            right: lit_10,
            policy: ArithmeticDomain::Saturating,
            negation: false,
        }));
    let const_sat = push_constant(&mut syntax, "SAT_U8", sat_add);

    // const NEG_CMP: bool = !(10 == 10) == false
    let neg_cmp = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: lit_10,
            operator: BinaryOperator::Equal,
            right: lit_10,
            policy: ArithmeticDomain::Exact,
            negation: true,
        }));
    let const_neg_cmp = push_constant(&mut syntax, "NEG_CMP", neg_cmp);

    // const ARR_PROJ = [10, 250][1] == 250
    let array_elements = syntax
        .expressions
        .insert_expression_handles([lit_10, lit_250]);
    let array_lit = syntax
        .expressions
        .insert(ExpressionNode::ArrayLiteral(array_elements));
    let lit_one = integer(&mut syntax, 1);
    let indexed_ok = syntax
        .expressions
        .insert(ExpressionNode::Indexed(TableIndexedExpression {
            collection: array_lit,
            index: lit_one,
        }));
    let const_arr_proj = push_constant(&mut syntax, "ARR_PROJ", indexed_ok);

    // const STRUCT_PROJ = Point { x: 10, y: 250 }.y == 250
    let fields = syntax.expressions.insert_struct_fields([
        TableStructLiteralField {
            qualifier: None,
            name: Identifier::generated("x"),
            value: lit_10,
        },
        TableStructLiteralField {
            qualifier: None,
            name: Identifier::generated("y"),
            value: lit_250,
        },
    ]);
    let struct_lit = syntax.expressions.insert_struct_literal_expression(
        TableStructLiteral {
            zero_omitted_fields: false,
            application_type: Default::default(),
            constructor_name: Identifier::generated("Point"),
            fields,
        },
        Default::default(),
    );
    let member_proj = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: struct_lit,
            access_source_span: Default::default(),
            qualifier: None,
            member: Identifier::generated("y"),
            position: None,
            case_variant: None,
        },
        Default::default(),
    );
    let const_struct_proj = push_constant(&mut syntax, "STRUCT_PROJ", member_proj);

    // const BLOCK_VAL = { 250 } == 250
    let block_expression = syntax
        .expressions
        .insert(ExpressionNode::Block(TableBlockExpression {
            statements: HandleSpan::empty(),
            tail: lit_250,
        }));
    let const_block = push_constant(&mut syntax, "BLOCK_VAL", block_expression);

    // const ZERO_BOOL: bool = zero(bool) == false
    let bool_type_ref = syntax.type_references.insert_unit();
    let zero_bool = syntax
        .expressions
        .insert(ExpressionNode::ZeroValue(bool_type_ref));
    let const_zero = push_constant(&mut syntax, "ZERO_BOOL", zero_bool);

    // const NARROW_OVERFLOW = 300 as u8 -> ConstOverflow refusal
    let lit_300 = integer(&mut syntax, 300);
    let u8_type_ref = syntax.type_references.insert_unit();
    let bad_cast = syntax.expressions.insert_cast_expression(
        TableCastExpression {
            value: lit_300,
            target_type: u8_type_ref,
            target_label: HandleSpan::empty(),
            domain: ArithmeticDomain::Exact,
            semantic_domain: HandleSpan::empty(),
            semantic_domain_arguments: HandleSpan::empty(),
            form: Default::default(),
        },
        Default::default(),
    );
    let const_bad_cast = push_constant(&mut syntax, "NARROW_OVERFLOW", bad_cast);

    let dense_index = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense_index);
    let symbol_wrap = SymbolId::from_zero_based(1);
    let symbol_sat = SymbolId::from_zero_based(2);
    let symbol_neg = SymbolId::from_zero_based(3);
    let array_projection_symbol = SymbolId::from_zero_based(4);
    let symbol_struct = SymbolId::from_zero_based(5);
    let symbol_block = SymbolId::from_zero_based(6);
    let symbol_zero = SymbolId::from_zero_based(7);
    let symbol_bad_cast = SymbolId::from_zero_based(8);

    resolved.bind_item_symbol(&dense_index, const_wrap, symbol_wrap);
    resolved.bind_item_symbol(&dense_index, const_sat, symbol_sat);
    resolved.bind_item_symbol(&dense_index, const_neg_cmp, symbol_neg);
    resolved.bind_item_symbol(&dense_index, const_arr_proj, array_projection_symbol);
    resolved.bind_item_symbol(&dense_index, const_struct_proj, symbol_struct);
    resolved.bind_item_symbol(&dense_index, const_block, symbol_block);
    resolved.bind_item_symbol(&dense_index, const_zero, symbol_zero);
    resolved.bind_item_symbol(&dense_index, const_bad_cast, symbol_bad_cast);

    let mut typed = build_typed_side_table(&syntax, 16);
    typed.bind_expression_type(dense_index.expression_slot(wrap_add).unwrap(), TypeId::U8);
    typed.bind_expression_type(dense_index.expression_slot(sat_add).unwrap(), TypeId::U8);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(bool_type_ref).unwrap(),
        TypeId::BOOL,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u8_type_ref).unwrap(),
        TypeId::U8,
    );

    let prepared = prepare_syntax_side_table(&syntax, &dense_index, &resolved, &typed);

    assert_eq!(
        prepared.symbol_const_value(symbol_wrap.raw()),
        Some(PreparedConstValue::Uint(4))
    );
    assert_eq!(
        prepared.symbol_const_value(symbol_sat.raw()),
        Some(PreparedConstValue::Uint(255))
    );
    assert_eq!(
        prepared.symbol_const_value(symbol_neg.raw()),
        Some(PreparedConstValue::Bool(false))
    );
    assert_eq!(
        prepared.symbol_const_value(array_projection_symbol.raw()),
        Some(PreparedConstValue::Uint(250))
    );
    assert_eq!(
        prepared.symbol_const_value(symbol_struct.raw()),
        Some(PreparedConstValue::Uint(250))
    );
    assert_eq!(
        prepared.symbol_const_value(symbol_block.raw()),
        Some(PreparedConstValue::Uint(250))
    );
    assert_eq!(
        prepared.symbol_const_value(symbol_zero.raw()),
        Some(PreparedConstValue::Bool(false))
    );
    assert_eq!(prepared.metrics.projection_folded_count, 2);
    assert_eq!(prepared.symbol_const_value(symbol_bad_cast.raw()), None);
    assert!(
        prepared
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::ConstOverflow
                && refusal.related_symbol_id == symbol_bad_cast.raw())
    );
}

#[test]
fn explicit_provider_binding_closes_provider_machine_and_substitutes_compound_reference() {
    let mut syntax = SyntaxTrees::new(SourceId(5));

    // Generic provider realization machine `impl_op<T>`: body expression has type `@T`.
    let generic_param_handle = syntax.items.append_type_parameter(TypeParameter {
        name: Identifier::generated("T"),
        ..Default::default()
    });
    let generic_param_span = HandleSpan::from_parts(generic_param_handle, 1);
    let impl_body_expression = name_reference(&mut syntax);
    let impl_states = expression_body(&mut syntax, "entry", impl_body_expression);
    let impl_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("impl_op"),
        type_parameters: generic_param_span,
        states: impl_states,
        ..Default::default()
    }));

    // Caller `main` invokes boundary requirement `Req::<u32>()`.
    let arg_u32_ref = syntax.type_references.insert_unit();
    let call_req = insert_call(
        &mut syntax,
        TableCallExpression {
            machine_arguments: std::sync::Arc::from([StaticMachineArgument {
                type_reference: arg_u32_ref,
                ..Default::default()
            }]),
            ..bare_call(Identifier::generated("Req"))
        },
    );
    let main_states = expression_body(&mut syntax, "entry", call_req);
    let main_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("main"),
        states: main_states,
        ..Default::default()
    }));

    let dense_index = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense_index);
    let symbol_impl = SymbolId::from_zero_based(30);
    let symbol_main = SymbolId::from_zero_based(31);
    let symbol_req = SymbolId::from_zero_based(32);

    resolved.bind_item_symbol(&dense_index, impl_item, symbol_impl);
    resolved.bind_item_symbol(&dense_index, main_item, symbol_main);
    resolved.bind_expression_symbol(&dense_index, call_req, symbol_req);

    let mut typed = build_typed_side_table(&syntax, 40);
    let generic_t = typed.type_pool.intern(TypeKind::GenericParam, 1, 0, 0);
    let ref_generic_t = typed.type_pool.intern_reference(generic_t, 0);
    let ref_u32 = typed.type_pool.intern_reference(TypeId::U32, 0);
    let impl_body_slot = dense_index.expression_slot(impl_body_expression).unwrap();
    typed.bind_expression_type(impl_body_slot, ref_generic_t);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(arg_u32_ref).unwrap(),
        TypeId::U32,
    );

    let prepared = prepare_syntax_side_table_with_options(
        &syntax,
        &dense_index,
        &resolved,
        &typed,
        PreparationOptions {
            specialization_requests: &[],
            explicit_provider_bindings: &[ExplicitProviderBinding {
                requirement_symbol_id: symbol_req.raw(),
                provider_symbol_id: symbol_impl.raw(),
                kind: ProviderBindingKind::HostService,
            }],
            ..Default::default()
        },
    );

    assert!(prepared.is_ok());
    let main_spec = prepared
        .find_monomorphic_specialization(symbol_main.raw())
        .expect("main registered");
    let call_local = prepared
        .local_expression_index(main_spec, dense_index.expression_slot(call_req).unwrap())
        .unwrap();
    assert_eq!(
        prepared.closed_call_target(main_spec, call_local),
        Some(PreparedCallTarget::Provider { binding_index: 0 })
    );
    // Provider realization `impl_op::<u32>` was automatically closed and its `@T` substituted to `@u32`!
    let impl_spec = prepared
        .find_specialization(symbol_impl.raw(), &[TypeId::U32.raw()])
        .expect("provider realization closed");
    let impl_local = prepared
        .local_expression_index(impl_spec, impl_body_slot)
        .unwrap();
    assert_eq!(
        prepared.specialized_type(impl_spec, impl_local),
        Some(ref_u32.raw())
    );
}

#[test]
fn indexes_conformance_methods_dispatches_by_receiver_and_prepares_domain_predicates() {
    let mut syntax = SyntaxTrees::new(SourceId(6));

    // Conformance for `u32` implementing `score` with a body expression `10 + 5`.
    let lit_10 = integer(&mut syntax, 10);
    let lit_5 = integer(&mut syntax, 5);
    let method_add = exact_binary(&mut syntax, lit_10, BinaryOperator::Add, lit_5);
    let method_states = expression_body(&mut syntax, "entry", method_add);
    let conformance_member = syntax
        .items
        .append_conformance_member(ConformanceMember::Machine(Machine {
            name: Identifier::generated("score"),
            states: method_states,
            ..Default::default()
        }));
    let u32_arg_ref = syntax.type_references.insert_unit();
    let trait_arguments = syntax
        .type_references
        .insert_type_reference_handles([u32_arg_ref]);
    let conformance_item = syntax.push_root_item(Item::Conformance(ConformanceItem {
        is_public: true,
        trait_name: Identifier::generated("Scorable"),
        trait_arguments,
        members: HandleSpan::from_parts(conformance_member, 1),
        ..Default::default()
    }));

    // Caller `main` calls `receiver.score()` where `receiver: u32`.
    let receiver_expression = name_reference(&mut syntax);
    let method_call = insert_call(
        &mut syntax,
        TableCallExpression {
            receiver: receiver_expression,
            ..bare_call(Identifier::generated("score"))
        },
    );
    let main_states = expression_body(&mut syntax, "entry", method_call);
    let main_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("main"),
        states: main_states,
        ..Default::default()
    }));

    // Domain `Bounded::u32` with predicate `self > (2 + 3)`.
    let domain_carrier_ref = syntax.type_references.insert_unit();
    let self_ref = name_reference(&mut syntax);
    let lit_2 = integer(&mut syntax, 2);
    let lit_3 = integer(&mut syntax, 3);
    let bound_add = exact_binary(&mut syntax, lit_2, BinaryOperator::Add, lit_3);
    let pred_cmp = exact_binary(&mut syntax, self_ref, BinaryOperator::Greater, bound_add);
    let fact_handle = syntax
        .items
        .append_proof_fact(ProofFact::Expression(pred_cmp));
    let domain_item = syntax.push_root_item(Item::Domain(DomainDefinition {
        name: Identifier::generated("Bounded"),
        target_type: domain_carrier_ref,
        facts: HandleSpan::from_parts(fact_handle, 1),
        ..Default::default()
    }));

    let dense_index = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense_index);
    let symbol_conformance = SymbolId::from_zero_based(40);
    let symbol_main = SymbolId::from_zero_based(41);
    let symbol_req = SymbolId::from_zero_based(42);
    let symbol_domain = SymbolId::from_zero_based(43);

    resolved.bind_item_symbol(&dense_index, conformance_item, symbol_conformance);
    resolved.bind_item_symbol(&dense_index, main_item, symbol_main);
    resolved.bind_item_symbol(&dense_index, domain_item, symbol_domain);
    resolved.bind_expression_symbol(&dense_index, method_call, symbol_req);

    let mut typed = build_typed_side_table(&syntax, 50);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u32_arg_ref).unwrap(),
        TypeId::U32,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(domain_carrier_ref).unwrap(),
        TypeId::U32,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(receiver_expression).unwrap(),
        TypeId::U32,
    );

    let prepared = prepare_syntax_side_table(&syntax, &dense_index, &resolved, &typed);
    assert!(prepared.is_ok());

    // 1. Conformance method call closed to the synthesized conformance machine specialization
    //    and its body expression `10 + 5` folded to 15.
    let main_spec = prepared
        .find_monomorphic_specialization(symbol_main.raw())
        .expect("main registered");
    let call_local = prepared
        .local_expression_index(main_spec, dense_index.expression_slot(method_call).unwrap())
        .unwrap();
    let Some(PreparedCallTarget::Machine {
        spec_id: method_spec,
    }) = prepared.closed_call_target(main_spec, call_local)
    else {
        panic!("expected conformance method call to close to a machine specialization");
    };
    let add_local = prepared
        .local_expression_index(
            method_spec,
            dense_index.expression_slot(method_add).unwrap(),
        )
        .unwrap();
    let folded_id = prepared
        .specialized_const_id(method_spec, add_local)
        .expect("conformance method body const folded");
    assert_eq!(
        prepared.const_value(folded_id),
        Some(PreparedConstValue::Uint(15))
    );

    // 2. Domain predicate constant subexpression `2 + 3` folded to 5.
    assert_eq!(
        prepared.expression_const_value(dense_index.expression_slot(bound_add).unwrap()),
        Some(PreparedConstValue::Uint(5))
    );
    assert!(prepared.metrics.domain_checks_count >= 2);
}

#[test]
fn closes_path_based_static_type_arguments_across_nested_generic_calls() {
    check_forwarded_type("u64");
    check_forwarded_type("Record");
}

fn check_forwarded_type(argument: &str) {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // machine same<T>() -> bool { false }
    let same_type_parameter = syntax.items.append_type_parameter(TypeParameter {
        name: Identifier::generated("T"),
        ..Default::default()
    });
    let same_body_expression = syntax.expressions.insert(ExpressionNode::Boolean(false));
    let same_states = expression_body(&mut syntax, "entry", same_body_expression);
    let same_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("same"),
        type_parameters: HandleSpan::from_parts(same_type_parameter, 1),
        states: same_states,
        ..Default::default()
    }));

    // machine compare<T>() -> bool { same::<T>() }
    let compare_type_parameter = syntax.items.append_type_parameter(TypeParameter {
        name: argument_identifier("T"),
        ..Default::default()
    });
    let call_same = insert_call(
        &mut syntax,
        TableCallExpression {
            machine_arguments: std::sync::Arc::from([static_argument("T")]),
            ..bare_call(Identifier::generated("same"))
        },
    );
    let compare_states = expression_body(&mut syntax, "entry", call_same);
    let compare_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("compare"),
        type_parameters: HandleSpan::from_parts(compare_type_parameter, 1),
        states: compare_states,
        ..Default::default()
    }));

    // machine main() -> bool { compare::<{argument}>() }
    let call_compare = insert_call(
        &mut syntax,
        TableCallExpression {
            machine_arguments: std::sync::Arc::from([static_argument(argument)]),
            ..bare_call(Identifier::generated("compare"))
        },
    );
    let main_states = expression_body(&mut syntax, "entry", call_compare);
    let main_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("main"),
        states: main_states,
        ..Default::default()
    }));

    // Two exported types share a spelling. Resolution selected the later one.
    let record = || {
        Item::Data(syntax_trees::item::DataDefinition {
            name: Identifier::generated("Record"),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: Default::default(),
            quotient: None,
            access_policy: None,
            requires_facts: Default::default(),
            members: Default::default(),
        })
    };
    let other_record = syntax.push_root_item(record());
    let selected_record = syntax.push_root_item(record());
    let dense_index = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense_index);
    let symbol_same = SymbolId::from_zero_based(1);
    let symbol_compare = SymbolId::from_zero_based(2);
    let symbol_main = SymbolId::from_zero_based(3);
    resolved.bind_item_symbol(&dense_index, same_item, symbol_same);
    resolved.bind_item_symbol(&dense_index, compare_item, symbol_compare);
    resolved.bind_item_symbol(&dense_index, main_item, symbol_main);
    resolved.bind_expression_symbol(&dense_index, call_same, symbol_same);
    resolved.bind_expression_symbol(&dense_index, call_compare, symbol_compare);
    let parameter = SymbolId::from_zero_based(4);
    let occurrence = argument_identifier("T").source_span();
    resolved.parameter_symbols.push((occurrence, parameter));
    assert!(resolved.bind_static_descriptor(occurrence, StaticDescriptor::Declaration(parameter)));

    let mut typed = build_typed_side_table(&syntax, 10);
    let selected = SymbolId::from_zero_based(5);
    let other = SymbolId::from_zero_based(6);
    for (item, symbol) in [(other_record, other), (selected_record, selected)] {
        resolved.bind_item_symbol(&dense_index, item, symbol);
        let record_type = typed.type_pool.intern(TypeKind::Data, symbol.raw(), 0, 0);
        typed.bind_item_type(dense_index.item_slot(item).unwrap(), record_type);
    }
    let expected = if argument == "Record" {
        assert!(resolved.bind_static_descriptor(
            argument_identifier(argument).source_span(),
            StaticDescriptor::Data(selected),
        ));
        typed
            .item_type(dense_index.item_slot(selected_record).unwrap())
            .unwrap()
    } else {
        typed.set_builtin_operands(vec![(
            argument_identifier(argument).source_span(),
            TypeId::U64,
        )]);
        TypeId::U64
    };
    let prepared = prepare_syntax_side_table(&syntax, &dense_index, &resolved, &typed);
    assert!(
        prepared.is_ok(),
        "expected path-based static type arguments to close cleanly, got {:?}",
        prepared.refusals()
    );

    let main_spec = prepared
        .find_monomorphic_specialization(symbol_main.raw())
        .expect("main registered");
    let compare_call_local = prepared
        .local_expression_index(
            main_spec,
            dense_index.expression_slot(call_compare).unwrap(),
        )
        .unwrap();
    let Some(PreparedCallTarget::Machine {
        spec_id: compare_spec,
    }) = prepared.closed_call_target(main_spec, compare_call_local)
    else {
        panic!("expected compare::<{argument}>() to close to a concrete machine specialization");
    };
    assert_eq!(
        prepared.specialization_type_args(compare_spec),
        &[expected.raw()]
    );

    let same_call_local = prepared
        .local_expression_index(
            compare_spec,
            dense_index.expression_slot(call_same).unwrap(),
        )
        .unwrap();
    let Some(PreparedCallTarget::Machine { spec_id: same_spec }) =
        prepared.closed_call_target(compare_spec, same_call_local)
    else {
        panic!(
            "expected same::<T>() inside compare::<{argument}>() to close to same::<{argument}>"
        );
    };
    assert_eq!(
        prepared.specialization_type_args(same_spec),
        &[expected.raw()]
    );
}

#[test]
fn folds_compound_struct_and_array_constants_and_const_symbol_projections() {
    let mut syntax = SyntaxTrees::new(SourceId(12));

    // const INNER = Inner { flag: true };
    // const OUTER = Outer { count: 24, inner: Inner { flag: true } };
    // const COUNT = OUTER.count;
    // const ITEMS = [10, 20];
    // const SECOND = ITEMS[1];
    let lit_true = syntax.expressions.insert(ExpressionNode::Boolean(true));
    let inner_fields = syntax
        .expressions
        .insert_struct_fields([TableStructLiteralField {
            qualifier: None,
            name: Identifier::generated("flag"),
            value: lit_true,
        }]);
    let inner_literal = syntax.expressions.insert_struct_literal_expression(
        TableStructLiteral {
            zero_omitted_fields: false,
            application_type: Default::default(),
            constructor_name: Identifier::generated("Inner"),
            fields: inner_fields,
        },
        Default::default(),
    );
    let lit_24 = integer(&mut syntax, 24);
    let outer_fields = syntax.expressions.insert_struct_fields([
        TableStructLiteralField {
            qualifier: None,
            name: Identifier::generated("count"),
            value: lit_24,
        },
        TableStructLiteralField {
            qualifier: None,
            name: Identifier::generated("inner"),
            value: inner_literal,
        },
    ]);
    let outer_literal = syntax.expressions.insert_struct_literal_expression(
        TableStructLiteral {
            zero_omitted_fields: false,
            application_type: Default::default(),
            constructor_name: Identifier::generated("Outer"),
            fields: outer_fields,
        },
        Default::default(),
    );
    let const_outer = push_constant(&mut syntax, "OUTER", outer_literal);

    let ref_outer = name_reference(&mut syntax);
    let outer_count = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: ref_outer,
            member: Identifier::generated("count"),
            position: None,
            access_source_span: Default::default(),
            qualifier: None,
            case_variant: None,
        },
        Default::default(),
    );
    let const_count = push_constant(&mut syntax, "COUNT", outer_count);

    let lit_10 = integer(&mut syntax, 10);
    let lit_20 = integer(&mut syntax, 20);
    let arr_first = syntax.expressions.append_expression_handle(lit_10);
    let _ = syntax.expressions.append_expression_handle(lit_20);
    let arr_literal =
        syntax
            .expressions
            .insert(ExpressionNode::ArrayLiteral(HandleSpan::from_parts(
                arr_first, 2,
            )));
    let const_items = push_constant(&mut syntax, "ITEMS", arr_literal);

    let ref_items = name_reference(&mut syntax);
    let lit_one = integer(&mut syntax, 1);
    let items_second = syntax
        .expressions
        .insert(ExpressionNode::Indexed(TableIndexedExpression {
            collection: ref_items,
            index: lit_one,
        }));
    let const_second = push_constant(&mut syntax, "SECOND", items_second);

    let dense_index = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense_index);
    let symbol_outer = SymbolId::from_zero_based(1);
    let symbol_count = SymbolId::from_zero_based(2);
    let symbol_items = SymbolId::from_zero_based(3);
    let symbol_second = SymbolId::from_zero_based(4);
    resolved.bind_item_symbol(&dense_index, const_outer, symbol_outer);
    resolved.bind_item_symbol(&dense_index, const_count, symbol_count);
    resolved.bind_item_symbol(&dense_index, const_items, symbol_items);
    resolved.bind_item_symbol(&dense_index, const_second, symbol_second);
    resolved.bind_expression_symbol(&dense_index, ref_outer, symbol_outer);
    resolved.bind_expression_symbol(&dense_index, ref_items, symbol_items);

    let typed = build_typed_side_table(&syntax, 10);
    let prepared = prepare_syntax_side_table(&syntax, &dense_index, &resolved, &typed);
    assert!(
        prepared.is_ok(),
        "expected compound struct/array constants to prepare cleanly, got {:?}",
        prepared.refusals()
    );
    assert!(matches!(
        prepared.symbol_const_value(symbol_outer.raw()),
        Some(PreparedConstValue::EvaluatedRef { .. })
    ));
    assert!(matches!(
        prepared.symbol_const_value(symbol_items.raw()),
        Some(PreparedConstValue::EvaluatedRef { .. })
    ));
    assert_eq!(
        prepared.symbol_const_value(symbol_count.raw()),
        Some(PreparedConstValue::Uint(24))
    );
    assert_eq!(
        prepared.symbol_const_value(symbol_second.raw()),
        Some(PreparedConstValue::Uint(20))
    );
}

#[test]
fn closes_builtin_atomic_method_calls_and_refuses_unknown_methods() {
    let mut syntax = SyntaxTrees::new(SourceId(13));

    let atomic_type_ref = syntax
        .type_references
        .insert_named(Identifier::generated("AtomicU32"));
    let receiver_good = name_reference(&mut syntax);
    let good_call = insert_call(
        &mut syntax,
        TableCallExpression {
            receiver: receiver_good,
            ..bare_call(Identifier::generated("fetch_or"))
        },
    );
    let good_states = expression_body(&mut syntax, "entry", good_call);
    let good_machine = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("good_atomic"),
        states: good_states,
        ..Default::default()
    }));

    let dense_index = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense_index);
    let sym_atomic_u32 = SymbolId::from_zero_based(1);
    let symbol_good = SymbolId::from_zero_based(2);
    resolved.bind_type_symbol(&dense_index, atomic_type_ref, sym_atomic_u32);
    resolved.bind_item_symbol(&dense_index, good_machine, symbol_good);

    let mut typed = build_typed_side_table(&syntax, 10);
    let atomic_data_type = typed
        .type_pool
        .intern(TypeKind::Data, sym_atomic_u32.raw(), 0, 0);
    let atomic_ref_type = typed
        .type_pool
        .intern(TypeKind::Reference, atomic_data_type.raw(), 0, 0);
    typed.bind_expression_type(
        dense_index.expression_slot(receiver_good).unwrap(),
        atomic_ref_type,
    );

    let prepared = prepare_syntax_side_table(&syntax, &dense_index, &resolved, &typed);
    assert!(
        prepared.is_ok(),
        "expected builtin AtomicU32::fetch_or to close cleanly, got {:?}",
        prepared.refusals()
    );
    let good_spec = prepared
        .find_monomorphic_specialization(symbol_good.raw())
        .expect("good_atomic registered");
    let call_local = prepared
        .local_expression_index(good_spec, dense_index.expression_slot(good_call).unwrap())
        .unwrap();
    assert_eq!(
        prepared.closed_call_target(good_spec, call_local),
        Some(PreparedCallTarget::Boundary { application_id: 0 })
    );

    // Negative twin: unknown method on AtomicU32 must fail closed with UnresolvedCallTarget.
    let mut bad_syntax = SyntaxTrees::new(SourceId(14));
    let bad_atomic_ref = bad_syntax
        .type_references
        .insert_named(Identifier::generated("AtomicU32"));
    let receiver_bad = name_reference(&mut bad_syntax);
    let bad_call = insert_call(
        &mut bad_syntax,
        TableCallExpression {
            receiver: receiver_bad,
            ..bare_call(Identifier::generated("not_an_atomic_op"))
        },
    );
    let bad_states = expression_body(&mut bad_syntax, "entry", bad_call);
    let bad_machine = bad_syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("bad_atomic"),
        states: bad_states,
        ..Default::default()
    }));
    let bad_dense = bad_syntax.dense_index();
    let mut bad_resolved = ResolvedSideTable::from_dense_index(&bad_dense);
    bad_resolved.bind_type_symbol(&bad_dense, bad_atomic_ref, sym_atomic_u32);
    bad_resolved.bind_item_symbol(&bad_dense, bad_machine, symbol_good);
    let mut bad_typed = build_typed_side_table(&bad_syntax, 10);
    let bad_atomic_type = bad_typed
        .type_pool
        .intern(TypeKind::Data, sym_atomic_u32.raw(), 0, 0);
    bad_typed.bind_expression_type(
        bad_dense.expression_slot(receiver_bad).unwrap(),
        bad_atomic_type,
    );
    let bad_prepared =
        prepare_syntax_side_table(&bad_syntax, &bad_dense, &bad_resolved, &bad_typed);
    assert!(
        bad_prepared
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::UnresolvedCallTarget),
        "unknown method on AtomicU32 must fail closed with UnresolvedCallTarget"
    );
}

#[test]
fn float_constant_rounds_the_anonymous_expression_once() {
    use syntax_trees::FloatSpelling;

    let fold = |format, big: &str, small: &str| {
        let mut syntax = SyntaxTrees::new(SourceId(0));
        let large = syntax
            .expressions
            .insert(ExpressionNode::Float(FloatSpelling::generated(big)));
        let unit = syntax
            .expressions
            .insert(ExpressionNode::Float(FloatSpelling::generated(small)));
        let sum = exact_binary(&mut syntax, large, BinaryOperator::Add, unit);
        let other = syntax
            .expressions
            .insert(ExpressionNode::Float(FloatSpelling::generated(big)));
        let result = exact_binary(&mut syntax, sum, BinaryOperator::Subtract, other);
        let item = push_constant(&mut syntax, "OFFSET", result);
        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        resolved.bind_item_symbol(&dense, item, SymbolId::from_zero_based(1));
        let mut typed = build_typed_side_table(&syntax, 4);
        typed.bind_expression_type(dense.expression_slot(result).unwrap(), format);
        let prepared = prepare_syntax_side_table(&syntax, &dense, &resolved, &typed);
        prepared.symbol_const_value(SymbolId::from_zero_based(1).raw())
    };
    // Rounding either sum before subtraction loses the unit.
    for (format, big) in [
        (TypeId::F32, "16777216.0"),
        (TypeId::F64, "9007199254740992.0"),
    ] {
        assert_eq!(
            fold(format, big, "1.0"),
            Some(PreparedConstValue::FloatBits(1.0f64.to_bits()))
        );
    }
    assert_eq!(
        fold(TypeId::F32, "1.0", "0.1"),
        Some(PreparedConstValue::FloatBits(f64::from(0.1f32).to_bits()))
    );
}

#[test]
fn side_table_const_division_accepts_exact_untyped_quotient_and_refuses_fractional_intermediate() {
    let build_const_div = |numerator: i64, denominator: i64| {
        let mut syntax = SyntaxTrees::new(SourceId(0));
        let left_operand = integer(&mut syntax, numerator);
        let right_operand = integer(&mut syntax, denominator);
        let div_expression = exact_binary(
            &mut syntax,
            left_operand,
            BinaryOperator::Divide,
            right_operand,
        );
        let two = integer(&mut syntax, 2);
        let mul_expression =
            exact_binary(&mut syntax, div_expression, BinaryOperator::Multiply, two);
        let const_item = push_constant(&mut syntax, "X", mul_expression);
        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let sym_x = SymbolId::from_zero_based(1);
        resolved.bind_item_symbol(&dense, const_item, sym_x);
        let typed = build_typed_side_table(&syntax, 4);
        let prepared = prepare_syntax_side_table(&syntax, &dense, &resolved, &typed);
        let mul_slot = dense.expression_slot(mul_expression).unwrap();
        let folded = prepared
            .expression_const_id(mul_slot)
            .and_then(|id| prepared.const_value(id));
        (prepared, folded)
    };

    // Positive twin: `(6 / 2) * 2` has an exact integer quotient (6 % 2 == 0) -> folds to 6.
    let (exact_prepared, folded_exact) = build_const_div(6, 2);
    assert!(
        exact_prepared.is_ok(),
        "exact untyped division `(6 / 2) * 2` must fold cleanly: {:?}",
        exact_prepared.refusals()
    );
    assert_eq!(folded_exact, Some(PreparedConstValue::Uint(6)));

    // Negative twin: `(5 / 2) * 2` has a fractional intermediate (5 % 2 != 0) -> must refuse.
    let (frac_prepared, _) = build_const_div(5, 2);
    assert!(
        frac_prepared
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::NonConstExpression),
        "untyped division with fractional intermediate `(5 / 2) * 2` must fail closed: {:?}",
        frac_prepared.refusals()
    );
}

#[test]
fn implicit_integer_landing_checks_intermediate_steps_outside_const_initializers() {
    use BinaryOperator::{Add, Divide, Multiply};
    use prepared_source::side_table::PreparedSideTable;

    for (values, operators, destination, expected) in [
        ([5, 2, 2], [Divide, Multiply], TypeId::U8, None),
        ([6, 2, 2], [Divide, Multiply], TypeId::U8, Some(6)),
        ([260, 97, 98], [Add, Add], TypeId::U32, Some(455)),
        ([250, 6, 1], [Add, Add], TypeId::U8, None),
    ] {
        let mut syntax = SyntaxTrees::new(SourceId(0));
        let [first, second, third] = values.map(|value| integer(&mut syntax, value));
        let intermediate = exact_binary(&mut syntax, first, operators[0], second);
        let expression = exact_binary(&mut syntax, intermediate, operators[1], third);
        let dense = syntax.dense_index();
        let resolved = ResolvedSideTable::from_dense_index(&dense);
        let mut typed = build_typed_side_table(&syntax, 0);
        for operand in [first, second, third, intermediate] {
            typed
                .bind_expression_type(dense.expression_slot(operand).unwrap(), TypeId::UNTYPED_INT);
        }
        let expression_slot = dense.expression_slot(expression).unwrap();
        typed.bind_expression_type(expression_slot, destination);
        typed.record_coercion(CoercionEntry {
            expression_slot,
            kind: CoercionKind::UntypedIntMaterialize,
            source_type: TypeId::UNTYPED_INT,
            target_type: destination,
        });
        let index = super::DeclarationIndex::build(&syntax, &dense, &resolved, &typed);
        let inputs = super::IndexedPreparationInputs {
            syntax: &syntax,
            dense_index: &dense,
            resolved: &resolved,
            typed: &typed,
            index: &index,
        };
        let mut prepared = PreparedSideTable::new();
        let folded = super::evaluate_const_expression(inputs, &mut prepared, expression, false, 0)
            .and_then(|id| prepared.const_value(id));
        assert_eq!(folded, expected.map(PreparedConstValue::Uint), "{values:?}");
        if expected.is_some() {
            assert!(prepared.is_ok(), "{:?}", prepared.refusals());
        } else if operators[0] == Add {
            assert_eq!(prepared.refusals().len(), 1);
            assert_eq!(
                prepared.refusals()[0].kind,
                PrepareRefusalKind::ConstOverflow
            );
        } else {
            assert_eq!(prepared.refusals().len(), 1);
            assert_eq!(
                prepared.refusals()[0].kind,
                PrepareRefusalKind::NonConstExpression
            );
            assert!(
                prepared
                    .refusal_detail(0)
                    .unwrap()
                    .contains("integral arithmetic at every step")
            );
        }
    }
}

#[test]
fn side_table_closes_atomic_once_callable_fields_evidence_args_and_partial_generics() {
    use super::is_builtin_atomic_method;
    use syntax_trees::expression::{EvidenceProjection, StaticMachineArgument};
    use syntax_trees::item::TypeParameter;

    // 1. Atomic `compare_exchange_once` / `try_exchange_once` close cleanly.
    assert!(is_builtin_atomic_method("compare_exchange_once"));
    assert!(is_builtin_atomic_method("try_exchange_once"));
    assert!(!is_builtin_atomic_method("not_an_atomic_op"));

    // 2. Indirect callable expression (`(s.step)(s.state)`) closes cleanly;
    //    non-callable expression fails closed with UnresolvedCallTarget.
    let build_indirect_call = |callee_is_callable: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(0));
        let callee_expression = name_reference(&mut syntax);
        let call_expression = insert_call(
            &mut syntax,
            TableCallExpression {
                callee: callee_expression,
                ..bare_call(Default::default())
            },
        );
        let states = expression_body(&mut syntax, "entry", call_expression);
        let main_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("main"),
            states,
            ..Default::default()
        }));
        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        resolved.bind_item_symbol(&dense, main_item, SymbolId::from_zero_based(1));
        let mut typed = build_typed_side_table(&syntax, 4);
        let callee_type = if callee_is_callable {
            typed.type_pool.intern(TypeKind::Machine, 0, 0, 0)
        } else {
            TypeId::U32
        };
        typed.bind_expression_type(
            dense.expression_slot(callee_expression).unwrap(),
            callee_type,
        );
        prepare_syntax_side_table(&syntax, &dense, &resolved, &typed)
    };
    assert!(
        build_indirect_call(true).is_ok(),
        "callable-typed expression call must close cleanly"
    );
    assert!(
        build_indirect_call(false)
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::UnresolvedCallTarget),
        "non-callable expression call must fail closed with UnresolvedCallTarget"
    );

    // 3. Evidence-projection static argument (`read_at::<held.count>(items)`) preserves arity,
    //    and partial explicit static arguments with inferred trailing parameter close cleanly,
    //    while excess explicit static arguments still fail closed with StaticArityMismatch.
    let build_generic_call = |explicit_arg_count: usize, use_evidence_projection: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(0));
        let param_a = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("T"),
            ..Default::default()
        });
        let _param_b = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("Context"),
            ..Default::default()
        });
        let parameter_count = if use_evidence_projection { 1 } else { 2 };
        let callee_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("helper"),
            type_parameters: HandleSpan::from_parts(param_a, parameter_count),
            ..Default::default()
        }));
        let callee_expression = name_reference(&mut syntax);
        let value_argument = integer(&mut syntax, 1);
        let value_arg_ref = syntax.expressions.append_expression_handle(value_argument);
        let args_span = HandleSpan::from_parts(value_arg_ref, 1);
        let machine_arguments: Vec<StaticMachineArgument> = if use_evidence_projection {
            vec![StaticMachineArgument {
                type_reference: Default::default(),
                path: std::sync::Arc::from([]),
                application: None,
                const_literal: None,
                evidence_projection: Some(EvidenceProjection {
                    term: Identifier::generated("held"),
                    member: Identifier::generated("count"),
                }),
            }]
        } else {
            (0..explicit_arg_count)
                .map(|_| StaticMachineArgument {
                    type_reference: Default::default(),
                    path: std::sync::Arc::from([Identifier::generated("u32")]),
                    application: None,
                    const_literal: None,
                    evidence_projection: None,
                })
                .collect()
        };
        let call_expression = insert_call(
            &mut syntax,
            TableCallExpression {
                callee: callee_expression,
                machine_arguments: machine_arguments.into(),
                arguments: args_span,
                ..bare_call(Default::default())
            },
        );
        let states = expression_body(&mut syntax, "entry", call_expression);
        let main_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("main"),
            states,
            ..Default::default()
        }));
        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let symbol_helper = SymbolId::from_zero_based(1);
        let symbol_main = SymbolId::from_zero_based(2);
        resolved.bind_item_symbol(&dense, callee_item, symbol_helper);
        resolved.bind_item_symbol(&dense, main_item, symbol_main);
        resolved.bind_expression_symbol(&dense, callee_expression, symbol_helper);
        let mut typed = build_typed_side_table(&syntax, 4);
        typed.set_builtin_operands(vec![(
            Identifier::generated("u32").source_span(),
            TypeId::U32,
        )]);
        prepare_syntax_side_table(&syntax, &dense, &resolved, &typed)
    };
    assert!(
        build_generic_call(1, true).is_ok(),
        "evidence-projection static argument must preserve arity"
    );
    assert!(
        build_generic_call(1, false).is_ok(),
        "partial explicit static arguments with inferred trailing parameter must close cleanly"
    );
    assert!(
        build_generic_call(3, false)
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::StaticArityMismatch),
        "excess explicit static arguments must fail closed with StaticArityMismatch"
    );
}

#[test]
fn prepares_build_facet_method_calls_and_refuses_unknown_build_facet_method() {
    let run_facet_call = |facet_name: &str, method_name: &str, installed: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let facet_data_item =
            syntax.push_root_item(Item::Data(syntax_trees::item::DataDefinition {
                name: Identifier::generated(facet_name),
                is_public: true,
                supply_mode: Default::default(),
                lifetime_parameters: Vec::new(),
                type_parameters: Default::default(),
                generic_instance: None,
                conformance_bounds: Vec::new(),
                properties: Default::default(),
                quotient: None,
                access_policy: None,
                requires_facts: Default::default(),
                members: Default::default(),
            }));
        let receiver_expression = name_reference(&mut syntax);
        let call_expression = insert_call(
            &mut syntax,
            TableCallExpression {
                receiver: receiver_expression,
                ..bare_call(Identifier::generated(method_name))
            },
        );
        let states = expression_body(&mut syntax, "build", call_expression);
        let main_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("build"),
            states,
            ..Default::default()
        }));

        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let symbol_facet = SymbolId::from_zero_based(1);
        let symbol_main = SymbolId::from_zero_based(2);
        resolved.bind_item_symbol(&dense, facet_data_item, symbol_facet);
        resolved.bind_item_symbol(&dense, main_item, symbol_main);

        let mut typed = build_typed_side_table(&syntax, 4);
        let facet_type = typed.type_pool.intern(
            TypeKind::Data,
            symbol_facet.raw(),
            0,
            typed_trees::side_table::TypeId::NONE,
        );
        let receiver_slot = dense.expression_slot(receiver_expression).unwrap();
        typed.bind_expression_type(receiver_slot, facet_type);
        if installed
            && let Some(method) = language_core::build_operations::BuildFacet::installed(facet_name)
                .and_then(|facet| facet.method(method_name))
        {
            typed.record_build_method(dense.expression_slot(call_expression).unwrap(), method);
        }

        prepare_syntax_side_table(&syntax, &dense, &resolved, &typed)
    };

    assert!(
        run_facet_call("BuildLog", "write_line", true).is_ok(),
        "BuildLog::write_line facet method must prepare cleanly"
    );
    assert!(
        run_facet_call("BuildTests", "group", false)
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::UnresolvedCallTarget),
        "a same-named user record cannot register tests"
    );
    assert!(
        run_facet_call("BuildTests", "group", true).is_ok(),
        "BuildTests::group facet method must prepare cleanly"
    );
    assert!(
        run_facet_call("BuildDeclarations", "entry", true).is_ok(),
        "BuildDeclarations::entry facet method must prepare cleanly"
    );
    assert!(
        run_facet_call("BuildLog", "nonexistent", true)
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::UnresolvedCallTarget),
        "unknown BuildLog method must fail closed with UnresolvedCallTarget"
    );
    assert!(
        run_facet_call("OrdinaryData", "write_line", true)
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::UnresolvedCallTarget),
        "ordinary non-facet Data receiver must still fail closed with UnresolvedCallTarget"
    );
}

fn layout_query(
    syntax: &mut SyntaxTrees,
    query: &str,
    name: &str,
    type_reference: syntax_trees::types::TypeReferenceHandle,
) -> ExpressionHandle {
    insert_call(
        syntax,
        TableCallExpression {
            machine_arguments: std::sync::Arc::from([StaticMachineArgument {
                type_reference,
                path: if type_reference.is_valid() {
                    std::sync::Arc::from([])
                } else {
                    std::sync::Arc::from([Identifier::generated(name)])
                },
                application: None,
                const_literal: None,
                evidence_projection: None,
            }]),
            ..bare_call(Identifier::generated(query))
        },
    )
}

#[test]
fn preparation_requires_a_layout_route_and_one_type_operand() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let direct = layout_query(&mut syntax, "size_of", "u24", Default::default());
    let ExpressionNode::Call(mut duplicate) = syntax.expressions.expression(direct).clone() else {
        unreachable!()
    };
    let argument = duplicate.machine_arguments[0].clone();
    duplicate
        .update(|call| call.machine_arguments = std::sync::Arc::from([argument.clone(), argument]));
    let extra = syntax
        .expressions
        .insert_spanned(ExpressionNode::Call(duplicate), Default::default());
    let items = [direct, extra].map(|initializer| {
        syntax.push_root_item(Item::Const(
            ConstSyntax {
                name: Identifier::generated(if initializer == direct {
                    "ORDINARY"
                } else {
                    "EXTRA"
                }),
                initializer,
                ..Default::default()
            }
            .into(),
        ))
    });
    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    for (index, item) in items.into_iter().enumerate() {
        resolved.bind_item_symbol(&dense, item, SymbolId::from_zero_based(index + 1));
    }
    resolved.record_call_route(
        &dense,
        extra,
        CallRoute {
            kind: CallRouteKind::DataLayout(DataLayoutQueryKind::Size),
            operation: 0,
        },
    );
    let typed = build_typed_side_table(&syntax, 3);
    let prepared = prepare_syntax_side_table(&syntax, &dense, &resolved, &typed);
    for kind in [
        PrepareRefusalKind::NonConstExpression,
        PrepareRefusalKind::StaticArityMismatch,
    ] {
        assert!(
            prepared.refusals().iter().any(|r| r.kind == kind),
            "{:?}",
            prepared.refusals()
        );
    }
}

#[test]
fn layout_queries_distinguish_extent_from_alignment_for_named_and_typed_operands() {
    for (name, bits, size, alignment) in [
        ("Unit", 0, 0, 1),
        ("bool1", 1, 1, 1),
        ("bool24", 24, 3, 4),
        ("bool128", 128, 16, 8),
        ("bool4096", 4096, 512, 8),
        ("u1", 1, 1, 1),
        ("u24", 24, 3, 4),
        ("i33", 33, 5, 8),
        ("u128", 128, 16, 8),
        ("i4096", 4096, 512, 8),
    ] {
        for (query, expected) in [("size_of", size), ("align_of", alignment)] {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let reference = syntax.type_references.insert_unit();
            let mut items = Vec::new();
            let mut queries = Vec::new();
            for (label, operand) in [("NAMED", Default::default()), ("TYPED", reference)] {
                let initializer = layout_query(&mut syntax, query, name, operand);
                queries.push(initializer);
                items.push(push_constant(&mut syntax, label, initializer));
            }
            let dense = syntax.dense_index();
            let mut resolved = ResolvedSideTable::from_dense_index(&dense);
            for &initializer in &queries {
                resolved.record_call_route(
                    &dense,
                    initializer,
                    CallRoute {
                        kind: CallRouteKind::DataLayout(
                            DataLayoutQueryKind::from_target_name(query).unwrap(),
                        ),
                        operation: 0,
                    },
                );
            }
            let symbols = [SymbolId::from_zero_based(1), SymbolId::from_zero_based(2)];
            for (item, symbol) in items.into_iter().zip(symbols) {
                resolved.bind_item_symbol(&dense, item, symbol);
            }
            let mut typed = build_typed_side_table(&syntax, 3);
            let value_type = if bits == 0 {
                TypeId::UNIT
            } else if name.starts_with("bool") {
                typed.type_pool.intern_boolean(u64::from(bits)).unwrap()
            } else {
                typed.type_pool.intern(
                    TypeKind::Int,
                    u32::from(name.starts_with('i')),
                    bits,
                    TypeId::NONE,
                )
            };
            typed.record_applied_call_argument(
                dense.expression_slot(queries[0]).unwrap(),
                0,
                value_type,
            );
            typed.bind_type_reference_type(
                dense.type_reference_slot(reference).unwrap(),
                value_type,
            );
            let prepared = prepare_syntax_side_table(&syntax, &dense, &resolved, &typed);
            for symbol in symbols {
                let id = prepared.symbol_const_id(symbol.raw()).unwrap();
                assert_eq!(
                    prepared.const_value(id),
                    Some(PreparedConstValue::Uint(expected)),
                    "{query}::<{name}>()"
                );
            }
        }
    }
}

#[test]
fn layout_of_a_boolean_constant_uses_the_carrier_row() {
    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts::default());
    let flag = typed.type_pool.intern_const_bool(true);
    let geometry = super::layout_queries::primitive(
        &typed,
        flag,
        layout_planning::standalone_integer_geometry,
    )
    .unwrap();
    assert_eq!((geometry.byte_size, geometry.byte_alignment), (1, 1));
}

#[test]
fn boolean_fields_use_field_alignment_and_never_truncate_widths() {
    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts::default());
    let flag = typed.type_pool.intern_boolean(128).unwrap();
    let field =
        super::layout_queries::primitive(&typed, flag, layout_planning::field_integer_geometry)
            .unwrap();
    assert_eq!((field.byte_size, field.byte_alignment), (16, 16));
    for width in [4097, 65536 + 8, (1 << 32) + 8, u64::MAX] {
        let flag = typed.type_pool.intern_boolean(width).unwrap();
        assert!(
            super::layout_queries::primitive(
                &typed,
                flag,
                layout_planning::standalone_integer_geometry
            )
            .is_none()
        );
    }
}

#[test]
fn evaluates_const_layout_queries_and_refuses_non_const_runtime_call() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // const BYTE_PLUS_ONE = size_of::<u8>() + 1;
    let size_u8_call = layout_query(&mut syntax, "size_of", "u8", Default::default());
    let lit_one = integer(&mut syntax, 1);
    let add_u8 = exact_binary(&mut syntax, size_u8_call, BinaryOperator::Add, lit_one);
    let const_u8_item = push_constant(&mut syntax, "BYTE_PLUS_ONE", add_u8);

    // const MAIN_PLUS_ONE = size_of::<Main>() + 1; (deferred target-layout query)
    let size_main_call = layout_query(&mut syntax, "size_of", "Main", Default::default());
    let lit_one_b = integer(&mut syntax, 1);
    let add_main = exact_binary(&mut syntax, size_main_call, BinaryOperator::Add, lit_one_b);
    let const_main_item = push_constant(&mut syntax, "MAIN_PLUS_ONE", add_main);

    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    let sym_u8 = SymbolId::from_zero_based(1);
    let symbol_main = SymbolId::from_zero_based(2);
    for initializer in [size_u8_call, size_main_call] {
        resolved.record_call_route(
            &dense,
            initializer,
            CallRoute {
                kind: CallRouteKind::DataLayout(DataLayoutQueryKind::Size),
                operation: 0,
            },
        );
    }
    resolved.bind_item_symbol(&dense, const_u8_item, sym_u8);
    resolved.bind_item_symbol(&dense, const_main_item, symbol_main);
    let mut typed = build_typed_side_table(&syntax, 4);
    typed.record_applied_call_argument(dense.expression_slot(size_u8_call).unwrap(), 0, TypeId::U8);

    let prepared = prepare_syntax_side_table(&syntax, &dense, &resolved, &typed);
    assert!(
        prepared.is_ok(),
        "const layout queries should prepare cleanly, got: {:?}",
        prepared.refusals()
    );
    let u8_const_id = prepared.symbol_const_id(sym_u8.raw()).unwrap();
    assert_eq!(
        prepared.const_value(u8_const_id),
        Some(PreparedConstValue::Uint(2))
    );
    assert!(prepared.symbol_const_id(symbol_main.raw()).is_some());

    // Negative twin: ordinary runtime call in const initializer must still fail closed.
    let mut bad_syntax = SyntaxTrees::new(SourceId(1));
    let bad_call = insert_call(
        &mut bad_syntax,
        bare_call(Identifier::generated("runtime_fn")),
    );
    let bad_const = push_constant(&mut bad_syntax, "BAD", bad_call);
    let bad_dense = bad_syntax.dense_index();
    let mut bad_resolved = ResolvedSideTable::from_dense_index(&bad_dense);
    bad_resolved.bind_item_symbol(&bad_dense, bad_const, SymbolId::from_zero_based(1));
    let bad_typed = build_typed_side_table(&bad_syntax, 2);
    let bad_prepared =
        prepare_syntax_side_table(&bad_syntax, &bad_dense, &bad_resolved, &bad_typed);
    assert!(
        bad_prepared
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::NonConstExpression),
        "runtime call in const initializer must fail closed with NonConstExpression"
    );
}

#[test]
fn validates_conformance_implementation_binder_bounds() {
    let build_and_prepare = |supplied_reader_alias: &str| {
        let mut syntax = SyntaxTrees::new(SourceId(1));

        // trait Reading {}
        let reading_trait =
            syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
                is_boundary: false,
                is_public: false,
                name: Identifier::generated("Reading"),
                lifetime_parameters: Vec::new(),
                type_parameters: Default::default(),
                conformance_bounds: Vec::new(),
                parents: Default::default(),
                requires: Default::default(),
                machines: Default::default(),
                fields: Default::default(),
                requires_facts: Default::default(),
                refines: None,
                refinement_clauses: Vec::new(),
            }));
        // trait Loose {}
        let loose_trait = syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
            is_boundary: false,
            is_public: false,
            name: Identifier::generated("Loose"),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            conformance_bounds: Vec::new(),
            parents: Default::default(),
            requires: Default::default(),
            machines: Default::default(),
            fields: Default::default(),
            requires_facts: Default::default(),
            refines: None,
            refinement_clauses: Vec::new(),
        }));
        // Seven satisfies Reading {}
        let seven_conf =
            syntax.push_root_item(Item::Conformance(syntax_trees::item::ConformanceItem {
                trait_name: Identifier::generated("Reading"),
                alias: Some(Identifier::generated("Seven")),
                ..Default::default()
            }));
        // Other satisfies Loose {}
        let other_conf =
            syntax.push_root_item(Item::Conformance(syntax_trees::item::ConformanceItem {
                trait_name: Identifier::generated("Loose"),
                alias: Some(Identifier::generated("Other")),
                ..Default::default()
            }));
        // trait Carrier<Mark, const Reader: Reading, Tag> {}
        let mark_parameter = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("Mark"),
            kind: syntax_trees::item::TypeParameterKind::Type,
            bounds: Default::default(),
        });
        let _reader_param = syntax.items.append_type_parameter(TypeParameter {
            name: argument_identifier("Reader"),
            kind: syntax_trees::item::TypeParameterKind::Implementation,
            bounds: Default::default(),
        });
        let _tag_param = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("Tag"),
            kind: syntax_trees::item::TypeParameterKind::Type,
            bounds: Default::default(),
        });
        let carrier_parameters = HandleSpan::from_parts(mark_parameter, 3);
        let carrier_trait =
            syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
                is_boundary: false,
                is_public: false,
                name: Identifier::generated("Carrier"),
                lifetime_parameters: Vec::new(),
                type_parameters: carrier_parameters,
                conformance_bounds: vec![syntax_trees::item::GenericConformanceBound {
                    binder: Identifier::generated("Reader"),
                    trait_name: Identifier::generated("Reading"),
                    lifetime_arguments: Vec::new(),
                    arguments: Default::default(),
                }],
                parents: Default::default(),
                requires: Default::default(),
                machines: Default::default(),
                fields: Default::default(),
                requires_facts: Default::default(),
                refines: None,
                refinement_clauses: Vec::new(),
            }));
        // Chosen satisfies Carrier<u64, <supplied_reader_alias>, i32> {}
        let mark_argument =
            syntax
                .type_references
                .insert(syntax_trees::types::TypeReferenceNode::Named(
                    Identifier::generated("u64"),
                ));
        let reader_argument =
            syntax
                .type_references
                .insert(syntax_trees::types::TypeReferenceNode::Named(
                    Identifier::generated(supplied_reader_alias),
                ));
        let tag_argument =
            syntax
                .type_references
                .insert(syntax_trees::types::TypeReferenceNode::Named(
                    Identifier::generated("i32"),
                ));
        let trait_arguments = syntax.type_references.insert_type_reference_handles([
            mark_argument,
            reader_argument,
            tag_argument,
        ]);
        let chosen_conf =
            syntax.push_root_item(Item::Conformance(syntax_trees::item::ConformanceItem {
                trait_name: Identifier::generated("Carrier"),
                trait_arguments,
                alias: Some(Identifier::generated("Chosen")),
                ..Default::default()
            }));

        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        for (ordinal, item) in [
            reading_trait,
            loose_trait,
            seven_conf,
            other_conf,
            carrier_trait,
            chosen_conf,
        ]
        .into_iter()
        .enumerate()
        {
            resolved.bind_item_symbol(&dense, item, SymbolId::from_zero_based(ordinal + 1));
        }
        let reading = resolved.item_symbol(&dense, reading_trait).unwrap();
        let loose = resolved.item_symbol(&dense, loose_trait).unwrap();
        let carrier = resolved.item_symbol(&dense, carrier_trait).unwrap();
        let seven = resolved.item_symbol(&dense, seven_conf).unwrap();
        let other = resolved.item_symbol(&dense, other_conf).unwrap();
        let chosen = resolved.item_symbol(&dense, chosen_conf).unwrap();
        let reader = SymbolId::from_zero_based(7);
        resolved
            .conformance_traits
            .extend([(seven, reading), (other, loose), (chosen, carrier)]);
        resolved
            .parameter_symbols
            .push((argument_identifier("Reader").source_span(), reader));
        resolved.parameter_bounds.push((reader, reading));
        resolved.bind_type_symbol(
            &dense,
            reader_argument,
            match supplied_reader_alias {
                "Seven" => seven,
                "Other" => other,
                _ => unreachable!(),
            },
        );
        let typed = build_typed_side_table(&syntax, 8);
        prepare_syntax_side_table(&syntax, &dense, &resolved, &typed)
    };

    let positive = build_and_prepare("Seven");
    assert!(
        positive.is_ok(),
        "conformance passing `Seven satisfies Reading` must prepare cleanly, got: {:?}",
        positive.refusals()
    );

    let negative = build_and_prepare("Other");
    assert!(
        negative
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::ConformanceMismatch),
        "conformance passing `Other satisfies Loose` for `Reading` must fail closed with ConformanceMismatch"
    );
}

#[test]
fn validates_nominal_machine_parameter_satisfies_contract() {
    let build_and_prepare = |supplied_callback: &str| {
        let mut syntax = SyntaxTrees::new(SourceId(1));

        // machine bump() satisfies StepContract::step {}
        let signature = syntax
            .items
            .insert_state_signature(&syntax_trees::item::StateSignature {
                name: Identifier::generated("step"),
                ..Default::default()
            });
        let signature_slot = syntax.items.append_state_signature_handle(signature);
        let contract_item =
            syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
                is_boundary: false,
                is_public: false,
                name: Identifier::generated("StepContract"),
                lifetime_parameters: Vec::new(),
                type_parameters: Default::default(),
                conformance_bounds: Vec::new(),
                parents: Default::default(),
                requires: Default::default(),
                machines: HandleSpan::from_parts(signature_slot, 1),
                fields: Default::default(),
                requires_facts: Default::default(),
                refines: None,
                refinement_clauses: Vec::new(),
            }));
        let bump_satisfies_handle =
            syntax
                .items
                .append_satisfies_clause(syntax_trees::item::SatisfiesClause {
                    trait_name: Identifier::generated("StepContract"),
                    requirement: Some(Identifier::generated("step")),
                    ..Default::default()
                });
        let bump_satisfies = HandleSpan::from_parts(bump_satisfies_handle, 1);
        let bump_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("bump"),
            satisfies: bump_satisfies,
            ..Default::default()
        }));

        // machine noise() {} (no `satisfies StepContract::step`)
        let noise_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("noise"),
            ..Default::default()
        }));

        // machine walk<const Step: StepContract::step>() {}
        let req_path = syntax.items.insert_identifier_path_members([
            Identifier::generated("StepContract"),
            Identifier::generated("step"),
        ]);
        let walk_param_handle = syntax.items.append_type_parameter(TypeParameter {
            name: argument_identifier("Step"),
            kind: syntax_trees::item::TypeParameterKind::Machine {
                contract: Some(syntax_trees::item::MachineParameterContract::Nominal {
                    requirement: req_path,
                    trait_arguments: Default::default(),
                }),
            },
            bounds: Default::default(),
        });
        let walk_parameters = HandleSpan::from_parts(walk_param_handle, 1);
        let walk_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("walk"),
            type_parameters: walk_parameters,
            ..Default::default()
        }));

        // machine main() { walk::<supplied_callback>(); }
        let call_expression = insert_call(
            &mut syntax,
            TableCallExpression {
                machine_arguments: std::sync::Arc::from([static_argument(supplied_callback)]),
                ..bare_call(Identifier::generated("walk"))
            },
        );
        let states = expression_body(&mut syntax, "main", call_expression);
        let main_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("main"),
            states,
            ..Default::default()
        }));

        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let symbol_bump = SymbolId::from_zero_based(1);
        let symbol_noise = SymbolId::from_zero_based(2);
        let symbol_walk = SymbolId::from_zero_based(3);
        let symbol_main = SymbolId::from_zero_based(4);
        let contract = SymbolId::from_zero_based(5);
        let member = SymbolId::from_zero_based(6);
        let parameter = SymbolId::from_zero_based(7);
        resolved.bind_item_symbol(&dense, contract_item, contract);
        resolved.trait_members.push((member, contract, 0));
        resolved
            .parameter_symbols
            .push((argument_identifier("Step").source_span(), parameter));
        resolved.nominal_contracts.push((parameter, member));
        resolved.satisfied_traits.push((
            syntax.items.satisfies_clauses(bump_satisfies)[0]
                .trait_name
                .source_span(),
            contract,
        ));
        resolved.bind_item_symbol(&dense, bump_item, symbol_bump);
        resolved.bind_item_symbol(&dense, noise_item, symbol_noise);
        resolved.bind_item_symbol(&dense, walk_item, symbol_walk);
        resolved.bind_item_symbol(&dense, main_item, symbol_main);
        resolved.bind_expression_symbol(&dense, call_expression, symbol_walk);
        let callback = match supplied_callback {
            "bump" => symbol_bump,
            "noise" => symbol_noise,
            _ => unreachable!(),
        };
        assert!(resolved.bind_static_descriptor(
            argument_identifier(supplied_callback).source_span(),
            StaticDescriptor::Machine(callback)
        ));

        let typed = build_typed_side_table(&syntax, 8);
        prepare_syntax_side_table(&syntax, &dense, &resolved, &typed)
    };

    let positive = build_and_prepare("bump");
    assert!(
        positive.is_ok(),
        "nominal callback `bump` with `satisfies StepContract::step` must prepare cleanly, got: {:?}",
        positive.refusals()
    );

    let negative = build_and_prepare("noise");
    assert!(
        negative
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::BinderContract),
        "nominal callback `noise` without `satisfies StepContract::step` must fail closed with BinderContract"
    );
}

#[test]
fn infers_trailing_borrowed_context_type_argument_and_refuses_arity_overflow() {
    let build_and_prepare = |extra_static_arg: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));

        // data Subject {}; data Counts {};
        let subject_item = syntax.push_root_item(Item::Data(syntax_trees::item::DataDefinition {
            name: Identifier::generated("Subject"),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: Default::default(),
            quotient: None,
            access_policy: None,
            requires_facts: Default::default(),
            members: Default::default(),
        }));
        let counts_item = syntax.push_root_item(Item::Data(syntax_trees::item::DataDefinition {
            name: Identifier::generated("Counts"),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: Default::default(),
            quotient: None,
            access_policy: None,
            requires_facts: Default::default(),
            members: Default::default(),
        }));

        // machine inspect_record_fields<T, const Visitor, Context>(context: @mutable Context) {}
        let tp_t = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("T"),
            kind: syntax_trees::item::TypeParameterKind::Type,
            bounds: Default::default(),
        });
        let _tp_visitor = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("Visitor"),
            kind: syntax_trees::item::TypeParameterKind::Type,
            bounds: Default::default(),
        });
        let _tp_context = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("Context"),
            kind: syntax_trees::item::TypeParameterKind::Type,
            bounds: Default::default(),
        });
        let inspect_tparams = HandleSpan::from_parts(tp_t, 3);
        let ctx_inner = syntax
            .type_references
            .insert_named(Identifier::generated("Context"));
        let ctx_ref = syntax
            .type_references
            .insert_reference(ctx_inner, language_core::ReferenceAccess::Mutable);
        let parameter_handle =
            syntax
                .items
                .insert_state_parameter_node(syntax_trees::item::StateParameterNode {
                    name: Identifier::generated("context"),
                    type_reference: ctx_ref,
                    is_const: false,
                    is_mutable: false,
                    relevance: Default::default(),
                });
        let parameter_list = syntax.items.append_state_parameter_handle(parameter_handle);
        let inspect_state = syntax.items.insert_state(&State {
            name: Identifier::generated("inspect_record_fields"),
            parameters: HandleSpan::from_parts(parameter_list, 1),
            ..Default::default()
        });
        let inspect_state_list = syntax.items.append_state_handle(inspect_state);
        let inspect_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("inspect_record_fields"),
            type_parameters: inspect_tparams,
            states: HandleSpan::from_parts(inspect_state_list, 1),
            ..Default::default()
        }));

        // machine main() { inspect_record_fields::<Subject, describe>(ctx_ref_arg); }
        let argument_expression = name_reference(&mut syntax);
        let argument_list = syntax
            .expressions
            .append_expression_handle(argument_expression);
        let mut static_arguments = vec![static_argument("Subject"), static_argument("describe")];
        if extra_static_arg {
            static_arguments.push(static_argument("Counts"));
            static_arguments.push(static_argument("Counts"));
        }
        let call_expression = insert_call(
            &mut syntax,
            TableCallExpression {
                machine_arguments: static_arguments.into(),
                arguments: HandleSpan::from_parts(argument_list, 1),
                ..bare_call(Identifier::generated("inspect_record_fields"))
            },
        );
        let main_states = expression_body(&mut syntax, "main", call_expression);
        let main_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("main"),
            states: main_states,
            ..Default::default()
        }));

        let describe_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("describe"),
            ..Default::default()
        }));
        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let symbol_subject = SymbolId::from_zero_based(1);
        let symbol_counts = SymbolId::from_zero_based(2);
        let symbol_inspect = SymbolId::from_zero_based(3);
        let symbol_main = SymbolId::from_zero_based(4);
        resolved.bind_item_symbol(&dense, subject_item, symbol_subject);
        assert!(resolved.bind_static_descriptor(
            argument_identifier("Subject").source_span(),
            StaticDescriptor::Data(symbol_subject)
        ));
        assert!(resolved.bind_static_descriptor(
            argument_identifier("Counts").source_span(),
            StaticDescriptor::Data(symbol_counts)
        ));
        resolved.bind_item_symbol(&dense, counts_item, symbol_counts);
        resolved.bind_item_symbol(&dense, inspect_item, symbol_inspect);
        resolved.intrinsics.push((
            symbol_inspect,
            symbol_resolved_trees::side_table::IntrinsicDeclaration::InspectRecordFields,
        ));
        resolved.bind_item_symbol(&dense, main_item, symbol_main);
        resolved.bind_expression_symbol(&dense, call_expression, symbol_inspect);
        let symbol_describe = SymbolId::from_zero_based(5);
        resolved.bind_item_symbol(&dense, describe_item, symbol_describe);
        assert!(resolved.bind_static_descriptor(
            argument_identifier("describe").source_span(),
            StaticDescriptor::Machine(symbol_describe)
        ));

        let mut typed = build_typed_side_table(&syntax, 8);
        let subject_type = typed
            .type_pool
            .intern(TypeKind::Data, symbol_subject.raw(), 0, 0);
        let counts_type = typed
            .type_pool
            .intern(TypeKind::Data, symbol_counts.raw(), 0, 0);
        let ref_counts_type = typed
            .type_pool
            .intern(TypeKind::Reference, counts_type.raw(), 1, 0);
        typed.bind_item_type(dense.item_slot(subject_item).unwrap(), subject_type);
        typed.bind_item_type(dense.item_slot(counts_item).unwrap(), counts_type);
        typed.bind_expression_type(
            dense.expression_slot(argument_expression).unwrap(),
            ref_counts_type,
        );

        let prepared = prepare_syntax_side_table(&syntax, &dense, &resolved, &typed);
        (
            prepared,
            symbol_inspect,
            subject_type,
            counts_type,
            ref_counts_type,
        )
    };

    let (positive, symbol_inspect, subject_type, counts_type, ref_counts_type) =
        build_and_prepare(false);
    assert!(
        positive.is_ok(),
        "trailing `Context` inference from `@mutable Counts` must prepare cleanly, got: {:?}",
        positive.refusals()
    );
    let inspect_spec = positive
        .specs
        .iter()
        .enumerate()
        .find(|(_, entry)| entry.declaration_symbol_id == symbol_inspect.raw())
        .map(|(slot, _)| prepared_source::side_table::SpecId::from_zero_based(slot))
        .expect("specialized inspect_record_fields");
    let spec_arguments = positive.specialization_type_args(inspect_spec);
    assert_eq!(spec_arguments.len(), 3);
    assert_eq!(spec_arguments[0], subject_type.raw());
    assert_eq!(
        spec_arguments[2],
        counts_type.raw(),
        "inferred `Context` must peel `@mutable` to `Counts` (not `@mutable Counts` = {})",
        ref_counts_type.raw()
    );

    let (negative, _, _, _, _) = build_and_prepare(true);
    assert!(
        negative
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::StaticArityMismatch),
        "excess explicit static arguments must fail closed with StaticArityMismatch"
    );
}

#[test]
fn reflection_visitor_requires_clause_admits_matching_fields_and_refuses_excluded_field() {
    let build_and_prepare = |allow_bool_field: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));

        // data Subject { first: u64; second: bool; }
        let u64_ref = syntax
            .type_references
            .insert_named(Identifier::generated("u64"));
        let bool_ref = syntax
            .type_references
            .insert_named(Identifier::generated("bool"));
        let f0 = syntax
            .items
            .append_data_member(syntax_trees::item::DataMember::Field(
                syntax_trees::item::DataField {
                    name: Identifier::generated("first"),
                    type_reference: u64_ref,
                    ..Default::default()
                },
            ));
        let _f1 = syntax
            .items
            .append_data_member(syntax_trees::item::DataMember::Field(
                syntax_trees::item::DataField {
                    name: Identifier::generated("second"),
                    type_reference: bool_ref,
                    ..Default::default()
                },
            ));
        let subject_item = syntax.push_root_item(Item::Data(syntax_trees::item::DataDefinition {
            name: Identifier::generated("Subject"),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: Default::default(),
            quotient: None,
            access_policy: None,
            requires_facts: Default::default(),
            members: HandleSpan::from_parts(f0, 2),
        }));

        // machine describe<Kind>() requires Kind == u64 [|| Kind == bool]
        let kind_tp = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("Kind"),
            kind: syntax_trees::item::TypeParameterKind::Type,
            bounds: Default::default(),
        });
        let kind_m0 = syntax
            .expressions
            .append_identifier_path_member(Identifier::generated("Kind"));
        let u64_m0 = syntax
            .expressions
            .append_identifier_path_member(Identifier::generated("u64"));
        let kind_expr0 = syntax.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::from_parts(kind_m0, 1),
            application: None,
        });
        let u64_expr = syntax.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::from_parts(u64_m0, 1),
            application: None,
        });
        let eq_u64 = exact_binary(&mut syntax, kind_expr0, BinaryOperator::Equal, u64_expr);
        let req_expression = if allow_bool_field {
            let kind_m1 = syntax
                .expressions
                .append_identifier_path_member(Identifier::generated("Kind"));
            let bool_m1 = syntax
                .expressions
                .append_identifier_path_member(Identifier::generated("bool"));
            let kind_expr1 = syntax.expressions.insert(ExpressionNode::Name {
                members: HandleSpan::from_parts(kind_m1, 1),
                application: None,
            });
            let bool_expression = syntax.expressions.insert(ExpressionNode::Name {
                members: HandleSpan::from_parts(bool_m1, 1),
                application: None,
            });
            let eq_bool = exact_binary(
                &mut syntax,
                kind_expr1,
                BinaryOperator::Equal,
                bool_expression,
            );
            exact_binary(&mut syntax, eq_u64, BinaryOperator::Or, eq_bool)
        } else {
            eq_u64
        };
        let fact_h = syntax
            .items
            .append_proof_fact(ProofFact::Expression(req_expression));
        let contract_h =
            syntax
                .items
                .append_capability_contract(syntax_trees::item::CapabilityContract {
                    kind: syntax_trees::item::CapabilityContractKind::Requires,
                    facts: HandleSpan::from_parts(fact_h, 1),
                    ..Default::default()
                });
        let describe_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("describe"),
            type_parameters: HandleSpan::from_parts(kind_tp, 1),
            contracts: HandleSpan::from_parts(contract_h, 1),
            ..Default::default()
        }));

        // machine inspect_record_fields<T, Visitor, Context>(ctx: @mutable Context) {}
        let tp_t = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("T"),
            kind: syntax_trees::item::TypeParameterKind::Type,
            bounds: Default::default(),
        });
        let _tp_v = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("Visitor"),
            kind: syntax_trees::item::TypeParameterKind::Type,
            bounds: Default::default(),
        });
        let _tp_c = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("Context"),
            kind: syntax_trees::item::TypeParameterKind::Type,
            bounds: Default::default(),
        });
        let ctx_inner = syntax
            .type_references
            .insert_named(Identifier::generated("Context"));
        let ctx_ref = syntax
            .type_references
            .insert_reference(ctx_inner, language_core::ReferenceAccess::Mutable);
        let p0 = syntax
            .items
            .insert_state_parameter_node(syntax_trees::item::StateParameterNode {
                name: Identifier::generated("context"),
                type_reference: ctx_ref,
                is_const: false,
                is_mutable: false,
                relevance: Default::default(),
            });
        let p0_list = syntax.items.append_state_parameter_handle(p0);
        let inspect_state = syntax.items.insert_state(&State {
            name: Identifier::generated("inspect_record_fields"),
            parameters: HandleSpan::from_parts(p0_list, 1),
            ..Default::default()
        });
        let inspect_state_h = syntax.items.append_state_handle(inspect_state);
        let inspect_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("inspect_record_fields"),
            type_parameters: HandleSpan::from_parts(tp_t, 3),
            states: HandleSpan::from_parts(inspect_state_h, 1),
            ..Default::default()
        }));

        let argument_expression = name_reference(&mut syntax);
        let argument_list = syntax
            .expressions
            .append_expression_handle(argument_expression);
        let call_expression = insert_call(
            &mut syntax,
            TableCallExpression {
                machine_arguments: std::sync::Arc::from([
                    static_argument("Subject"),
                    static_argument("describe"),
                ]),
                arguments: HandleSpan::from_parts(argument_list, 1),
                ..bare_call(Identifier::generated("inspect_record_fields"))
            },
        );
        let main_states = expression_body(&mut syntax, "main", call_expression);
        let main_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("main"),
            states: main_states,
            ..Default::default()
        }));

        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let symbol_subject = SymbolId::from_zero_based(1);
        let symbol_describe = SymbolId::from_zero_based(2);
        let symbol_inspect = SymbolId::from_zero_based(3);
        let symbol_main = SymbolId::from_zero_based(4);
        resolved.bind_item_symbol(&dense, subject_item, symbol_subject);
        assert!(resolved.bind_static_descriptor(
            argument_identifier("Subject").source_span(),
            StaticDescriptor::Data(symbol_subject)
        ));
        resolved.bind_item_symbol(&dense, describe_item, symbol_describe);
        resolved.bind_item_symbol(&dense, inspect_item, symbol_inspect);
        resolved.intrinsics.push((
            symbol_inspect,
            symbol_resolved_trees::side_table::IntrinsicDeclaration::InspectRecordFields,
        ));
        resolved.bind_item_symbol(&dense, main_item, symbol_main);
        resolved.bind_expression_symbol(&dense, call_expression, symbol_inspect);
        assert!(resolved.bind_static_descriptor(
            argument_identifier("describe").source_span(),
            StaticDescriptor::Machine(symbol_describe)
        ));

        let mut typed = build_typed_side_table(&syntax, 8);
        let subject_type = typed
            .type_pool
            .intern(TypeKind::Data, symbol_subject.raw(), 0, 0);
        let ref_u64 = typed
            .type_pool
            .intern(TypeKind::Reference, TypeId::U64.raw(), 1, 0);
        typed.bind_item_type(dense.item_slot(subject_item).unwrap(), subject_type);
        typed.bind_expression_type(dense.expression_slot(argument_expression).unwrap(), ref_u64);

        prepare_syntax_side_table(&syntax, &dense, &resolved, &typed)
    };

    let positive = build_and_prepare(true);
    assert!(
        positive.is_ok(),
        "visitor covering all subject field types must prepare cleanly, got: {:?}",
        positive.refusals()
    );

    let negative = build_and_prepare(false);
    assert!(
        negative
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::BinderContract),
        "visitor excluding Subject.second: bool8 must fail closed with BinderContract"
    );
}

#[test]
fn encodes_composite_array_and_record_const_spec_args_and_refuses_conformance_mismatch() {
    use prepared_source::side_table::decode_spec_const_value;

    let run_case =
        |supplied_offset: i64| {
            let mut syntax = SyntaxTrees::new(SourceId(1));

            // trait Reading<const Required: [u64; 2]> {}
            let u64_ref = syntax
                .type_references
                .insert_named(Identifier::generated("u64"));
            let arr_ref = syntax.type_references.insert_fixed_array(u64_ref, 2usize);
            let trait_tp = syntax.items.append_type_parameter(TypeParameter {
                name: Identifier::generated("Required"),
                kind: syntax_trees::item::TypeParameterKind::Const {
                    type_reference: arr_ref,
                },
                bounds: Default::default(),
            });
            let trait_item =
                syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
                    is_boundary: false,
                    is_public: false,
                    name: Identifier::generated("Reading"),
                    lifetime_parameters: Vec::new(),
                    type_parameters: HandleSpan::from_parts(trait_tp, 1),
                    conformance_bounds: Vec::new(),
                    parents: Default::default(),
                    requires: Default::default(),
                    machines: Default::default(),
                    fields: Default::default(),
                    requires_facts: Default::default(),
                    refines: None,
                    refinement_clauses: Vec::new(),
                }));

            // Selected<const Setting: [u64; 2]> satisfies Reading<Setting> {}
            let conf_tp = syntax.items.append_type_parameter(TypeParameter {
                name: Identifier::generated("Setting"),
                kind: syntax_trees::item::TypeParameterKind::Const {
                    type_reference: arr_ref,
                },
                bounds: Default::default(),
            });
            let setting_ref = syntax
                .type_references
                .insert_named(Identifier::generated("Setting"));
            let conf_trait_argument = syntax
                .type_references
                .append_type_reference_handle(setting_ref);
            let conf_item = syntax.push_root_item(Item::Conformance(ConformanceItem {
                alias: Some(Identifier::generated("Selected")),
                trait_name: Identifier::generated("Reading"),
                trait_arguments: HandleSpan::from_parts(conf_trait_argument, 1),
                type_parameters: HandleSpan::from_parts(conf_tp, 1),
                ..Default::default()
            }));

            // machine selected<const Required: [u64; 2], const Implementation: Reading<Required>>() {}
            let sel_tp0 = syntax.items.append_type_parameter(TypeParameter {
                name: Identifier::generated("Required"),
                kind: syntax_trees::item::TypeParameterKind::Const {
                    type_reference: arr_ref,
                },
                bounds: Default::default(),
            });
            let req_named = syntax
                .type_references
                .insert_named(Identifier::generated("Required"));
            let req_arg_h = syntax
                .type_references
                .append_type_reference_handle(req_named);
            let reading_req =
                syntax
                    .type_references
                    .insert(syntax_trees::types::TypeReferenceNode::Generic {
                        base_name: Identifier::generated("Reading"),
                        lifetime_arguments: Vec::new(),
                        arguments: HandleSpan::from_parts(req_arg_h, 1),
                    });
            let _sel_tp1 = syntax.items.append_type_parameter(TypeParameter {
                name: argument_identifier("Implementation"),
                kind: syntax_trees::item::TypeParameterKind::Const {
                    type_reference: reading_req,
                },
                bounds: Default::default(),
            });
            let selected_state = syntax.items.insert_state(&State {
                name: Identifier::generated("selected"),
                ..Default::default()
            });
            let selected_state_h = syntax.items.append_state_handle(selected_state);
            let selected_item = syntax.push_root_item(Item::Machine(Machine {
                name: Identifier::generated("selected"),
                type_parameters: HandleSpan::from_parts(sel_tp0, 2),
                states: HandleSpan::from_parts(selected_state_h, 1),
                ..Default::default()
            }));

            // machine main() { selected::<([3, 7]), Selected<([3, 3 + supplied_offset])>>(); }
            let lit3_a = integer(&mut syntax, 3);
            let lit7_a = integer(&mut syntax, 7);
            let arr_a0 = syntax.expressions.append_expression_handle(lit3_a);
            let _arr_a1 = syntax.expressions.append_expression_handle(lit7_a);
            let required_array_expression =
                syntax
                    .expressions
                    .insert(ExpressionNode::ArrayLiteral(HandleSpan::from_parts(
                        arr_a0, 2,
                    )));
            let required_array_type_reference = syntax.type_references.insert(
                syntax_trees::types::TypeReferenceNode::ConstExpression(required_array_expression),
            );

            let lit3_b = integer(&mut syntax, 3);
            let lit3_b2 = integer(&mut syntax, 3);
            let lit_off = integer(&mut syntax, supplied_offset);
            let add_b = exact_binary(&mut syntax, lit3_b2, BinaryOperator::Add, lit_off);
            let arr_b0 = syntax.expressions.append_expression_handle(lit3_b);
            let _arr_b1 = syntax.expressions.append_expression_handle(add_b);
            let supplied_array_expression =
                syntax
                    .expressions
                    .insert(ExpressionNode::ArrayLiteral(HandleSpan::from_parts(
                        arr_b0, 2,
                    )));
            let supplied_array_type_reference = syntax.type_references.insert(
                syntax_trees::types::TypeReferenceNode::ConstExpression(supplied_array_expression),
            );

            let call_expression = insert_call(
                &mut syntax,
                TableCallExpression {
                    machine_arguments: std::sync::Arc::from([
                        StaticMachineArgument {
                            type_reference: required_array_type_reference,
                            path: std::sync::Arc::from([]),
                            application: None,
                            const_literal: None,
                            evidence_projection: None,
                        },
                        StaticMachineArgument {
                            type_reference: Default::default(),
                            path: std::sync::Arc::from([argument_identifier("Selected")]),
                            application: Some(std::sync::Arc::new(
                                syntax_trees::expression::StaticSymbolApplication {
                                    member: Default::default(),
                                    lifetime_arguments: std::sync::Arc::from([]),
                                    arguments: std::sync::Arc::from([StaticMachineArgument {
                                        type_reference: supplied_array_type_reference,
                                        path: std::sync::Arc::from([]),
                                        application: None,
                                        const_literal: None,
                                        evidence_projection: None,
                                    }]),
                                },
                            )),
                            const_literal: None,
                            evidence_projection: None,
                        },
                    ]),
                    ..bare_call(Identifier::generated("selected"))
                },
            );
            let main_states = expression_body(&mut syntax, "main", call_expression);
            let main_item = syntax.push_root_item(Item::Machine(Machine {
                name: Identifier::generated("main"),
                states: main_states,
                ..Default::default()
            }));

            let dense = syntax.dense_index();
            let mut resolved = ResolvedSideTable::from_dense_index(&dense);
            let symbol_trait = SymbolId::from_zero_based(1);
            let symbol_conf = SymbolId::from_zero_based(2);
            let symbol_selected = SymbolId::from_zero_based(3);
            let symbol_main = SymbolId::from_zero_based(4);
            resolved.bind_item_symbol(&dense, trait_item, symbol_trait);
            resolved.bind_item_symbol(&dense, conf_item, symbol_conf);
            resolved.bind_item_symbol(&dense, selected_item, symbol_selected);
            resolved.bind_item_symbol(&dense, main_item, symbol_main);
            resolved.bind_expression_symbol(&dense, call_expression, symbol_selected);
            assert!(resolved.bind_static_descriptor(
                argument_identifier("Selected").source_span(),
                StaticDescriptor::Conformance {
                    symbol: symbol_conf,
                    implemented_trait: Some(symbol_trait)
                }
            ));
            resolved
                .conformance_traits
                .push((symbol_conf, symbol_trait));
            resolved.bind_type_symbol(&dense, reading_req, symbol_trait);
            resolved.parameter_symbols.push((
                argument_identifier("Implementation").source_span(),
                SymbolId::from_zero_based(5),
            ));

            let mut typed = build_typed_side_table(&syntax, 8);
            let descriptor = typed.type_pool.intern_data(symbol_conf.raw());
            assert!(typed.bind_symbol_type(symbol_conf.zero_based_index() as u32, descriptor));
            let prepared = prepare_syntax_side_table(&syntax, &dense, &resolved, &typed);
            (prepared, symbol_selected)
        };

    let (positive, symbol_selected) = run_case(4);
    assert!(
        positive.is_ok(),
        "matching composite array const arg [3, 7] must prepare cleanly, got: {:?}",
        positive.refusals()
    );
    let sel_spec = positive
        .specs
        .iter()
        .enumerate()
        .find(|(_, entry)| entry.declaration_symbol_id == symbol_selected.raw())
        .map(|(slot, _)| prepared_source::side_table::SpecId::from_zero_based(slot))
        .expect("specialized selected");
    let spec_arguments = positive.specialization_type_args(sel_spec);
    let const_id = decode_spec_const_value(spec_arguments[0]).expect("encoded ConstValueId");
    assert_eq!(
        positive.const_array_element(const_id, 0),
        Some(PreparedConstValue::Uint(3))
    );
    assert_eq!(
        positive.const_array_element(const_id, 1),
        Some(PreparedConstValue::Uint(7))
    );

    let (negative, _) = run_case(3);
    assert!(
        negative
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::ConformanceMismatch),
        "mismatched applied conformance const arg [3, 6] != [3, 7] must fail closed with ConformanceMismatch"
    );
}

#[test]
fn nested_machines_inside_generic_parent_inherit_enclosing_specialization_args() {
    use syntax_trees::expression::StaticMachineArgument;
    use syntax_trees::item::TypeParameter;

    let build_program = |pass_wrong_arity: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(0));

        // Nested machine `up` (inside `push_heap<T>`), leaf body.
        let up_state = syntax.items.insert_state(&State {
            name: Identifier::generated("up"),
            statements: HandleSpan::empty(),
            ..Default::default()
        });
        let up_state_ref = syntax.items.append_state_handle(up_state);
        let up_item = syntax.items.append_item(Item::Machine(Machine {
            name: Identifier::generated("up"),
            states: HandleSpan::from_parts(up_state_ref, 1),
            ..Default::default()
        }));

        // Nested machine `place` (inside `push_heap<T>`), calls sibling nested `up()`.
        let call_up_expression = insert_call(&mut syntax, bare_call(Identifier::generated("up")));
        let place_states = expression_body(&mut syntax, "place", call_up_expression);
        let place_item = syntax.items.append_item(Item::Machine(Machine {
            name: Identifier::generated("place"),
            states: place_states,
            ..Default::default()
        }));

        // Generic parent `push_heap<T>` calling nested `place()`.
        let call_place_expression =
            insert_call(&mut syntax, bare_call(Identifier::generated("place")));
        let push_states = expression_body(&mut syntax, "push_heap", call_place_expression);
        let t_param_handle = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("T"),
            ..Default::default()
        });
        let t_param = HandleSpan::from_parts(t_param_handle, 1);
        let push_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("push_heap"),
            type_parameters: t_param,
            states: push_states,
            nested_machines: HandleSpan::from_parts(up_item, 2),
            ..Default::default()
        }));

        // Monomorphic `main` calling `push_heap::<u64>()` (or wrong arity `::<u64, u64>()`).
        let u64_arg = StaticMachineArgument {
            path: std::sync::Arc::from([Identifier::generated("u64")]),
            ..Default::default()
        };
        let static_arguments = if pass_wrong_arity {
            std::sync::Arc::from([u64_arg.clone(), u64_arg])
        } else {
            std::sync::Arc::from([u64_arg])
        };
        let call_push_expression = insert_call(
            &mut syntax,
            TableCallExpression {
                machine_arguments: static_arguments,
                ..bare_call(Identifier::generated("push_heap"))
            },
        );
        let main_states = expression_body(&mut syntax, "main", call_push_expression);
        let main_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("main"),
            states: main_states,
            ..Default::default()
        }));

        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let sym_up = SymbolId::from_zero_based(1);
        let symbol_place = SymbolId::from_zero_based(2);
        let symbol_push = SymbolId::from_zero_based(3);
        let symbol_main = SymbolId::from_zero_based(4);
        resolved.bind_item_symbol(&dense, up_item, sym_up);
        resolved.bind_item_symbol(&dense, place_item, symbol_place);
        resolved.bind_item_symbol(&dense, push_item, symbol_push);
        resolved.bind_item_symbol(&dense, main_item, symbol_main);
        resolved.bind_expression_symbol(&dense, call_up_expression, sym_up);
        resolved.bind_expression_symbol(&dense, call_place_expression, symbol_place);
        resolved.bind_expression_symbol(&dense, call_push_expression, symbol_push);

        let mut typed = build_typed_side_table(&syntax, 8);
        typed.set_builtin_operands(vec![(
            Identifier::generated("u64").source_span(),
            TypeId::U64,
        )]);
        let prepared = prepare_syntax_side_table(&syntax, &dense, &resolved, &typed);
        (prepared, symbol_place, sym_up)
    };

    let (prepared, symbol_place, sym_up) = build_program(false);
    assert!(
        prepared.is_ok(),
        "nested machines inside generic parent must specialize cleanly, got: {:?}",
        prepared.refusals()
    );
    assert!(
        prepared
            .find_monomorphic_specialization(symbol_place.raw())
            .is_none(),
        "nested machine inside generic parent must not be seeded as monomorphic"
    );
    let place_spec = prepared
        .specs
        .iter()
        .enumerate()
        .find(|(_, entry)| entry.declaration_symbol_id == symbol_place.raw())
        .map(|(slot, _)| prepared_source::side_table::SpecId::from_zero_based(slot))
        .expect("nested `place` must receive a specialization inheriting `[u64]`");
    assert_eq!(
        prepared.specialization_type_args(place_spec),
        &[TypeId::U64.raw()]
    );
    let up_spec = prepared
        .specs
        .iter()
        .enumerate()
        .find(|(_, entry)| entry.declaration_symbol_id == sym_up.raw())
        .map(|(slot, _)| prepared_source::side_table::SpecId::from_zero_based(slot))
        .expect("transitively called nested `up` must also inherit `[u64]`");
    assert_eq!(
        prepared.specialization_type_args(up_spec),
        &[TypeId::U64.raw()]
    );

    // Negative twin: wrong static arity on the generic parent fails closed.
    let (bad_prepared, _, _) = build_program(true);
    assert!(
        bad_prepared
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::StaticArityMismatch),
        "mismatched static arity on generic parent must fail closed with StaticArityMismatch"
    );
}

#[test]
fn pure_machine_const_init_defers_while_effectful_machine_refuses_fail_closed() {
    let run_case = |has_reaches: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let reach_ref = syntax
            .type_references
            .insert_named(Identifier::generated("Io"));
        let reach_span = if has_reaches {
            let start = syntax
                .type_references
                .append_type_reference_handle(reach_ref);
            arena::HandleSpan::from_parts(start, 1)
        } else {
            arena::HandleSpan::empty()
        };
        let state = syntax.items.insert_state(&State {
            name: Identifier::generated("make_entry"),
            ..Default::default()
        });
        let state_h = syntax.items.append_state_handle(state);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("make_entry"),
            service_reaches: reach_span,
            states: arena::HandleSpan::from_parts(state_h, 1),
            ..Default::default()
        }));
        let call_expression =
            insert_call(&mut syntax, bare_call(Identifier::generated("make_entry")));
        let const_item = push_constant(&mut syntax, "ENTRY", call_expression);
        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let symbol_machine = SymbolId::from_zero_based(1);
        let symbol_const = SymbolId::from_zero_based(2);
        resolved.bind_item_symbol(&dense, machine_item, symbol_machine);
        resolved.bind_item_symbol(&dense, const_item, symbol_const);
        resolved.bind_expression_symbol(&dense, call_expression, symbol_machine);
        let typed = build_typed_side_table(&syntax, 4);
        prepare_syntax_side_table(&syntax, &dense, &resolved, &typed)
    };

    let pure_prepared = run_case(false);
    assert!(
        !pure_prepared
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::NonConstExpression),
        "pure reaches-none machine call in const initializer must defer cleanly: {:?}",
        pure_prepared.refusals()
    );

    let effectful_prepared = run_case(true);
    assert!(
        effectful_prepared
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::NonConstExpression),
        "effectful machine call in const initializer must fail closed with NonConstExpression"
    );
}

#[test]
fn const_literal_static_arg_encodes_via_spec_const_value_without_type_id_collision() {
    use syntax_trees::item::{TypeParameter, TypeParameterKind};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_ref = syntax
        .type_references
        .insert_named(Identifier::generated("u64"));
    let count_tp = syntax.items.append_type_parameter(TypeParameter {
        name: Identifier::generated("Count"),
        kind: TypeParameterKind::Const {
            type_reference: u64_ref,
        },
        ..Default::default()
    });
    let kernel_state = syntax.items.insert_state(&State {
        name: Identifier::generated("kernel"),
        ..Default::default()
    });
    let kernel_state_h = syntax.items.append_state_handle(kernel_state);
    let kernel_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("kernel"),
        type_parameters: HandleSpan::from_parts(count_tp, 1),
        states: HandleSpan::from_parts(kernel_state_h, 1),
        ..Default::default()
    }));

    // Call `kernel::<5>()` where raw `5` would collide with `TypeId::U8` if not encoded.
    let call_expression = insert_call(
        &mut syntax,
        TableCallExpression {
            machine_arguments: std::sync::Arc::from([StaticMachineArgument {
                const_literal: Some(IntegerLiteral::from_value(5)),
                ..Default::default()
            }]),
            ..bare_call(Identifier::generated("kernel"))
        },
    );
    let main_states = expression_body(&mut syntax, "main", call_expression);
    let main_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("main"),
        states: main_states,
        ..Default::default()
    }));

    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    let symbol_kernel = SymbolId::from_zero_based(1);
    let symbol_main = SymbolId::from_zero_based(2);
    resolved.bind_item_symbol(&dense, kernel_item, symbol_kernel);
    resolved.bind_item_symbol(&dense, main_item, symbol_main);
    resolved.bind_expression_symbol(&dense, call_expression, symbol_kernel);

    let typed = build_typed_side_table(&syntax, 4);
    let prepared = prepare_syntax_side_table(&syntax, &dense, &resolved, &typed);
    assert!(
        prepared.is_ok(),
        "const literal static arg `5` must prepare cleanly, got: {:?}",
        prepared.refusals()
    );
    let kernel_spec = prepared
        .specs
        .iter()
        .enumerate()
        .find(|(_, entry)| entry.declaration_symbol_id == symbol_kernel.raw())
        .map(|(slot, _)| prepared_source::side_table::SpecId::from_zero_based(slot))
        .expect("specialized kernel");
    let spec_arguments = prepared.specialization_type_args(kernel_spec);
    let const_id = prepared_source::side_table::decode_spec_const_value(spec_arguments[0])
        .expect("const literal `5` must encode via encode_spec_const_value, not raw TypeId");
    assert_eq!(
        prepared.const_value(const_id),
        Some(PreparedConstValue::Uint(5))
    );
}

#[test]
fn specialization_depth_is_independent_of_root_and_sibling_count() {
    use super::{MAX_SPECIALIZATION_DEPTH, SpecId, SpecializationWorklist};

    let width = MAX_SPECIALIZATION_DEPTH + 1;
    let mut work = SpecializationWorklist::with_capacity(width);
    for slot in 0..width {
        work.push(SpecId::from_zero_based(slot));
    }
    assert_eq!(
        work.pop().unwrap().unwrap(),
        SpecId::from_zero_based(width - 1)
    );
    for slot in width..2 * width {
        work.push(SpecId::from_zero_based(slot));
    }
    for slot in (width..2 * width).rev().chain((0..width - 1).rev()) {
        assert_eq!(work.pop().unwrap().unwrap(), SpecId::from_zero_based(slot));
    }
    assert!(work.pop().is_none());
}

#[test]
fn specialization_depth_refuses_the_first_excessive_descendant() {
    use super::{MAX_SPECIALIZATION_DEPTH, SpecId, SpecializationWorklist};

    let mut work = SpecializationWorklist::with_capacity(1);
    for slot in 0..MAX_SPECIALIZATION_DEPTH {
        let id = SpecId::from_zero_based(slot);
        work.push(id);
        assert_eq!(work.pop().unwrap().unwrap(), id);
    }
    let excess = SpecId::from_zero_based(MAX_SPECIALIZATION_DEPTH);
    work.push(excess);
    let refusal = work.pop().unwrap().unwrap_err();
    assert_eq!(refusal.kind, PrepareRefusalKind::SpecializationDepthLimit);
    assert_eq!(refusal.specialization, Some(excess));
}

#[test]
fn inferred_fixed_array_const_extent_encodes_as_spec_const_value() {
    use super::unify_type_param_from_reference;
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};
    use typed_trees::side_table::{FixedArrayExtent, TypeId, TypedSideTable, TypedSideTableCounts};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let element_ref = syntax
        .type_references
        .insert(TypeReferenceNode::Named(Identifier::generated("u8")));
    let parameter_ident = Identifier::generated("N");
    let array_ref = syntax
        .type_references
        .insert(TypeReferenceNode::FixedArray {
            element_type: element_ref,
            length: FixedArrayLength::ConstParameter(parameter_ident),
        });
    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts::default());
    let actual_array = typed
        .type_pool
        .intern_array(TypeId::U8, FixedArrayExtent::Literal(2))
        .expect("intern [u8; 2]");
    let mut prepared = prepared_source::side_table::PreparedSideTable::new();

    let encoded = unify_type_param_from_reference(
        &syntax,
        &typed,
        &mut prepared,
        "N",
        array_ref,
        actual_array.raw(),
        0,
    )
    .expect("fixed-array const parameter must infer from literal extent");
    let const_id = prepared_source::side_table::decode_spec_const_value(encoded)
        .expect("inferred fixed-array extent `2` must encode via encode_spec_const_value");
    assert_eq!(
        prepared.const_value(const_id),
        Some(PreparedConstValue::Uint(2))
    );
}

#[test]
fn exact_unsigned_overflow_preserves_the_mathematical_result_and_carrier() {
    for (operator, left, right, expected) in [
        (BinaryOperator::Add, u64::MAX, 1, "18446744073709551616"),
        (BinaryOperator::Subtract, 0, 1, "-1"),
        (
            BinaryOperator::Multiply,
            u64::MAX,
            2,
            "36893488147419103230",
        ),
    ] {
        let mut prepared = prepared_source::side_table::PreparedSideTable::new();
        let result = super::evaluate_binary_const(
            super::BinaryConstOperation {
                operator,
                policy: ArithmeticDomain::Exact,
                negation: false,
                bit_width: Some(64),
                untyped_division: false,
            },
            PreparedConstValue::Uint(left),
            PreparedConstValue::Uint(right),
            super::ConstDiagnosticSite {
                span_start: 4,
                span_end: 9,
                owner_symbol_id: 1,
                require_const: true,
            },
            &mut prepared,
        );
        assert!(result.is_none());
        assert_eq!(
            prepared.refusals()[0].kind,
            PrepareRefusalKind::ConstOverflow
        );
        let detail = prepared.refusal_detail(0).expect("overflow bounds");
        assert!(
            detail.contains(&format!(
                "bounds [{expected}, {expected}] lie outside [0, {}]",
                u64::MAX
            )),
            "{detail}"
        );
    }
}

#[test]
fn build_spec_const_env_ignores_untagged_type_ids() {
    let syntax = SyntaxTrees::default();
    let parameter_name = argument_identifier("Base");
    let parameter = TypeParameter {
        name: parameter_name,
        kind: syntax_trees::item::TypeParameterKind::Const {
            type_reference: Default::default(),
        },
        bounds: Default::default(),
    };
    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    let parameter_symbol = SymbolId::from_zero_based(7);
    resolved
        .parameter_symbols
        .push((parameter.name.source_span(), parameter_symbol));
    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts::default());
    let generic_param_type = typed.type_pool.intern(TypeKind::GenericParam, 0, 0, 0);
    let mut prepared = prepared_source::side_table::PreparedSideTable::new();
    let mut env = Vec::new();
    let parameters = [parameter];
    super::static_arguments::build_spec_const_env(
        &mut env,
        &resolved,
        &typed,
        &mut prepared,
        &[],
        &parameters,
        &[TypeId::U64.raw()],
    );
    assert!(
        env.is_empty(),
        "untagged TypeId::U64 must not bind as a const integer"
    );
    super::static_arguments::build_spec_const_env(
        &mut env,
        &resolved,
        &typed,
        &mut prepared,
        &[],
        &parameters,
        &[generic_param_type.raw()],
    );
    assert!(
        env.is_empty(),
        "untagged GenericParam TypeId must not bind as a const integer"
    );
}

#[test]
fn applied_generic_conformance_static_call_uses_receiver_type_arguments() {
    let mut syntax = SyntaxTrees::new(SourceId(6));

    // Generic conformance `Policy<T>` with member `plan(arg: u64)`.
    let body_lit = integer(&mut syntax, 1);
    let plan_states = expression_body(&mut syntax, "entry", body_lit);
    let plan_member = syntax
        .items
        .append_conformance_member(ConformanceMember::Machine(Machine {
            name: Identifier::generated("plan"),
            states: plan_states,
            ..Default::default()
        }));
    let t_param = syntax.items.append_type_parameter(TypeParameter {
        name: Identifier::generated("T"),
        kind: syntax_trees::item::TypeParameterKind::Type,
        bounds: Default::default(),
    });
    let conformance_item = syntax.push_root_item(Item::Conformance(ConformanceItem {
        is_public: true,
        alias: Some(Identifier::generated("Policy")),
        type_parameters: HandleSpan::from_parts(t_param, 1),
        trait_name: Identifier::generated("Layout"),
        members: HandleSpan::from_parts(plan_member, 1),
        ..Default::default()
    }));

    // Caller `wrapper` calls `Policy::<u32>::plan(arg)` where `arg` has type `u64`.
    let u32_arg_ref = syntax
        .type_references
        .insert(syntax_trees::types::TypeReferenceNode::Named(
            Identifier::generated("u32"),
        ));
    let receiver_arguments = syntax
        .type_references
        .insert_type_reference_handles([u32_arg_ref]);
    let recv_type_ref =
        syntax
            .type_references
            .insert(syntax_trees::types::TypeReferenceNode::Generic {
                base_name: Identifier::generated("Policy"),
                lifetime_arguments: Vec::new(),
                arguments: receiver_arguments,
            });
    let receiver_expression = syntax
        .expressions
        .insert(ExpressionNode::TypeExpression(recv_type_ref));
    let argument_expression = integer(&mut syntax, 9);
    let call_arguments = syntax
        .expressions
        .insert_expression_handles([argument_expression]);
    let call_expression = insert_call(
        &mut syntax,
        TableCallExpression {
            receiver: receiver_expression,
            target_is_static: true,
            arguments: call_arguments,
            ..bare_call(Identifier::generated("plan"))
        },
    );
    let wrapper_states = expression_body(&mut syntax, "entry", call_expression);
    let wrapper_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("wrapper"),
        states: wrapper_states,
        ..Default::default()
    }));

    let dense_index = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense_index);
    let policy_sym = SymbolId::from_zero_based(10);
    let wrapper_sym = SymbolId::from_zero_based(12);
    let expected_plan_sym = super::synthesized_conformance_method_symbol(policy_sym.raw(), 0);
    resolved.bind_item_symbol(&dense_index, conformance_item, policy_sym);
    resolved.bind_item_symbol(&dense_index, wrapper_item, wrapper_sym);
    resolved.bind_expression_symbol(&dense_index, receiver_expression, policy_sym);
    // Leave `call_expr` unresolved on the call node to verify fallback to `receiver_expr`.

    let mut typed = build_typed_side_table(&syntax, 20);
    let u32_slot = dense_index.type_reference_slot(u32_arg_ref).unwrap();
    typed.bind_type_reference_type(u32_slot, TypeId::U32);
    let argument_slot = dense_index.expression_slot(argument_expression).unwrap();
    typed.bind_expression_type(argument_slot, TypeId::U64);

    let prepared = prepare_syntax_side_table(&syntax, &dense_index, &resolved, &typed);
    assert!(
        prepared.is_ok(),
        "unexpected refusals: {:?}",
        prepared.refusals()
    );
    let wrapper_spec = prepared
        .find_monomorphic_specialization(wrapper_sym.raw())
        .expect("wrapper monomorphic specialization");
    let call_slot = dense_index.expression_slot(call_expression).unwrap();
    let local_index = prepared
        .local_expression_index(wrapper_spec, call_slot)
        .expect("call expression in wrapper body");
    let Some(PreparedCallTarget::Machine { spec_id }) =
        prepared.closed_call_target(wrapper_spec, local_index)
    else {
        panic!(
            "expected closed Machine target, got {:?}",
            prepared.closed_call_target(wrapper_spec, local_index)
        );
    };
    let callee_spec = prepared
        .specialization(spec_id)
        .expect("plan specialization");
    assert_eq!(callee_spec.declaration_symbol_id, expected_plan_sym);
    assert_eq!(
        prepared.specialization_type_args(spec_id),
        &[TypeId::U32.raw()],
        "conformance static call must use receiver type arg `u32`, not value arg `u64`"
    );
}

#[test]
fn body_columns_keep_holes_and_fold_across_tiles() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let left = integer(&mut syntax, 5);
    let hole = syntax.expressions.insert(ExpressionNode::Boolean(false));
    let right = integer(&mut syntax, 7);
    let sum = exact_binary(&mut syntax, left, BinaryOperator::Add, right);
    let statement = syntax.statements.insert(StatementNode::Expression(sum));
    let first = syntax.items.append_statement_handle(statement);
    // Put a tile boundary between the parent and its operands.
    for _ in 1..super::specialization::TILE_ROWS {
        let value = syntax.expressions.insert(ExpressionNode::Boolean(true));
        let statement = syntax.statements.insert(StatementNode::Expression(value));
        syntax.items.append_statement_handle(statement);
    }
    let state = syntax.items.insert_state(&State {
        statements: HandleSpan::from_parts(first, super::specialization::TILE_ROWS as u32),
        ..Default::default()
    });
    let states = HandleSpan::from_parts(syntax.items.append_state_handle(state), 1);
    let root = syntax.push_root_item(Item::Machine(Machine {
        states,
        ..Default::default()
    }));
    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    let machine = SymbolId::from_zero_based(3);
    resolved.bind_item_symbol(&dense, root, machine);
    resolved.bind_expression_symbol(&dense, hole, machine);
    let mut typed = build_typed_side_table(&syntax, 5);
    let left_slot = dense.expression_slot(left).unwrap();
    let hole_slot = dense.expression_slot(hole).unwrap();
    typed.bind_expression_type(hole_slot, TypeId::U64);
    typed.bind_expression_type(left_slot, TypeId::U32);
    for kind in [
        CoercionKind::UntypedIntMaterialize,
        CoercionKind::DomainCarrier,
    ] {
        typed.record_coercion(CoercionEntry {
            expression_slot: left_slot,
            kind,
            source_type: TypeId::U32,
            target_type: TypeId::U64,
        });
    }
    let prepared = prepare_syntax_side_table(&syntax, &dense, &resolved, &typed);
    assert!(prepared.is_ok());
    let spec = prepared
        .find_monomorphic_specialization(machine.raw())
        .unwrap();
    let local = |slot| prepared.local_expression_index(spec, slot).unwrap();
    assert_eq!(prepared.specialized_type(spec, local(left_slot)), None);
    assert_eq!(prepared.specialized_coercion(spec, local(left_slot)), None);
    assert_eq!(prepared.specialized_type(spec, local(hole_slot)), None);
    assert_eq!(prepared.specialized_symbol(spec, local(hole_slot)), None);
    assert_eq!(prepared.specialized_const_id(spec, local(hole_slot)), None);
    assert_eq!(
        prepared.specialized_const_value(spec, local(dense.expression_slot(sum).unwrap())),
        Some(PreparedConstValue::Uint(12))
    );
    assert!(prepared.spec_expr_symbols.is_empty());
    assert!(prepared.spec_expr_coercions.is_empty());
    assert!(prepared.spec_expr_types.is_empty());
}

#[test]
fn skips_const_slice_allocation_for_constant_free_monomorphic_body() {
    let mut syntax = SyntaxTrees::new(SourceId(99));
    let body_expr = name_reference(&mut syntax);
    let statement = syntax
        .statements
        .insert(StatementNode::Expression(body_expr));
    let first = syntax.items.append_statement_handle(statement);
    let state = syntax.items.insert_state(&State {
        statements: HandleSpan::from_parts(first, 1),
        ..Default::default()
    });
    let states = HandleSpan::from_parts(syntax.items.append_state_handle(state), 1);
    let root = syntax.push_root_item(Item::Machine(Machine {
        states,
        ..Default::default()
    }));
    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    let sym = SymbolId::from_zero_based(1);
    resolved.bind_item_symbol(&dense, root, sym);
    let mut typed = build_typed_side_table(&syntax, 2);
    typed.bind_expression_type(dense.expression_slot(body_expr).unwrap(), TypeId::U64);

    let prepared = prepare_syntax_side_table(&syntax, &dense, &resolved, &typed);
    assert!(prepared.is_ok());
    let spec = prepared
        .find_monomorphic_specialization(sym.raw())
        .expect("monomorphic specialization registered");
    assert!(prepared.spec_expr_types.is_empty());
    assert!(prepared.spec_expr_symbols.is_empty());
    assert!(prepared.spec_expr_coercions.is_empty());
    assert!(prepared.spec_expr_consts.is_empty());
    assert!(prepared.specialized_consts_slice(spec).is_empty());
}
