use arena::HandleSpan;
use numeric_literals::IntegerLiteral;
use numerics::arithmetic::ArithmeticDomain;
use prepared_source::side_table::{
    ConstEvalState, PrepareRefusalKind, PreparedCallTarget, PreparedConstValue, ProviderBindingKind,
};
use source_text::SourceId;
use symbol_resolved_trees::side_table::{CallRoute, CallRouteKind, ResolvedSideTable, SymbolId};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, StaticMachineArgument, TableBinaryExpression,
    TableCallExpression,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    CapabilityDefinition, ConstDefinition, ConstSyntax, Item, Machine, State, TypeParameter,
};
use syntax_trees::statement::StatementNode;
use typed_trees::side_table::{
    CoercionEntry, CoercionKind, TypeId, TypeKind, TypedSideTable, TypedSideTableCounts,
};

use super::{
    SpecializationRequest, prepare_syntax_side_table, prepare_syntax_side_table_with_requests,
};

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
    let lit_six = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(6)));
    let const_a_item = syntax.push_root_item(Item::Const(ConstDefinition::from(ConstSyntax {
        name: Identifier::generated("A"),
        initializer: lit_six,
        ..Default::default()
    })));

    // const B = A * 7;
    let ref_a = syntax.expressions.insert(ExpressionNode::Name {
        members: Default::default(),
        application: None,
    });
    let lit_seven = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(7)));
    let mul_expr = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: ref_a,
            operator: BinaryOperator::Multiply,
            right: lit_seven,
            policy: ArithmeticDomain::Exact,
            negation: false,
        }));
    let const_b_item = syntax.push_root_item(Item::Const(ConstDefinition::from(ConstSyntax {
        name: Identifier::generated("B"),
        initializer: mul_expr,
        ..Default::default()
    })));

    // const DIV_ZERO = 10 / 0;
    let lit_ten = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(10)));
    let lit_zero = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    let div_expr = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: lit_ten,
            operator: BinaryOperator::Divide,
            right: lit_zero,
            policy: ArithmeticDomain::Exact,
            negation: false,
        }));
    let const_div_item = syntax.push_root_item(Item::Const(ConstDefinition::from(ConstSyntax {
        name: Identifier::generated("DIV_ZERO"),
        initializer: div_expr,
        ..Default::default()
    })));

    // const CYCLE = CYCLE;
    let ref_cycle = syntax.expressions.insert(ExpressionNode::Name {
        members: Default::default(),
        application: None,
    });
    let const_cycle_item = syntax.push_root_item(Item::Const(ConstDefinition::from(ConstSyntax {
        name: Identifier::generated("CYCLE"),
        initializer: ref_cycle,
        ..Default::default()
    })));

    let dense_index = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense_index);
    let sym_a = SymbolId::from_zero_based(10);
    let sym_b = SymbolId::from_zero_based(11);
    let sym_div = SymbolId::from_zero_based(12);
    let sym_cycle = SymbolId::from_zero_based(13);

    resolved.bind_item_symbol(&dense_index, const_a_item, sym_a);
    resolved.bind_item_symbol(&dense_index, const_b_item, sym_b);
    resolved.bind_item_symbol(&dense_index, const_div_item, sym_div);
    resolved.bind_item_symbol(&dense_index, const_cycle_item, sym_cycle);
    resolved.bind_expression_symbol(&dense_index, ref_a, sym_a);
    resolved.bind_expression_symbol(&dense_index, ref_cycle, sym_cycle);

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
    assert_eq!(prepared.symbol_const_value(sym_div.raw()), None);
    assert_eq!(prepared.symbol_const_value(sym_cycle.raw()), None);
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
    let template_body_expr = syntax.expressions.insert(ExpressionNode::Name {
        members: Default::default(),
        application: None,
    });
    let template_stmt = syntax
        .statements
        .insert(StatementNode::Expression(template_body_expr));
    let template_stmt_handle = syntax.items.append_statement_handle(template_stmt);
    let template_stmts = HandleSpan::from_parts(template_stmt_handle, 1);
    let template_state = syntax.items.insert_state(&State {
        name: Identifier::generated("entry"),
        statements: template_stmts,
        ..Default::default()
    });
    let template_state_handle = syntax.items.append_state_handle(template_state);
    let template_states = HandleSpan::from_parts(template_state_handle, 1);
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

    let call_u32 = syntax
        .expressions
        .insert(ExpressionNode::Call(Box::new(TableCallExpression {
            callee: ExpressionHandle::invalid(),
            receiver: ExpressionHandle::invalid(),
            target: Identifier::generated("identity"),
            target_is_static: false,
            lifetime_arguments: Box::new([]),
            machine_arguments: Box::new([StaticMachineArgument {
                type_reference: arg_u32_type_ref,
                ..Default::default()
            }]),
            arguments: Default::default(),
            evidence_arguments: Default::default(),
            operational_acknowledgement: Default::default(),
        })));
    let call_u64 = syntax
        .expressions
        .insert(ExpressionNode::Call(Box::new(TableCallExpression {
            callee: ExpressionHandle::invalid(),
            receiver: ExpressionHandle::invalid(),
            target: Identifier::generated("identity"),
            target_is_static: false,
            lifetime_arguments: Box::new([]),
            machine_arguments: Box::new([StaticMachineArgument {
                type_reference: arg_u64_type_ref,
                ..Default::default()
            }]),
            arguments: Default::default(),
            evidence_arguments: Default::default(),
            operational_acknowledgement: Default::default(),
        })));
    let call_provider =
        syntax
            .expressions
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                callee: ExpressionHandle::invalid(),
                receiver: ExpressionHandle::invalid(),
                target: Identifier::generated("Clock"),
                target_is_static: false,
                lifetime_arguments: Box::new([]),
                machine_arguments: Box::new([]),
                arguments: Default::default(),
                evidence_arguments: Default::default(),
                operational_acknowledgement: Default::default(),
            })));
    let call_selection =
        syntax
            .expressions
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                callee: ExpressionHandle::invalid(),
                receiver: ExpressionHandle::invalid(),
                target: Identifier::generated("select"),
                target_is_static: false,
                lifetime_arguments: Box::new([]),
                machine_arguments: Box::new([]),
                arguments: Default::default(),
                evidence_arguments: Default::default(),
                operational_acknowledgement: Default::default(),
            })));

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
    let sym_template = SymbolId::from_zero_based(20);
    let sym_main = SymbolId::from_zero_based(22);
    let sym_clock = SymbolId::from_zero_based(23);

    resolved.bind_item_symbol(&dense_index, template_item, sym_template);
    resolved.bind_item_symbol(&dense_index, main_item, sym_main);
    resolved.bind_item_symbol(&dense_index, capability_item, sym_clock);
    resolved.bind_expression_symbol(&dense_index, call_u32, sym_template);
    resolved.bind_expression_symbol(&dense_index, call_u64, sym_template);
    resolved.bind_expression_symbol(&dense_index, call_provider, sym_clock);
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
    let template_body_slot = dense_index.expression_slot(template_body_expr).unwrap();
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
        .find_monomorphic_specialization(sym_main.raw())
        .expect("monomorphic main registered");
    let spec_u32 = prepared
        .find_specialization(sym_template.raw(), &[TypeId::U32.raw()])
        .expect("identity<u32> specialized");
    let spec_u64 = prepared
        .find_specialization(sym_template.raw(), &[TypeId::U64.raw()])
        .expect("identity<u64> specialized");
    assert_ne!(spec_u32, spec_u64);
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
    assert_eq!(
        prepared.specialized_coercion(spec_u32, local_idx_u32),
        Some(CoercionKind::UntypedIntMaterialize as u32)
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
            .provider_binding(sym_clock.raw(), None)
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
    let sym_machine = SymbolId::from_zero_based(5);
    resolved.bind_item_symbol(&dense_index, machine_item, sym_machine);
    let typed = build_typed_side_table(&syntax, 10);

    let prepared = prepare_syntax_side_table_with_requests(
        &syntax,
        &dense_index,
        &resolved,
        &typed,
        &[SpecializationRequest {
            declaration_symbol_id: sym_machine.raw(),
            type_args: vec![TypeId::U32.raw(), TypeId::U64.raw()],
        }],
    );

    assert!(!prepared.is_ok());
    assert_eq!(prepared.refusals().len(), 1);
    assert_eq!(
        prepared.refusals()[0].kind,
        PrepareRefusalKind::StaticArityMismatch
    );
}
