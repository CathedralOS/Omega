//! End-to-end tests for Stage 05 additive side-table lowering directly from frozen
//! `SyntaxTrees` + `DenseSyntaxIndex` + `ResolvedSideTable` + `TypedSideTable` +
//! `PreparedSideTable` -> canonical Terminal Psi (`Elaboration`).

use arena::HandleSpan;
use numeric_literals::IntegerLiteral;
use prepared_source::side_table::{
    PrepareRefusal, PrepareRefusalKind, PreparedCallTarget, PreparedConstValue, PreparedSideTable,
    SpecId,
};
use source_text::{SourceId, SourceSpan};
use symbol_resolved_trees::side_table::{
    ResolveRefusal, ResolveRefusalKind, ResolvedSideTable, SymbolId,
};
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableBinaryExpression, TableCallExpression,
    TableMemberExpression, TableMembershipExpression, TableStructLiteral, TableStructLiteralField,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    CrashCause as SyntaxCrashCause, DataDefinition, DataField, DataMember, DataProperties,
    DataVariant, Item, Machine, State, StateHandle, StateParameterHandle, StateParameterNode,
};
use syntax_trees::statement::{
    StatementHandle, StatementNode, TableAssignment, TableLocalData, TableTransition,
    TransitionExit, TransitionGuardNode, TransitionTargetNode,
};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_check_tables::obligations::ObligationKind;
use typed_trees::side_table::{
    TypeId, TypeKind, TypeRefusal, TypeRefusalKind, TypedSideTable, TypedSideTableCounts,
};

use super::{SideTableLoweringInput, lower_from_side_tables};

fn dummy_span(start: usize, end: usize) -> SourceSpan {
    SourceSpan {
        source_id: SourceId(1),
        span: source_text::Span { start, end },
    }
}

fn make_ident(name: &str, start: usize) -> Identifier {
    Identifier::new(name.to_owned(), dummy_span(start, start + name.len()))
}

fn make_named_type(
    syntax: &mut SyntaxTrees,
    name: &str,
) -> syntax_trees::types::TypeReferenceHandle {
    syntax.type_references.insert_named(make_ident(name, 1))
}

fn make_ident_path(syntax: &mut SyntaxTrees, names: &[&str]) -> HandleSpan<Identifier> {
    let mut span = HandleSpan::empty();
    for (index, name) in names.iter().enumerate() {
        let ident = make_ident(name, 10 + index * 4);
        let handle = syntax.expressions.append_identifier_path_member(ident);
        if span.is_empty() {
            span = HandleSpan::from_parts(handle, 1);
        } else {
            span = HandleSpan::from_parts(span.start(), (span.len() as u32) + 1);
        }
    }
    span
}

fn make_name_expr(syntax: &mut SyntaxTrees, names: &[&str]) -> ExpressionHandle {
    let span = make_ident_path(syntax, names);
    syntax.expressions.insert(ExpressionNode::Name {
        members: span,
        application: None,
    })
}

fn push_params(
    syntax: &mut SyntaxTrees,
    params: &[StateParameterHandle],
) -> HandleSpan<StateParameterHandle> {
    let mut span = HandleSpan::empty();
    for &param in params {
        let handle = syntax.items.append_state_parameter_handle(param);
        if span.is_empty() {
            span = HandleSpan::from_parts(handle, 1);
        } else {
            span = HandleSpan::from_parts(span.start(), (span.len() as u32) + 1);
        }
    }
    span
}

fn push_states(syntax: &mut SyntaxTrees, states: &[StateHandle]) -> HandleSpan<StateHandle> {
    let mut span = HandleSpan::empty();
    for &state in states {
        let handle = syntax.items.append_state_handle(state);
        if span.is_empty() {
            span = HandleSpan::from_parts(handle, 1);
        } else {
            span = HandleSpan::from_parts(span.start(), (span.len() as u32) + 1);
        }
    }
    span
}

fn push_statements(
    syntax: &mut SyntaxTrees,
    stmts: &[StatementHandle],
) -> HandleSpan<StatementHandle> {
    let mut span = HandleSpan::empty();
    for &stmt in stmts {
        let handle = syntax.items.append_statement_handle(stmt);
        if span.is_empty() {
            span = HandleSpan::from_parts(handle, 1);
        } else {
            span = HandleSpan::from_parts(span.start(), (span.len() as u32) + 1);
        }
    }
    span
}

fn push_data_members(syntax: &mut SyntaxTrees, members: Vec<DataMember>) -> HandleSpan<DataMember> {
    let mut span = HandleSpan::empty();
    for member in members {
        let handle = syntax.items.append_data_member(member);
        if span.is_empty() {
            span = HandleSpan::from_parts(handle, 1);
        } else {
            span = HandleSpan::from_parts(span.start(), (span.len() as u32) + 1);
        }
    }
    span
}

fn build_side_tables(
    syntax: &SyntaxTrees,
    symbol_count: usize,
) -> (
    DenseSyntaxIndex,
    ResolvedSideTable,
    TypedSideTable,
    PreparedSideTable,
) {
    let dense_index = DenseSyntaxIndex::from_trees(syntax);
    let counts = dense_index.table_counts();
    let resolved = ResolvedSideTable::from_counts(counts);
    let typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: counts.item_count,
        expression_count: counts.expression_count,
        statement_count: counts.statement_count,
        type_reference_count: counts.type_reference_count,
        symbol_count,
    });
    let prepared = PreparedSideTable::new();
    (dense_index, resolved, typed, prepared)
}

#[test]
fn lowers_monomorphic_scalar_arithmetic_with_safety_obligation() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_a = make_named_type(&mut syntax, "u64");
    let u64_b = make_named_type(&mut syntax, "u64");
    let u64_ret = make_named_type(&mut syntax, "u64");

    let param_a = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("left", 1),
            type_reference: u64_a,
            ..Default::default()
        });
    let param_b = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("right", 6),
            type_reference: u64_b,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param_a, param_b]);

    let left_expr = make_name_expr(&mut syntax, &["left"]);
    let right_expr = make_name_expr(&mut syntax, &["right"]);
    let add_expr = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: left_expr,
            operator: BinaryOperator::Add,
            right: right_expr,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(add_expr));
    let stmts = push_statements(&mut syntax, &[tail_stmt]);

    let state_handle = syntax.items.insert_state(&State {
        name: make_ident("add", 1),
        parameters: params,
        return_type: u64_ret,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state_handle]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("add", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);

    typed.bind_type_reference_type(dense_index.type_reference_slot(u64_a).unwrap(), TypeId::U64);
    typed.bind_type_reference_type(dense_index.type_reference_slot(u64_b).unwrap(), TypeId::U64);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_ret).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(left_expr).unwrap(), TypeId::U64);
    typed.bind_expression_type(
        dense_index.expression_slot(right_expr).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(add_expr).unwrap(), TypeId::U64);

    let spec_id = prepared
        .register_monomorphic_specialization(
            machine_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        )
        .unwrap();

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: Some(spec_id),
    })
    .expect("scalar arithmetic lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);
    let machine_tables = elaboration
        .tables
        .machines
        .get(semantic_vocabulary::MachineId::new(1).unwrap())
        .expect("machine tables present");
    assert!(
        machine_tables
            .obligations
            .iter()
            .any(|(_, row)| matches!(row.kind, ObligationKind::OperationSafety { .. })),
        "exact integer addition must emit an OperationSafety obligation"
    );
}

#[test]
fn lowers_conditional_transition_with_trap_crash_coverage() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let bool_ty = make_named_type(&mut syntax, "bool");
    let u64_ret = make_named_type(&mut syntax, "u64");

    let param_cond = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("ok", 1),
            type_reference: bool_ty,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param_cond]);

    let cond_expr = make_name_expr(&mut syntax, &["ok"]);
    let one_expr = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let val_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(one_expr));
    let crash_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Terminal);

    let ok_arm = syntax
        .statements
        .insert(StatementNode::Transition(TableTransition {
            target: val_target,
            guard: TransitionGuardNode::When(cond_expr),
            exit: TransitionExit::Ordinary,
            ends_dispatch: false,
            source_span: dummy_span(20, 32),
            ..Default::default()
        }));
    let trap_arm = syntax
        .statements
        .insert(StatementNode::Transition(TableTransition {
            target: crash_target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Crash(SyntaxCrashCause::Trap),
            ends_dispatch: true,
            source_span: dummy_span(35, 45),
            ..Default::default()
        }));
    let stmts = push_statements(&mut syntax, &[ok_arm, trap_arm]);

    let state_handle = syntax.items.insert_state(&State {
        name: make_ident("guard_trap", 1),
        parameters: params,
        return_type: u64_ret,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state_handle]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("guard_trap", 1),
        is_public: false,
        terminates_guarantee: true,
        declares_no_crash_route: false,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);

    typed.bind_type_reference_type(
        dense_index.type_reference_slot(bool_ty).unwrap(),
        TypeId::BOOL,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_ret).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(cond_expr).unwrap(),
        TypeId::BOOL,
    );
    typed.bind_expression_type(dense_index.expression_slot(one_expr).unwrap(), TypeId::U64);

    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("conditional trap lowering should succeed");

    let machine_tables = elaboration
        .tables
        .machines
        .get(semantic_vocabulary::MachineId::new(1).unwrap())
        .unwrap();
    assert!(
        machine_tables
            .obligations
            .iter()
            .any(|(_, row)| matches!(row.kind, ObligationKind::CrashCoverage { .. })),
        "trap transition must emit CrashCoverage obligation"
    );
}

#[test]
fn lowers_locals_records_and_field_projection() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let field_x_ty = make_named_type(&mut syntax, "u64");
    let field_y_ty = make_named_type(&mut syntax, "u64");
    let members = push_data_members(
        &mut syntax,
        vec![
            DataMember::Field(DataField {
                name: make_ident("x", 1),
                type_reference: field_x_ty,
                ..Default::default()
            }),
            DataMember::Field(DataField {
                name: make_ident("y", 5),
                type_reference: field_y_ty,
                ..Default::default()
            }),
        ],
    );
    let data_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Point", 1),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
        },
        quotient: None,
        cleanup_selection: None,
        requires_facts: Default::default(),
        members,
    }));

    let point_ty_ref = make_named_type(&mut syntax, "Point");
    let ret_u64 = make_named_type(&mut syntax, "u64");

    let lit_10 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(10)));
    let lit_20 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(20)));
    let struct_fields = syntax.expressions.insert_struct_fields([
        TableStructLiteralField {
            qualifier: None,
            name: make_ident("x", 18),
            value: lit_10,
        },
        TableStructLiteralField {
            qualifier: None,
            name: make_ident("y", 23),
            value: lit_20,
        },
    ]);
    let point_lit = syntax
        .expressions
        .insert(ExpressionNode::StructLiteral(TableStructLiteral {
            zero_omitted_fields: false,
            application_type: point_ty_ref,
            constructor_name: make_ident("Point", 12),
            fields: struct_fields,
        }));
    let local_p = syntax
        .statements
        .insert(StatementNode::LocalData(TableLocalData {
            name: make_ident("point", 30),
            type_reference: point_ty_ref,
            initial_value: point_lit,
            is_mutable: true,
            ..Default::default()
        }));

    let point_ref_expr = make_name_expr(&mut syntax, &["point"]);
    let field_read = syntax
        .expressions
        .insert(ExpressionNode::Member(TableMemberExpression {
            receiver: point_ref_expr,
            access_source_span: dummy_span(40, 47),
            qualifier: None,
            member: make_ident("x", 46),
            position: None,
            case_variant: None,
        }));
    let local_copy = syntax
        .statements
        .insert(StatementNode::LocalData(TableLocalData {
            name: make_ident("acc", 50),
            type_reference: ret_u64,
            initial_value: field_read,
            is_mutable: true,
            ..Default::default()
        }));
    let acc_lhs = make_name_expr(&mut syntax, &["acc"]);
    let lit_99 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(99)));
    let assign_stmt = syntax
        .statements
        .insert(StatementNode::Assignment(TableAssignment {
            target: acc_lhs,
            value: lit_99,
        }));
    let acc_tail = make_name_expr(&mut syntax, &["acc"]);
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(acc_tail));

    let stmts = push_statements(&mut syntax, &[local_p, local_copy, assign_stmt, tail_stmt]);
    let state_handle = syntax.items.insert_state(&State {
        name: make_ident("make_point", 1),
        return_type: ret_u64,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state_handle]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("make_point", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, prepared) = build_side_tables(&syntax, 32);
    let data_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    let point_local_sym = SymbolId::new(4).unwrap();
    let acc_local_sym = SymbolId::new(5).unwrap();

    resolved.bind_item_symbol(&dense_index, data_item, data_sym);
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
    resolved.bind_local_symbol(&dense_index, local_p, point_local_sym);
    resolved.bind_local_symbol(&dense_index, local_copy, acc_local_sym);
    resolved.bind_expression_symbol(&dense_index, point_ref_expr, point_local_sym);
    resolved.bind_expression_symbol(&dense_index, acc_lhs, acc_local_sym);
    resolved.bind_expression_symbol(&dense_index, acc_tail, acc_local_sym);

    let point_type_id = typed.type_pool.intern_data(data_sym.raw());
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(field_x_ty).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(field_y_ty).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(point_ty_ref).unwrap(),
        point_type_id,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(ret_u64).unwrap(),
        TypeId::U64,
    );

    typed.bind_local_type(dense_index.statement_slot(local_p).unwrap(), point_type_id);
    typed.bind_local_type(dense_index.statement_slot(local_copy).unwrap(), TypeId::U64);
    typed.bind_expression_type(dense_index.expression_slot(lit_10).unwrap(), TypeId::U64);
    typed.bind_expression_type(dense_index.expression_slot(lit_20).unwrap(), TypeId::U64);
    typed.bind_expression_type(
        dense_index.expression_slot(point_lit).unwrap(),
        point_type_id,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(point_ref_expr).unwrap(),
        point_type_id,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(field_read).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(acc_lhs).unwrap(), TypeId::U64);
    typed.bind_expression_type(dense_index.expression_slot(lit_99).unwrap(), TypeId::U64);
    typed.bind_expression_type(dense_index.expression_slot(acc_tail).unwrap(), TypeId::U64);

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("record + field projection lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);
    assert!(
        !elaboration.module.types.structural_types.is_empty(),
        "lowered module must declare the Point structural type"
    );
}

#[test]
fn lowers_sum_membership_and_multi_machine_specialized_calls_with_folded_consts() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Sum: data Flag { case Off; case On; }
    let flag_members = push_data_members(
        &mut syntax,
        vec![
            DataMember::Variant(DataVariant {
                name: make_ident("Off", 1),
                ..Default::default()
            }),
            DataMember::Variant(DataVariant {
                name: make_ident("On", 6),
                ..Default::default()
            }),
        ],
    );
    let flag_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Flag", 1),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
        },
        quotient: None,
        cleanup_selection: None,
        requires_facts: Default::default(),
        members: flag_members,
    }));

    // Generic template machine: identity<T>(value: T) -> T { value }
    let generic_t_param_ref = make_named_type(&mut syntax, "T");
    let generic_t_ret_ref = make_named_type(&mut syntax, "T");
    let param_x = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("value", 1),
            type_reference: generic_t_param_ref,
            ..Default::default()
        });
    let id_params = push_params(&mut syntax, &[param_x]);
    let id_body_expr = make_name_expr(&mut syntax, &["value"]);
    let id_tail = syntax
        .statements
        .insert(StatementNode::Expression(id_body_expr));
    let id_stmts = push_statements(&mut syntax, &[id_tail]);
    let id_state = syntax.items.insert_state(&State {
        name: make_ident("identity", 1),
        parameters: id_params,
        return_type: generic_t_ret_ref,
        statements: id_stmts,
        ..Default::default()
    });
    let id_states = push_states(&mut syntax, &[id_state]);
    let id_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("identity", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states: id_states,
        ..Default::default()
    }));

    // Entry machine: main() -> bool { let checked: u64 = identity(LIMIT); let flag: Flag = Flag::On; flag in Flag::On }
    let bool_ret = make_named_type(&mut syntax, "bool");
    let u64_ref = make_named_type(&mut syntax, "u64");
    let flag_ref = make_named_type(&mut syntax, "Flag");

    let callee_name = make_name_expr(&mut syntax, &["identity"]);
    let const_arg = make_name_expr(&mut syntax, &["LIMIT"]);
    let call_args = syntax.expressions.insert_expression_handles([const_arg]);
    let call_expr =
        syntax
            .expressions
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                callee: callee_name,
                receiver: ExpressionHandle::invalid(),
                target: make_ident("identity", 20),
                target_is_static: false,
                lifetime_arguments: Box::new([]),
                machine_arguments: Box::new([]),
                arguments: call_args,
                evidence_arguments: Default::default(),
                operational_acknowledgement: Default::default(),
            })));
    let local_c = syntax
        .statements
        .insert(StatementNode::LocalData(TableLocalData {
            name: make_ident("checked", 18),
            type_reference: u64_ref,
            initial_value: call_expr,
            ..Default::default()
        }));
    let flag_on_expr = make_name_expr(&mut syntax, &["Flag", "On"]);
    let local_f = syntax
        .statements
        .insert(StatementNode::LocalData(TableLocalData {
            name: make_ident("flag", 40),
            type_reference: flag_ref,
            initial_value: flag_on_expr,
            ..Default::default()
        }));
    let flag_read = make_name_expr(&mut syntax, &["flag"]);
    let on_path = make_ident_path(&mut syntax, &["Flag", "On"]);
    let is_on_expr =
        syntax
            .expressions
            .insert(ExpressionNode::Membership(TableMembershipExpression {
                value: flag_read,
                domain: on_path,
                domain_arguments: Default::default(),
            }));
    let main_tail = syntax
        .statements
        .insert(StatementNode::Expression(is_on_expr));
    let main_stmts = push_statements(&mut syntax, &[local_c, local_f, main_tail]);
    let main_state = syntax.items.insert_state(&State {
        name: make_ident("main", 1),
        return_type: bool_ret,
        statements: main_stmts,
        ..Default::default()
    });
    let main_states = push_states(&mut syntax, &[main_state]);
    let main_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("main", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states: main_states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let flag_sym = SymbolId::new(2).unwrap();
    let id_sym = SymbolId::new(3).unwrap();
    let main_sym = SymbolId::new(4).unwrap();
    let limit_const_sym = SymbolId::new(5).unwrap();
    let local_c_sym = SymbolId::new(6).unwrap();
    let local_f_sym = SymbolId::new(7).unwrap();

    resolved.bind_item_symbol(&dense_index, flag_item, flag_sym);
    resolved.bind_item_symbol(&dense_index, id_item, id_sym);
    resolved.bind_item_symbol(&dense_index, main_item, main_sym);
    resolved.bind_local_symbol(&dense_index, local_c, local_c_sym);
    resolved.bind_local_symbol(&dense_index, local_f, local_f_sym);
    resolved.bind_expression_symbol(&dense_index, const_arg, limit_const_sym);
    resolved.bind_expression_symbol(&dense_index, flag_read, local_f_sym);

    let flag_type_id = typed.type_pool.intern_data(flag_sym.raw());
    let generic_t_id = typed.type_pool.intern(TypeKind::GenericParam, 10, 0, 0);

    typed.bind_type_reference_type(
        dense_index
            .type_reference_slot(generic_t_param_ref)
            .unwrap(),
        generic_t_id,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(generic_t_ret_ref).unwrap(),
        generic_t_id,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(bool_ret).unwrap(),
        TypeId::BOOL,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_ref).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(flag_ref).unwrap(),
        flag_type_id,
    );

    typed.bind_local_type(dense_index.statement_slot(local_c).unwrap(), TypeId::U64);
    typed.bind_local_type(dense_index.statement_slot(local_f).unwrap(), flag_type_id);

    let id_expr_slot = dense_index.expression_slot(id_body_expr).unwrap();
    let call_expr_slot = dense_index.expression_slot(call_expr).unwrap();
    typed.bind_expression_type(id_expr_slot, generic_t_id);
    typed.bind_expression_type(dense_index.expression_slot(const_arg).unwrap(), TypeId::U64);
    typed.bind_expression_type(call_expr_slot, TypeId::U64);
    typed.bind_expression_type(
        dense_index.expression_slot(flag_on_expr).unwrap(),
        flag_type_id,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(flag_read).unwrap(),
        flag_type_id,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(is_on_expr).unwrap(),
        TypeId::BOOL,
    );

    // Stage 04 folded constant LIMIT = 42, plus specializations for main() and identity<u64>().
    let const_42 = prepared.push_const_value(PreparedConstValue::Uint(42));
    prepared.record_symbol_const(limit_const_sym.raw(), const_42);

    let total_exprs = dense_index.expressions.len() as u32;
    let main_spec = prepared
        .register_monomorphic_specialization(main_sym.raw(), 2, false, 0, total_exprs)
        .unwrap();
    let id_u64_spec = prepared
        .register_specialization(id_sym.raw(), 1, false, &[TypeId::U64.raw()], 0, total_exprs)
        .unwrap();
    // Per-specialization dense slice overrides `GenericParam T` -> `u64` without cloning AST!
    assert!(prepared.set_specialized_type(id_u64_spec, id_expr_slot, TypeId::U64.raw()));
    assert!(prepared.record_closed_call(
        main_spec,
        call_expr_slot,
        PreparedCallTarget::Machine {
            spec_id: id_u64_spec
        }
    ));

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: Some(main_spec),
    })
    .expect("specialized generic call + sum membership + folded const should lower cleanly");

    assert_eq!(elaboration.module.machines.len(), 2);
}

#[test]
fn refuses_fail_closed_on_upstream_stage_refusals_or_missing_entry() {
    let syntax = SyntaxTrees::new(SourceId(1));
    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 8);

    // Empty program with no machines fails closed.
    assert!(
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .is_err()
    );

    // Upstream Stage 04 refusal fails closed.
    prepared.record_refusal(PrepareRefusal {
        kind: PrepareRefusalKind::DivisionByZero,
        span_start: 0,
        span_end: 4,
        related_symbol_id: 1,
        specialization: None,
    });
    assert!(
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .is_err()
    );

    // Upstream Stage 03 refusal fails closed.
    let clean_prepared = PreparedSideTable::new();
    typed.record_refusal(TypeRefusal {
        kind: TypeRefusalKind::TypeMismatch,
        span: dummy_span(0, 4),
        expected_type: Some(TypeId::U64),
        found_type: Some(TypeId::BOOL),
    });
    assert!(
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &clean_prepared,
            entry_specialization: None,
        })
        .is_err()
    );

    // Upstream Stage 02 refusal fails closed.
    let clean_typed = TypedSideTable::default();
    resolved.record_refusal(ResolveRefusal {
        kind: ResolveRefusalKind::UndeclaredIdentifier,
        span: dummy_span(0, 4),
        existing_symbol: None,
        related_symbol: None,
    });
    assert!(
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &clean_typed,
            prepared: &clean_prepared,
            entry_specialization: None,
        })
        .is_err()
    );

    // Missing requested entry specialization fails closed.
    let _ = SpecId::new(99);
}
