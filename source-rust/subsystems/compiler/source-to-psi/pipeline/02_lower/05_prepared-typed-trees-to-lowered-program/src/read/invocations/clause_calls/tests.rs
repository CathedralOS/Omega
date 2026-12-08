use super::*;
use crate::source_state::TypedTrees;
use crate::source_state::machine::Machine;
use crate::source_state::state::State;
use crate::source_symbols::SymbolTableBuilder;
use symbols::{SymbolKind, SymbolNameRef};
use terminal_check_tables::RefusalReason;

#[test]
fn synthesized_comparison_and_nonterminating_dispatch_classify_handoff_and_violation() {
    let mut symbols = SymbolTableBuilder::new();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = symbols.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("synth_eq")),
            (SymbolKind::State, SymbolNameRef::Static("entry")),
            (SymbolKind::Machine, SymbolNameRef::Static("nonterm")),
            (SymbolKind::State, SymbolNameRef::Static("entry")),
        ],
    );
    let synth_sym = children.handle_at(0);
    let synth_state_sym = children.handle_at(1);
    let nonterm_sym = children.handle_at(2);
    let nonterm_state_sym = children.handle_at(3);

    let mut typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let synth_states = typed.machine_states.insert_many([State {
        symbol: synth_state_sym,
        ..Default::default()
    }]);
    let nonterm_states = typed.machine_states.insert_many([State {
        symbol: nonterm_state_sym,
        ..Default::default()
    }]);
    let mut nonterm_machine = Machine {
        symbol: nonterm_sym,
        states: nonterm_states,
        ..Default::default()
    };
    nonterm_machine.termination_plan.interface =
        source_declarations::TerminationInterface::Published(
            source_declarations::TerminationGuarantee::NoGuarantee,
        );
    typed.push_machine(Machine {
        symbol: synth_sym,
        states: synth_states,
        body_is_present: false,
        ..Default::default()
    });
    typed.push_machine(nonterm_machine);

    let mut program = Program::new(&typed, false);
    let id = MachineId::new(1).expect("1 is nonzero");
    let scope = ClauseScope {
        slots: &[],
        values: &[],
        bound: &[],
        owner: SymbolHandle::invalid(),
        result: ResultTerm::Absent("no result"),
        subject: None,
        formal_fields: false,
        logical: None,
    };
    let call = TableCallExpression::default();

    // Bodyless synthesized comparison -> ForeignIdentity.
    let synth_err = program
        .unfold_synthesized_comparison(id, &scope, &call, synth_sym)
        .expect_err("bodyless synthesized comparison must refuse as ForeignIdentity");
    assert_eq!(synth_err.reason, RefusalReason::ForeignIdentity);

    // Non-terminating predicate dispatch -> Violation.
    let nonterm_err = program
        .dispatch_proposition(id, &scope, nonterm_sym)
        .expect_err("non-terminating predicate dispatch must reject as Violation");
    assert_eq!(nonterm_err.reason, RefusalReason::Violation);

    // Missing clause owner state in scoped_overload -> ForeignIdentity.
    let owner_err = program
        .scoped_overload(id, &scope, source_text::SourceSpan::default(), &[], &call)
        .expect_err("missing owner state must refuse as ForeignIdentity");
    assert_eq!(owner_err.reason, RefusalReason::ForeignIdentity);

    // Operational acknowledgement on a clause call -> Violation.
    let mut ack_call = TableCallExpression::default();
    ack_call.operational_acknowledgement.acknowledges_suspend = true;
    let ack_err = program
        .selected_clause_machine(id, None, &ack_call)
        .expect_err("clause call acknowledging suspend must reject as Violation");
    assert_eq!(ack_err.reason, RefusalReason::Violation);

    // Bodyless machine in unfold_machine and unfold_definition -> Violation.
    let unfold_err = program
        .unfold_machine(
            id,
            &scope,
            source_text::SourceSpan::default(),
            &[],
            &call,
            synth_sym,
        )
        .err()
        .expect("bodyless machine in unfold_machine must reject as Violation");
    assert_eq!(unfold_err.reason, RefusalReason::Violation);
    assert!(unfold_err.detail.contains("no body to unfold"));

    let def_err = program
        .unfold_definition(id, synth_sym, synth_sym, |_, _, _| Ok(()))
        .err()
        .expect("bodyless machine in unfold_definition must reject as Violation");
    assert_eq!(def_err.reason, RefusalReason::Violation);
    assert!(def_err.detail.contains("no body to unfold"));
}

#[test]
fn clause_calls_classify_retired_coercion_compiler_ops_and_terminal_dispatch() {
    use crate::source_state::statement::{
        StatementNode, TableTransition, TransitionExit, TransitionGuardNode,
        TransitionTargetNode,
    };
    use crate::source_state::types::TypeReferenceHandle;

    let mut symbols = SymbolTableBuilder::new();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = symbols.insert_children(
        root,
        [
            (
                SymbolKind::Machine,
                SymbolNameRef::Static("terminating_pred"),
            ),
            (SymbolKind::State, SymbolNameRef::Static("entry")),
        ],
    );
    let pred_sym = children.handle_at(0);
    let pred_state_sym = children.handle_at(1);

    let mut typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let terminal_target = typed
        .statement_table
        .insert_transition_target(TransitionTargetNode::Terminal);
    let stmts = typed
        .statement_table
        .insert_statements([StatementNode::Transition(TableTransition {
            exit: TransitionExit::Ordinary,
            guard: TransitionGuardNode::Always,
            target: terminal_target,
            ..Default::default()
        })]);
    let states = typed.machine_states.insert_many([State {
        symbol: pred_state_sym,
        statement_nodes: stmts,
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: pred_sym,
        states,
        body_is_present: true,
        ..Default::default()
    });

    let mut program = Program::new(&typed, false);
    let id = MachineId::new(1).expect("1 is nonzero");
    let scope = ClauseScope {
        slots: &[],
        values: &[],
        bound: &[],
        owner: SymbolHandle::invalid(),
        result: ResultTerm::Absent("no result"),
        subject: None,
        formal_fields: false,
        logical: None,
    };

    // Retired exact_coercion_target in a clause call -> ForeignIdentity.
    let coercion_call = TableCallExpression {
        exact_coercion_target: TypeReferenceHandle::from_parts(1, 1),
        ..Default::default()
    };
    let coercion_err = program
        .selected_clause_machine(id, None, &coercion_call)
        .expect_err("retired exact_coercion_target must refuse as ForeignIdentity");
    assert_eq!(coercion_err.reason, RefusalReason::ForeignIdentity);

    // Build selection in a clause call -> Violation.
    let build_call = TableCallExpression {
        build_selection: arena::Handle::from_parts(1, 1),
        ..Default::default()
    };
    let build_err = program
        .selected_clause_machine(id, None, &build_call)
        .expect_err("Build operation in a clause must reject as Violation");
    assert_eq!(build_err.reason, RefusalReason::Violation);

    // Terminal transition target in predicate dispatch -> Violation.
    let term_err = program
        .dispatch_proposition(id, &scope, pred_sym)
        .expect_err(
            "terminal transition target in predicate dispatch must reject as Violation",
        );
    assert_eq!(term_err.reason, RefusalReason::Violation);
    assert!(
        term_err
            .detail
            .contains("cannot terminate without returning a value"),
        "{term_err:?}"
    );
}

#[test]
fn qualified_local_in_predicate_dispatch_preserves_and_restores_unfolding_qualification() {
    use crate::source_state::expression::{
        BinaryOperator, ExpressionNode, NamePath, TableBinaryExpression,
    };
    use crate::source_state::name::Identifier;
    use crate::source_state::statement::{StatementNode, TableLocalData};
    use crate::source_state::types::{TypeConstraintNode, TypeReferenceNode};
    use crate::source_symbols::builtin_type_symbols;
    use numerics::arithmetic::ArithmeticDomain;
    use numerics::integer_carrier::FixedInteger;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    use symbols::BuiltinTypeAtom;

    let mut symbols = SymbolTableBuilder::new();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = symbols.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (SymbolKind::Machine, SymbolNameRef::Static("check_wrap")),
            (SymbolKind::State, SymbolNameRef::Static("entry")),
            (SymbolKind::Parameter, SymbolNameRef::Static("x")),
            (SymbolKind::Local, SymbolNameRef::Static("y")),
            (SymbolKind::Machine, SymbolNameRef::Static("bad_wrap")),
            (SymbolKind::State, SymbolNameRef::Static("entry")),
            (SymbolKind::Local, SymbolNameRef::Static("z")),
        ]),
    );
    let handles: Vec<_> = children.handles().collect();
    let base = symbols::BUILTIN_TYPE_COUNT;
    let check_sym = handles[base];
    let check_state = handles[base + 1];
    let param_x = handles[base + 2];
    let local_y = handles[base + 3];
    let bad_sym = handles[base + 4];
    let bad_state = handles[base + 5];
    let local_z = handles[base + 6];

    let mut typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let u32_symbol = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
        .unwrap();
    let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: u32_symbol,
        name: Identifier::generated("u32"),
    });
    let mut wrap_constraints = arena::HandleSpan::empty();
    typed.type_reference_table.push_constraint(
        &mut wrap_constraints,
        TypeConstraintNode::ArithmeticDomain(ArithmeticDomain::Wrapping),
    );
    let wrap_u32_ref = typed
        .type_reference_table
        .insert(TypeReferenceNode::Constrained {
            base_type: u32_ref,
            constraints: wrap_constraints,
        });

    let name_expr = |typed: &mut TypedTrees, symbol, text: &str| {
        let path = NamePath::resolved(vec![Identifier::generated(text)], symbol, symbol);
        typed.expression_table.insert_name_path(&path)
    };
    let x_init = name_expr(&mut typed, param_x, "x");
    let y_read = name_expr(&mut typed, local_y, "y");
    let x_read = name_expr(&mut typed, param_x, "x");
    let eq_expr =
        typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Equal,
                left: y_read,
                right: x_read,
                policy: ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
            }));
    let check_stmts = typed.statement_table.insert_statements([
        StatementNode::LocalData(TableLocalData {
            role: language_core::LocalBindingRole::Value,
            symbol: local_y,
            name: Identifier::generated("y"),
            type_reference: wrap_u32_ref,
            initial_value: x_init,
            is_mutable: false,
            ..Default::default()
        }),
        StatementNode::Expression(eq_expr),
    ]);
    let check_states = typed.machine_states.insert_many([State {
        symbol: check_state,
        statement_nodes: check_stmts,
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: check_sym,
        states: check_states,
        body_is_present: true,
        ..Default::default()
    });

    // Negative twin: declares plain `u32` local initialized from `u32 wrapping` formal.
    let bad_x_init = name_expr(&mut typed, param_x, "x");
    let z_read = name_expr(&mut typed, local_z, "z");
    let bad_x_read = name_expr(&mut typed, param_x, "x");
    let bad_eq = typed
        .expression_table
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator: BinaryOperator::Equal,
            left: z_read,
            right: bad_x_read,
            policy: ArithmeticDomain::Exact,
            policy_operands: None,
            negation: false,
        }));
    let bad_stmts = typed.statement_table.insert_statements([
        StatementNode::LocalData(TableLocalData {
            role: language_core::LocalBindingRole::Value,
            symbol: local_z,
            name: Identifier::generated("z"),
            type_reference: u32_ref,
            initial_value: bad_x_init,
            is_mutable: false,
            ..Default::default()
        }),
        StatementNode::Expression(bad_eq),
    ]);
    let bad_states = typed.machine_states.insert_many([State {
        symbol: bad_state,
        statement_nodes: bad_stmts,
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: bad_sym,
        states: bad_states,
        body_is_present: true,
        ..Default::default()
    });

    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let wrap_qual = Qualification {
        policy: Some(crate::body::Policy::Wrapping),
        ..Qualification::NONE
    };
    let bound = [(
        param_x,
        ScalarTerm::value(ValueId::new(1).unwrap(), u32_scalar),
    )];
    let id = MachineId::new(1).unwrap();
    let mut program = Program::new(&typed, false);

    // Positive twin: qualified local unfolds cleanly inside an active unfolding frame and
    // truncates its temporary entry from `frame.qualifications` on exit.
    let scope = ClauseScope {
        slots: &[],
        values: &[],
        bound: &bound,
        owner: check_sym,
        result: ResultTerm::Absent("unused"),
        subject: None,
        formal_fields: false,
        logical: None,
    };
    let (prop, used) = program
        .within_unfolding(
            id,
            Unfolding::new(check_sym, 1, vec![(0, wrap_qual)]),
            |p| p.dispatch_proposition(id, &scope, check_sym),
        )
        .expect("qualified local in predicate dispatch must unfold cleanly");
    assert_eq!(used, vec![true]);
    assert!(matches!(
        prop,
        semantic_vocabulary::Proposition::Equal(_, _)
    ));

    // Negative twin: mismatching local qualification rejects with Violation.
    let bad_scope = ClauseScope {
        owner: bad_sym,
        ..scope
    };
    let err = program
        .within_unfolding(id, Unfolding::new(bad_sym, 1, vec![(0, wrap_qual)]), |p| {
            p.dispatch_proposition(id, &bad_scope, bad_sym)
        })
        .expect_err("mistyped qualified local in predicate dispatch must reject");
    assert_eq!(err.reason, RefusalReason::Violation);
}

#[test]
fn synthesized_comparison_and_shared_reference_projection_accept_nested_fields() {
    use crate::source_state::data::{DataDefinition, DataField, DataMember};
    use crate::source_state::expression::{
        BinaryOperator, ExpressionNode, MemberSelection, NamePath, TableBinaryExpression,
        TableBorrowExpression, TableMemberExpression,
    };
    use crate::source_state::name::Identifier;
    use crate::source_state::signature::StateParameter;
    use crate::source_state::statement::StatementNode;
    use crate::source_state::types::TypeReferenceNode;
    use crate::source_symbols::builtin_type_symbols;
    use numerics::integer_carrier::FixedInteger;
    use symbols::BuiltinTypeAtom;

    let mut symbols = SymbolTableBuilder::new();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = symbols.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (SymbolKind::Data, SymbolNameRef::Static("Pair")),
            (SymbolKind::Field, SymbolNameRef::Static("x")),
            (SymbolKind::Data, SymbolNameRef::Static("Outer")),
            (SymbolKind::Field, SymbolNameRef::Static("left")),
            (SymbolKind::Field, SymbolNameRef::Static("right")),
            (SymbolKind::Parameter, SymbolNameRef::Static("outer")),
            (SymbolKind::Machine, SymbolNameRef::Static("pair_eq")),
            (SymbolKind::State, SymbolNameRef::Static("entry")),
            (SymbolKind::Parameter, SymbolNameRef::Static("a")),
            (SymbolKind::Parameter, SymbolNameRef::Static("b")),
            (SymbolKind::Parameter, SymbolNameRef::Static("self_ref")),
        ]),
    );
    let handles: Vec<_> = children.handles().collect();
    let base = symbols::BUILTIN_TYPE_COUNT;
    let pair_sym = handles[base];
    let pair_x = handles[base + 1];
    let outer_sym = handles[base + 2];
    let outer_left = handles[base + 3];
    let outer_right = handles[base + 4];
    let param_outer = handles[base + 5];
    let eq_sym = handles[base + 6];
    let eq_state = handles[base + 7];
    let param_a = handles[base + 8];
    let param_b = handles[base + 9];
    let self_ref_sym = handles[base + 10];

    let mut typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let u32_symbol = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
        .unwrap();
    let bool_symbol = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Bool)
        .unwrap();
    let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: u32_symbol,
        name: Identifier::generated("u32"),
    });
    let bool_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: bool_symbol,
        name: Identifier::generated("bool"),
    });
    let pair_members = typed
        .data_members
        .insert_many([DataMember::Field(DataField {
            symbol: pair_x,
            name: Identifier::generated("x"),
            type_reference: u32_ref,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        })]);
    typed.push_data_definition(DataDefinition {
        symbol: pair_sym,
        name: Identifier::generated("Pair"),
        members: pair_members,
        ..Default::default()
    });
    let pair_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: pair_sym,
        name: Identifier::generated("Pair"),
    });
    let outer_members = typed.data_members.insert_many([
        DataMember::Field(DataField {
            symbol: outer_left,
            name: Identifier::generated("left"),
            type_reference: pair_ref,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        }),
        DataMember::Field(DataField {
            symbol: outer_right,
            name: Identifier::generated("right"),
            type_reference: pair_ref,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        }),
    ]);
    typed.push_data_definition(DataDefinition {
        symbol: outer_sym,
        name: Identifier::generated("Outer"),
        members: outer_members,
        ..Default::default()
    });
    let outer_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: outer_sym,
        name: Identifier::generated("Outer"),
    });
    let shared_pair_ref = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: pair_ref,
            access: language_core::ReferenceAccess::Shared,
            lifetime: None,
        });

    let name_expr = |typed: &mut TypedTrees, symbol, text: &str| {
        let path = NamePath::resolved(vec![Identifier::generated(text)], symbol, symbol);
        typed.expression_table.insert_name_path(&path)
    };
    let member_expr = |typed: &mut TypedTrees, receiver, field_sym, text: &str| {
        typed
            .expression_table
            .insert(ExpressionNode::Member(TableMemberExpression {
                receiver,
                selection: MemberSelection::Field(field_sym),
                member: Identifier::generated(text),
                case_variant: None,
            }))
    };
    // Synthesized comparison body: `a.x == b.x`
    let a_name = name_expr(&mut typed, param_a, "a");
    let b_name = name_expr(&mut typed, param_b, "b");
    let a_x = member_expr(&mut typed, a_name, pair_x, "x");
    let b_x = member_expr(&mut typed, b_name, pair_x, "x");
    let body_eq =
        typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Equal,
                left: a_x,
                right: b_x,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
            }));
    let eq_params = typed.state_parameters.insert_many([
        StateParameter {
            symbol: param_a,
            name: Identifier::generated("a"),
            type_reference: shared_pair_ref,
            is_const: false,
            is_mutable: false,
            relevance: language_core::BindingRelevance::Relevant,
        },
        StateParameter {
            symbol: param_b,
            name: Identifier::generated("b"),
            type_reference: shared_pair_ref,
            is_const: false,
            is_mutable: false,
            relevance: language_core::BindingRelevance::Relevant,
        },
    ]);
    let eq_stmts = typed
        .statement_table
        .insert_statements([StatementNode::Expression(body_eq)]);
    let eq_states = typed.machine_states.insert_many([State {
        symbol: eq_state,
        parameters: eq_params,
        return_type: bool_ref,
        statement_nodes: eq_stmts,
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: eq_sym,
        states: eq_states,
        body_is_present: true,
        ..Default::default()
    });

    let outer_name1 = name_expr(&mut typed, param_outer, "outer");
    let outer_name2 = name_expr(&mut typed, param_outer, "outer");
    let left_field = member_expr(&mut typed, outer_name1, outer_left, "left");
    let right_field = member_expr(&mut typed, outer_name2, outer_right, "right");
    let borrow_left =
        typed
            .expression_table
            .insert(ExpressionNode::Borrow(TableBorrowExpression {
                target: left_field,
                access: language_core::ReferenceAccess::Shared,
            }));
    let borrow_right =
        typed
            .expression_table
            .insert(ExpressionNode::Borrow(TableBorrowExpression {
                target: right_field,
                access: language_core::ReferenceAccess::Shared,
            }));
    let pos_args = typed
        .expression_table
        .insert_expression_handles([borrow_left, borrow_right]);
    let neg_args = typed
        .expression_table
        .insert_expression_handles([left_field, right_field]);
    let self_expr = name_expr(&mut typed, self_ref_sym, "self");

    let id = MachineId::new(1).unwrap();
    let mut program = Program::new(&typed, false);
    let outer_ty = program.value_type(id, outer_ref).unwrap();
    let pair_ty = program.value_type(id, pair_ref).unwrap();
    let stored_shared_pair = program.value_type(id, shared_pair_ref).unwrap();
    let slots = [crate::read::Slot {
        symbol: param_outer,
        value_type: outer_ty,
        assignable: false,
        homed: false,
        erased: false,
        borrowed: None,
        borrowed_regions: crate::body::Regions::NONE,
    }];
    let scope = ClauseScope {
        slots: &slots,
        values: &[],
        bound: &[],
        owner: root,
        result: ResultTerm::Absent("unused"),
        subject: None,
        formal_fields: true,
        logical: None,
    };

    // Positive twin: `@outer.left == @outer.right` unfolds with nested field paths.
    let pos_call = TableCallExpression {
        target_symbol: eq_sym,
        arguments: pos_args,
        ..Default::default()
    };
    let prop = program
        .unfold_synthesized_comparison(id, &scope, &pos_call, eq_sym)
        .expect("synthesized comparison on nested record fields must unfold cleanly");
    assert!(matches!(
        prop,
        semantic_vocabulary::Proposition::Equal(_, _)
    ));

    // Negative twin: passing by-value `outer.left` without `@` rejects as Violation.
    let neg_call = TableCallExpression {
        target_symbol: eq_sym,
        arguments: neg_args,
        ..Default::default()
    };
    let neg_err = program
        .unfold_synthesized_comparison(id, &scope, &neg_call, eq_sym)
        .expect_err("by-value field passed to shared synthesized comparison must reject");
    assert_eq!(neg_err.reason, RefusalReason::Violation);

    // Domain subject `self` storing `@Pair` lends its referent directly through
    // `shared_borrowed_clause_projection`, while a plain `Pair` subject rejects as Violation.
    let ref_subject_scope = ClauseScope {
        slots: &[],
        subject: Some(crate::read::clauses::contracts::DataSubject {
            value_type: stored_shared_pair,
            symbol: self_ref_sym,
            root: PlaceId::new(1).unwrap(),
            path: &[],
            bare_fields: false,
        }),
        ..scope
    };
    let (_, (root_place, path)) = program
        .shared_borrowed_clause_projection(id, &ref_subject_scope, param_a, pair_ty, self_expr)
        .expect("domain subject storing a shared reference must lend its referent");
    assert_eq!(root_place, PlaceId::new(1).unwrap());
    assert_eq!(path.len(), 1);

    let plain_subject_scope = ClauseScope {
        slots: &[],
        subject: Some(crate::read::clauses::contracts::DataSubject {
            value_type: pair_ty,
            symbol: self_ref_sym,
            root: PlaceId::new(1).unwrap(),
            path: &[],
            bare_fields: false,
        }),
        ..scope
    };
    let Err(plain_err) = program.shared_borrowed_clause_projection(
        id,
        &plain_subject_scope,
        param_a,
        pair_ty,
        self_expr,
    ) else {
        panic!("plain non-reference domain subject without `@` must reject as Violation");
    };
    assert_eq!(plain_err.reason, RefusalReason::Violation);
}

#[test]
fn value_static_parameter_and_lifetime_record_unfold_in_clause_calls() {
    use crate::source_state::data::{
        DataDefinition, DataField, DataMember, TypeParameter, TypeParameterKind,
    };
    use crate::source_state::expression::{
        BinaryOperator, ExpressionNode, NamePath, TableBinaryExpression,
    };
    use crate::source_state::name::Identifier;
    use crate::source_state::signature::StateParameter;
    use crate::source_state::statement::StatementNode;
    use crate::source_state::static_applications::{
        StaticMachineBinding, StaticMachineBindingValue,
    };
    use crate::source_state::types::TypeReferenceNode;
    use crate::source_symbols::builtin_type_symbols;
    use numerics::integer_carrier::FixedInteger;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    use symbols::BuiltinTypeAtom;

    let mut symbols = SymbolTableBuilder::new();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = symbols.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (SymbolKind::Data, SymbolNameRef::Static("View")),
            (SymbolKind::Field, SymbolNameRef::Static("ptr")),
            (SymbolKind::Data, SymbolNameRef::Static("Other")),
            (SymbolKind::Field, SymbolNameRef::Static("val")),
            (SymbolKind::Machine, SymbolNameRef::Static("check_view")),
            (SymbolKind::State, SymbolNameRef::Static("entry")),
            (SymbolKind::TypeParameter, SymbolNameRef::Static("limit")),
            (SymbolKind::Parameter, SymbolNameRef::Static("v")),
            (SymbolKind::Parameter, SymbolNameRef::Static("caller_v")),
            (SymbolKind::Parameter, SymbolNameRef::Static("caller_other")),
            (SymbolKind::Parameter, SymbolNameRef::Static("caller_n")),
            (SymbolKind::Parameter, SymbolNameRef::Static("caller_bad")),
            (SymbolKind::Machine, SymbolNameRef::Static("caller_machine")),
        ]),
    );
    let handles: Vec<_> = children.handles().collect();
    let base = symbols::BUILTIN_TYPE_COUNT;
    let view_sym = handles[base];
    let view_ptr = handles[base + 1];
    let other_sym = handles[base + 2];
    let other_val = handles[base + 3];
    let helper_sym = handles[base + 4];
    let helper_state = handles[base + 5];
    let limit_param = handles[base + 6];
    let param_v = handles[base + 7];
    let caller_v = handles[base + 8];
    let caller_other = handles[base + 9];
    let caller_n = handles[base + 10];
    let caller_bad = handles[base + 11];
    let caller_sym = handles[base + 12];

    let mut typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let u32_symbol = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
        .unwrap();
    let i32_symbol = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::signed(32)))
        .unwrap();
    let bool_symbol = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Bool)
        .unwrap();
    let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: u32_symbol,
        name: Identifier::generated("u32"),
    });
    let i32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: i32_symbol,
        name: Identifier::generated("i32"),
    });
    let bool_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: bool_symbol,
        name: Identifier::generated("bool"),
    });

    let shared_u32_a = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: u32_ref,
            access: language_core::ReferenceAccess::Shared,
            lifetime: Some(Identifier::generated("a")),
        });
    let view_lifetimes = vec![Identifier::generated("a")];
    let view_members = typed
        .data_members
        .insert_many([DataMember::Field(DataField {
            symbol: view_ptr,
            name: Identifier::generated("ptr"),
            type_reference: shared_u32_a,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        })]);
    typed.push_data_definition(DataDefinition {
        symbol: view_sym,
        name: Identifier::generated("View"),
        lifetime_parameters: view_lifetimes,
        members: view_members,
        ..Default::default()
    });
    let other_members = typed
        .data_members
        .insert_many([DataMember::Field(DataField {
            symbol: other_val,
            name: Identifier::generated("val"),
            type_reference: u32_ref,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        })]);
    typed.push_data_definition(DataDefinition {
        symbol: other_sym,
        name: Identifier::generated("Other"),
        members: other_members,
        ..Default::default()
    });

    let callee_view_ref = typed
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: view_sym,
            base_name: Identifier::generated("View"),
            lifetime_arguments: vec![Identifier::generated("a")],
            arguments: arena::HandleSpan::empty(),
        });
    let caller_view_ref = typed
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: view_sym,
            base_name: Identifier::generated("View"),
            lifetime_arguments: vec![Identifier::generated("caller")],
            arguments: arena::HandleSpan::empty(),
        });
    let other_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: other_sym,
        name: Identifier::generated("Other"),
    });

    let name_expr = |typed: &mut TypedTrees, symbol, text: &str| {
        let path = NamePath::resolved(vec![Identifier::generated(text)], symbol, symbol);
        typed.expression_table.insert_name_path(&path)
    };
    let limit_read1 = name_expr(&mut typed, limit_param, "limit");
    let limit_read2 = name_expr(&mut typed, limit_param, "limit");
    let helper_body =
        typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Equal,
                left: limit_read1,
                right: limit_read2,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
            }));
    let helper_tparams = typed.data_type_parameters.insert_many([TypeParameter {
        symbol: limit_param,
        name: Identifier::generated("limit"),
        kind: TypeParameterKind::Value {
            type_reference: u32_ref,
        },
        ..Default::default()
    }]);
    let helper_params = typed.state_parameters.insert_many([StateParameter {
        symbol: param_v,
        name: Identifier::generated("v"),
        type_reference: callee_view_ref,
        is_const: false,
        is_mutable: false,
        relevance: language_core::BindingRelevance::Relevant,
    }]);
    let helper_stmts = typed
        .statement_table
        .insert_statements([StatementNode::Expression(helper_body)]);
    let helper_states = typed.machine_states.insert_many([State {
        symbol: helper_state,
        parameters: helper_params,
        return_type: bool_ref,
        statement_nodes: helper_stmts,
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: helper_sym,
        lifetime_parameters: vec![Identifier::generated("a")],
        type_parameters: helper_tparams,
        states: helper_states,
        body_is_present: true,
        ..Default::default()
    });
    typed.push_machine(Machine {
        symbol: caller_sym,
        lifetime_parameters: vec![Identifier::generated("caller")],
        ..Default::default()
    });

    let caller_v_expr = name_expr(&mut typed, caller_v, "caller_v");
    let caller_other_expr = name_expr(&mut typed, caller_other, "caller_other");
    let caller_n_expr = name_expr(&mut typed, caller_n, "caller_n");
    let caller_bad_expr = name_expr(&mut typed, caller_bad, "caller_bad");
    let pos_args = typed
        .expression_table
        .insert_expression_handles([caller_v_expr]);
    let bad_rec_args = typed
        .expression_table
        .insert_expression_handles([caller_other_expr]);

    let good_arg = crate::source_state::expression::StaticMachineArgument {
        symbol: caller_n,
        ..Default::default()
    };
    let bad_arg = crate::source_state::expression::StaticMachineArgument {
        symbol: caller_bad,
        ..Default::default()
    };
    let good_app = typed.expression_table.retain_static_machine_application(
        helper_sym,
        Identifier::generated("check_view"),
        std::slice::from_ref(&good_arg),
    );
    {
        let app = typed
            .expression_table
            .static_machine_application_mut(good_app);
        app.lexical_owner = caller_sym;
        app.binding_declaration = helper_sym;
    }
    typed
        .expression_table
        .set_static_machine_application_bindings(
            good_app,
            &[StaticMachineBinding {
                parameter: limit_param,
                value: StaticMachineBindingValue::RuntimeValue {
                    type_reference: u32_ref,
                    subject: caller_n,
                    expression: caller_n_expr,
                },
            }],
        );
    let bad_val_app = typed.expression_table.retain_static_machine_application(
        helper_sym,
        Identifier::generated("check_view"),
        std::slice::from_ref(&bad_arg),
    );
    {
        let app = typed
            .expression_table
            .static_machine_application_mut(bad_val_app);
        app.lexical_owner = caller_sym;
        app.binding_declaration = helper_sym;
    }
    typed
        .expression_table
        .set_static_machine_application_bindings(
            bad_val_app,
            &[StaticMachineBinding {
                parameter: limit_param,
                value: StaticMachineBindingValue::RuntimeValue {
                    type_reference: i32_ref,
                    subject: caller_bad,
                    expression: caller_bad_expr,
                },
            }],
        );

    let id = MachineId::new(1).unwrap();
    let mut program = Program::new(&typed, false);
    program.lifetime_owner = caller_sym;
    let caller_view_ty = program.value_type(id, caller_view_ref).unwrap();
    let other_ty = program.value_type(id, other_ref).unwrap();
    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let i32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
    let slots = [
        crate::read::Slot {
            symbol: caller_v,
            value_type: caller_view_ty,
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        },
        crate::read::Slot {
            symbol: caller_other,
            value_type: other_ty,
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        },
    ];
    let bound = [
        (
            caller_n,
            ScalarTerm::value(ValueId::new(1).unwrap(), u32_scalar),
        ),
        (
            caller_bad,
            ScalarTerm::value(ValueId::new(2).unwrap(), i32_scalar),
        ),
    ];
    let scope = ClauseScope {
        slots: &slots,
        values: &[],
        bound: &bound,
        owner: caller_sym,
        result: ResultTerm::Absent("unused"),
        subject: None,
        formal_fields: true,
        logical: None,
    };

    // Positive twin: `TypeParameterKind::Value` runtime value + lifetime-bearing `View<'caller>`
    // record unfold cleanly and keep the caller's region on `callee_slots`.
    let pos_call = TableCallExpression {
        target_symbol: helper_sym,
        arguments: pos_args,
        machine_arguments: Box::new([good_arg.clone()]),
        authored_machine_application: good_app,
        ..Default::default()
    };
    let unfolded = match program.unfold_machine(
        id,
        &scope,
        source_text::SourceSpan::default(),
        &[caller_v_expr],
        &pos_call,
        helper_sym,
    ) {
        Ok(unfolded) => unfolded,
        Err(err) => panic!(
            "value static parameter and lifetime-bearing record must unfold cleanly: {err:?}"
        ),
    };
    assert_eq!(unfolded.callee_slots.len(), 1);
    assert_eq!(unfolded.callee_slots[0].value_type, caller_view_ty);
    assert_eq!(unfolded.bound.len(), 1);
    assert_eq!(unfolded.bound[0].0, limit_param);

    // Negative twin 1: mistyped runtime value for `TypeParameterKind::Value` rejects as Violation.
    let bad_val_call = TableCallExpression {
        target_symbol: helper_sym,
        arguments: pos_args,
        machine_arguments: Box::new([bad_arg]),
        authored_machine_application: bad_val_app,
        ..Default::default()
    };
    let bad_val_err = program
        .unfold_machine(
            id,
            &scope,
            source_text::SourceSpan::default(),
            &[caller_v_expr],
            &bad_val_call,
            helper_sym,
        )
        .err()
        .expect("mistyped value static argument must reject");
    assert_eq!(bad_val_err.reason, RefusalReason::Violation);

    // Negative twin 2: different record type passed for `View<'a>` rejects.
    let bad_rec_call = TableCallExpression {
        target_symbol: helper_sym,
        arguments: bad_rec_args,
        machine_arguments: Box::new([good_arg]),
        authored_machine_application: good_app,
        ..Default::default()
    };
    assert!(
        program
            .unfold_machine(
                id,
                &scope,
                source_text::SourceSpan::default(),
                &[caller_other_expr],
                &bad_rec_call,
                helper_sym,
            )
            .is_err()
    );
}

#[test]
fn bind_clause_local_classifies_type_mismatches_as_violation_and_unprojected_record_as_unsupported()
 {
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::{ExpressionNode, TableNamePath};
    use crate::source_state::statement::TableLocalData;
    use crate::source_symbols::SymbolTableBuilder;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralTypeId};
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::{Unsupported, Violation};

    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let mut children = symbols
        .insert_children(
            root,
            [
                (SymbolKind::State, SymbolNameRef::Static("owner")),
                (SymbolKind::Parameter, SymbolNameRef::Static("p")),
                (SymbolKind::Local, SymbolNameRef::Static("loc")),
            ],
        )
        .handles();
    let owner = children.next().unwrap();
    let param_p = children.next().unwrap();
    let local_sym = children.next().unwrap();

    let mut typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let int_five = typed.expression_table.insert(ExpressionNode::Integer(
        numeric_literals::IntegerLiteral::from_value(5),
    ));
    let bool_true = typed.expression_table.insert(ExpressionNode::Boolean(true));
    let mut p_members = arena::HandleSpan::empty();
    typed.expression_table.push_name_path_member(
        &mut p_members,
        crate::source_state::name::Identifier::generated("p"),
    );
    let p_name = typed
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath {
            members: p_members,
            symbol: param_p,
            ..Default::default()
        }));

    let u32_ty = ValueType::plain(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
    ));
    let pair_ty = ValueType::record(StructuralTypeId::new(1).unwrap());
    let other_ty = ValueType::record(StructuralTypeId::new(2).unwrap());

    let slots = [crate::read::Slot {
        symbol: param_p,
        value_type: pair_ty,
        assignable: false,
        homed: false,
        erased: false,
        borrowed: None,
        borrowed_regions: crate::body::Regions::NONE,
    }];
    let scope = ClauseScope {
        slots: &slots,
        values: &[None],
        bound: &[],
        owner,
        result: ResultTerm::Absent("unused"),
        subject: None,
        formal_fields: true,
        logical: None,
    };
    let id = MachineId::new(1).unwrap();
    let mut program = Program::new(&typed, false);
    let mut bindings = Vec::new();

    // Positive twin 1: matching scalar local binds cleanly.
    let ok_scalar = TableLocalData {
        symbol: local_sym,
        initial_value: int_five,
        ..Default::default()
    };
    program
        .bind_clause_local(id, &scope, &ok_scalar, u32_ty, &mut bindings)
        .expect("matching scalar local must bind");
    assert_eq!(bindings.len(), 1);

    // Negative twin 1: scalar local with wrong initializer type rejects as Violation.
    let bad_scalar = TableLocalData {
        symbol: local_sym,
        initial_value: bool_true,
        ..Default::default()
    };
    let scalar_err = program
        .bind_clause_local(id, &scope, &bad_scalar, u32_ty, &mut bindings)
        .expect_err("mistyped scalar local must reject");
    assert_eq!(scalar_err.reason, Violation);

    // Positive twin 2: matching projected record local binds cleanly.
    let ok_record = TableLocalData {
        symbol: local_sym,
        initial_value: p_name,
        ..Default::default()
    };
    program
        .bind_clause_local(id, &scope, &ok_record, pair_ty, &mut bindings)
        .expect("matching projected record local must bind");

    // Negative twin 2: projected record local with wrong record type rejects as Violation.
    let rec_err = program
        .bind_clause_local(id, &scope, &ok_record, other_ty, &mut bindings)
        .expect_err("mistyped record local must reject");
    assert_eq!(rec_err.reason, Violation);

    // Unprojected record local initializer stays Unsupported.
    let unproj_record = TableLocalData {
        symbol: local_sym,
        initial_value: int_five,
        ..Default::default()
    };
    let unproj_err = program
        .bind_clause_local(id, &scope, &unproj_record, pair_ty, &mut bindings)
        .expect_err("unprojected record local must stay Unsupported");
    assert_eq!(unproj_err.reason, Unsupported);
}
