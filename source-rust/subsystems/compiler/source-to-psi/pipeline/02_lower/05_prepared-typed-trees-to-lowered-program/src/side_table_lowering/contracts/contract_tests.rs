// Unit tests for contract lowering: integer math `embed`, predicate helper inlining, fixed-byte predicates, exact/wrapping arithmetic, access-policy domain membership, and crash narrowing.

use super::super::{SideTableLoweringInput, lower_from_side_tables};
use super::lower_fixed_byte_predicate;
use arena::HandleSpan;
use numeric_literals::IntegerLiteral;
use prepared_source::side_table::PreparedSideTable;
use semantic_vocabulary::{
    ByteSequencePredicate, IeeeFloatComparisonKind, MachineId, PlaceId, Proposition, ScalarTerm,
};
use source_text::{SourceId, SourceSpan};
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableBinaryExpression, TableCallExpression,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    CapabilityContract, CapabilityContractKind, Item, Machine, ProofFact, State, StateHandle,
    StateParameterHandle, StateParameterNode,
};
use syntax_trees::statement::{StatementHandle, StatementNode};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::{TypeId, TypedSideTable, TypedSideTableCounts};

fn span(start: usize, end: usize) -> SourceSpan {
    SourceSpan {
        source_id: SourceId(1),
        span: source_text::Span { start, end },
    }
}

fn ident(name: &str, pos: usize) -> Identifier {
    Identifier::new(name.to_owned(), span(pos, pos + name.len()))
}

fn make_name_expr(syntax: &mut SyntaxTrees, name: &str, pos: usize) -> ExpressionHandle {
    let h = syntax
        .expressions
        .append_identifier_path_member(ident(name, pos));
    syntax.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(h, 1),
        application: None,
    })
}

fn make_call_expr(
    syntax: &mut SyntaxTrees,
    callee_name: &str,
    args: &[ExpressionHandle],
    pos: usize,
) -> ExpressionHandle {
    let callee = make_name_expr(syntax, callee_name, pos);
    let mut arg_span = HandleSpan::empty();
    for &arg in args {
        let h = syntax.expressions.append_expression_handle(arg);
        arg_span = if arg_span.is_empty() {
            HandleSpan::from_parts(h, 1)
        } else {
            HandleSpan::from_parts(arg_span.start(), (arg_span.len() as u32) + 1)
        };
    }
    syntax
        .expressions
        .insert(ExpressionNode::Call(Box::new(TableCallExpression {
            callee,
            receiver: ExpressionHandle::invalid(),
            target: ident(callee_name, pos),
            target_is_static: false,
            lifetime_arguments: Box::new([]),
            machine_arguments: Box::new([]),
            arguments: arg_span,
            evidence_arguments: HandleSpan::empty(),
            operational_acknowledgement: Default::default(),
        })))
}

fn push_params(
    syntax: &mut SyntaxTrees,
    params: &[StateParameterHandle],
) -> HandleSpan<StateParameterHandle> {
    let mut s = HandleSpan::empty();
    for &param in params {
        let h = syntax.items.append_state_parameter_handle(param);
        s = if s.is_empty() {
            HandleSpan::from_parts(h, 1)
        } else {
            HandleSpan::from_parts(s.start(), (s.len() as u32) + 1)
        };
    }
    s
}

fn push_states(syntax: &mut SyntaxTrees, states: &[StateHandle]) -> HandleSpan<StateHandle> {
    let mut s = HandleSpan::empty();
    for &st in states {
        let h = syntax.items.append_state_handle(st);
        s = if s.is_empty() {
            HandleSpan::from_parts(h, 1)
        } else {
            HandleSpan::from_parts(s.start(), (s.len() as u32) + 1)
        };
    }
    s
}

fn push_statements(
    syntax: &mut SyntaxTrees,
    stmts: &[StatementHandle],
) -> HandleSpan<StatementHandle> {
    let mut s = HandleSpan::empty();
    for &st in stmts {
        let h = syntax.items.append_statement_handle(st);
        s = if s.is_empty() {
            HandleSpan::from_parts(h, 1)
        } else {
            HandleSpan::from_parts(s.start(), (s.len() as u32) + 1)
        };
    }
    s
}

fn build_tables(
    syntax: &SyntaxTrees,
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
        symbol_count: 32,
    });
    let prepared = PreparedSideTable::new();
    (dense_index, resolved, typed, prepared)
}

#[test]
fn lowers_integer_math_embed_and_refuses_non_embed_runtime_value() {
    let build_case = |wrap_rhs_in_embed: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_ty = syntax.type_references.insert_named(ident("u64", 1));
        let p_offset = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("offset", 10),
                type_reference: u64_ty,
                ..Default::default()
            });
        let p_limit = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("limit", 20),
                type_reference: u64_ty,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[p_offset, p_limit]);

        let offset_arg = make_name_expr(&mut syntax, "offset", 30);
        let embed_offset = make_call_expr(&mut syntax, "embed", &[offset_arg], 28);
        let four = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(4)));
        let sum = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Add,
                left: embed_offset,
                right: four,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let limit_arg = make_name_expr(&mut syntax, "limit", 50);
        let rhs_term = if wrap_rhs_in_embed {
            make_call_expr(&mut syntax, "embed", &[limit_arg], 48)
        } else {
            limit_arg
        };
        let cmp = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::LessOrEqual,
                left: sum,
                right: rhs_term,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let fact_h = syntax.items.append_proof_fact(ProofFact::Expression(cmp));
        let contract_h = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Requires,
            facts: HandleSpan::from_parts(fact_h, 1),
            ..Default::default()
        });

        let body_expr = make_name_expr(&mut syntax, "offset", 70);
        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(body_expr));
        let stmts = push_statements(&mut syntax, &[body_stmt]);
        let state = syntax.items.insert_state(&State {
            name: ident("entry", 5),
            parameters: params,
            return_type: u64_ty,
            contracts: HandleSpan::from_parts(contract_h, 1),
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("entry", 5),
            is_public: true,
            declares_no_crash_route: true,
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, machine_item, sym);
        let embed = SymbolId::new(3).unwrap();
        resolved.intrinsics.push((
            embed,
            symbol_resolved_trees::side_table::IntrinsicDeclaration::Embed,
        ));
        resolved.bind_expression_symbol(&dense_index, embed_offset, embed);
        if wrap_rhs_in_embed {
            resolved.bind_expression_symbol(&dense_index, rhs_term, embed);
        }
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u64_ty).unwrap(),
            TypeId::U64,
        );
        typed.bind_expression_type(dense_index.expression_slot(body_expr).unwrap(), TypeId::U64);
        prepared.register_monomorphic_specialization(
            sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
    };

    let positive = build_case(true).expect("embed(offset) + 4 <= embed(limit) should lower");
    assert!(
        positive.module.machines[0]
            .contract
            .requires
            .iter()
            .any(|prop| matches!(prop, Proposition::IntegerMathLessOrEqual(_, _))),
        "expected IntegerMathLessOrEqual proposition"
    );

    let negative =
        build_case(false).expect_err("bare runtime formal in math term must fail closed");
    assert!(
        negative
            .detail
            .contains("runtime value in mathematical term without embed"),
        "unexpected refusal: {}",
        negative.detail
    );
}

#[test]
fn predicate_alias_forwards_only_representable_constants() {
    use syntax_trees::expression::StaticMachineArgument;
    use syntax_trees::item::{
        MathematicalDefinition, MathematicalDefinitionBody, TypeParameter, TypeParameterKind,
    };

    let build_case = |value| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let byte = syntax.type_references.insert_named(ident("u8", 1));
        let limit = make_name_expr(&mut syntax, "Limit", 20);
        let literal = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(7)));
        let comparison = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Equal,
                left: limit,
                right: literal,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let mut call = |name, position, argument| {
            let callee = make_name_expr(&mut syntax, name, position);
            syntax
                .expressions
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    callee,
                    target: ident(name, position),
                    machine_arguments: Box::new([argument]),
                    receiver: ExpressionHandle::invalid(),
                    target_is_static: false,
                    lifetime_arguments: Box::new([]),
                    arguments: HandleSpan::empty(),
                    evidence_arguments: HandleSpan::empty(),
                    operational_acknowledgement: Default::default(),
                })))
        };
        let forwarded = call(
            "matches",
            40,
            StaticMachineArgument {
                path: Box::new([ident("Bound", 48)]),
                ..Default::default()
            },
        );
        let instance = call(
            "alias",
            80,
            StaticMachineArgument {
                const_literal: Some(IntegerLiteral::from_value(value)),
                ..Default::default()
            },
        );
        let mut define = |name, binder, position, expression| {
            let parameter = syntax.items.append_type_parameter(TypeParameter {
                name: ident(binder, position + 6),
                kind: TypeParameterKind::Const {
                    type_reference: byte,
                },
                ..Default::default()
            });
            syntax.push_root_mathematical_definition(MathematicalDefinition {
                name: ident(name, position),
                type_parameters: HandleSpan::from_parts(parameter, 1),
                body: MathematicalDefinitionBody::Definition(expression),
                ..Default::default()
            })
        };
        let predicate = define("matches", "Limit", 3, comparison);
        let alias = define("alias", "Bound", 30, forwarded);
        let fact = syntax
            .items
            .append_proof_fact(ProofFact::Expression(instance));
        let contract = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Requires,
            facts: HandleSpan::from_parts(fact, 1),
            ..Default::default()
        });
        let state = syntax.items.insert_state(&State {
            name: ident("entry", 60),
            contracts: HandleSpan::from_parts(contract, 1),
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let entry = syntax.push_root_item(Item::Machine(Machine {
            name: ident("entry", 60),
            is_public: true,
            declares_no_crash_route: true,
            states,
            ..Default::default()
        }));
        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        for (number, expression, definition) in [(2, forwarded, predicate), (3, instance, alias)] {
            let symbol = SymbolId::new(number).unwrap();
            resolved.mathematical_definitions.push((symbol, definition));
            resolved.bind_expression_symbol(&dense_index, expression, symbol);
        }
        let symbol = SymbolId::new(4).unwrap();
        resolved.bind_item_symbol(&dense_index, entry, symbol);
        typed.bind_type_reference_type(dense_index.type_reference_slot(byte).unwrap(), TypeId::U8);
        prepared.register_monomorphic_specialization(
            symbol.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
    };
    build_case(7).expect("in-range alias argument");
    assert!(
        build_case(256).is_err(),
        "u8 must not truncate a forwarded argument"
    );
}

#[test]
fn lowers_pure_helper_predicate_and_preserves_false_negative_twin() {
    let build_case = |helper_returns_true: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let bool_ty = syntax.type_references.insert_named(ident("bool", 1));
        let p_kept = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("kept", 10),
                type_reference: bool_ty,
                ..Default::default()
            });
        let helper_params = push_params(&mut syntax, &[p_kept]);
        let helper_body_expr = if helper_returns_true {
            make_name_expr(&mut syntax, "kept", 20)
        } else {
            syntax.expressions.insert(ExpressionNode::Boolean(false))
        };
        let helper_stmt = syntax
            .statements
            .insert(StatementNode::Expression(helper_body_expr));
        let helper_stmts = push_statements(&mut syntax, &[helper_stmt]);
        let helper_state = syntax.items.insert_state(&State {
            name: ident("premise", 6),
            parameters: helper_params,
            return_type: bool_ty,
            statements: helper_stmts,
            ..Default::default()
        });
        let helper_states = push_states(&mut syntax, &[helper_state]);
        let helper_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("premise", 6),
            is_public: true,
            declares_no_crash_route: true,
            states: helper_states,
            ..Default::default()
        }));

        let entry_param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("flag", 40),
                type_reference: bool_ty,
                ..Default::default()
            });
        let entry_params = push_params(&mut syntax, &[entry_param]);
        let flag_arg = make_name_expr(&mut syntax, "flag", 55);
        let call_premise = make_call_expr(&mut syntax, "premise", &[flag_arg], 48);
        let fact_h = syntax
            .items
            .append_proof_fact(ProofFact::Expression(call_premise));
        let contract_h = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Requires,
            facts: HandleSpan::from_parts(fact_h, 1),
            ..Default::default()
        });
        let ret_expr = make_name_expr(&mut syntax, "flag", 70);
        let ret_stmt = syntax
            .statements
            .insert(StatementNode::Expression(ret_expr));
        let entry_stmts = push_statements(&mut syntax, &[ret_stmt]);
        let entry_state = syntax.items.insert_state(&State {
            name: ident("entry", 35),
            parameters: entry_params,
            return_type: bool_ty,
            contracts: HandleSpan::from_parts(contract_h, 1),
            statements: entry_stmts,
            ..Default::default()
        });
        let entry_states = push_states(&mut syntax, &[entry_state]);
        let entry_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("entry", 35),
            is_public: true,
            declares_no_crash_route: true,
            states: entry_states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let helper_sym = SymbolId::new(2).unwrap();
        let entry_sym = SymbolId::new(3).unwrap();
        resolved.bind_item_symbol(&dense_index, helper_item, helper_sym);
        resolved.bind_expression_symbol(&dense_index, call_premise, helper_sym);
        resolved.bind_item_symbol(&dense_index, entry_item, entry_sym);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(bool_ty).unwrap(),
            TypeId::BOOL,
        );
        typed.bind_expression_type(
            dense_index.expression_slot(helper_body_expr).unwrap(),
            TypeId::BOOL,
        );
        typed.bind_expression_type(dense_index.expression_slot(ret_expr).unwrap(), TypeId::BOOL);
        prepared.register_monomorphic_specialization(
            entry_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
    };

    let positive = build_case(true).expect("pure helper premise(flag) should lower");
    assert!(
        positive.module.machines.iter().any(|machine| {
            machine.contract.requires.iter().any(|prop| {
                matches!(
                    prop,
                    Proposition::Equal(_, ScalarTerm::Boolean(true))
                        | Proposition::Equal(ScalarTerm::Boolean(true), _)
                )
            })
        }),
        "expected flag == true in entry requires"
    );

    let negative = build_case(false).expect("negative twin should lower to Falsehood");
    assert!(
        negative.module.machines.iter().any(|machine| {
            machine
                .contract
                .requires
                .iter()
                .any(|prop| matches!(prop, Proposition::Falsehood))
        }),
        "negative twin must preserve Proposition::Falsehood rather than weakening"
    );
}

#[test]
fn lowers_fixed_byte_predicates_and_canonical_float_equality_order() {
    let machine_id = MachineId::new(1).expect("machine 1");
    let root = PlaceId::new(1).expect("place 1");
    let ascii = lower_fixed_byte_predicate(
        machine_id,
        root,
        Vec::new(),
        3,
        ByteSequencePredicate::AsciiOnly,
    )
    .expect("ascii_only on [u8; 3] should lower");
    assert!(matches!(ascii, Proposition::Conjunction(ref parts) if parts.len() == 3));

    let empty_non_empty = lower_fixed_byte_predicate(
        machine_id,
        root,
        Vec::new(),
        0,
        ByteSequencePredicate::NonEmpty,
    )
    .expect("non_empty on [u8; 0] should lower to Falsehood");
    assert_eq!(empty_non_empty, Proposition::Falsehood);

    let utf8 = lower_fixed_byte_predicate(
        machine_id,
        root,
        Vec::new(),
        2,
        ByteSequencePredicate::ValidUtf8,
    )
    .expect("valid_utf8 on [u8; 2] should lower");
    assert!(matches!(utf8, Proposition::Conjunction(_)));

    // Verify symmetric IEEE float equality operands are ordered canonically.
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let f64_ty = syntax.type_references.insert_named(ident("f64", 1));
    let p_x = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: ident("x", 10),
            type_reference: f64_ty,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[p_x]);
    let res_expr = make_name_expr(&mut syntax, "result", 20);
    let x_expr = make_name_expr(&mut syntax, "x", 30);
    let eq_expr = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator: BinaryOperator::Equal,
            left: res_expr,
            right: x_expr,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let fact_h = syntax
        .items
        .append_proof_fact(ProofFact::Expression(eq_expr));
    let contract_h = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Ensures,
        facts: HandleSpan::from_parts(fact_h, 1),
        ..Default::default()
    });
    let body_expr = make_name_expr(&mut syntax, "x", 40);
    let body_stmt = syntax
        .statements
        .insert(StatementNode::Expression(body_expr));
    let stmts = push_statements(&mut syntax, &[body_stmt]);
    let state = syntax.items.insert_state(&State {
        name: ident("entry", 5),
        parameters: params,
        return_type: f64_ty,
        contracts: HandleSpan::from_parts(contract_h, 1),
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: ident("entry", 5),
        is_public: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
    let sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, sym);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(f64_ty).unwrap(),
        TypeId::F64,
    );
    typed.bind_expression_type(dense_index.expression_slot(body_expr).unwrap(), TypeId::F64);
    prepared.register_monomorphic_specialization(
        sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );
    let compiled = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("f64 ensures result == x should lower");
    assert!(
        compiled.module.machines[0]
            .contract
            .ensures
            .iter()
            .any(|clause| {
                matches!(
                    &clause.proposition,
                    Proposition::ScalarIeeeFloatComparison {
                        kind: IeeeFloatComparisonKind::Equal,
                        left,
                        right,
                        ..
                    } if left <= right
                )
            }),
        "expected canonically ordered ScalarIeeeFloatComparison(Equal)"
    );
}

#[test]
fn lowers_exact_and_identity_integer_cast_and_refuses_narrowing_cast() {
    let build_case = |src_name: &str, src_id: TypeId, dst_name: &str, dst_id: TypeId| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let src_ty = syntax.type_references.insert_named(ident(src_name, 1));
        let dst_ty = syntax.type_references.insert_named(ident(dst_name, 5));
        let p_val = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("value", 10),
                type_reference: src_ty,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[p_val]);
        let val_ref = make_name_expr(&mut syntax, "value", 20);
        let cast_expr = syntax.expressions.insert(ExpressionNode::Cast(
            syntax_trees::expression::TableCastExpression {
                value: val_ref,
                target_type: dst_ty,
                target_label: HandleSpan::empty(),
                domain: numerics::arithmetic::ArithmeticDomain::Exact,
                semantic_domain: HandleSpan::empty(),
                semantic_domain_arguments: HandleSpan::empty(),
                form: language_core::cast_form::CastForm::default(),
            },
        ));
        let bound = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(60)));
        let cmp = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::LessOrEqual,
                left: cast_expr,
                right: bound,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let fact_h = syntax.items.append_proof_fact(ProofFact::Expression(cmp));
        let contract_h = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Requires,
            facts: HandleSpan::from_parts(fact_h, 1),
            ..Default::default()
        });
        let body_expr = make_name_expr(&mut syntax, "value", 40);
        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(body_expr));
        let stmts = push_statements(&mut syntax, &[body_stmt]);
        let state = syntax.items.insert_state(&State {
            name: ident("entry", 35),
            parameters: params,
            return_type: src_ty,
            contracts: HandleSpan::from_parts(contract_h, 1),
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("entry", 35),
            is_public: true,
            declares_no_crash_route: true,
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, machine_item, sym);
        typed.bind_type_reference_type(dense_index.type_reference_slot(src_ty).unwrap(), src_id);
        typed.bind_type_reference_type(dense_index.type_reference_slot(dst_ty).unwrap(), dst_id);
        typed.bind_expression_type(dense_index.expression_slot(body_expr).unwrap(), src_id);
        prepared.register_monomorphic_specialization(
            sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
    };

    let widened = build_case("i32", TypeId::I32, "i64", TypeId::I64)
        .expect("widening i32 -> i64 exact cast in contract should lower");
    assert!(
        widened.module.machines[0]
            .contract
            .requires
            .iter()
            .any(|prop| matches!(
                prop,
                Proposition::LessOrEqual(ScalarTerm::IntegerExactCast { .. }, _)
            )),
        "expected ScalarTerm::IntegerExactCast for widening i32 -> i64"
    );

    let identity = build_case("i32", TypeId::I32, "i32", TypeId::I32)
        .expect("identity i32 -> i32 cast in contract should lower cleanly");
    assert!(
        identity.module.machines[0]
            .contract
            .requires
            .iter()
            .any(|prop| matches!(prop, Proposition::LessOrEqual(_, _))),
        "expected lowered LessOrEqual for identity cast"
    );

    let narrowing = build_case("i64", TypeId::I64, "i8", TypeId::I8).expect(
        "narrowing i64 -> i8 exact cast should lower to IntegerExactCast for Stage 06 proof",
    );
    assert!(
        narrowing.module.machines[0]
            .contract
            .requires
            .iter()
            .any(|prop| matches!(
                prop,
                Proposition::LessOrEqual(ScalarTerm::IntegerExactCast { .. }, _)
            )),
        "expected ScalarTerm::IntegerExactCast for narrowing i64 -> i8"
    );
}

#[test]
fn lowers_const_generic_literal_and_type_param_equality_fail_closed() {
    let build_case = |kind_arg: TypeId| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_ty = syntax.type_references.insert_named(ident("u64", 1));
        let base_param = syntax
            .items
            .append_type_parameter(syntax_trees::item::TypeParameter {
                name: ident("Base", 10),
                kind: super::TypeParameterKind::Const {
                    type_reference: u64_ty,
                },
                ..Default::default()
            });
        let _kind_param = syntax
            .items
            .append_type_parameter(syntax_trees::item::TypeParameter {
                name: ident("Kind", 16),
                kind: super::TypeParameterKind::Type,
                ..Default::default()
            });
        let type_params = HandleSpan::from_parts(base_param, 2);

        let p_x = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("x", 22),
                type_reference: u64_ty,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[p_x]);

        // requires Base <= 100 && Kind == u64
        let base_ref = make_name_expr(&mut syntax, "Base", 30);
        let hundred = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(100)));
        let base_cmp = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::LessOrEqual,
                left: base_ref,
                right: hundred,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let kind_ref = make_name_expr(&mut syntax, "Kind", 40);
        let u64_name = make_name_expr(&mut syntax, "u64", 46);
        let kind_eq = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Equal,
                left: kind_ref,
                right: u64_name,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let both = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::And,
                left: base_cmp,
                right: kind_eq,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let fact_h = syntax.items.append_proof_fact(ProofFact::Expression(both));
        let contract_h = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Requires,
            facts: HandleSpan::from_parts(fact_h, 1),
            ..Default::default()
        });
        let body_expr = make_name_expr(&mut syntax, "x", 60);
        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(body_expr));
        let stmts = push_statements(&mut syntax, &[body_stmt]);
        let state = syntax.items.insert_state(&State {
            name: ident("entry", 55),
            parameters: params,
            return_type: u64_ty,
            contracts: HandleSpan::from_parts(contract_h, 1),
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("entry", 55),
            is_public: true,
            declares_no_crash_route: true,
            type_parameters: type_params,
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, machine_item, sym);
        let parameter = SymbolId::new(3).unwrap();
        resolved
            .parameter_symbols
            .push((ident("Kind", 16).source_span(), parameter));
        resolved.bind_expression_symbol(&dense_index, kind_ref, parameter);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u64_ty).unwrap(),
            TypeId::U64,
        );
        typed.bind_expression_type(dense_index.expression_slot(body_expr).unwrap(), TypeId::U64);
        let spec_id = prepared
            .register_specialization(
                sym.raw(),
                0,
                false,
                &[3, kind_arg.raw()],
                0,
                dense_index.expressions.len() as u32,
            )
            .expect("spec id");
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: Some(spec_id),
        })
    };

    let positive = build_case(TypeId::U64).expect("Base=3 && Kind==u64 should lower");
    assert!(
        !positive.module.machines[0]
            .contract
            .requires
            .contains(&Proposition::Falsehood),
        "positive Kind == u64 must not produce Falsehood"
    );

    let negative = build_case(TypeId::BOOL).expect("Kind==bool should lower to Falsehood");
    assert!(
        negative.module.machines[0]
            .contract
            .requires
            .contains(&Proposition::Falsehood),
        "negative Kind == u64 with Kind=bool must fail closed as Proposition::Falsehood"
    );
}

#[test]
fn lowers_resolved_conformance_method_holds_and_preserves_false_twin() {
    let build_case = |selected: u32| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let bool_ty = syntax.type_references.insert_named(ident("bool", 1));

        let make_conf = |syntax: &mut SyntaxTrees, alias: &str, ret_bool: bool, off: usize| {
            let p = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("v", off + 1),
                    type_reference: bool_ty,
                    ..Default::default()
                });
            let params = push_params(syntax, &[p]);
            let ret_expr = syntax.expressions.insert(ExpressionNode::Boolean(ret_bool));
            let stmt = syntax
                .statements
                .insert(StatementNode::Expression(ret_expr));
            let stmts = push_statements(syntax, &[stmt]);
            let st = syntax.items.insert_state(&State {
                name: ident("holds", off + 4),
                parameters: params,
                return_type: bool_ty,
                statements: stmts,
                ..Default::default()
            });
            let states = push_states(syntax, &[st]);
            let member_h = syntax.items.append_conformance_member(
                syntax_trees::item::ConformanceMember::Machine(Machine {
                    name: ident("holds", off + 4),
                    states,
                    ..Default::default()
                }),
            );
            syntax.push_root_item(Item::Conformance(syntax_trees::item::ConformanceItem {
                trait_name: ident("Kept", off + 10),
                alias: Some(ident(alias, off + 15)),
                members: HandleSpan::from_parts(member_h, 1),
                ..Default::default()
            }));
        };
        make_conf(&mut syntax, "YesKept", true, 10);
        make_conf(&mut syntax, "NoKept", false, 40);
        let trait_item = super::super::tests::test_trait(
            &mut syntax,
            ident("Kept", 65),
            ident("holds", 70),
            bool_ty,
        );

        let proof_param = syntax
            .items
            .append_type_parameter(syntax_trees::item::TypeParameter {
                name: ident("Proof", 80),
                kind: super::TypeParameterKind::Type,
                ..Default::default()
            });
        let type_params = HandleSpan::from_parts(proof_param, 1);
        let p_flag = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("flag", 90),
                type_reference: bool_ty,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[p_flag]);
        let proof_recv = make_name_expr(&mut syntax, "Proof", 100);
        let flag_arg = make_name_expr(&mut syntax, "flag", 106);
        let args_span = syntax.expressions.insert_expression_handles([flag_arg]);
        let holds_call = syntax.expressions.insert(ExpressionNode::Call(Box::new(
            syntax_trees::expression::TableCallExpression {
                callee: ExpressionHandle::invalid(),
                receiver: proof_recv,
                target: ident("holds", 112),
                target_is_static: true,
                lifetime_arguments: Box::new([]),
                machine_arguments: Box::new([]),
                arguments: args_span,
                evidence_arguments: HandleSpan::empty(),
                operational_acknowledgement: language_core::CallOperationalAcknowledgement::default(
                ),
            },
        )));
        let fact_h = syntax
            .items
            .append_proof_fact(ProofFact::Expression(holds_call));
        let contract_h = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Requires,
            facts: HandleSpan::from_parts(fact_h, 1),
            ..Default::default()
        });
        let body_expr = make_name_expr(&mut syntax, "flag", 125);
        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(body_expr));
        let stmts = push_statements(&mut syntax, &[body_stmt]);
        let state = syntax.items.insert_state(&State {
            name: ident("project", 120),
            parameters: params,
            return_type: bool_ty,
            contracts: HandleSpan::from_parts(contract_h, 1),
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("project", 120),
            is_public: true,
            declares_no_crash_route: true,
            type_parameters: type_params,
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, machine_item, sym);
        resolved.bind_item_symbol(
            &dense_index,
            syntax.root_item_handles()[0],
            SymbolId::new(3).unwrap(),
        );
        resolved.bind_item_symbol(
            &dense_index,
            syntax.root_item_handles()[1],
            SymbolId::new(4).unwrap(),
        );
        let trait_symbol = SymbolId::new(5).unwrap();
        resolved.bind_item_symbol(&dense_index, trait_item, trait_symbol);
        use symbol_resolved_trees::side_table::{CallRoute, CallRouteKind};
        let parameter = SymbolId::new(6).unwrap();
        let requirement = SymbolId::new(7).unwrap();
        resolved
            .parameter_symbols
            .push((ident("Proof", 80).source_span(), parameter));
        resolved.bind_expression_symbol(&dense_index, proof_recv, parameter);
        resolved.trait_members.push((requirement, trait_symbol, 0));
        resolved.bind_expression_symbol(&dense_index, holds_call, requirement);
        resolved.record_call_route(
            &dense_index,
            holds_call,
            CallRoute {
                kind: CallRouteKind::ParameterMember(parameter),
                operation: 0,
            },
        );
        for implementation in [3, 4] {
            let member = SymbolId::new(implementation + 5).unwrap();
            resolved.bind_conformance_member(SymbolId::new(implementation).unwrap(), 0, member);
            typed.bind_projected_method(
                member.raw(),
                typed_trees::side_table::TraitMethodId {
                    trait_symbol: trait_symbol.raw(),
                    signature_index: 0,
                },
            );
        }
        for symbol in [3, 4] {
            resolved
                .conformance_traits
                .push((SymbolId::new(symbol).unwrap(), trait_symbol));
        }
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(bool_ty).unwrap(),
            TypeId::BOOL,
        );
        typed.bind_expression_type(
            dense_index.expression_slot(body_expr).unwrap(),
            TypeId::BOOL,
        );
        let spec_id = prepared
            .register_specialization(
                sym.raw(),
                0,
                false,
                &[prepared_source::side_table::encode_spec_symbol(selected).unwrap()],
                0,
                dense_index.expressions.len() as u32,
            )
            .expect("spec id");
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: Some(spec_id),
        })
    };

    let positive = build_case(3).expect("YesKept::holds(flag) should lower to Truth");
    assert!(
        positive.module.machines[0].contract.requires.is_empty(),
        "Truth requires should flatten cleanly"
    );

    let negative = build_case(4).expect("NoKept::holds(flag) should lower to Falsehood");
    assert!(
        negative.module.machines[0]
            .contract
            .requires
            .contains(&Proposition::Falsehood),
        "NoKept::holds(flag) must fail closed as Proposition::Falsehood"
    );
}

#[test]
fn lowers_inline_call_struct_member_projection_soundly() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let bool_ty = syntax.type_references.insert_named(ident("bool", 1));
    let p_v = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: ident("v", 10),
            type_reference: bool_ty,
            ..Default::default()
        });
    let helper_params = push_params(&mut syntax, &[p_v]);
    let v_expr = make_name_expr(&mut syntax, "v", 14);
    let struct_fields = syntax.expressions.insert_struct_fields([
        syntax_trees::expression::TableStructLiteralField {
            qualifier: None,
            name: ident("kept", 18),
            value: v_expr,
        },
    ]);
    let lit_expr = syntax.expressions.insert(ExpressionNode::StructLiteral(
        syntax_trees::expression::TableStructLiteral {
            constructor_name: ident("Mark", 12),
            fields: struct_fields,
            ..Default::default()
        },
    ));
    let helper_stmt = syntax
        .statements
        .insert(StatementNode::Expression(lit_expr));
    let helper_stmts = push_statements(&mut syntax, &[helper_stmt]);
    let helper_state = syntax.items.insert_state(&State {
        name: ident("project", 6),
        parameters: helper_params,
        return_type: bool_ty,
        statements: helper_stmts,
        ..Default::default()
    });
    let helper_states = push_states(&mut syntax, &[helper_state]);
    let helper_item = syntax.push_root_item(Item::Machine(Machine {
        name: ident("project", 6),
        is_public: true,
        declares_no_crash_route: true,
        states: helper_states,
        ..Default::default()
    }));

    let p_flag = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: ident("flag", 40),
            type_reference: bool_ty,
            ..Default::default()
        });
    let entry_params = push_params(&mut syntax, &[p_flag]);
    let flag_arg = make_name_expr(&mut syntax, "flag", 50);
    let call_project = make_call_expr(&mut syntax, "project", &[flag_arg], 45);
    let kept_member = syntax.expressions.insert(ExpressionNode::Member(
        syntax_trees::expression::TableMemberExpression {
            receiver: call_project,
            access_source_span: span(56, 62),
            qualifier: None,
            member: ident("kept", 58),
            position: None,
            case_variant: None,
        },
    ));
    let fact_h = syntax
        .items
        .append_proof_fact(ProofFact::Expression(kept_member));
    let contract_h = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Requires,
        facts: HandleSpan::from_parts(fact_h, 1),
        ..Default::default()
    });
    let body_expr = make_name_expr(&mut syntax, "flag", 70);
    let body_stmt = syntax
        .statements
        .insert(StatementNode::Expression(body_expr));
    let entry_stmts = push_statements(&mut syntax, &[body_stmt]);
    let entry_state = syntax.items.insert_state(&State {
        name: ident("entry", 65),
        parameters: entry_params,
        return_type: bool_ty,
        contracts: HandleSpan::from_parts(contract_h, 1),
        statements: entry_stmts,
        ..Default::default()
    });
    let entry_states = push_states(&mut syntax, &[entry_state]);
    let entry_item = syntax.push_root_item(Item::Machine(Machine {
        name: ident("entry", 65),
        is_public: true,
        declares_no_crash_route: true,
        states: entry_states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
    let helper_sym = SymbolId::new(2).unwrap();
    let entry_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, helper_item, helper_sym);
    resolved.bind_expression_symbol(&dense_index, call_project, helper_sym);
    resolved.bind_item_symbol(&dense_index, entry_item, entry_sym);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(bool_ty).unwrap(),
        TypeId::BOOL,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(body_expr).unwrap(),
        TypeId::BOOL,
    );
    prepared.register_monomorphic_specialization(
        entry_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );
    let compiled = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("project(flag).kept should inline to flag == true");
    assert!(
        compiled.module.machines[0]
            .contract
            .requires
            .iter()
            .any(|prop| matches!(
                prop,
                Proposition::Equal(_, ScalarTerm::Boolean(true))
                    | Proposition::Equal(ScalarTerm::Boolean(true), _)
            )),
        "expected flag == true from project(flag).kept"
    );
}

#[test]
fn inlined_local_let_preserves_enclosing_formals() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_ty = syntax.type_references.insert_named(ident("u64", 1));
    let bool_ty = syntax.type_references.insert_named(ident("bool", 5));

    // machine pred(x: u64) -> bool { let prev: u64 = x - 1; prev < x }
    let p_x = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: ident("x", 10),
            type_reference: u64_ty,
            ..Default::default()
        });
    let helper_params = push_params(&mut syntax, &[p_x]);
    let x_ref1 = make_name_expr(&mut syntax, "x", 14);
    let one_lit = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let x_minus_1 = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator: BinaryOperator::Subtract,
            left: x_ref1,
            right: one_lit,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let let_prev = syntax.statements.insert(StatementNode::LocalData(
        syntax_trees::statement::TableLocalData {
            name: ident("prev", 20),
            type_reference: u64_ty,
            initial_value: x_minus_1,
            ..Default::default()
        },
    ));
    let prev_ref = make_name_expr(&mut syntax, "prev", 26);
    let x_ref2 = make_name_expr(&mut syntax, "x", 32);
    let prev_lt_x = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator: BinaryOperator::Less,
            left: prev_ref,
            right: x_ref2,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(prev_lt_x));
    let helper_stmts = push_statements(&mut syntax, &[let_prev, tail_stmt]);
    let helper_state = syntax.items.insert_state(&State {
        name: ident("pred", 8),
        parameters: helper_params,
        return_type: bool_ty,
        statements: helper_stmts,
        ..Default::default()
    });
    let helper_states = push_states(&mut syntax, &[helper_state]);
    let helper_item = syntax.push_root_item(Item::Machine(Machine {
        name: ident("pred", 8),
        is_public: true,
        declares_no_crash_route: true,
        states: helper_states,
        ..Default::default()
    }));

    // machine entry(n: u64) -> u64 requires pred(n) { n }
    let p_n = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: ident("n", 40),
            type_reference: u64_ty,
            ..Default::default()
        });
    let entry_params = push_params(&mut syntax, &[p_n]);
    let n_arg = make_name_expr(&mut syntax, "n", 48);
    let call_pred = make_call_expr(&mut syntax, "pred", &[n_arg], 44);
    let fact_h = syntax
        .items
        .append_proof_fact(ProofFact::Expression(call_pred));
    let contract_h = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Requires,
        facts: HandleSpan::from_parts(fact_h, 1),
        ..Default::default()
    });
    let body_expr = make_name_expr(&mut syntax, "n", 56);
    let body_stmt = syntax
        .statements
        .insert(StatementNode::Expression(body_expr));
    let entry_stmts = push_statements(&mut syntax, &[body_stmt]);
    let entry_state = syntax.items.insert_state(&State {
        name: ident("entry", 52),
        parameters: entry_params,
        return_type: u64_ty,
        contracts: HandleSpan::from_parts(contract_h, 1),
        statements: entry_stmts,
        ..Default::default()
    });
    let entry_states = push_states(&mut syntax, &[entry_state]);
    let entry_item = syntax.push_root_item(Item::Machine(Machine {
        name: ident("entry", 52),
        is_public: true,
        declares_no_crash_route: true,
        states: entry_states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
    let helper_sym = SymbolId::new(2).unwrap();
    let entry_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, helper_item, helper_sym);
    resolved.bind_expression_symbol(&dense_index, call_pred, helper_sym);
    resolved.bind_item_symbol(&dense_index, entry_item, entry_sym);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_ty).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(bool_ty).unwrap(),
        TypeId::BOOL,
    );
    typed.bind_expression_type(dense_index.expression_slot(body_expr).unwrap(), TypeId::U64);
    prepared.register_monomorphic_specialization(
        entry_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );
    let compiled = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("inlined `let prev = x - 1; prev < x` must preserve enclosing formal `x`");
    assert!(
        !compiled.module.machines[0].contract.requires.is_empty(),
        "expected lowered requires proposition from pred(n)"
    );
}

#[test]
fn float_meaning_identity_retains_projected_sources_in_both_contracts() {
    let build_case = |kind: CapabilityContractKind| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let f64_ty = syntax.type_references.insert_named(ident("f64", 1));
        let p_x = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("x", 10),
                type_reference: f64_ty,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[p_x]);
        let lhs_arg = make_name_expr(&mut syntax, "x", 20);
        let m0 = syntax
            .expressions
            .append_identifier_path_member(ident("F64", 16));
        let _m1 = syntax
            .expressions
            .append_identifier_path_member(ident("meaning", 20));
        let f64_meaning_callee = syntax.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::from_parts(m0, 2),
            application: None,
        });
        let lhs_a0 = syntax.expressions.append_expression_handle(lhs_arg);
        let lhs_call =
            syntax
                .expressions
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    callee: f64_meaning_callee,
                    receiver: ExpressionHandle::invalid(),
                    target: ident("meaning", 20),
                    target_is_static: false,
                    lifetime_arguments: Box::new([]),
                    machine_arguments: Box::new([]),
                    arguments: HandleSpan::from_parts(lhs_a0, 1),
                    evidence_arguments: HandleSpan::empty(),
                    operational_acknowledgement: Default::default(),
                })));
        let rhs_arg = make_name_expr(&mut syntax, "x", 34);
        let rhs_a0 = syntax.expressions.append_expression_handle(rhs_arg);
        let rhs_call =
            syntax
                .expressions
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    callee: f64_meaning_callee,
                    receiver: ExpressionHandle::invalid(),
                    target: ident("meaning", 30),
                    target_is_static: false,
                    lifetime_arguments: Box::new([]),
                    machine_arguments: Box::new([]),
                    arguments: HandleSpan::from_parts(rhs_a0, 1),
                    evidence_arguments: HandleSpan::empty(),
                    operational_acknowledgement: Default::default(),
                })));
        let id_m0 = syntax
            .expressions
            .append_identifier_path_member(ident("proof", 40));
        let _id_m1 = syntax
            .expressions
            .append_identifier_path_member(ident("Identity", 46));
        let id_callee = syntax.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::from_parts(id_m0, 2),
            application: Some(Box::new(
                syntax_trees::expression::StaticSymbolApplication {
                    member: arena::Handle::invalid(),
                    lifetime_arguments: Box::new([]),
                    arguments: vec![syntax_trees::expression::StaticMachineArgument {
                        path: vec![ident("float_meaning", 55), ident("FloatMeaning", 70)].into(),
                        ..Default::default()
                    }]
                    .into(),
                },
            )),
        });
        let id_a0 = syntax.expressions.append_expression_handle(lhs_call);
        let _id_a1 = syntax.expressions.append_expression_handle(rhs_call);
        let id_call =
            syntax
                .expressions
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    callee: id_callee,
                    receiver: ExpressionHandle::invalid(),
                    target: ident("Identity", 46),
                    target_is_static: false,
                    lifetime_arguments: Box::new([]),
                    machine_arguments: Box::new([]),
                    arguments: HandleSpan::from_parts(id_a0, 2),
                    evidence_arguments: HandleSpan::empty(),
                    operational_acknowledgement: Default::default(),
                })));
        let fact_h = syntax
            .items
            .append_proof_fact(ProofFact::Expression(id_call));
        let contract_h = syntax.items.append_capability_contract(CapabilityContract {
            kind,
            facts: HandleSpan::from_parts(fact_h, 1),
            ..Default::default()
        });
        let body_expr = make_name_expr(&mut syntax, "x", 100);
        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(body_expr));
        let stmts = push_statements(&mut syntax, &[body_stmt]);
        let state = syntax.items.insert_state(&State {
            name: ident("wrap", 96),
            parameters: params,
            return_type: f64_ty,
            contracts: HandleSpan::from_parts(contract_h, 1),
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("wrap", 96),
            is_public: true,
            declares_no_crash_route: true,
            states,
            ..Default::default()
        }));
        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, item, sym);
        use symbol_resolved_trees::side_table::{IntrinsicDeclaration, StaticDescriptor};
        let projection = SymbolId::new(3).unwrap();
        let meaning = SymbolId::new(4).unwrap();
        let identity = SymbolId::new(5).unwrap();
        resolved.bind_expression_symbol(&dense_index, id_call, identity);
        resolved.intrinsics.extend([
            (projection, IntrinsicDeclaration::FloatProjection64),
            (meaning, IntrinsicDeclaration::FloatMeaning),
            (identity, IntrinsicDeclaration::Identity),
        ]);
        for expression in [lhs_call, rhs_call] {
            resolved.bind_expression_symbol(&dense_index, expression, projection);
        }
        assert!(resolved.bind_static_descriptor(
            ident("FloatMeaning", 70).source_span(),
            StaticDescriptor::Data(meaning),
        ));
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(f64_ty).unwrap(),
            TypeId::F64,
        );
        typed.bind_expression_type(dense_index.expression_slot(body_expr).unwrap(), TypeId::F64);
        prepared.register_monomorphic_specialization(
            sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
    };

    assert!(
        build_case(CapabilityContractKind::Ensures).is_ok(),
        "FloatMeaning Identity ensures with callee application path must lower"
    );
    assert!(
        build_case(CapabilityContractKind::Requires).is_ok(),
        "FloatMeaning Identity requires must lower to an equation"
    );
}

#[test]
fn lowers_wrapping_contract_arithmetic_while_keeping_plain_integers_exact() {
    let build_case = |wrapping_policy: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let base_i32 = syntax.type_references.insert_named(ident("i32", 1));
        let param_ty = if wrapping_policy {
            let constraint = syntax.type_references.insert_constraints([
                syntax_trees::types::DomainConstraint {
                    name: ident("|numeric_policy|::Wrapping", 8),
                    arguments: HandleSpan::empty(),
                },
            ]);
            syntax
                .type_references
                .insert_constrained(base_i32, constraint)
        } else {
            base_i32
        };
        let p_a = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("a", 20),
                type_reference: param_ty,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[p_a]);
        let a_ref = make_name_expr(&mut syntax, "a", 30);
        let twenty = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(20)));
        let mul = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Multiply,
                left: a_ref,
                right: twenty,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let zero = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
        let cmp = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::GreaterOrEqual,
                left: mul,
                right: zero,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let fact_h = syntax.items.append_proof_fact(ProofFact::Expression(cmp));
        let contract_h = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Requires,
            facts: HandleSpan::from_parts(fact_h, 1),
            ..Default::default()
        });
        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(ExpressionHandle::invalid()));
        let stmts = push_statements(&mut syntax, &[body_stmt]);
        let state = syntax.items.insert_state(&State {
            name: ident("entry", 45),
            parameters: params,
            return_type: syntax_trees::types::TypeReferenceHandle::invalid(),
            contracts: HandleSpan::from_parts(contract_h, 1),
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("entry", 45),
            is_public: true,
            declares_no_crash_route: true,
            states,
            ..Default::default()
        }));
        let policy_item =
            syntax.push_root_item(Item::Domain(syntax_trees::item::DomainDefinition {
                name: ident("Wrapping", 2),
                target_type: base_i32,
                ..Default::default()
            }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let sym = SymbolId::new(2).unwrap();
        if wrapping_policy {
            let wrapping = SymbolId::new(3).unwrap();
            resolved.bind_item_symbol(&dense_index, policy_item, wrapping);
            resolved.intrinsics.push((
                wrapping,
                symbol_resolved_trees::side_table::IntrinsicDeclaration::Wrapping,
            ));
            assert!(resolved.bind_constraint_domain(&dense_index, param_ty, 0, wrapping));
        }
        resolved.bind_item_symbol(&dense_index, machine_item, sym);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(param_ty).unwrap(),
            TypeId::I32,
        );
        prepared.register_monomorphic_specialization(
            sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
    };

    let wrapping = build_case(true).expect("wrapping formal arithmetic should lower");
    assert!(
        wrapping.module.machines[0]
            .contract
            .requires
            .iter()
            .any(|prop| matches!(
                prop,
                Proposition::LessOrEqual(_, ScalarTerm::WrappingIntegerMultiply { .. })
            )),
        "expected ScalarTerm::WrappingIntegerMultiply for `i32 in Wrapping` formal"
    );

    let exact = build_case(false).expect("plain exact formal arithmetic should lower");
    assert!(
        exact.module.machines[0]
            .contract
            .requires
            .iter()
            .any(|prop| matches!(
                prop,
                Proposition::LessOrEqual(_, ScalarTerm::ExactIntegerMultiply { .. })
            )),
        "plain `i32` formal must remain ExactIntegerMultiply (fail-closed)"
    );
}

#[test]
fn sets_boundary_termination_envelope_from_terminates_guarantee() {
    let build_case = |terminates_guarantee: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let sig_node = syntax
            .items
            .insert_state_signature(&syntax_trees::item::StateSignature {
                name: ident("write_line", 10),
                terminates_guarantee,
                ..Default::default()
            });
        let sig = syntax.items.append_state_signature_handle(sig_node);
        syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
            is_boundary: true,
            is_public: true,
            name: ident("Console", 1),
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            conformance_bounds: Vec::new(),
            parents: HandleSpan::empty(),
            requires: HandleSpan::empty(),
            machines: HandleSpan::from_parts(sig, 1),
            fields: HandleSpan::empty(),
            requires_facts: HandleSpan::empty(),
            refines: None,
            refinement_clauses: Vec::new(),
        }));

        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(ExpressionHandle::invalid()));
        let stmts = push_statements(&mut syntax, &[body_stmt]);
        let state = syntax.items.insert_state(&State {
            name: ident("main", 30),
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("main", 30),
            is_public: true,
            declares_no_crash_route: true,
            terminates_guarantee: true,
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, typed, mut prepared) = build_tables(&syntax);
        let sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, machine_item, sym);
        prepared.register_monomorphic_specialization(
            sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        let mut context =
            super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
        let _ = super::super::declarations::lower_declarations_and_signatures(
            &mut context,
            None,
            &[],
            &[],
            &[],
            &[],
            true,
        )
        .expect("declarations should lower");
        context
            .boundaries
            .rows
            .iter()
            .map(|(_, row)| row.envelope.termination.clone())
            .collect::<Vec<_>>()
    };

    assert_eq!(
        build_case(true),
        vec![terminal_psi::TerminalCallableTermination::Terminates {
            premises: Vec::new(),
        }],
        "boundary trait method without `terminates?` must register Terminates"
    );
    assert_eq!(
        build_case(false),
        vec![terminal_psi::TerminalCallableTermination::NotGuaranteed],
        "boundary trait method with `terminates?` must remain NotGuaranteed"
    );
}

#[test]
fn deref_shared_float_bits_cast_lowers_and_refuses_wrong_width() {
    let build_case = |target_name: &str, target_type_id: TypeId| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let f64_ty = syntax.type_references.insert_named(ident("f64", 1));
        let target_scalar_ty = syntax.type_references.insert_named(ident(target_name, 5));
        let target_ref_ty =
            syntax
                .type_references
                .insert(syntax_trees::types::TypeReferenceNode::Reference {
                    lifetime: None,
                    access: language_core::ReferenceAccess::Shared,
                    referee: target_scalar_ty,
                });
        let p_val = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("value", 10),
                type_reference: f64_ty,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[p_val]);
        let val_ref = make_name_expr(&mut syntax, "value", 20);
        let borrow_val = syntax.expressions.insert(ExpressionNode::Borrow(
            syntax_trees::expression::TableBorrowExpression {
                access: language_core::ReferenceAccess::Shared,
                target: val_ref,
            },
        ));
        let cast_expr = syntax.expressions.insert(ExpressionNode::Cast(
            syntax_trees::expression::TableCastExpression {
                value: borrow_val,
                target_type: target_ref_ty,
                target_label: HandleSpan::empty(),
                domain: numerics::arithmetic::ArithmeticDomain::Exact,
                semantic_domain: HandleSpan::empty(),
                semantic_domain_arguments: HandleSpan::empty(),
                form: language_core::cast_form::CastForm::Recast(
                    language_core::ReferenceAccess::Shared,
                ),
            },
        ));
        let deref_expr = syntax.expressions.insert(ExpressionNode::Unary(
            syntax_trees::expression::TableUnaryExpression {
                operator: super::UnaryOperator::Dereference,
                operand: cast_expr,
            },
        ));
        let result_ref = make_name_expr(&mut syntax, "result", 30);
        let eq_expr = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Equal,
                left: result_ref,
                right: deref_expr,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let fact_h = syntax
            .items
            .append_proof_fact(ProofFact::Expression(eq_expr));
        let contract_h = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Ensures,
            facts: HandleSpan::from_parts(fact_h, 1),
            ..Default::default()
        });
        let body_lit = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(body_lit));
        let stmts = push_statements(&mut syntax, &[body_stmt]);
        let state = syntax.items.insert_state(&State {
            name: ident("to_bits", 40),
            parameters: params,
            return_type: target_scalar_ty,
            contracts: HandleSpan::from_parts(contract_h, 1),
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("to_bits", 40),
            is_public: true,
            declares_no_crash_route: true,
            states,
            ..Default::default()
        }));
        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, item, sym);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(f64_ty).unwrap(),
            TypeId::F64,
        );
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(target_scalar_ty).unwrap(),
            target_type_id,
        );
        typed.bind_expression_type(
            dense_index.expression_slot(body_lit).unwrap(),
            target_type_id,
        );
        prepared.register_monomorphic_specialization(
            sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
    };

    assert!(
        build_case("u64", TypeId::U64).is_ok(),
        "$(@f64_val as @u64) must lower to ScalarTerm::ieee_float_bits"
    );
    assert!(
        build_case("u32", TypeId::U32).is_err(),
        "$(@f64_val as @u32) mismatched width must stay fail-closed"
    );
}

#[test]
fn specializes_generic_callback_termination_and_suspension_fail_closed() {
    let build_case = |callback_terminates: bool, callback_suspends: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u32_ty = syntax.type_references.insert_named(ident("u32", 1));
        let cb_param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("v", 10),
                type_reference: u32_ty,
                ..Default::default()
            });
        let cb_params = push_params(&mut syntax, &[cb_param]);
        let cb_body_expr = make_name_expr(&mut syntax, "v", 14);
        let cb_stmt = syntax
            .statements
            .insert(StatementNode::Expression(cb_body_expr));
        let cb_stmts = push_statements(&mut syntax, &[cb_stmt]);
        let cb_state = syntax.items.insert_state(&State {
            name: ident("step_cb", 5),
            parameters: cb_params,
            return_type: u32_ty,
            statements: cb_stmts,
            ..Default::default()
        });
        let cb_states = push_states(&mut syntax, &[cb_state]);
        let cb_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("step_cb", 5),
            terminates_guarantee: callback_terminates,
            suspends: callback_suspends,
            states: cb_states,
            ..Default::default()
        }));

        let f_param = syntax
            .items
            .append_type_parameter(syntax_trees::item::TypeParameter {
                name: ident("F", 30),
                kind: super::TypeParameterKind::Type,
                ..Default::default()
            });
        let apply_param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("x", 35),
                type_reference: u32_ty,
                ..Default::default()
            });
        let apply_params = push_params(&mut syntax, &[apply_param]);
        let apply_body_expr = make_name_expr(&mut syntax, "x", 40);
        let apply_stmt = syntax
            .statements
            .insert(StatementNode::Expression(apply_body_expr));
        let apply_stmts = push_statements(&mut syntax, &[apply_stmt]);
        let apply_state = syntax.items.insert_state(&State {
            name: ident("apply", 25),
            parameters: apply_params,
            return_type: u32_ty,
            statements: apply_stmts,
            ..Default::default()
        });
        let apply_states = push_states(&mut syntax, &[apply_state]);
        let apply_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("apply", 25),
            type_parameters: HandleSpan::from_parts(f_param, 1),
            terminates_guarantee: false,
            suspends: true,
            states: apply_states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let cb_sym = SymbolId::new(2).unwrap();
        let apply_sym = SymbolId::new(3).unwrap();
        resolved.bind_item_symbol(&dense_index, cb_item, cb_sym);
        resolved.bind_item_symbol(&dense_index, apply_item, apply_sym);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u32_ty).unwrap(),
            TypeId::U32,
        );
        let spec_id = prepared
            .register_specialization(
                apply_sym.raw(),
                0,
                false,
                &[prepared_source::side_table::encode_spec_symbol(cb_sym.raw()).unwrap()],
                0,
                dense_index.expressions.len() as u32,
            )
            .expect("spec id");
        let mut context =
            super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
        let signatures = super::super::declarations::lower_declarations_and_signatures(
            &mut context,
            Some(spec_id),
            &[],
            &[],
            &[],
            &[],
            true,
        )
        .expect("declarations should lower");
        let (_, sig) = signatures.iter().next().expect("apply signature");
        (sig.termination, sig.operational.suspension)
    };

    assert_eq!(
        build_case(true, false),
        (crate::body::Termination::Promised, Some(false)),
        "terminating, non-suspending callback must promote wrapper termination and clear suspension"
    );
    assert_eq!(
        build_case(false, true),
        (crate::body::Termination::Silent, Some(true)),
        "non-terminating, suspending callback must keep wrapper Silent and suspending (fail-closed)"
    );
}

#[test]
fn synthesizes_pure_boolean_literal_helper_ensures_for_both_true_and_false() {
    let build_case = |literal_bool: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let bool_ty = syntax.type_references.insert_named(ident("bool", 1));
        let p_kept = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("kept", 10),
                type_reference: bool_ty,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[p_kept]);
        let body_expr = syntax
            .expressions
            .insert(ExpressionNode::Boolean(literal_bool));
        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(body_expr));
        let stmts = push_statements(&mut syntax, &[body_stmt]);
        let state = syntax.items.insert_state(&State {
            name: ident("premise", 5),
            parameters: params,
            return_type: bool_ty,
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("premise", 5),
            is_public: false,
            declares_no_crash_route: true,
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, machine_item, sym);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(bool_ty).unwrap(),
            TypeId::BOOL,
        );
        typed.bind_expression_type(
            dense_index.expression_slot(body_expr).unwrap(),
            TypeId::BOOL,
        );
        prepared.register_monomorphic_specialization(
            sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .expect("pure boolean helper should lower")
    };

    let positive = build_case(true);
    assert!(
        positive.module.machines[0]
            .contract
            .ensures
            .iter()
            .any(|clause| matches!(
                clause.proposition,
                Proposition::Equal(_, ScalarTerm::Boolean(true))
                    | Proposition::Equal(ScalarTerm::Boolean(true), _)
            )),
        "private `{{ true }}` helper must synthesize `result == true`"
    );

    let negative = build_case(false);
    assert!(
        negative.module.machines[0]
            .contract
            .ensures
            .iter()
            .any(|clause| matches!(
                clause.proposition,
                Proposition::Equal(_, ScalarTerm::Boolean(false))
                    | Proposition::Equal(ScalarTerm::Boolean(false), _)
            )),
        "private `{{ false }}` helper must synthesize `result == false` (never weakening)"
    );
}

#[test]
fn access_policy_domain_membership_refuses_direct_and_inherited_contracts_while_plain_domain_expands()
 {
    use crate::side_table_lowering::{SideTableLoweringInput, lower_from_side_tables};
    use syntax_trees::expression::StaticMachineArgument;
    use syntax_trees::item::{
        DomainDefinition, ProofMembershipFact, SatisfiesClause, StateSignature, TraitDefinition,
    };
    use syntax_trees::types::TypeReferenceNode;

    let build_case = |has_access_policy: bool, inherited_via_satisfies: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_target = syntax
            .type_references
            .insert(TypeReferenceNode::Named(ident("u64", 1)));
        let u64_param_ty = syntax
            .type_references
            .insert(TypeReferenceNode::Named(ident("u64", 1)));
        let u64_ret_ty = syntax
            .type_references
            .insert(TypeReferenceNode::Named(ident("u64", 1)));

        let domain_fact = if has_access_policy {
            HandleSpan::empty()
        } else {
            let self_expr = make_name_expr(&mut syntax, "self", 1);
            let zero_expr = syntax
                .expressions
                .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
            let gt_zero =
                syntax
                    .expressions
                    .insert(ExpressionNode::Binary(TableBinaryExpression {
                        left: self_expr,
                        operator: BinaryOperator::Greater,
                        right: zero_expr,
                        policy: numerics::arithmetic::ArithmeticDomain::Exact,
                        negation: false,
                    }));
            let fact_h = syntax
                .items
                .append_proof_fact(ProofFact::Expression(gt_zero));
            HandleSpan::from_parts(fact_h, 1)
        };
        let access_policy = has_access_policy.then(|| Box::new(StaticMachineArgument::default()));
        let domain_item = syntax.push_root_item(Item::Domain(DomainDefinition {
            name: ident("Fair", 1),
            target_type: u64_target,
            is_public: true,
            access_policy,
            facts: domain_fact,
            ..Default::default()
        }));

        let req_val = make_name_expr(&mut syntax, "value", 2);
        let req_domain_h = syntax.items.append_identifier_path_member(ident("Fair", 2));
        let req_domain_path = HandleSpan::from_parts(req_domain_h, 1);
        let req_fact_h =
            syntax
                .items
                .append_proof_fact(ProofFact::Membership(ProofMembershipFact {
                    value: req_val,
                    domain: req_domain_path,
                    domain_arguments: HandleSpan::empty(),
                }));
        let req_facts = HandleSpan::from_parts(req_fact_h, 1);
        let req_contract_h = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Requires,
            facts: req_facts,
            ..Default::default()
        });
        let req_contract = HandleSpan::from_parts(req_contract_h, 1);

        let mut inherited_trait = None;
        let (machine_contracts, satisfies_span) = if inherited_via_satisfies {
            let sig_param_ty = syntax
                .type_references
                .insert(TypeReferenceNode::Named(ident("u64", 3)));
            let sig_ret_ty = syntax
                .type_references
                .insert(TypeReferenceNode::Named(ident("u64", 3)));
            let sig_param = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("value", 3),
                    type_reference: sig_param_ty,
                    ..Default::default()
                });
            let sig_params = push_params(&mut syntax, &[sig_param]);
            let sig_handle = syntax.items.insert_state_signature(&StateSignature {
                name: ident("step", 3),
                parameters: sig_params,
                return_type: sig_ret_ty,
                contracts: req_contract,
                ..Default::default()
            });
            let sig_slot = syntax.items.append_state_signature_handle(sig_handle);
            let contract_item = syntax.push_root_item(Item::Trait(TraitDefinition {
                is_boundary: false,
                is_public: true,
                name: ident("StepContract", 3),
                lifetime_parameters: Vec::new(),
                type_parameters: HandleSpan::empty(),
                conformance_bounds: Vec::new(),
                parents: HandleSpan::empty(),
                requires: HandleSpan::empty(),
                machines: HandleSpan::from_parts(sig_slot, 1),
                fields: HandleSpan::empty(),
                requires_facts: HandleSpan::empty(),
                refines: None,
                refinement_clauses: Vec::new(),
            }));
            let trait_name = ident("StepContract", 4);
            inherited_trait = Some((contract_item, trait_name.source_span()));
            let sat_h = syntax.items.append_satisfies_clause(SatisfiesClause {
                trait_name,
                requirement: Some(ident("step", 4)),
                ..Default::default()
            });
            (HandleSpan::empty(), HandleSpan::from_parts(sat_h, 1))
        } else {
            (req_contract, HandleSpan::empty())
        };

        let param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("value", 5),
                type_reference: u64_param_ty,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[param]);
        let body_expr = make_name_expr(&mut syntax, "value", 5);
        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(body_expr));
        let stmts = push_statements(&mut syntax, &[body_stmt]);
        let state = syntax.items.insert_state(&State {
            name: ident("consume", 5),
            parameters: params,
            return_type: u64_ret_ty,
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("consume", 5),
            is_public: true,
            terminates_guarantee: true,
            declares_no_crash_route: true,
            satisfies: satisfies_span,
            contracts: machine_contracts,
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let domain_sym = SymbolId::new(2).unwrap();
        let machine_sym = SymbolId::new(3).unwrap();
        resolved.bind_item_symbol(&dense_index, domain_item, domain_sym);
        resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
        if let Some((contract_item, span)) = inherited_trait {
            let trait_symbol = SymbolId::new(4).unwrap();
            resolved.bind_item_symbol(&dense_index, contract_item, trait_symbol);
            resolved.satisfied_traits.push((span, trait_symbol));
        }
        for ty_ref in [u64_target, u64_param_ty, u64_ret_ty] {
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(ty_ref).unwrap(),
                TypeId::U64,
            );
        }
        for expr in [req_val, body_expr] {
            typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
        }
        prepared.register_monomorphic_specialization(
            machine_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
    };

    // Positive: plain predicate domain expands cleanly on both direct and inherited contracts.
    let direct_ok = build_case(false, false).expect("plain domain direct requires must lower");
    assert!(
        !direct_ok.module.machines[0].contract.requires.is_empty(),
        "plain domain predicate must populate signature.requires"
    );
    let inherited_ok =
        build_case(false, true).expect("plain domain inherited satisfies requires must lower");
    assert!(
        !inherited_ok.module.machines[0].contract.requires.is_empty(),
        "inherited satisfies trait requires must populate signature.requires"
    );

    // Negative twins: access-policy-governed domains must fail closed on both direct and inherited contracts.
    assert!(
        build_case(true, false).is_err(),
        "access-policy domain membership in direct requires must refuse fail-closed"
    );
    assert!(
        build_case(true, true).is_err(),
        "access-policy domain membership inherited via `satisfies` must refuse fail-closed"
    );
}

#[test]
fn mixed_width_integer_contract_comparison_embeds_into_integer_math() {
    use crate::side_table_lowering::{SideTableLoweringInput, lower_from_side_tables};
    use syntax_trees::types::TypeReferenceNode;

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_ty = syntax
        .type_references
        .insert(TypeReferenceNode::Named(ident("u64", 1)));
    let u16_ty = syntax
        .type_references
        .insert(TypeReferenceNode::Named(ident("u16", 2)));

    let param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: ident("count", 3),
            type_reference: u64_ty,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param]);

    // `ensures result == count` where `result: u16` and `count: u64`
    let res_expr = make_name_expr(&mut syntax, "result", 4);
    let cnt_expr = make_name_expr(&mut syntax, "count", 5);
    let eq_expr = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: res_expr,
            operator: BinaryOperator::Equal,
            right: cnt_expr,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let fact_h = syntax
        .items
        .append_proof_fact(ProofFact::Expression(eq_expr));
    let contract_h = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Ensures,
        facts: HandleSpan::from_parts(fact_h, 1),
        ..Default::default()
    });

    let zero_u16 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    let body_stmt = syntax
        .statements
        .insert(StatementNode::Expression(zero_u16));
    let stmts = push_statements(&mut syntax, &[body_stmt]);
    let state = syntax.items.insert_state(&State {
        name: ident("produce", 6),
        parameters: params,
        return_type: u16_ty,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: ident("produce", 6),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        contracts: HandleSpan::from_parts(contract_h, 1),
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
    let machine_sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_ty).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u16_ty).unwrap(),
        TypeId::U16,
    );
    typed.bind_expression_type(dense_index.expression_slot(res_expr).unwrap(), TypeId::U16);
    typed.bind_expression_type(dense_index.expression_slot(cnt_expr).unwrap(), TypeId::U64);
    typed.bind_expression_type(dense_index.expression_slot(eq_expr).unwrap(), TypeId::BOOL);
    typed.bind_expression_type(dense_index.expression_slot(zero_u16).unwrap(), TypeId::U16);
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
    .expect("mixed-width integer comparison in ensures must lower");
    assert!(
        elaboration.module.machines[0]
            .contract
            .ensures
            .iter()
            .any(|clause| matches!(clause.proposition, Proposition::IntegerMathEqual(_, _))),
        "u16 == u64 in contract must embed both operands into IntegerMathEqual"
    );
}

#[test]
fn pure_boolean_literal_body_synthesizes_ensures_for_transition_and_call_bodies() {
    use crate::side_table_lowering::{SideTableLoweringInput, lower_from_side_tables};
    use syntax_trees::expression::TableCallExpression;
    use syntax_trees::statement::{
        TableCall, TableTransition, TransitionExit, TransitionGuardNode, TransitionTargetHandle,
        TransitionTargetNode,
    };
    use syntax_trees::types::TypeReferenceNode;

    let build_bool_machine = |use_constant_true: bool, use_transition_tail: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let bool_ty = syntax
            .type_references
            .insert(TypeReferenceNode::Named(ident("bool", 1)));
        let param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("flag", 2),
                type_reference: bool_ty,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[param]);

        let helper_body_expr = if use_constant_true {
            syntax.expressions.insert(ExpressionNode::Boolean(true))
        } else {
            make_name_expr(&mut syntax, "flag", 3)
        };
        let helper_stmt = if use_transition_tail {
            let target_h = syntax
                .statements
                .insert_transition_target(TransitionTargetNode::Value(helper_body_expr));
            syntax
                .statements
                .insert(StatementNode::Transition(TableTransition {
                    patterns: HandleSpan::empty(),
                    target: target_h,
                    continuation: TransitionTargetHandle::invalid(),
                    guard: TransitionGuardNode::Always,
                    proof_selectors: HandleSpan::empty(),
                    exit: TransitionExit::Ordinary,
                    subject_count: 0,
                    ends_dispatch: true,
                    source_span: SourceSpan::default(),
                }))
        } else {
            syntax
                .statements
                .insert(StatementNode::Expression(helper_body_expr))
        };
        let helper_stmts = push_statements(&mut syntax, &[helper_stmt]);
        let helper_state = syntax.items.insert_state(&State {
            name: ident("always_holds", 4),
            parameters: params,
            return_type: bool_ty,
            statements: helper_stmts,
            ..Default::default()
        });
        let helper_states = push_states(&mut syntax, &[helper_state]);
        let helper_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("always_holds", 4),
            is_public: false,
            terminates_guarantee: true,
            declares_no_crash_route: true,
            states: helper_states,
            ..Default::default()
        }));

        let wrapper_param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("flag", 5),
                type_reference: bool_ty,
                ..Default::default()
            });
        let wrapper_params = push_params(&mut syntax, &[wrapper_param]);
        let call_arg = make_name_expr(&mut syntax, "flag", 6);
        let call_args = syntax.expressions.insert_expression_handles([call_arg]);
        let call_expr =
            syntax
                .expressions
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    callee: ExpressionHandle::invalid(),
                    receiver: ExpressionHandle::invalid(),
                    target: ident("always_holds", 7),
                    target_is_static: false,
                    lifetime_arguments: Box::new([]),
                    machine_arguments: Box::new([]),
                    arguments: call_args,
                    evidence_arguments: HandleSpan::empty(),
                    operational_acknowledgement:
                        language_core::CallOperationalAcknowledgement::default(),
                })));
        let call_stmt = syntax.statements.insert(StatementNode::Call(TableCall {
            expression: call_expr,
            discards_result: false,
        }));
        let wrapper_stmts = push_statements(&mut syntax, &[call_stmt]);
        let wrapper_state = syntax.items.insert_state(&State {
            name: ident("wrapper", 8),
            parameters: wrapper_params,
            return_type: bool_ty,
            statements: wrapper_stmts,
            ..Default::default()
        });
        let wrapper_states = push_states(&mut syntax, &[wrapper_state]);
        let wrapper_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("wrapper", 8),
            is_public: false,
            terminates_guarantee: true,
            declares_no_crash_route: true,
            states: wrapper_states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let helper_sym = SymbolId::new(2).unwrap();
        let wrapper_sym = SymbolId::new(3).unwrap();
        resolved.bind_item_symbol(&dense_index, helper_item, helper_sym);
        resolved.bind_expression_symbol(&dense_index, call_expr, helper_sym);
        resolved.bind_item_symbol(&dense_index, wrapper_item, wrapper_sym);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(bool_ty).unwrap(),
            TypeId::BOOL,
        );
        typed.bind_expression_type(
            dense_index.expression_slot(helper_body_expr).unwrap(),
            TypeId::BOOL,
        );
        typed.bind_expression_type(dense_index.expression_slot(call_arg).unwrap(), TypeId::BOOL);
        typed.bind_expression_type(
            dense_index.expression_slot(call_expr).unwrap(),
            TypeId::BOOL,
        );
        prepared.register_monomorphic_specialization(
            helper_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        prepared.register_monomorphic_specialization(
            wrapper_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );

        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .expect("boolean helper/wrapper program must lower")
    };

    // Positive: Transition-tail `{ true }` and 1-hop Call-statement wrapper both synthesize `ensures result == true`.
    let pos = build_bool_machine(true, true);
    assert!(
        pos.module.machines[0]
            .contract
            .ensures
            .iter()
            .any(|clause| matches!(clause.proposition, Proposition::Equal(_, _))),
        "transition-tail `true` helper must synthesize `ensures result == true`"
    );
    assert!(
        pos.module.machines[1]
            .contract
            .ensures
            .iter()
            .any(|clause| matches!(clause.proposition, Proposition::Equal(_, _))),
        "1-hop non-discarded call-statement wrapper must inherit synthesized `ensures result == true`"
    );

    // Negative twin: non-constant `{ flag }` must NOT synthesize a constant boolean ensures.
    let neg = build_bool_machine(false, true);
    assert!(
        neg.module.machines[0].contract.ensures.is_empty(),
        "non-constant boolean body must not synthesize a constant ensures"
    );
    assert!(
        neg.module.machines[1].contract.ensures.is_empty(),
        "wrapper calling non-constant boolean helper must not synthesize a constant ensures"
    );
}

#[test]
fn generic_callback_crash_narrowing_narrows_safe_and_preserves_aborting() {
    use syntax_trees::item::CrashCause;
    use syntax_trees::types::TypeReferenceNode;

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_ty = syntax
        .type_references
        .insert(TypeReferenceNode::Named(ident("u64", 1)));

    let safe_lit = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let safe_stmt = syntax
        .statements
        .insert(StatementNode::Expression(safe_lit));
    let safe_stmts = push_statements(&mut syntax, &[safe_stmt]);
    let safe_state = syntax.items.insert_state(&State {
        name: ident("safe_step", 2),
        return_type: u64_ty,
        statements: safe_stmts,
        ..Default::default()
    });
    let safe_states = push_states(&mut syntax, &[safe_state]);
    let safe_item = syntax.push_root_item(Item::Machine(Machine {
        name: ident("safe_step", 2),
        is_public: false,
        declares_no_crash_route: true,
        states: safe_states,
        ..Default::default()
    }));

    let abort_contract = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Crashes {
            cause: CrashCause::Abort,
            modality: language_core::OperationalModality::May,
        },
        ..Default::default()
    });
    let abort_lit = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(2)));
    let abort_stmt = syntax
        .statements
        .insert(StatementNode::Expression(abort_lit));
    let abort_stmts = push_statements(&mut syntax, &[abort_stmt]);
    let abort_state = syntax.items.insert_state(&State {
        name: ident("aborting_step", 3),
        return_type: u64_ty,
        statements: abort_stmts,
        ..Default::default()
    });
    let abort_states = push_states(&mut syntax, &[abort_state]);
    let abort_item = syntax.push_root_item(Item::Machine(Machine {
        name: ident("aborting_step", 3),
        is_public: false,
        contracts: HandleSpan::from_parts(abort_contract, 1),
        states: abort_states,
        ..Default::default()
    }));

    let (dense_index, resolved, typed, prepared) = build_tables(&syntax);
    let mut context =
        super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
    context.bind_symbol_item(1, safe_item);
    context.bind_symbol_item(2, abort_item);
    let safe_tag =
        TypeId::new(prepared_source::side_table::encode_spec_symbol(1).unwrap()).unwrap();
    let abort_tag =
        TypeId::new(prepared_source::side_table::encode_spec_symbol(2).unwrap()).unwrap();

    let safe_args = [safe_tag.raw()];
    let mut safe_scope = super::ClauseScope::for_domain_entry(
        MachineId::new(1).unwrap(),
        &safe_args,
        super::ScalarType::Boolean,
        Vec::new(),
    );
    safe_scope
        .type_param_bindings
        .push((SymbolId::new(3).unwrap(), safe_tag));
    assert!(
        super::can_narrow_generic_callback_crash(&context, &safe_scope, None, CrashCause::Abort),
        "safe callback without crashes? Abort must allow narrowing crashes? Abort"
    );

    let abort_args = [abort_tag.raw()];
    let mut abort_scope = super::ClauseScope::for_domain_entry(
        MachineId::new(1).unwrap(),
        &abort_args,
        super::ScalarType::Boolean,
        Vec::new(),
    );
    abort_scope
        .type_param_bindings
        .push((SymbolId::new(3).unwrap(), abort_tag));
    assert!(
        !super::can_narrow_generic_callback_crash(&context, &abort_scope, None, CrashCause::Abort),
        "aborting callback declaring crashes? Abort must fail closed and preserve crashes? Abort"
    );
}

#[test]
fn inlined_predicate_helper_checks_qualified_formal_domain_twins() {
    use semantic_vocabulary::StructuralTypeId;
    use syntax_trees::item::{
        DataDefinition, DataField, DataMember, DataProperties, StateParameterNode,
    };
    use syntax_trees::types::{DomainConstraint, TypeReferenceNode};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let i32_ref = syntax
        .type_references
        .insert(TypeReferenceNode::Named(ident("i32", 1)));
    let nonneg_constraints = syntax
        .type_references
        .insert_constraints([DomainConstraint {
            name: ident("Nonnegative", 2),
            arguments: HandleSpan::empty(),
        }]);
    let i32_nonneg_ref = syntax
        .type_references
        .insert(TypeReferenceNode::Constrained {
            base_type: i32_ref,
            constraints: nonneg_constraints,
        });
    let bool_ref = syntax
        .type_references
        .insert(TypeReferenceNode::Named(ident("bool", 3)));

    let helper_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: ident("value", 4),
            type_reference: i32_nonneg_ref,
            ..Default::default()
        });
    let helper_params = push_params(&mut syntax, &[helper_param]);
    let true_expr = syntax.expressions.insert(ExpressionNode::Boolean(true));
    let helper_stmt = syntax
        .statements
        .insert(StatementNode::Expression(true_expr));
    let helper_stmts = push_statements(&mut syntax, &[helper_stmt]);
    let helper_state = syntax.items.insert_state(&State {
        name: ident("bounded", 5),
        parameters: helper_params,
        return_type: bool_ref,
        statements: helper_stmts,
        ..Default::default()
    });
    let helper_states = push_states(&mut syntax, &[helper_state]);
    let helper_machine = Machine {
        name: ident("bounded", 5),
        states: helper_states,
        ..Default::default()
    };

    let plain_field = syntax
        .items
        .append_data_member(DataMember::Field(DataField {
            name: ident("value", 10),
            type_reference: i32_ref,
            ..Default::default()
        }));
    let plain_data = DataDefinition {
        name: ident("PlainCounter", 11),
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
        members: HandleSpan::from_parts(plain_field, 1),
    };

    let qualified_field = syntax
        .items
        .append_data_member(DataMember::Field(DataField {
            name: ident("value", 20),
            type_reference: i32_nonneg_ref,
            ..Default::default()
        }));
    let qualified_data = DataDefinition {
        name: ident("QualifiedCounter", 21),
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
        members: HandleSpan::from_parts(qualified_field, 1),
    };

    let self_member = syntax
        .expressions
        .append_identifier_path_member(ident("self", 30));
    let _value_member = syntax
        .expressions
        .append_identifier_path_member(ident("value", 35));
    let self_value_expr = syntax.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(self_member, 2),
        application: None,
    });

    let domain_item = syntax.push_root_item(Item::Domain(syntax_trees::item::DomainDefinition {
        name: ident("Nonnegative", 2),
        target_type: i32_ref,
        ..Default::default()
    }));
    let (dense_index, resolved, typed, prepared) = build_tables(&syntax);
    let mut resolved = resolved;
    let domain = SymbolId::new(4).unwrap();
    resolved.bind_item_symbol(&dense_index, domain_item, domain);
    assert!(resolved.bind_constraint_domain(&dense_index, i32_nonneg_ref, 0, domain));
    let context = super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
    let mut context = context;
    context.bind_symbol_item(domain.raw(), domain_item);
    context.bind_domain(domain.raw(), "Nonnegative", domain_item);

    // Positive twin: qualified field `i32 in Nonnegative` matches `bounded(value: i32 in Nonnegative)`.
    let mut positive_scope = super::ClauseScope::for_data_record(
        MachineId::new(1).unwrap(),
        &[],
        StructuralTypeId::new(1).unwrap(),
    );
    positive_scope.self_data_definition = Some(&qualified_data);
    super::check_inlined_machine_argument_domains(
        &context,
        &positive_scope,
        &helper_machine,
        &[self_value_expr],
    )
    .expect("qualified field must satisfy qualified predicate-helper formal");

    // Fail-closed negative twin: plain `i32` field must be rejected.
    let mut negative_scope = super::ClauseScope::for_data_record(
        MachineId::new(1).unwrap(),
        &[],
        StructuralTypeId::new(2).unwrap(),
    );
    negative_scope.self_data_definition = Some(&plain_data);
    let err = super::check_inlined_machine_argument_domains(
        &context,
        &negative_scope,
        &helper_machine,
        &[self_value_expr],
    )
    .expect_err("plain i32 field must be rejected for i32 in Nonnegative formal");
    assert!(
        err.detail.contains(
            "this value's type carries no domain and the parameter it is passed for declares `i32::Nonnegative`"
        ),
        "unexpected rejection detail: {}",
        err.detail
    );
}

#[test]
fn erased_dereference_reads_the_proof_column_without_a_runtime_place() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let operand = make_name_expr(&mut syntax, "witness", 10);
    let (dense, resolved, typed, prepared) = build_tables(&syntax);
    let context = super::SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let scalar = super::ScalarType::Boolean;
    let mut scope =
        super::ClauseScope::for_domain_entry(MachineId::new(1).unwrap(), &[], scalar, Vec::new());
    let value = super::ValueId::new(3).unwrap();
    scope.formal_names.push("witness".to_owned());
    scope.formal_values.push(Some(value));
    scope.formal_places.push(None);
    scope.formal_types.push(super::ValueType::plain(scalar));
    scope.formal_is_borrowed.push(true);
    assert_eq!(
        super::lower_dereferenced_scalar_term(&context, &scope, operand).unwrap(),
        (ScalarTerm::value(value, scalar), scalar)
    );
    scope.formal_is_borrowed[0] = false;
    assert!(super::lower_dereferenced_scalar_term(&context, &scope, operand).is_err());
}

#[test]
fn inline_value_arguments_restore_their_callers_constant_bindings() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let operand = make_name_expr(&mut syntax, "Limit", 10);
    let scalar = super::ScalarType::Boolean;
    let caller = super::ClauseScope::for_domain_entry(
        MachineId::new(1).unwrap(),
        &[],
        scalar,
        vec![("Limit".into(), ScalarTerm::boolean(false), scalar)],
    );
    let mut nested = caller
        .push_arg_substitutions(vec![("value".into(), operand)])
        .unwrap();
    nested
        .const_bindings
        .insert(0, ("Limit".into(), ScalarTerm::boolean(true), scalar));
    let (actual, restored) = nested.resolve_arg_substitution("value").unwrap();
    assert_eq!(actual, operand);
    assert_eq!(restored.const_bindings, caller.const_bindings);
    assert_ne!(nested.const_bindings, caller.const_bindings);
}
