// Unit tests for contract lowering: integer math `embed`, predicate helper inlining, fixed-byte predicates, exact/wrapping arithmetic, access-policy domain membership, and crash narrowing.

use super::lower_fixed_byte_predicate;
use arena::HandleSpan;
use language_core::{BindingRelevance, OperationalModality, ReferenceAccess};
use numeric_literals::IntegerLiteral;
use prepared_source::side_table::encode_spec_symbol;
use semantic_vocabulary::{
    ByteSequencePredicate, IeeeFloatComparisonKind, MachineId, PlaceId, Proposition, ScalarTerm,
    StructuralTypeId,
};
use source_text::SourceId;
use symbol_resolved_trees::side_table::{
    CallRoute, CallRouteKind, IntrinsicDeclaration, StaticDescriptor, SymbolId,
};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, StaticMachineArgument,
    StaticSymbolApplication, TableBorrowExpression, TableCallExpression, TableCastExpression,
    TableStructLiteral, TableStructLiteralField, TableUnaryExpression,
};
use syntax_trees::item::{
    CapabilityContract, CapabilityContractKind, ConformanceItem, ConformanceMember, CrashCause,
    DomainDefinition, Item, Machine, MathematicalDefinition, MathematicalDefinitionBody, ProofFact,
    ProofMembershipFact, SatisfiesClause, State, StateSignature, TypeParameterKind,
};
use syntax_trees::statement::{StatementNode, TableCall};
use syntax_trees::types::TypeReferenceHandle;
use typed_trees::side_table::{TraitMethodId, TypeId};

use super::super::test_inputs::{
    SideTableBundle, bare_call, data_definition, expression_body, expression_statement,
    fixture_span, integer, make_binary, make_boolean, make_call, make_constrained_type,
    make_expression_contract, make_identifier, make_local_data, make_member_expression,
    make_name_at, make_named_type_at, make_reference_type, make_state_parameter,
    make_value_transition, non_crashing_machine, public_machine, push_contracted_machine,
    push_machine, push_parameters, push_single_field_data, push_single_signature_trait,
    push_statements, push_states, push_type_parameters, total_machine,
};

fn make_single_parameter(
    syntax: &mut SyntaxTrees,
    name: &str,
    source_offset: usize,
    type_reference: TypeReferenceHandle,
) -> HandleSpan<syntax_trees::item::StateParameterHandle> {
    let parameter = make_state_parameter(syntax, name, source_offset, type_reference);
    push_parameters(syntax, &[parameter])
}

fn has_boolean_equality(propositions: &[Proposition], expected: bool) -> bool {
    propositions.iter().any(|proposition| {
        matches!(
            proposition,
            Proposition::Equal(_, ScalarTerm::Boolean(actual))
                | Proposition::Equal(ScalarTerm::Boolean(actual), _)
                if *actual == expected
        )
    })
}

fn has_boolean_ensures(clauses: &[terminal_psi::ContractClause], expected: bool) -> bool {
    clauses.iter().any(|clause| {
        matches!(
            clause.proposition,
            Proposition::Equal(_, ScalarTerm::Boolean(actual))
                | Proposition::Equal(ScalarTerm::Boolean(actual), _)
                if actual == expected
        )
    })
}

#[test]
fn lowers_integer_math_embed_and_refuses_non_embed_runtime_value() {
    let build_case = |wrap_right_in_embed: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_type = make_named_type_at(&mut syntax, "u64", 1);
        let offset_parameter = make_state_parameter(&mut syntax, "offset", 10, u64_type);
        let limit_parameter = make_state_parameter(&mut syntax, "limit", 20, u64_type);
        let parameters = push_parameters(&mut syntax, &[offset_parameter, limit_parameter]);

        let offset_argument = make_name_at(&mut syntax, "offset", 30);
        let embed_offset = make_call(&mut syntax, "embed", &[offset_argument], 28);
        let four = integer(&mut syntax, 4);
        let sum = make_binary(&mut syntax, BinaryOperator::Add, embed_offset, four);
        let limit_argument = make_name_at(&mut syntax, "limit", 50);
        let right_term = if wrap_right_in_embed {
            make_call(&mut syntax, "embed", &[limit_argument], 48)
        } else {
            limit_argument
        };
        let comparison = make_binary(&mut syntax, BinaryOperator::LessOrEqual, sum, right_term);
        let contracts =
            make_expression_contract(&mut syntax, CapabilityContractKind::Requires, comparison);

        let body_expression = make_name_at(&mut syntax, "offset", 70);
        let statements = expression_body(&mut syntax, body_expression);
        let machine_item = push_contracted_machine(
            &mut syntax,
            non_crashing_machine(make_identifier("entry", 5)),
            parameters,
            u64_type,
            statements,
            contracts,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let machine_symbol = SymbolId::new(2).unwrap();
        let embed_symbol = SymbolId::new(3).unwrap();
        bundle.bind_item(machine_item, machine_symbol);
        bundle
            .resolved
            .intrinsics
            .push((embed_symbol, IntrinsicDeclaration::Embed));
        bundle.bind_expression_symbol(embed_offset, embed_symbol);
        if wrap_right_in_embed {
            bundle.bind_expression_symbol(right_term, embed_symbol);
        }
        bundle.bind_type(u64_type, TypeId::U64);
        bundle.bind_expression_type(body_expression, TypeId::U64);
        bundle.register_monomorphic(machine_symbol);
        bundle.lower(&syntax, None)
    };

    let positive = build_case(true).expect("embed(offset) + 4 <= embed(limit) should lower");
    assert!(
        positive.module.machines[0]
            .contract
            .requires
            .iter()
            .any(|proposition| matches!(proposition, Proposition::IntegerMathLessOrEqual(_, _))),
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
    let build_case = |value| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let byte_type = make_named_type_at(&mut syntax, "u8", 1);
        let limit = make_name_at(&mut syntax, "Limit", 20);
        let literal = integer(&mut syntax, 7);
        let comparison = make_binary(&mut syntax, BinaryOperator::Equal, limit, literal);
        let mut call_static = |name, position, argument| {
            let callee = make_name_at(&mut syntax, name, position);
            syntax.expressions.insert(ExpressionNode::Call(
                syntax_trees::expression::CallRow::new(TableCallExpression {
                    machine_arguments: std::sync::Arc::from([argument]),
                    ..bare_call(callee, make_identifier(name, position), HandleSpan::empty())
                }),
            ))
        };
        let forwarded = call_static(
            "matches",
            40,
            StaticMachineArgument {
                path: std::sync::Arc::from([make_identifier("Bound", 48)]),
                ..Default::default()
            },
        );
        let instance = call_static(
            "alias",
            80,
            StaticMachineArgument {
                const_literal: Some(IntegerLiteral::from_value(value)),
                ..Default::default()
            },
        );
        let mut define_predicate = |name, binder, position, expression| {
            let type_parameters = push_type_parameters(
                &mut syntax,
                &[(
                    binder,
                    position + 6,
                    TypeParameterKind::Const {
                        type_reference: byte_type,
                    },
                )],
            );
            syntax.push_root_mathematical_definition(MathematicalDefinition {
                name: make_identifier(name, position),
                type_parameters,
                body: MathematicalDefinitionBody::Definition(expression),
                ..Default::default()
            })
        };
        let predicate = define_predicate("matches", "Limit", 3, comparison);
        let alias = define_predicate("alias", "Bound", 30, forwarded);
        let contracts =
            make_expression_contract(&mut syntax, CapabilityContractKind::Requires, instance);
        // A contract-only declaration has no executable entry to lower.
        let result_expression = make_boolean(&mut syntax, true);
        let statements = expression_body(&mut syntax, result_expression);
        let boolean_type = make_named_type_at(&mut syntax, "bool", 70);
        let entry = push_contracted_machine(
            &mut syntax,
            non_crashing_machine(make_identifier("entry", 60)),
            HandleSpan::empty(),
            boolean_type,
            statements,
            contracts,
        );
        let mut bundle = SideTableBundle::new(&syntax, 32);
        for (number, expression, definition) in [(2, forwarded, predicate), (3, instance, alias)] {
            let symbol = SymbolId::new(number).unwrap();
            bundle
                .resolved
                .mathematical_definitions
                .push((symbol, definition));
            bundle.bind_expression_symbol(expression, symbol);
        }
        let entry_symbol = SymbolId::new(4).unwrap();
        bundle.bind_item(entry, entry_symbol);
        bundle.bind_types(&[(byte_type, TypeId::U8), (boolean_type, TypeId::BOOL)]);
        bundle.bind_expression_type(result_expression, TypeId::BOOL);
        let entry_specialization = bundle.register_monomorphic(entry_symbol);
        bundle.lower(&syntax, entry_specialization)
    };
    build_case(7).expect("in-range alias argument");
    assert!(
        build_case(256).is_err(),
        "u8 must not truncate a forwarded argument"
    );
}

#[test]
fn lowers_pure_helper_predicate_and_preserves_false_negative_twin() {
    let build_equation_case = |helper_returns_true: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let bool_type = make_named_type_at(&mut syntax, "bool", 1);
        let bool_math_type = syntax.items.insert_mathematical_type(
            syntax_trees::item::MathematicalTypeNode::Ordinary(bool_type),
        );
        let kept_ident = make_identifier("kept", 10);
        let param_handle = syntax.items.insert_mathematical_parameter(
            syntax_trees::item::MathematicalParameterNode {
                name: kept_ident.clone(),
                relevance: language_core::BindingRelevance::default(),
                ty: bool_math_type,
            },
        );
        let param_span_handle = syntax
            .items
            .append_mathematical_parameter_handle(param_handle);
        let mut helper_parameters = HandleSpan::empty();
        helper_parameters.push_contiguous(param_span_handle);
        let helper_body_expression = if helper_returns_true {
            make_name_at(&mut syntax, "kept", 20)
        } else {
            make_boolean(&mut syntax, false)
        };
        let helper_def = syntax.push_root_mathematical_definition(MathematicalDefinition {
            name: make_identifier("premise", 6),
            parameters: helper_parameters,
            result: bool_math_type,
            body: MathematicalDefinitionBody::Definition(helper_body_expression),
            ..Default::default()
        });

        let entry_parameters = make_single_parameter(&mut syntax, "flag", 40, bool_type);
        let flag_argument = make_name_at(&mut syntax, "flag", 55);
        let call_premise = make_call(&mut syntax, "premise", &[flag_argument], 48);
        let contracts =
            make_expression_contract(&mut syntax, CapabilityContractKind::Requires, call_premise);
        let return_expression = make_name_at(&mut syntax, "flag", 70);
        let entry_statements = expression_body(&mut syntax, return_expression);
        let entry_item = push_contracted_machine(
            &mut syntax,
            non_crashing_machine(make_identifier("entry", 35)),
            entry_parameters,
            bool_type,
            entry_statements,
            contracts,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let helper_symbol = SymbolId::new(2).unwrap();
        let entry_symbol = SymbolId::new(3).unwrap();
        let param_symbol = SymbolId::new(5).unwrap();
        bundle
            .resolved
            .mathematical_definitions
            .push((helper_symbol, helper_def));
        bundle
            .resolved
            .bind_parameter_symbol(kept_ident.source_span(), param_symbol);
        if helper_returns_true {
            bundle.bind_expression_symbol(helper_body_expression, param_symbol);
        }
        bundle.bind_item(entry_item, entry_symbol);
        bundle.bind_expression_symbol(call_premise, helper_symbol);
        bundle.bind_type(bool_type, TypeId::BOOL);
        bundle.bind_expression_types(&[
            (helper_body_expression, TypeId::BOOL),
            (return_expression, TypeId::BOOL),
        ]);
        bundle.register_monomorphic(entry_symbol);
        bundle
            .lower_compilation(
                &syntax,
                None,
                crate::side_table_lowering::SideTableLoweringRequest {
                    collect_mathematics: true,
                    ..Default::default()
                },
            )
            .map(|output| output.elaboration)
    };

    let positive =
        build_equation_case(true).expect("transparent equation premise(flag) should lower");
    assert!(
        positive
            .module
            .machines
            .iter()
            .any(|machine| has_boolean_equality(&machine.contract.requires, true)),
        "expected flag == true in entry requires"
    );

    let negative = build_equation_case(false).expect("negative twin should lower to Falsehood");
    assert!(
        negative.module.machines.iter().any(|machine| {
            machine
                .contract
                .requires
                .iter()
                .any(|proposition| matches!(proposition, Proposition::Falsehood))
        }),
        "negative twin must preserve Proposition::Falsehood rather than weakening"
    );

    // Opacity twin: an equally pure braced machine must NOT unfold its body into contracts.
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let bool_type = make_named_type_at(&mut syntax, "bool", 1);
    let helper_parameters = make_single_parameter(&mut syntax, "kept", 10, bool_type);
    let helper_body_expression = make_name_at(&mut syntax, "kept", 20);
    let helper_statements = expression_body(&mut syntax, helper_body_expression);
    let helper_item = push_machine(
        &mut syntax,
        non_crashing_machine(make_identifier("braced_premise", 6)),
        helper_parameters,
        bool_type,
        helper_statements,
    );
    let entry_parameters = make_single_parameter(&mut syntax, "flag", 40, bool_type);
    let flag_argument = make_name_at(&mut syntax, "flag", 55);
    let call_premise = make_call(&mut syntax, "braced_premise", &[flag_argument], 48);
    let contracts =
        make_expression_contract(&mut syntax, CapabilityContractKind::Requires, call_premise);
    let return_expression = make_name_at(&mut syntax, "flag", 70);
    let entry_statements = expression_body(&mut syntax, return_expression);
    let entry_item = push_contracted_machine(
        &mut syntax,
        non_crashing_machine(make_identifier("entry", 35)),
        entry_parameters,
        bool_type,
        entry_statements,
        contracts,
    );
    let mut bundle = SideTableBundle::new(&syntax, 32);
    let helper_symbol = SymbolId::new(2).unwrap();
    let entry_symbol = SymbolId::new(3).unwrap();
    bundle.bind_items(&[(helper_item, helper_symbol), (entry_item, entry_symbol)]);
    bundle.bind_expression_symbol(call_premise, helper_symbol);
    bundle.bind_type(bool_type, TypeId::BOOL);
    bundle.bind_expression_types(&[
        (helper_body_expression, TypeId::BOOL),
        (return_expression, TypeId::BOOL),
    ]);
    bundle.register_monomorphic(entry_symbol);
    assert!(
        bundle.lower(&syntax, None).is_err(),
        "braced machine helper must remain opaque and not unfold in contract propositions"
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
    let f64_type = make_named_type_at(&mut syntax, "f64", 1);
    let parameters = make_single_parameter(&mut syntax, "x", 10, f64_type);
    let result_expression = make_name_at(&mut syntax, "result", 20);
    let value_expression = make_name_at(&mut syntax, "x", 30);
    let equality_expression = make_binary(
        &mut syntax,
        BinaryOperator::Equal,
        result_expression,
        value_expression,
    );
    let contracts = make_expression_contract(
        &mut syntax,
        CapabilityContractKind::Ensures,
        equality_expression,
    );
    let body_expression = make_name_at(&mut syntax, "x", 40);
    let statements = expression_body(&mut syntax, body_expression);
    let machine_item = push_contracted_machine(
        &mut syntax,
        non_crashing_machine(make_identifier("entry", 5)),
        parameters,
        f64_type,
        statements,
        contracts,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let machine_symbol = SymbolId::new(2).unwrap();
    bundle.bind_item(machine_item, machine_symbol);
    bundle.bind_type(f64_type, TypeId::F64);
    bundle.bind_expression_type(body_expression, TypeId::F64);
    bundle.register_monomorphic(machine_symbol);
    let compiled = bundle
        .lower(&syntax, None)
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
    let build_case = |source_name: &str,
                      source_type_id: TypeId,
                      destination_name: &str,
                      destination_type_id: TypeId| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let source_type = make_named_type_at(&mut syntax, source_name, 1);
        let destination_type = make_named_type_at(&mut syntax, destination_name, 5);
        let parameters = make_single_parameter(&mut syntax, "value", 10, source_type);
        let value_reference = make_name_at(&mut syntax, "value", 20);
        let cast_expression = syntax.expressions.insert_cast_expression(
            TableCastExpression {
                value: value_reference,
                target_type: destination_type,
                target_label: HandleSpan::empty(),
                domain: numerics::arithmetic::ArithmeticDomain::Exact,
                semantic_domain: HandleSpan::empty(),
                semantic_domain_arguments: HandleSpan::empty(),
                form: language_core::cast_form::CastForm::default(),
            },
            Default::default(),
        );
        let bound = integer(&mut syntax, 60);
        let comparison = make_binary(
            &mut syntax,
            BinaryOperator::LessOrEqual,
            cast_expression,
            bound,
        );
        let contracts =
            make_expression_contract(&mut syntax, CapabilityContractKind::Requires, comparison);
        let body_expression = make_name_at(&mut syntax, "value", 40);
        let statements = expression_body(&mut syntax, body_expression);
        let machine_item = push_contracted_machine(
            &mut syntax,
            non_crashing_machine(make_identifier("entry", 35)),
            parameters,
            source_type,
            statements,
            contracts,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let machine_symbol = SymbolId::new(2).unwrap();
        bundle.bind_item(machine_item, machine_symbol);
        bundle.bind_types(&[
            (source_type, source_type_id),
            (destination_type, destination_type_id),
        ]);
        bundle.bind_expression_type(body_expression, source_type_id);
        bundle.register_monomorphic(machine_symbol);
        bundle.lower(&syntax, None)
    };

    let widened = build_case("i32", TypeId::I32, "i64", TypeId::I64)
        .expect("widening i32 -> i64 exact cast in contract should lower");
    assert!(
        widened.module.machines[0]
            .contract
            .requires
            .iter()
            .any(|proposition| matches!(
                proposition,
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
            .any(|proposition| matches!(proposition, Proposition::LessOrEqual(_, _))),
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
            .any(|proposition| matches!(
                proposition,
                Proposition::LessOrEqual(ScalarTerm::IntegerExactCast { .. }, _)
            )),
        "expected ScalarTerm::IntegerExactCast for narrowing i64 -> i8"
    );
}

#[test]
fn lowers_const_generic_literal_and_type_param_equality_fail_closed() {
    let build_case = |kind_argument: TypeId| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_type = make_named_type_at(&mut syntax, "u64", 1);
        let type_parameters = push_type_parameters(
            &mut syntax,
            &[
                (
                    "Base",
                    10,
                    TypeParameterKind::Const {
                        type_reference: u64_type,
                    },
                ),
                ("Kind", 16, TypeParameterKind::Type),
            ],
        );
        let parameters = make_single_parameter(&mut syntax, "x", 22, u64_type);

        // requires Base <= 100 && Kind == u64
        let base_reference = make_name_at(&mut syntax, "Base", 30);
        let hundred = integer(&mut syntax, 100);
        let base_comparison = make_binary(
            &mut syntax,
            BinaryOperator::LessOrEqual,
            base_reference,
            hundred,
        );
        let kind_reference = make_name_at(&mut syntax, "Kind", 40);
        let u64_name = make_name_at(&mut syntax, "u64", 46);
        let kind_equality =
            make_binary(&mut syntax, BinaryOperator::Equal, kind_reference, u64_name);
        let both = make_binary(
            &mut syntax,
            BinaryOperator::And,
            base_comparison,
            kind_equality,
        );
        let contracts =
            make_expression_contract(&mut syntax, CapabilityContractKind::Requires, both);
        let body_expression = make_name_at(&mut syntax, "x", 60);
        let statements = expression_body(&mut syntax, body_expression);
        let machine_item = push_contracted_machine(
            &mut syntax,
            Machine {
                type_parameters,
                ..non_crashing_machine(make_identifier("entry", 55))
            },
            parameters,
            u64_type,
            statements,
            contracts,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let machine_symbol = SymbolId::new(2).unwrap();
        let parameter_symbol = SymbolId::new(3).unwrap();
        bundle.bind_item(machine_item, machine_symbol);
        bundle
            .resolved
            .parameter_symbols
            .push((make_identifier("Kind", 16).source_span(), parameter_symbol));
        bundle.bind_expression_symbol(kind_reference, parameter_symbol);
        bundle.typed.set_builtin_operands(vec![(
            make_identifier("u64", 46).source_span(),
            TypeId::U64,
        )]);
        bundle.bind_type(u64_type, TypeId::U64);
        bundle.bind_expression_type(body_expression, TypeId::U64);
        let specialization = bundle
            .prepared
            .register_specialization(
                machine_symbol.raw(),
                0,
                false,
                &[3, kind_argument.raw()],
                0,
                bundle.dense_index.expressions.len() as u32,
            )
            .expect("spec id");
        bundle.lower(&syntax, Some(specialization))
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
        let bool_type = make_named_type_at(&mut syntax, "bool", 1);

        let add_conformance =
            |syntax: &mut SyntaxTrees, alias: &str, return_value: bool, source_offset: usize| {
                let parameters = make_single_parameter(syntax, "v", source_offset + 1, bool_type);
                let return_expression = make_boolean(syntax, return_value);
                let statements = expression_body(syntax, return_expression);
                let holds_state = syntax.items.insert_state(&State {
                    name: make_identifier("holds", source_offset + 4),
                    parameters,
                    return_type: bool_type,
                    statements,
                    ..Default::default()
                });
                let states = push_states(syntax, &[holds_state]);
                let member_handle =
                    syntax
                        .items
                        .append_conformance_member(ConformanceMember::Machine(Machine {
                            name: make_identifier("holds", source_offset + 4),
                            states,
                            ..Default::default()
                        }));
                syntax.push_root_item(Item::Conformance(ConformanceItem {
                    trait_name: make_identifier("Kept", source_offset + 10),
                    alias: Some(make_identifier(alias, source_offset + 15)),
                    members: HandleSpan::from_parts(member_handle, 1),
                    ..Default::default()
                }));
            };
        add_conformance(&mut syntax, "YesKept", true, 10);
        add_conformance(&mut syntax, "NoKept", false, 40);
        let (trait_item, _) = push_single_signature_trait(
            &mut syntax,
            make_identifier("Kept", 65),
            false,
            StateSignature {
                name: make_identifier("holds", 70),
                return_type: bool_type,
                ..Default::default()
            },
        );

        let type_parameters =
            push_type_parameters(&mut syntax, &[("Proof", 80, TypeParameterKind::Type)]);
        let parameters = make_single_parameter(&mut syntax, "flag", 90, bool_type);
        let proof_receiver = make_name_at(&mut syntax, "Proof", 100);
        let flag_argument = make_name_at(&mut syntax, "flag", 106);
        let argument_span = syntax
            .expressions
            .insert_expression_handles([flag_argument]);
        let holds_call = syntax.expressions.insert(ExpressionNode::Call(
            syntax_trees::expression::CallRow::new(TableCallExpression {
                receiver: proof_receiver,
                target_is_static: true,
                ..bare_call(
                    ExpressionHandle::invalid(),
                    make_identifier("holds", 112),
                    argument_span,
                )
            }),
        ));
        let contracts =
            make_expression_contract(&mut syntax, CapabilityContractKind::Requires, holds_call);
        let body_expression = make_name_at(&mut syntax, "flag", 125);
        let statements = expression_body(&mut syntax, body_expression);
        let machine_item = push_contracted_machine(
            &mut syntax,
            Machine {
                type_parameters,
                ..non_crashing_machine(make_identifier("project", 120))
            },
            parameters,
            bool_type,
            statements,
            contracts,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let machine_symbol = SymbolId::new(2).unwrap();
        let trait_symbol = SymbolId::new(5).unwrap();
        let parameter_symbol = SymbolId::new(6).unwrap();
        let requirement_symbol = SymbolId::new(7).unwrap();
        bundle.bind_items(&[
            (machine_item, machine_symbol),
            (syntax.root_item_handles()[0], SymbolId::new(3).unwrap()),
            (syntax.root_item_handles()[1], SymbolId::new(4).unwrap()),
            (trait_item, trait_symbol),
        ]);
        bundle
            .resolved
            .parameter_symbols
            .push((make_identifier("Proof", 80).source_span(), parameter_symbol));
        bundle.bind_expression_symbol(proof_receiver, parameter_symbol);
        bundle
            .resolved
            .trait_members
            .push((requirement_symbol, trait_symbol, 0));
        bundle.bind_expression_symbol(holds_call, requirement_symbol);
        bundle.resolved.record_call_route(
            &bundle.dense_index,
            holds_call,
            CallRoute {
                kind: CallRouteKind::ParameterMember(parameter_symbol),
                operation: 0,
            },
        );
        for implementation in [3, 4] {
            let conformance_symbol = SymbolId::new(implementation).unwrap();
            let member_symbol = SymbolId::new(implementation + 5).unwrap();
            bundle
                .resolved
                .bind_conformance_member(conformance_symbol, 0, member_symbol);
            bundle.typed.bind_projected_method(
                member_symbol.raw(),
                TraitMethodId {
                    trait_symbol: trait_symbol.raw(),
                    signature_index: 0,
                },
            );
            bundle
                .resolved
                .conformance_traits
                .push((conformance_symbol, trait_symbol));
        }
        bundle.bind_type(bool_type, TypeId::BOOL);
        bundle.bind_expression_type(body_expression, TypeId::BOOL);
        let specialization = bundle
            .prepared
            .register_specialization(
                machine_symbol.raw(),
                0,
                false,
                &[encode_spec_symbol(selected).unwrap()],
                0,
                bundle.dense_index.expressions.len() as u32,
            )
            .expect("spec id");
        bundle.lower(&syntax, Some(specialization))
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
fn unresolved_contract_projection_points_to_the_member() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let receiver = make_name_at(&mut syntax, "record", 1);
    let projection =
        make_member_expression(&mut syntax, receiver, "missing", fixture_span(7, 15), 8);
    let bundle = SideTableBundle::new(&syntax, 32);
    let context = bundle.context(&syntax);
    let scope = super::ClauseScope::for_domain_entry(
        MachineId::new(1).unwrap(),
        &[],
        super::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        Vec::new(),
    );
    let error = super::lower_scalar_term(&context, &scope, projection, None).unwrap_err();
    assert_eq!(error.source_span, Some(fixture_span(8, 15)));
}

#[test]
fn lowers_inline_call_struct_member_projection_soundly() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let bool_type = make_named_type_at(&mut syntax, "bool", 1);
    let mark_type_ref = make_named_type_at(&mut syntax, "Mark", 11);
    let mark_item = push_single_field_data(
        &mut syntax,
        make_identifier("Mark", 0),
        make_identifier("kept", 2),
        bool_type,
    );
    let bool_math_type =
        syntax
            .items
            .insert_mathematical_type(syntax_trees::item::MathematicalTypeNode::Ordinary(
                bool_type,
            ));
    let mark_math_type =
        syntax
            .items
            .insert_mathematical_type(syntax_trees::item::MathematicalTypeNode::Ordinary(
                mark_type_ref,
            ));
    let v_ident = make_identifier("v", 10);
    let param_handle =
        syntax
            .items
            .insert_mathematical_parameter(syntax_trees::item::MathematicalParameterNode {
                name: v_ident.clone(),
                relevance: language_core::BindingRelevance::default(),
                ty: bool_math_type,
            });
    let param_span_handle = syntax
        .items
        .append_mathematical_parameter_handle(param_handle);
    let mut helper_parameters = HandleSpan::empty();
    helper_parameters.push_contiguous(param_span_handle);
    let value_expression = make_name_at(&mut syntax, "v", 14);
    let struct_fields = syntax
        .expressions
        .insert_struct_fields([TableStructLiteralField {
            qualifier: None,
            name: make_identifier("kept", 18),
            value: value_expression,
        }]);
    let literal_expression = syntax.expressions.insert_struct_literal_expression(
        TableStructLiteral {
            constructor_name: make_identifier("Mark", 12),
            fields: struct_fields,
            ..Default::default()
        },
        Default::default(),
    );
    let helper_def = syntax.push_root_mathematical_definition(MathematicalDefinition {
        name: make_identifier("project", 6),
        parameters: helper_parameters,
        result: mark_math_type,
        body: MathematicalDefinitionBody::Definition(literal_expression),
        ..Default::default()
    });

    let entry_parameters = make_single_parameter(&mut syntax, "flag", 40, bool_type);
    let flag_argument = make_name_at(&mut syntax, "flag", 50);
    let call_project = make_call(&mut syntax, "project", &[flag_argument], 45);
    let kept_member =
        make_member_expression(&mut syntax, call_project, "kept", fixture_span(56, 62), 58);
    let contracts =
        make_expression_contract(&mut syntax, CapabilityContractKind::Requires, kept_member);
    let body_expression = make_name_at(&mut syntax, "flag", 70);
    let entry_statements = expression_body(&mut syntax, body_expression);
    let entry_item = push_contracted_machine(
        &mut syntax,
        non_crashing_machine(make_identifier("entry", 65)),
        entry_parameters,
        bool_type,
        entry_statements,
        contracts,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let helper_symbol = SymbolId::new(2).unwrap();
    let entry_symbol = SymbolId::new(3).unwrap();
    let mark_symbol = SymbolId::new(4).unwrap();
    let param_symbol = SymbolId::new(5).unwrap();
    bundle
        .resolved
        .mathematical_definitions
        .push((helper_symbol, helper_def));
    bundle
        .resolved
        .bind_parameter_symbol(v_ident.source_span(), param_symbol);
    bundle.bind_expression_symbol(value_expression, param_symbol);
    bundle.bind_expression_symbol(literal_expression, mark_symbol);
    bundle.bind_items(&[(mark_item, mark_symbol), (entry_item, entry_symbol)]);
    bundle.bind_type_symbol(mark_type_ref, mark_symbol);
    bundle.bind_expression_symbol(call_project, helper_symbol);
    let mark_type = bundle.typed.type_pool.intern_data(mark_symbol.raw());
    bundle.bind_types(&[(mark_type_ref, mark_type), (bool_type, TypeId::BOOL)]);
    bundle.bind_expression_types(&[
        (literal_expression, mark_type),
        (call_project, mark_type),
        (value_expression, TypeId::BOOL),
        (flag_argument, TypeId::BOOL),
        (kept_member, TypeId::BOOL),
        (body_expression, TypeId::BOOL),
    ]);
    let entry_specialization = bundle.register_monomorphic(entry_symbol);
    let compiled = bundle
        .lower_compilation(
            &syntax,
            entry_specialization,
            crate::side_table_lowering::SideTableLoweringRequest {
                collect_mathematics: true,
                ..Default::default()
            },
        )
        .expect("transparent equation project(flag).kept should inline to flag == true")
        .elaboration;
    assert!(
        has_boolean_equality(&compiled.module.machines[0].contract.requires, true),
        "expected flag == true from project(flag).kept"
    );
}

#[test]
fn braced_machine_with_local_let_stays_opaque_in_contracts() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_type = make_named_type_at(&mut syntax, "u64", 1);
    let bool_type = make_named_type_at(&mut syntax, "bool", 5);

    // machine pred(x: u64) -> bool { let prev: u64 = x - 1; prev < x }
    let helper_parameters = make_single_parameter(&mut syntax, "x", 10, u64_type);
    let x_first = make_name_at(&mut syntax, "x", 14);
    let one_literal = integer(&mut syntax, 1);
    let x_minus_one = make_binary(&mut syntax, BinaryOperator::Subtract, x_first, one_literal);
    let let_prev = make_local_data(&mut syntax, "prev", 20, u64_type, x_minus_one, false);
    let prev_reference = make_name_at(&mut syntax, "prev", 26);
    let x_second = make_name_at(&mut syntax, "x", 32);
    let prev_less_x = make_binary(&mut syntax, BinaryOperator::Less, prev_reference, x_second);
    let tail_statement = expression_statement(&mut syntax, prev_less_x);
    let helper_statements = push_statements(&mut syntax, &[let_prev, tail_statement]);
    let helper_item = push_machine(
        &mut syntax,
        non_crashing_machine(make_identifier("pred", 8)),
        helper_parameters,
        bool_type,
        helper_statements,
    );

    // machine entry(n: u64) -> u64 requires pred(n) { n }
    let entry_parameters = make_single_parameter(&mut syntax, "n", 40, u64_type);
    let n_argument = make_name_at(&mut syntax, "n", 48);
    let call_pred = make_call(&mut syntax, "pred", &[n_argument], 44);
    let contracts =
        make_expression_contract(&mut syntax, CapabilityContractKind::Requires, call_pred);
    let body_expression = make_name_at(&mut syntax, "n", 56);
    let entry_statements = expression_body(&mut syntax, body_expression);
    let entry_item = push_contracted_machine(
        &mut syntax,
        non_crashing_machine(make_identifier("entry", 52)),
        entry_parameters,
        u64_type,
        entry_statements,
        contracts,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let helper_symbol = SymbolId::new(2).unwrap();
    let entry_symbol = SymbolId::new(3).unwrap();
    bundle.bind_items(&[(helper_item, helper_symbol), (entry_item, entry_symbol)]);
    bundle.bind_expression_symbol(call_pred, helper_symbol);
    bundle.bind_types(&[(u64_type, TypeId::U64), (bool_type, TypeId::BOOL)]);
    bundle.bind_expression_type(body_expression, TypeId::U64);
    bundle.register_monomorphic(entry_symbol);
    assert!(
        bundle.lower(&syntax, None).is_err(),
        "braced machine with local let must stay opaque and not unfold in contracts"
    );
}

#[test]
fn float_meaning_identity_retains_projected_sources_in_both_contracts() {
    let build_case = |kind: CapabilityContractKind| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let f64_type = make_named_type_at(&mut syntax, "f64", 1);
        let parameters = make_single_parameter(&mut syntax, "x", 10, f64_type);
        let left_argument = make_name_at(&mut syntax, "x", 20);
        let first_member = syntax
            .expressions
            .append_identifier_path_member(make_identifier("F64", 16));
        let _second_member = syntax
            .expressions
            .append_identifier_path_member(make_identifier("meaning", 20));
        let f64_meaning_callee = syntax.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::from_parts(first_member, 2),
            application: None,
        });
        let left_argument_handle = syntax.expressions.append_expression_handle(left_argument);
        let left_call = syntax.expressions.insert(ExpressionNode::Call(
            syntax_trees::expression::CallRow::new(bare_call(
                f64_meaning_callee,
                make_identifier("meaning", 20),
                HandleSpan::from_parts(left_argument_handle, 1),
            )),
        ));
        let right_argument = make_name_at(&mut syntax, "x", 34);
        let right_argument_handle = syntax.expressions.append_expression_handle(right_argument);
        let right_call = syntax.expressions.insert(ExpressionNode::Call(
            syntax_trees::expression::CallRow::new(bare_call(
                f64_meaning_callee,
                make_identifier("meaning", 30),
                HandleSpan::from_parts(right_argument_handle, 1),
            )),
        ));
        let identity_first = syntax
            .expressions
            .append_identifier_path_member(make_identifier("proof", 40));
        let _identity_second = syntax
            .expressions
            .append_identifier_path_member(make_identifier("Identity", 46));
        let identity_callee = syntax.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::from_parts(identity_first, 2),
            application: Some(std::sync::Arc::new(StaticSymbolApplication {
                member: arena::Handle::invalid(),
                lifetime_arguments: std::sync::Arc::from([]),
                arguments: vec![StaticMachineArgument {
                    path: vec![
                        make_identifier("float_meaning", 55),
                        make_identifier("FloatMeaning", 70),
                    ]
                    .into(),
                    ..Default::default()
                }]
                .into(),
            })),
        });
        let identity_arguments = syntax
            .expressions
            .insert_expression_handles([left_call, right_call]);
        let identity_call = syntax.expressions.insert(ExpressionNode::Call(
            syntax_trees::expression::CallRow::new(bare_call(
                identity_callee,
                make_identifier("Identity", 46),
                identity_arguments,
            )),
        ));
        let contracts = make_expression_contract(&mut syntax, kind, identity_call);
        let body_expression = make_name_at(&mut syntax, "x", 100);
        let statements = expression_body(&mut syntax, body_expression);
        let machine_item = push_contracted_machine(
            &mut syntax,
            non_crashing_machine(make_identifier("wrap", 96)),
            parameters,
            f64_type,
            statements,
            contracts,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let machine_symbol = SymbolId::new(2).unwrap();
        let projection_symbol = SymbolId::new(3).unwrap();
        let meaning_symbol = SymbolId::new(4).unwrap();
        let identity_symbol = SymbolId::new(5).unwrap();
        bundle.bind_item(machine_item, machine_symbol);
        bundle.bind_expression_symbol(identity_call, identity_symbol);
        bundle.resolved.intrinsics.extend([
            (projection_symbol, IntrinsicDeclaration::FloatProjection64),
            (meaning_symbol, IntrinsicDeclaration::FloatMeaning),
            (identity_symbol, IntrinsicDeclaration::Identity),
        ]);
        for expression in [left_call, right_call] {
            bundle.bind_expression_symbol(expression, projection_symbol);
        }
        assert!(bundle.resolved.bind_static_descriptor(
            make_identifier("FloatMeaning", 70).source_span(),
            StaticDescriptor::Data(meaning_symbol),
        ));
        bundle.bind_type(f64_type, TypeId::F64);
        bundle.bind_expression_type(body_expression, TypeId::F64);
        bundle.register_monomorphic(machine_symbol);
        bundle.lower(&syntax, None)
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
        let base_i32 = make_named_type_at(&mut syntax, "i32", 1);
        let parameter_type = if wrapping_policy {
            make_constrained_type(&mut syntax, base_i32, "|numeric_policy|::Wrapping", 8)
        } else {
            base_i32
        };
        let parameters = make_single_parameter(&mut syntax, "a", 20, parameter_type);
        let a_reference = make_name_at(&mut syntax, "a", 30);
        let twenty = integer(&mut syntax, 20);
        let product = make_binary(&mut syntax, BinaryOperator::Multiply, a_reference, twenty);
        let zero = integer(&mut syntax, 0);
        let comparison = make_binary(&mut syntax, BinaryOperator::GreaterOrEqual, product, zero);
        let contracts =
            make_expression_contract(&mut syntax, CapabilityContractKind::Requires, comparison);
        let statements = expression_body(&mut syntax, ExpressionHandle::invalid());
        let machine_item = push_contracted_machine(
            &mut syntax,
            non_crashing_machine(make_identifier("entry", 45)),
            parameters,
            TypeReferenceHandle::invalid(),
            statements,
            contracts,
        );
        let policy_item = syntax.push_root_item(Item::Domain(DomainDefinition {
            name: make_identifier("Wrapping", 2),
            target_type: base_i32,
            ..Default::default()
        }));

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let machine_symbol = SymbolId::new(2).unwrap();
        if wrapping_policy {
            let wrapping_symbol = SymbolId::new(3).unwrap();
            bundle.bind_item(policy_item, wrapping_symbol);
            bundle
                .resolved
                .intrinsics
                .push((wrapping_symbol, IntrinsicDeclaration::Wrapping));
            assert!(bundle.resolved.bind_constraint_domain(
                &bundle.dense_index,
                parameter_type,
                0,
                wrapping_symbol,
            ));
        }
        bundle.bind_item(machine_item, machine_symbol);
        bundle.bind_type(parameter_type, TypeId::I32);
        bundle.register_monomorphic(machine_symbol);
        bundle.lower(&syntax, None)
    };

    let wrapping = build_case(true).expect("wrapping formal arithmetic should lower");
    assert!(
        wrapping.module.machines[0]
            .contract
            .requires
            .iter()
            .any(|proposition| matches!(
                proposition,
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
            .any(|proposition| matches!(
                proposition,
                Proposition::LessOrEqual(_, ScalarTerm::ExactIntegerMultiply { .. })
            )),
        "plain `i32` formal must remain ExactIntegerMultiply (fail-closed)"
    );
}

#[test]
fn sets_boundary_termination_envelope_from_terminates_guarantee() {
    let build_case = |terminates_guarantee: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        push_single_signature_trait(
            &mut syntax,
            make_identifier("Console", 1),
            true,
            StateSignature {
                name: make_identifier("write_line", 10),
                terminates_guarantee,
                ..Default::default()
            },
        );
        let statements = expression_body(&mut syntax, ExpressionHandle::invalid());
        let machine_item = push_machine(
            &mut syntax,
            total_machine(make_identifier("main", 30)),
            HandleSpan::empty(),
            TypeReferenceHandle::invalid(),
            statements,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let machine_symbol = SymbolId::new(2).unwrap();
        bundle.bind_item(machine_item, machine_symbol);
        bundle.register_monomorphic(machine_symbol);
        let mut context = bundle.context(&syntax);
        let _ = super::super::declarations::lower_declarations_and_signatures(
            &mut context,
            super::super::declarations::DeclarationLoweringOptions::default(),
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
        let f64_type = make_named_type_at(&mut syntax, "f64", 1);
        let target_scalar_type = make_named_type_at(&mut syntax, target_name, 5);
        let target_reference_type =
            make_reference_type(&mut syntax, target_scalar_type, ReferenceAccess::Shared);
        let parameters = make_single_parameter(&mut syntax, "value", 10, f64_type);
        let value_reference = make_name_at(&mut syntax, "value", 20);
        let borrow_value =
            syntax
                .expressions
                .insert(ExpressionNode::Borrow(TableBorrowExpression {
                    access: ReferenceAccess::Shared,
                    target: value_reference,
                }));
        let cast_expression = syntax.expressions.insert_cast_expression(
            TableCastExpression {
                value: borrow_value,
                target_type: target_reference_type,
                target_label: HandleSpan::empty(),
                domain: numerics::arithmetic::ArithmeticDomain::Exact,
                semantic_domain: HandleSpan::empty(),
                semantic_domain_arguments: HandleSpan::empty(),
                form: language_core::cast_form::CastForm::Recast(ReferenceAccess::Shared),
            },
            Default::default(),
        );
        let deref_expression =
            syntax
                .expressions
                .insert(ExpressionNode::Unary(TableUnaryExpression {
                    operator: super::UnaryOperator::Dereference,
                    operand: cast_expression,
                }));
        let result_reference = make_name_at(&mut syntax, "result", 30);
        let equality_expression = make_binary(
            &mut syntax,
            BinaryOperator::Equal,
            result_reference,
            deref_expression,
        );
        let contracts = make_expression_contract(
            &mut syntax,
            CapabilityContractKind::Ensures,
            equality_expression,
        );
        let body_literal = integer(&mut syntax, 0);
        let statements = expression_body(&mut syntax, body_literal);
        let machine_item = push_contracted_machine(
            &mut syntax,
            non_crashing_machine(make_identifier("to_bits", 40)),
            parameters,
            target_scalar_type,
            statements,
            contracts,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let machine_symbol = SymbolId::new(2).unwrap();
        bundle.bind_item(machine_item, machine_symbol);
        bundle.bind_types(&[
            (f64_type, TypeId::F64),
            (target_scalar_type, target_type_id),
        ]);
        bundle.bind_expression_type(body_literal, target_type_id);
        bundle.register_monomorphic(machine_symbol);
        bundle.lower(&syntax, None)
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
fn synthesizes_pure_boolean_literal_helper_ensures_for_both_true_and_false() {
    let build_case = |literal_bool: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let bool_type = make_named_type_at(&mut syntax, "bool", 1);
        let parameters = make_single_parameter(&mut syntax, "kept", 10, bool_type);
        let body_expression = make_boolean(&mut syntax, literal_bool);
        let statements = expression_body(&mut syntax, body_expression);
        let machine_item = push_machine(
            &mut syntax,
            Machine {
                is_public: false,
                ..non_crashing_machine(make_identifier("premise", 5))
            },
            parameters,
            bool_type,
            statements,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let machine_symbol = SymbolId::new(2).unwrap();
        bundle.bind_item(machine_item, machine_symbol);
        bundle.bind_type(bool_type, TypeId::BOOL);
        bundle.bind_expression_type(body_expression, TypeId::BOOL);
        bundle.register_monomorphic(machine_symbol);
        bundle
            .lower(&syntax, None)
            .expect("pure boolean helper should lower")
    };

    let positive = build_case(true);
    assert!(
        has_boolean_ensures(&positive.module.machines[0].contract.ensures, true),
        "private `{{ true }}` helper must synthesize `result == true`"
    );

    let negative = build_case(false);
    assert!(
        has_boolean_ensures(&negative.module.machines[0].contract.ensures, false),
        "private `{{ false }}` helper must synthesize `result == false` (never weakening)"
    );
}

#[test]
fn access_policy_domain_membership_refuses_direct_and_inherited_contracts_while_plain_domain_expands()
 {
    let build_case = |has_access_policy: bool, inherited_via_satisfies: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_target = make_named_type_at(&mut syntax, "u64", 1);
        let u64_parameter_type = make_named_type_at(&mut syntax, "u64", 1);
        let u64_return_type = make_named_type_at(&mut syntax, "u64", 1);

        let domain_facts = if has_access_policy {
            HandleSpan::empty()
        } else {
            let self_expression = make_name_at(&mut syntax, "self", 1);
            let zero_expression = integer(&mut syntax, 0);
            let greater_than_zero = make_binary(
                &mut syntax,
                BinaryOperator::Greater,
                self_expression,
                zero_expression,
            );
            let fact_handle = syntax
                .items
                .append_proof_fact(ProofFact::Expression(greater_than_zero));
            HandleSpan::from_parts(fact_handle, 1)
        };
        let access_policy =
            has_access_policy.then(|| std::sync::Arc::new(StaticMachineArgument::default()));
        let domain_item = syntax.push_root_item(Item::Domain(DomainDefinition {
            name: make_identifier("Fair", 1),
            target_type: u64_target,
            is_public: true,
            access_policy,
            facts: domain_facts,
            ..Default::default()
        }));

        let required_value = make_name_at(&mut syntax, "value", 2);
        let required_domain_handle = syntax
            .items
            .append_identifier_path_member(make_identifier("Fair", 2));
        let required_fact_handle =
            syntax
                .items
                .append_proof_fact(ProofFact::Membership(ProofMembershipFact {
                    value: required_value,
                    domain: HandleSpan::from_parts(required_domain_handle, 1),
                    domain_arguments: HandleSpan::empty(),
                }));
        let required_contract_handle =
            syntax.items.append_capability_contract(CapabilityContract {
                kind: CapabilityContractKind::Requires,
                facts: HandleSpan::from_parts(required_fact_handle, 1),
                ..Default::default()
            });
        let required_contract = HandleSpan::from_parts(required_contract_handle, 1);

        let mut inherited_trait = None;
        let (machine_contracts, satisfies_span) = if inherited_via_satisfies {
            let signature_parameter_type = make_named_type_at(&mut syntax, "u64", 3);
            let signature_return_type = make_named_type_at(&mut syntax, "u64", 3);
            let signature_parameters =
                make_single_parameter(&mut syntax, "value", 3, signature_parameter_type);
            let (contract_item, _) = push_single_signature_trait(
                &mut syntax,
                make_identifier("StepContract", 3),
                false,
                StateSignature {
                    name: make_identifier("step", 3),
                    parameters: signature_parameters,
                    return_type: signature_return_type,
                    contracts: required_contract,
                    ..Default::default()
                },
            );
            let trait_name = make_identifier("StepContract", 4);
            inherited_trait = Some((contract_item, trait_name.source_span()));
            let satisfies_handle = syntax.items.append_satisfies_clause(SatisfiesClause {
                trait_name,
                requirement: Some(make_identifier("step", 4)),
                ..Default::default()
            });
            (
                HandleSpan::empty(),
                HandleSpan::from_parts(satisfies_handle, 1),
            )
        } else {
            (required_contract, HandleSpan::empty())
        };

        let parameters = make_single_parameter(&mut syntax, "value", 5, u64_parameter_type);
        let body_expression = make_name_at(&mut syntax, "value", 5);
        let statements = expression_body(&mut syntax, body_expression);
        let machine_item = push_machine(
            &mut syntax,
            Machine {
                satisfies: satisfies_span,
                contracts: machine_contracts,
                ..total_machine(make_identifier("consume", 5))
            },
            parameters,
            u64_return_type,
            statements,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let domain_symbol = SymbolId::new(2).unwrap();
        let machine_symbol = SymbolId::new(3).unwrap();
        bundle.bind_items(&[(domain_item, domain_symbol), (machine_item, machine_symbol)]);
        if let Some((contract_item, span)) = inherited_trait {
            let trait_symbol = SymbolId::new(4).unwrap();
            bundle.bind_item(contract_item, trait_symbol);
            bundle.resolved.satisfied_traits.push((span, trait_symbol));
        }
        bundle.bind_types(&[
            (u64_target, TypeId::U64),
            (u64_parameter_type, TypeId::U64),
            (u64_return_type, TypeId::U64),
        ]);
        bundle.bind_expression_types(&[
            (required_value, TypeId::U64),
            (body_expression, TypeId::U64),
        ]);
        bundle.register_monomorphic(machine_symbol);
        bundle.lower(&syntax, None)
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
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_type = make_named_type_at(&mut syntax, "u64", 1);
    let u16_type = make_named_type_at(&mut syntax, "u16", 2);
    let parameters = make_single_parameter(&mut syntax, "count", 3, u64_type);

    // `ensures result == count` where `result: u16` and `count: u64`
    let result_expression = make_name_at(&mut syntax, "result", 4);
    let count_expression = make_name_at(&mut syntax, "count", 5);
    let equality_expression = make_binary(
        &mut syntax,
        BinaryOperator::Equal,
        result_expression,
        count_expression,
    );
    let contracts = make_expression_contract(
        &mut syntax,
        CapabilityContractKind::Ensures,
        equality_expression,
    );

    let zero_u16 = integer(&mut syntax, 0);
    let statements = expression_body(&mut syntax, zero_u16);
    let machine_item = push_machine(
        &mut syntax,
        Machine {
            contracts,
            ..total_machine(make_identifier("produce", 6))
        },
        parameters,
        u16_type,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let machine_symbol = SymbolId::new(2).unwrap();
    bundle.bind_item(machine_item, machine_symbol);
    bundle.bind_types(&[(u64_type, TypeId::U64), (u16_type, TypeId::U16)]);
    bundle.bind_expression_types(&[
        (result_expression, TypeId::U16),
        (count_expression, TypeId::U64),
        (equality_expression, TypeId::BOOL),
        (zero_u16, TypeId::U16),
    ]);
    bundle.register_monomorphic(machine_symbol);

    let elaboration = bundle
        .lower(&syntax, None)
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
    let build_bool_machine = |use_constant_true: bool, use_transition_tail: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let bool_type = make_named_type_at(&mut syntax, "bool", 1);
        let parameters = make_single_parameter(&mut syntax, "flag", 2, bool_type);

        let helper_body_expression = if use_constant_true {
            make_boolean(&mut syntax, true)
        } else {
            make_name_at(&mut syntax, "flag", 3)
        };
        let helper_statement = if use_transition_tail {
            make_value_transition(&mut syntax, helper_body_expression)
        } else {
            expression_statement(&mut syntax, helper_body_expression)
        };
        let helper_statements = push_statements(&mut syntax, &[helper_statement]);
        let helper_item = push_machine(
            &mut syntax,
            Machine {
                is_public: false,
                ..total_machine(make_identifier("always_holds", 4))
            },
            parameters,
            bool_type,
            helper_statements,
        );

        let wrapper_parameters = make_single_parameter(&mut syntax, "flag", 5, bool_type);
        let call_argument = make_name_at(&mut syntax, "flag", 6);
        let call_arguments = syntax
            .expressions
            .insert_expression_handles([call_argument]);
        let call_expression = syntax.expressions.insert(ExpressionNode::Call(
            syntax_trees::expression::CallRow::new(bare_call(
                ExpressionHandle::invalid(),
                make_identifier("always_holds", 7),
                call_arguments,
            )),
        ));
        let call_statement = syntax.statements.insert(StatementNode::Call(TableCall {
            expression: call_expression,
            discards_result: false,
        }));
        let wrapper_statements = push_statements(&mut syntax, &[call_statement]);
        let wrapper_item = push_machine(
            &mut syntax,
            Machine {
                is_public: false,
                ..total_machine(make_identifier("wrapper", 8))
            },
            wrapper_parameters,
            bool_type,
            wrapper_statements,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let helper_symbol = SymbolId::new(2).unwrap();
        let wrapper_symbol = SymbolId::new(3).unwrap();
        bundle.bind_items(&[(helper_item, helper_symbol), (wrapper_item, wrapper_symbol)]);
        bundle.bind_expression_symbol(call_expression, helper_symbol);
        bundle.bind_type(bool_type, TypeId::BOOL);
        bundle.bind_expression_types(&[
            (helper_body_expression, TypeId::BOOL),
            (call_argument, TypeId::BOOL),
            (call_expression, TypeId::BOOL),
        ]);
        bundle.register_monomorphic(helper_symbol);
        bundle.register_monomorphic(wrapper_symbol);

        bundle
            .lower(&syntax, None)
            .expect("boolean helper/wrapper program must lower")
    };

    // Positive: Transition-tail `{ true }` and 1-hop Call-statement wrapper both synthesize `ensures result == true`.
    let constant_result_case = build_bool_machine(true, true);
    assert!(
        constant_result_case.module.machines[0]
            .contract
            .ensures
            .iter()
            .any(|clause| matches!(clause.proposition, Proposition::Equal(_, _))),
        "transition-tail `true` helper must synthesize `ensures result == true`"
    );
    assert!(
        constant_result_case.module.machines[1]
            .contract
            .ensures
            .iter()
            .any(|clause| matches!(clause.proposition, Proposition::Equal(_, _))),
        "1-hop non-discarded call-statement wrapper must inherit synthesized `ensures result == true`"
    );

    // Negative twin: non-constant `{ flag }` must NOT synthesize a constant boolean ensures.
    let nonconstant_result_case = build_bool_machine(false, true);
    assert!(
        nonconstant_result_case.module.machines[0]
            .contract
            .ensures
            .is_empty(),
        "non-constant boolean body must not synthesize a constant ensures"
    );
    assert!(
        nonconstant_result_case.module.machines[1]
            .contract
            .ensures
            .is_empty(),
        "wrapper calling non-constant boolean helper must not synthesize a constant ensures"
    );
}

#[test]
fn generic_callback_crash_narrowing_narrows_safe_and_preserves_aborting() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_type = make_named_type_at(&mut syntax, "u64", 1);

    let safe_literal = integer(&mut syntax, 1);
    let safe_statements = expression_body(&mut syntax, safe_literal);
    let safe_item = push_machine(
        &mut syntax,
        Machine {
            is_public: false,
            ..non_crashing_machine(make_identifier("safe_step", 2))
        },
        HandleSpan::empty(),
        u64_type,
        safe_statements,
    );

    let abort_contract = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Crashes {
            cause: CrashCause::Abort,
            modality: OperationalModality::May,
        },
        ..Default::default()
    });
    let abort_literal = integer(&mut syntax, 2);
    let abort_statements = expression_body(&mut syntax, abort_literal);
    let abort_item = push_machine(
        &mut syntax,
        Machine {
            is_public: false,
            contracts: HandleSpan::from_parts(abort_contract, 1),
            ..public_machine(make_identifier("aborting_step", 3))
        },
        HandleSpan::empty(),
        u64_type,
        abort_statements,
    );

    let bundle = SideTableBundle::new(&syntax, 32);
    let mut context = bundle.context(&syntax);
    context.bind_symbol_item(1, safe_item);
    context.bind_symbol_item(2, abort_item);

    let check_narrowing = |encoded_symbol: u32| {
        let tag = TypeId::new(encode_spec_symbol(encoded_symbol).unwrap()).unwrap();
        let arguments = [tag.raw()];
        let mut scope = super::ClauseScope::for_domain_entry(
            MachineId::new(1).unwrap(),
            &arguments,
            super::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            Vec::new(),
        );
        scope
            .type_param_bindings
            .push((SymbolId::new(3).unwrap(), tag));
        super::can_narrow_generic_callback_crash(&context, &scope, None, CrashCause::Abort)
    };
    assert!(
        check_narrowing(1),
        "safe callback without crashes? Abort must allow narrowing crashes? Abort"
    );
    assert!(
        !check_narrowing(2),
        "aborting callback declaring crashes? Abort must fail closed and preserve crashes? Abort"
    );
}

#[test]
fn inlined_predicate_helper_checks_qualified_formal_domain_twins() {
    use syntax_trees::item::{DataField, DataMember};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let i32_ref = make_named_type_at(&mut syntax, "i32", 1);
    let i32_nonneg_ref = make_constrained_type(&mut syntax, i32_ref, "Nonnegative", 2);
    let bool_ref = make_named_type_at(&mut syntax, "bool", 3);

    let helper_parameters = make_single_parameter(&mut syntax, "value", 4, i32_nonneg_ref);
    let true_expression = make_boolean(&mut syntax, true);
    let helper_statements = expression_body(&mut syntax, true_expression);
    let helper_state = syntax.items.insert_state(&State {
        name: make_identifier("bounded", 5),
        parameters: helper_parameters,
        return_type: bool_ref,
        statements: helper_statements,
        ..Default::default()
    });
    let helper_machine = Machine {
        name: make_identifier("bounded", 5),
        states: push_states(&mut syntax, &[helper_state]),
        ..Default::default()
    };

    let make_counter_data =
        |syntax: &mut SyntaxTrees, data_name, data_offset, field_offset, field_type| {
            let field = syntax
                .items
                .append_data_member(DataMember::Field(DataField {
                    name: make_identifier("value", field_offset),
                    type_reference: field_type,
                    relevance: BindingRelevance::Relevant,
                    ..Default::default()
                }));
            data_definition(
                make_identifier(data_name, data_offset),
                HandleSpan::from_parts(field, 1),
            )
        };
    let plain_data = make_counter_data(&mut syntax, "PlainCounter", 11, 10, i32_ref);
    let qualified_data = make_counter_data(&mut syntax, "QualifiedCounter", 21, 20, i32_nonneg_ref);

    let self_member = syntax
        .expressions
        .append_identifier_path_member(make_identifier("self", 30));
    let _value_member = syntax
        .expressions
        .append_identifier_path_member(make_identifier("value", 35));
    let self_value_expression = syntax.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(self_member, 2),
        application: None,
    });

    let domain_item = syntax.push_root_item(Item::Domain(DomainDefinition {
        name: make_identifier("Nonnegative", 2),
        target_type: i32_ref,
        ..Default::default()
    }));
    let mut bundle = SideTableBundle::new(&syntax, 32);
    let domain_symbol = SymbolId::new(4).unwrap();
    bundle.bind_item(domain_item, domain_symbol);
    assert!(bundle.resolved.bind_constraint_domain(
        &bundle.dense_index,
        i32_nonneg_ref,
        0,
        domain_symbol,
    ));
    let mut context = bundle.context(&syntax);
    context.bind_symbol_item(domain_symbol.raw(), domain_item);
    context.bind_domain(domain_symbol.raw(), "Nonnegative", domain_item);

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
        &[self_value_expression],
    )
    .expect("qualified field must satisfy qualified predicate-helper formal");

    // Fail-closed negative twin: plain `i32` field must be rejected.
    let mut negative_scope = super::ClauseScope::for_data_record(
        MachineId::new(1).unwrap(),
        &[],
        StructuralTypeId::new(2).unwrap(),
    );
    negative_scope.self_data_definition = Some(&plain_data);
    let error = super::check_inlined_machine_argument_domains(
        &context,
        &negative_scope,
        &helper_machine,
        &[self_value_expression],
    )
    .expect_err("plain i32 field must be rejected for i32 in Nonnegative formal");
    assert!(
        error.detail.contains(
            "this value's type carries no domain and the parameter it is passed for declares `i32::Nonnegative`"
        ),
        "unexpected rejection detail: {}",
        error.detail
    );
}

#[test]
fn erased_dereference_reads_the_proof_column_without_a_runtime_place() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let operand = make_name_at(&mut syntax, "witness", 10);
    let bundle = SideTableBundle::new(&syntax, 32);
    let context = bundle.context(&syntax);
    let scalar = super::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
    let mut scope =
        super::ClauseScope::for_domain_entry(MachineId::new(1).unwrap(), &[], scalar, Vec::new());
    let value = super::ValueId::new(3).unwrap();
    scope.formals.push(super::ClauseFormal {
        name: Some(std::sync::Arc::from("witness")),
        value_type: super::ValueType::plain(scalar),
        domain: None,
        value: Some(value),
        place: None,
        is_borrowed: true,
    });
    assert_eq!(
        super::lower_dereferenced_scalar_term(&context, &scope, operand).unwrap(),
        (ScalarTerm::value(value, scalar), scalar)
    );
    scope.formals[0].is_borrowed = false;
    assert!(super::lower_dereferenced_scalar_term(&context, &scope, operand).is_err());
}

#[test]
fn inline_value_arguments_restore_their_callers_constant_bindings() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let operand = make_name_at(&mut syntax, "Limit", 10);
    let scalar = super::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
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
