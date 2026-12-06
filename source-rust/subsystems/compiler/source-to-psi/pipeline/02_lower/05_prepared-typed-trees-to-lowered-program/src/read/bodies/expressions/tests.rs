use super::equivalence::{Capture, CaptureScope, same_capture};
use super::*;
use crate::body::Policy;
use crate::source_state::expression::BinaryOperator;
use semantic_vocabulary::{IntegerSign, IntegerType};

fn carrier() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap())
}

#[test]
fn match_captures_only_correspond_in_their_binding_scope() {
    let local = |index| Capture::from_parts(index, 1);
    let outer = CaptureScope {
        pairs: vec![(local(1), local(2)), (local(6), local(7))],
        outer: None,
    };
    let inner = CaptureScope {
        pairs: vec![(local(3), local(4))],
        outer: Some(&outer),
    };
    assert!(same_capture(local(1), local(2), Some(&inner)));
    assert!(same_capture(local(3), local(4), Some(&inner)));
    assert!(same_capture(local(6), local(7), Some(&inner)));
    assert!(!same_capture(local(1), local(7), Some(&inner)));
    assert!(!same_capture(local(3), local(2), Some(&inner)));
    assert!(!same_capture(local(1), local(1), Some(&inner)));
    assert!(!same_capture(local(3), local(4), Some(&outer)));
    assert!(same_capture(local(5), local(5), Some(&inner)));
}

#[test]
fn suffix_policy_belongs_to_the_operation_not_its_values() {
    let source = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    let plain = ValueType::plain(carrier());
    let operand = |slot, result| Expression {
        call_context: None,
        kind: ExpressionKind::Slot(slot),
        result: Some(result),
        source,
    };
    let suffixed = |operator, policy, left, right| {
        binary_expression(
            MachineId::new(1).unwrap(),
            operator,
            operand(0, left),
            operand(1, right),
            (false, false),
            Some(policy),
            source,
        )
    };
    for operator in [
        BinaryOperator::Add,
        BinaryOperator::Subtract,
        BinaryOperator::Multiply,
        BinaryOperator::Divide,
        BinaryOperator::Modulo,
        BinaryOperator::ShiftLeft,
        BinaryOperator::ShiftRight,
    ] {
        let mut operations = Vec::new();
        for policy in [Policy::Wrapping, Policy::Saturating, Policy::Trapping] {
            let expression = suffixed(operator, policy, plain, plain).unwrap();
            assert_eq!(expression.result, Some(plain));
            let ExpressionKind::Strict {
                policy: selected,
                left,
                right,
                ..
            } = &expression.kind
            else {
                panic!("a suffix must select a strict operation");
            };
            assert_eq!(*selected, Some(policy));
            assert_eq!(left.result, Some(plain));
            assert_eq!(right.result, Some(plain));
            assert!(matches!(left.kind, ExpressionKind::Slot(0)));
            assert!(matches!(right.kind, ExpressionKind::Slot(1)));
            assert!(same_computation(&expression, &expression.clone()));
            for previous in &operations {
                assert!(!same_computation(previous, &expression));
            }
            operations.push(expression);

            let qualified = ValueType::Scalar(carrier(), Qualification::of_policy(policy));
            // A shift count is an operand too: no suffix removes its domain.
            for (left, right) in [(qualified, plain), (plain, qualified)] {
                assert_eq!(
                    suffixed(operator, policy, left, right).unwrap_err().detail,
                    crate::policy::QUALIFIED_OPERAND,
                );
            }
        }
    }
}

/// The type `operator` gives two operands of these types, or why it is
/// refused. `anonymous` says which operand is a literal in the source.
fn typed(
    operator: BinaryOperator,
    left: ValueType,
    right: ValueType,
    anonymous: (bool, bool),
) -> Result<ValueType, String> {
    let source = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    let operand = |slot, value_type| Expression {
        call_context: None,
        kind: ExpressionKind::Slot(slot),
        result: Some(value_type),
        source,
    };
    binary_expression(
        MachineId::new(1).unwrap(),
        operator,
        operand(0, left),
        operand(1, right),
        anonymous,
        None,
        source,
    )
    .map(|expression| expression.result.unwrap())
    .map_err(|refusal| refusal.detail)
}

#[test]
fn core_integer_operator_types_follow_their_selected_signatures() {
    let plain = ValueType::plain(carrier());
    let qualified = |policy| ValueType::Scalar(carrier(), Qualification::of_policy(policy));
    let wrapping = qualified(Policy::Wrapping);
    let saturating = qualified(Policy::Saturating);
    let trapping = qualified(Policy::Trapping);
    let policies = [
        None,
        Some(Policy::Wrapping),
        Some(Policy::Saturating),
        Some(Policy::Trapping),
    ];
    let types = [plain, wrapping, saturating, trapping];
    let boolean = ValueType::plain(ScalarType::Boolean);
    let neither = (false, false);
    let id = MachineId::new(1).unwrap();
    let source = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    let select = |operator, left, right| {
        binary_selection(
            id,
            operator,
            Some(left),
            Some(right),
            neither,
            None,
            (source, source),
        )
    };

    for operator in [
        BinaryOperator::Add,
        BinaryOperator::Subtract,
        BinaryOperator::Multiply,
        BinaryOperator::Divide,
        BinaryOperator::Modulo,
        BinaryOperator::BitwiseAnd,
        BinaryOperator::BitwiseOr,
        BinaryOperator::BitwiseXor,
        BinaryOperator::Less,
        BinaryOperator::Equal,
    ] {
        let comparison = matches!(operator, BinaryOperator::Less | BinaryOperator::Equal);
        let bitwise = matches!(
            operator,
            BinaryOperator::BitwiseAnd | BinaryOperator::BitwiseOr | BinaryOperator::BitwiseXor
        );
        for (value_type, policy) in types.into_iter().zip(policies) {
            let selected_policy = if comparison || bitwise { None } else { policy };
            let result = if comparison { boolean } else { value_type };
            for (left, right) in [
                (value_type, value_type),
                (value_type, plain),
                (plain, value_type),
            ] {
                let (_, found_policy, found_type) = select(operator, left, right).unwrap();
                assert_eq!((found_policy, found_type), (selected_policy, result));
            }
        }
        let literal_result = if comparison { boolean } else { wrapping };
        assert_eq!(
            typed(operator, wrapping, plain, (false, true)),
            Ok(literal_result)
        );
        assert_eq!(
            typed(operator, plain, wrapping, (true, false)),
            Ok(literal_result)
        );
        let refusal = select(operator, wrapping, saturating).unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Violation
        );
        assert_eq!(refusal.detail, "operands under two arithmetic policies");
    }

    // The count has a different sign and width. None of its four exact
    // qualifications can select the value's policy or transfer to the result.
    let count = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
    for operator in [BinaryOperator::ShiftLeft, BinaryOperator::ShiftRight] {
        for (value_type, value_policy) in types.into_iter().zip(policies) {
            for count_policy in policies {
                let count_type = ValueType::Scalar(
                    count,
                    count_policy.map_or(Qualification::NONE, Qualification::of_policy),
                );
                let (_, found_policy, found_type) =
                    select(operator, value_type, count_type).unwrap();
                assert_eq!((found_policy, found_type), (value_policy, value_type));
            }
        }
    }
    // A policy does not make two carriers one.
    let wider = ValueType::Scalar(
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        Qualification::of_policy(Policy::Wrapping),
    );
    assert_eq!(
        typed(BinaryOperator::Add, wrapping, wider, neither).unwrap_err(),
        "integer arithmetic operand types differ: `u32` and `u64`; convert one operand explicitly so both share one carrier"
    );
    // A plain operand of another carrier matches no policy operator.
    let plain_wider = ValueType::Scalar(
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        Qualification::NONE,
    );
    for (left, right) in [(wrapping, plain_wider), (plain_wider, wrapping)] {
        assert!(
            typed(BinaryOperator::Add, left, right, neither)
                .unwrap_err()
                .starts_with("no arithmetic-policy operator takes a policy-qualified operand"),
        );
    }
}

/// Integer comparisons preserve each operand's carrier and compare exact
/// values, including pairs with no common fixed carrier. Arithmetic still
/// needs one carrier. Native support is judged by the native compiler.
#[test]
fn a_comparison_preserves_operands_of_different_integer_carriers() {
    let integer = |sign, bits| {
        ValueType::Scalar(
            ScalarType::Integer(IntegerType::new(sign, bits).unwrap()),
            Qualification::NONE,
        )
    };
    let boolean = ValueType::Scalar(ScalarType::Boolean, Qualification::NONE);
    let neither = (false, false);
    let u32_ = integer(IntegerSign::Unsigned, 32);
    let u64_ = integer(IntegerSign::Unsigned, 64);
    let i32_ = integer(IntegerSign::Signed, 32);
    for operator in [
        BinaryOperator::Less,
        BinaryOperator::Equal,
        BinaryOperator::GreaterOrEqual,
    ] {
        assert_eq!(typed(operator, u32_, u64_, neither), Ok(boolean));
        assert_eq!(typed(operator, u64_, u32_, neither), Ok(boolean));
        assert_eq!(typed(operator, i32_, u32_, neither), Ok(boolean));
    }
    assert_eq!(
        typed(BinaryOperator::Add, u32_, u64_, neither).unwrap_err(),
        "integer arithmetic operand types differ: `u32` and `u64`; convert one operand explicitly so both share one carrier"
    );
    assert_eq!(
        typed(
            BinaryOperator::Less,
            integer(IntegerSign::Unsigned, 128),
            integer(IntegerSign::Signed, 8),
            neither
        ),
        Ok(boolean)
    );
    // The relation needs no common carrier or implicit cast.
    assert_eq!(
        typed(BinaryOperator::Less, u64_, i32_, neither),
        Ok(boolean)
    );
}

#[test]
fn slot_of_and_erased_aggregate_classify_violations_foreign_handoffs_and_unserved() {
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::expression::{ExpressionNode, NamePath};
    use crate::source_state::name::Identifier;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported, Violation};

    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let syms = builder.insert_children(
        root,
        [
            (SymbolKind::Local, SymbolNameRef::Static("bound_local")),
            (SymbolKind::Local, SymbolNameRef::Static("other_local")),
            (SymbolKind::Parameter, SymbolNameRef::Static("other_param")),
            (SymbolKind::Data, SymbolNameRef::Static("MyData")),
            (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
            (SymbolKind::Const, SymbolNameRef::Static("MY_CONST")),
        ],
    );
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let bound_local = syms.handle_at(0);
    let other_local = syms.handle_at(1);
    let other_param = syms.handle_at(2);
    let data_sym = syms.handle_at(3);
    let type_param_sym = syms.handle_at(4);
    let const_sym = syms.handle_at(5);
    typed.data_type_parameters.insert_many([TypeParameter {
        symbol: type_param_sym,
        name: Identifier::generated("T"),
        kind: TypeParameterKind::Type,
        bounds: Default::default(),
    }]);
    let machine_val = typed
        .expression_table
        .insert(ExpressionNode::MachineValue(Box::default()));

    let mut make_path = |symbol, spelling: &str| {
        let handle = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated(spelling)],
            symbol,
            symbol,
        ));
        *typed
            .expression_table
            .name_path_node(handle)
            .expect("inserted name path")
    };
    let p_bound = make_path(bound_local, "bound_local");
    let p_local = make_path(other_local, "other_local");
    let p_param = make_path(other_param, "other_param");
    let p_data = make_path(data_sym, "MyData");
    let p_type_param = make_path(type_param_sym, "T");
    let p_const = make_path(const_sym, "MY_CONST");

    let slots = [Slot {
        symbol: bound_local,
        value_type: ValueType::plain(carrier()),
        assignable: false,
        homed: false,
        erased: false,
        borrowed: None,
        borrowed_regions: crate::body::Regions::NONE,
    }];
    let id = MachineId::new(1).unwrap();
    let mut program = Program::new(&typed, false);

    // Positive: bound local resolves to slot 0.
    assert_eq!(program.slot_of(id, &slots, &p_bound), Ok(0));

    // ForeignIdentity: out-of-scope local or foreign machine parameter.
    assert_eq!(
        program.slot_of(id, &slots, &p_local).unwrap_err().reason,
        ForeignIdentity
    );
    assert_eq!(
        program.slot_of(id, &slots, &p_param).unwrap_err().reason,
        ForeignIdentity
    );

    // Violation: non-value declarations (data type, type parameter) used as runtime values.
    assert_eq!(
        program.slot_of(id, &slots, &p_data).unwrap_err().reason,
        Violation
    );
    assert_eq!(
        program
            .slot_of(id, &slots, &p_type_param)
            .unwrap_err()
            .reason,
        Violation
    );

    // Unsupported: unmaterialized const symbol remains Unsupported.
    assert_eq!(
        program.slot_of(id, &slots, &p_const).unwrap_err().reason,
        Unsupported
    );

    // Violation: MachineValue inside erased_aggregate rejects as Violation.
    let err = program
        .erased_aggregate(id, &slots, machine_val, ValueType::plain(carrier()))
        .expect_err("machine value in erased aggregate must reject as Violation");
    assert_eq!(err.reason, Violation);
}
