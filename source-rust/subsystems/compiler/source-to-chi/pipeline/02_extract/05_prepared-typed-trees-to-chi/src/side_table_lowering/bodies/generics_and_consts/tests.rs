use super::*;

fn argument(kind: ExpressionKind, value_type: ValueType) -> Expression {
    Expression {
        call_context: None,
        kind,
        result: Some(value_type),
        source: SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
    }
}

#[test]
fn runtime_argument_preserves_the_scalar_carrier() {
    let machine = MachineId::new(1).unwrap();
    let byte = ValueType::plain(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
    ));
    let count = ValueType::plain(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
    ));
    let slot = argument(ExpressionKind::Slot(0), count);
    assert!(check_runtime_argument(machine, Some(count), &slot).is_ok());
    assert!(check_runtime_argument(machine, Some(byte), &slot).is_err());
}

#[test]
fn destination_type_does_not_certify_a_runtime_literal() {
    let machine = MachineId::new(1).unwrap();
    for (sign, last, outside) in [
        (
            IntegerSign::Unsigned,
            IntegerValue::Unsigned(255),
            IntegerValue::Unsigned(256),
        ),
        (
            IntegerSign::Signed,
            IntegerValue::Signed(-128),
            IntegerValue::Signed(-129),
        ),
        (
            IntegerSign::Signed,
            IntegerValue::Signed(127),
            IntegerValue::Signed(128),
        ),
    ] {
        let integer_type =
            ValueType::plain(ScalarType::Integer(IntegerType::new(sign, 8).unwrap()));
        let check = |value| {
            check_runtime_argument(
                machine,
                Some(integer_type),
                &argument(ExpressionKind::Integer(value), integer_type),
            )
        };
        assert!(check(last).is_ok());
        assert!(check(outside).is_err());
    }
}
