use super::*;

#[test]
fn named_integer_declarations_keep_their_actual_source_form() {
    assert_eq!(
        CANONICAL_FLOAT_OPERATIONS.len(),
        CANONICAL_FLOAT_DECLARATIONS.len()
    );
    for (index, declaration) in CANONICAL_FLOAT_DECLARATIONS.iter().enumerate() {
        assert_eq!(CANONICAL_FLOAT_OPERATIONS[index], declaration.name);
        assert!(!CANONICAL_FLOAT_OPERATIONS[..index].contains(&declaration.name));
    }
    assert_eq!(
        declaration_form("I32::from_f32"),
        Some(FloatDeclarationForm::Machine)
    );
    assert_eq!(
        declaration_form("U32::from_f64"),
        Some(FloatDeclarationForm::Machine)
    );
    assert_eq!(
        declaration_form("I8::from_f32"),
        Some(FloatDeclarationForm::Machine)
    );
    assert_eq!(
        declaration_form("U64::from_f64"),
        Some(FloatDeclarationForm::Machine)
    );
    assert_eq!(
        declaration_form("I16::from_f32"),
        Some(FloatDeclarationForm::Machine)
    );
    assert_eq!(
        declaration_form("U16::from_f64"),
        Some(FloatDeclarationForm::Machine)
    );
    assert_eq!(declaration_form("I7::from_f32"), None);
}

#[test]
fn canonical_float_operation_name_matches_boundaries_and_tie_breakers() {
    for declaration in CANONICAL_FLOAT_DECLARATIONS {
        assert_eq!(declaration_form(declaration.name), Some(declaration.form));
        assert_eq!(
            canonical_float_operation_name(declaration.name),
            Some(declaration.name)
        );
        let wrapped_requirement = format!("operator::{}(lhs, rhs)", declaration.name);
        assert_eq!(
            canonical_float_operation_name(&wrapped_requirement),
            Some(declaration.name)
        );
    }
    assert_eq!(
        canonical_float_operation_name("my_F32::negate"),
        None,
        "leading identifier char disqualifies match"
    );
    assert_eq!(
        canonical_float_operation_name("F32::negate_extra"),
        None,
        "trailing identifier char disqualifies match"
    );
    assert_eq!(
        canonical_float_operation_name("αF32::negateβ"),
        Some("F32::negate"),
        "non-ASCII UTF-8 boundaries count as non-identifier delimiters"
    );
    assert_eq!(
        canonical_float_operation_name("Float::add + F64::fused_multiply_add_toward_negative"),
        Some("F64::fused_multiply_add_toward_negative")
    );
    // Equal-length tie-breaker selects the later entry in CANONICAL_FLOAT_OPERATIONS regardless of input order.
    assert_eq!(
        canonical_float_operation_name("F32::add_toward_zero vs F64::add_toward_zero"),
        Some("F64::add_toward_zero")
    );
    assert_eq!(
        canonical_float_operation_name("F64::add_toward_zero vs F32::add_toward_zero"),
        Some("F64::add_toward_zero")
    );
}
