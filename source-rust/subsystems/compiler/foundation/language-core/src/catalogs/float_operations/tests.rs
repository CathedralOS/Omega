// Unit tests verifying canonical float declaration forms, uniqueness, and
// strict single-declaration requirement parsing in `float_operations.rs`.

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
fn canonical_float_operations_require_one_designated_declaration() {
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
    for invalid in [
        "αF32::negateβ",
        "Float::add + F64::fused_multiply_add_toward_negative",
        "F32::add_toward_zero vs F64::add_toward_zero",
        "F64::add_toward_zero vs F32::add_toward_zero",
        "other::F32::negate",
        "operator::unrelated(F32::negate)",
        "operator::F32::negate(x)extra()",
    ] {
        assert_eq!(canonical_float_operation_name(invalid), None, "{invalid}");
    }
    assert_eq!(
        canonical_float_operation_name("operator::Float::add(F32::negate, rhs)"),
        Some("Float::add")
    );
}
