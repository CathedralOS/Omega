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
