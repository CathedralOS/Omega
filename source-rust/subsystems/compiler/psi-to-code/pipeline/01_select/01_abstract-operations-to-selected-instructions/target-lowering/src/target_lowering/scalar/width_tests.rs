// Verify closed-width scalar storage geometry and rejection of unresolved symbolic integer widths.

use semantic_vocabulary::{
    IntegerSign, IntegerType, MachineId, ScalarType, ValueId, WidthParameter,
};

#[test]
fn scalar_geometry_preserves_closed_width_and_refuses_symbolic_native_width() {
    let catalog = abstract_operations::StructuralTypeCatalog::default();
    let types = crate::target_lowering::structural_type_lookup::StructuralTypeLookup::new(
        &catalog,
        target::TargetProfile::LinuxX64
            .native_realization()
            .unwrap(),
        None,
        &[],
    )
    .unwrap();
    let value = ValueId::new(1).unwrap();
    let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 13).unwrap());
    let shape = super::scalar_shape(value, scalar, false, &types).unwrap();
    assert_eq!(shape.byte_size, 2);
    assert_eq!(shape.alignment, 2);
    assert_eq!(
        super::scalar_shape(value, scalar, true, &types).unwrap(),
        shape
    );
    let partial_word = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 24).unwrap());
    assert_eq!(
        super::scalar_shape(value, partial_word, false, &types)
            .unwrap()
            .byte_size,
        3
    );
    assert_eq!(
        super::scalar_shape(value, partial_word, true, &types)
            .unwrap()
            .byte_size,
        4
    );
    let symbolic = ScalarType::Integer(IntegerType::parameterized(
        IntegerSign::Unsigned,
        WidthParameter {
            owner: MachineId::new(1).unwrap(),
            value,
        },
    ));
    assert!(
        matches!(super::scalar_shape(value, symbolic, false, &types),
        Err(crate::target_lowering::LoweringError::ValueTypeMismatch(actual)) if actual == value)
    );
}
