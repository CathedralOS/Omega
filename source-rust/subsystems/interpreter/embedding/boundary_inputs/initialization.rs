// Pre-binding overlap check ensuring zero-initialized arguments, complete contents,
// established erased fields, and per-field/view inputs target disjoint storage paths.

use crate::boundary::errors::TerminalInterpretError;
use crate::boundary::structural_inputs::TerminalStructuralInputs;
use terminal_semantics::structural_paths_may_overlap;

pub(crate) fn validate(inputs: TerminalStructuralInputs<'_>) -> Result<(), TerminalInterpretError> {
    let argument_count = inputs.arguments.len();
    for field in inputs.scalar_fields {
        if field.argument_index as usize >= argument_count {
            return Err(
                TerminalInterpretError::StructuralScalarFieldArgumentInvalid {
                    argument_index: field.argument_index,
                    field: field.field,
                },
            );
        }
    }
    for field in inputs.boolean_fields {
        if field.argument_index as usize >= argument_count {
            return Err(
                TerminalInterpretError::StructuralBooleanFieldArgumentInvalid {
                    argument_index: field.argument_index,
                    field: field.field,
                },
            );
        }
    }
    for value in inputs.primitive_values {
        if value.argument_index as usize >= argument_count {
            return Err(TerminalInterpretError::StructuralPrimitiveValueInvalid {
                argument_index: value.argument_index,
            });
        }
    }
    for array in inputs.byte_arrays {
        if array.argument_index as usize >= argument_count {
            return Err(crate::boundary::errors::malformed());
        }
    }
    for field in inputs.established_erased_fields {
        if !inputs
            .zero_initialized_arguments
            .contains(&field.argument_index)
            || field.field_path.is_empty()
            || field.carrier_type_identity.is_empty()
        {
            return Err(TerminalInterpretError::ZeroInitializedArgumentInvalid {
                argument_index: field.argument_index,
            });
        }
    }
    for overrides in inputs.zero_initialized_leaf_overrides {
        if !inputs
            .zero_initialized_arguments
            .contains(&overrides.argument_index)
        {
            return Err(TerminalInterpretError::ZeroInitializedArgumentInvalid {
                argument_index: overrides.argument_index,
            });
        }
    }
    let initializers = || {
        inputs
            .zero_initialized_arguments
            .iter()
            .copied()
            .map(|argument_index| (argument_index, true))
            .chain(
                inputs
                    .contents
                    .iter()
                    .map(|contents| (contents.argument_index, false)),
            )
    };
    for (position, (argument_index, zeroed)) in initializers().enumerate() {
        let invalid = || {
            if zeroed {
                TerminalInterpretError::ZeroInitializedArgumentInvalid { argument_index }
            } else {
                TerminalInterpretError::StructuralContentsArgumentInvalid {
                    argument_index,
                    reason: "complete contents overlap another initializer or name no argument",
                }
            }
        };
        let root = inputs
            .arguments
            .get(argument_index as usize)
            .ok_or_else(invalid)?;
        let overlaps = |other_index: u32,
                        suffix: &[terminal_psi::StructuralPathSegment]|
         -> Result<bool, TerminalInterpretError> {
            let other = inputs
                .arguments
                .get(other_index as usize)
                .ok_or_else(invalid)?;
            Ok(root.opaque_identity == other.opaque_identity
                && structural_paths_may_overlap(&root.path, other.path.iter().chain(suffix)))
        };
        // Only compare against earlier initializers (`take(position)`) to avoid
        // repeating symmetric overlap pairs while still catching duplicate indices.
        let mut has_overlap = false;
        for (other, _) in initializers().take(position) {
            if overlaps(other, &[])? {
                has_overlap = true;
                break;
            }
        }
        if !has_overlap {
            for field in inputs.scalar_fields {
                if overlaps(field.argument_index, &field.path)? {
                    has_overlap = true;
                    break;
                }
            }
        }
        if !has_overlap {
            for field in inputs.boolean_fields {
                if overlaps(field.argument_index, &field.path)? {
                    has_overlap = true;
                    break;
                }
            }
        }
        if !has_overlap {
            for value in inputs.primitive_values {
                if overlaps(value.argument_index, &[])? {
                    has_overlap = true;
                    break;
                }
            }
        }
        if !has_overlap {
            for array in inputs.byte_arrays {
                if overlaps(array.argument_index, &array.path)? {
                    has_overlap = true;
                    break;
                }
            }
        }
        if has_overlap
            || inputs
                .access_view_establishments
                .iter()
                .any(|establishment| {
                    root.opaque_identity == establishment.referent.opaque_identity
                        && structural_paths_may_overlap(&root.path, &establishment.referent.path)
                })
        {
            return Err(invalid());
        }
    }
    Ok(())
}

#[test]
fn projected_initializer_checks_the_field_path_and_root_identity() {
    use crate::boundary::values::{TerminalStructuralBooleanFieldValue, TerminalStructuralValue};
    use semantic_vocabulary::{StructuralFieldId, StructuralTypeId};
    use terminal_psi::StructuralPathSegment::{FixedIndex, Referent};
    let value = |opaque_identity, path| TerminalStructuralValue {
        opaque_identity,
        structural_type: StructuralTypeId::new(1).unwrap(),
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
        path,
    };
    let check = |identity, index| {
        validate(TerminalStructuralInputs {
            arguments: &[
                value(7, vec![Referent, FixedIndex(3)]),
                value(identity, vec![Referent]),
            ],
            zero_initialized_arguments: &[0],
            boolean_fields: &[TerminalStructuralBooleanFieldValue {
                argument_index: 1,
                path: vec![FixedIndex(index)],
                field: StructuralFieldId::new(1).unwrap(),
                value: true,
            }],
            ..Default::default()
        })
    };
    assert_eq!(
        check(7, 3),
        Err(TerminalInterpretError::ZeroInitializedArgumentInvalid { argument_index: 0 })
    );
    assert_eq!(check(7, 4), Ok(()));
    assert_eq!(check(8, 3), Ok(()));
}

#[test]
fn out_of_range_field_primitive_and_byte_array_indices_are_rejected() {
    use crate::TerminalStructuralByteArrayValue;
    use crate::boundary::structural_inputs::scalar_fields::TerminalStructuralScalarFieldValue;
    use crate::boundary::values::{
        TerminalScalarValue, TerminalStructuralBooleanFieldValue, TerminalStructuralPrimitiveValue,
        TerminalStructuralValue,
    };
    use semantic_vocabulary::{StructuralFieldId, StructuralTypeId};

    let field_id = StructuralFieldId::new(1).unwrap();
    let argument = TerminalStructuralValue {
        opaque_identity: 1,
        structural_type: StructuralTypeId::new(1).unwrap(),
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
        path: Vec::new(),
    };

    assert_eq!(
        validate(TerminalStructuralInputs {
            arguments: std::slice::from_ref(&argument),
            zero_initialized_arguments: &[0],
            scalar_fields: &[TerminalStructuralScalarFieldValue {
                argument_index: 5,
                path: Vec::new(),
                field: field_id,
                value: TerminalScalarValue::Boolean(true),
            }],
            ..Default::default()
        }),
        Err(
            TerminalInterpretError::StructuralScalarFieldArgumentInvalid {
                argument_index: 5,
                field: field_id,
            }
        )
    );
    assert_eq!(
        validate(TerminalStructuralInputs {
            arguments: std::slice::from_ref(&argument),
            zero_initialized_arguments: &[0],
            boolean_fields: &[TerminalStructuralBooleanFieldValue {
                argument_index: 3,
                path: Vec::new(),
                field: field_id,
                value: false,
            }],
            ..Default::default()
        }),
        Err(
            TerminalInterpretError::StructuralBooleanFieldArgumentInvalid {
                argument_index: 3,
                field: field_id,
            }
        )
    );
    assert_eq!(
        validate(TerminalStructuralInputs {
            arguments: std::slice::from_ref(&argument),
            zero_initialized_arguments: &[0],
            primitive_values: &[TerminalStructuralPrimitiveValue {
                argument_index: 2,
                value: TerminalScalarValue::Boolean(true),
            }],
            ..Default::default()
        }),
        Err(TerminalInterpretError::StructuralPrimitiveValueInvalid { argument_index: 2 })
    );
    assert!(
        validate(TerminalStructuralInputs {
            arguments: std::slice::from_ref(&argument),
            zero_initialized_arguments: &[0],
            byte_arrays: &[TerminalStructuralByteArrayValue {
                argument_index: 4,
                path: Vec::new(),
                bytes: vec![1, 2, 3],
            }],
            ..Default::default()
        })
        .is_err()
    );
}
