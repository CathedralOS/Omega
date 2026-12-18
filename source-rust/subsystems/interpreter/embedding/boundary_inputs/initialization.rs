// Pre-binding overlap check ensuring zero-initialized arguments, complete contents,
// established erased fields, and per-field/view inputs target disjoint storage paths.

use crate::boundary::errors::TerminalInterpretError;
use crate::boundary::structural_inputs::TerminalStructuralInputs;
use terminal_semantics::structural_paths_may_overlap;

pub(crate) fn validate(inputs: TerminalStructuralInputs<'_>) -> Result<(), TerminalInterpretError> {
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
        let overlaps = |other_index: u32, suffix: &[terminal_psi::StructuralPathSegment]| {
            inputs
                .arguments
                .get(other_index as usize)
                .is_some_and(|other| {
                    root.opaque_identity == other.opaque_identity
                        && structural_paths_may_overlap(&root.path, other.path.iter().chain(suffix))
                })
        };
        // Only compare against earlier initializers (`take(position)`) to avoid
        // repeating symmetric overlap pairs while still catching duplicate indices.
        if initializers()
            .take(position)
            .any(|(other, _)| overlaps(other, &[]))
            || inputs
                .scalar_fields
                .iter()
                .any(|field| overlaps(field.argument_index, &field.path))
            || inputs
                .boolean_fields
                .iter()
                .any(|field| overlaps(field.argument_index, &field.path))
            || inputs
                .primitive_values
                .iter()
                .any(|value| overlaps(value.argument_index, &[]))
            || inputs
                .byte_arrays
                .iter()
                .any(|array| overlaps(array.argument_index, &array.path))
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
