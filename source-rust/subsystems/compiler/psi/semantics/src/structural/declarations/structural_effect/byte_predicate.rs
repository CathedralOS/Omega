// Converts a `ByteSequencePredicateEvaluated` effect observation into its canonical equality
// proposition.

use super::StructuralEffectObservation;
use semantic_vocabulary::{Proposition, ScalarTerm, ScalarType, StructuralTypeId};
use terminal_psi::{
    StructuralTypeDeclaration, StructuralTypeShape, control_flow::ByteSequenceOperand,
};

pub fn byte_predicate_equation(
    observation: &StructuralEffectObservation,
    root_type: StructuralTypeId,
    structural_types: &[StructuralTypeDeclaration],
) -> Option<Proposition> {
    let StructuralEffectObservation::ByteSequencePredicateEvaluated {
        operand,
        predicate,
        result,
    } = observation
    else {
        return None;
    };
    let (root, path) = match operand {
        ByteSequenceOperand::Whole { source, .. } => {
            let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(
                structural_types,
            );
            let (path, declaration) =
                crate::canonical_static_projection(&type_index, root_type, &source.path)?;
            if !matches!(declaration.shape, StructuralTypeShape::ByteSequence(_))
                && !(matches!(declaration.shape, StructuralTypeShape::FixedArray { .. })
                    && crate::fixed_byte_extent(&type_index, declaration.id).is_some())
            {
                return None;
            }
            (source.place, path)
        }
        ByteSequenceOperand::Field { .. } => {
            super::byte_sequence_field_path(operand, root_type, structural_types)?
        }
    };
    Some(Proposition::Equal(
        ScalarTerm::value(
            *result,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        ScalarTerm::ByteSequencePredicate {
            predicate: *predicate,
            root,
            path,
        },
    ))
}
