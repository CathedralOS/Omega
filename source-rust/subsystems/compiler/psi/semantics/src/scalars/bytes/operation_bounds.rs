// Computes byte access widths and safety-obligation propositions for
// byte-sequence and element-view operations.

use crate::{OperationSemanticError, OperationSemanticTag, ValueTypes};
use semantic_vocabulary::{
    IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, ObligationId, Proposition, ScalarTerm,
    ScalarType,
};
use terminal_psi::{Operation, OperationKind};

/// Returns the byte access width (`1`, `4`, or `8`) for a `ByteSequenceRead` or
/// `ByteSequenceWrite` operation based on its plain unsigned scalar type.
pub fn byte_sequence_access_width(operation: &Operation, types: &impl ValueTypes) -> Option<u64> {
    let scalar_type = match &operation.kind {
        OperationKind::ByteSequenceRead { .. } => {
            let result = operation.result.scalar_ref()?;
            if result.qualifications != Default::default() {
                return None;
            }
            result.scalar_type
        }
        OperationKind::ByteSequenceWrite { value, .. } => types.value_type(*value)?,
        _ => return None,
    };
    let ScalarType::Integer(integer) = scalar_type else {
        return None;
    };
    if integer.sign() != IntegerSign::Unsigned || integer.is_address() {
        return None;
    }
    match integer.bits() {
        Some(8) => Some(1),
        Some(32) => Some(4),
        Some(64) => Some(8),
        _ => None,
    }
}

/// The goal owned by an operation, shared by checking and evidence
/// publication. Collection bounds do not establish their own source, access or
/// measurement correspondence; those remain separate storage judgments.
pub fn operation_safety_goal(
    operation: &Operation,
    types: &impl ValueTypes,
) -> Result<Option<(ObligationId, Proposition)>, OperationSemanticError> {
    if let Some(semantics) = crate::proof_bearing_scalar_leaf_semantics(operation, types)? {
        return Ok(Some((
            semantics.obligation(),
            semantics.canonical_goal().kernel_proposition()?,
        )));
    }
    let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
    let count = ScalarType::Integer(u64_type);
    let value = |id, tag| {
        let actual = types
            .value_type(id)
            .ok_or(OperationSemanticError::UnknownValue(id))?;
        if actual != count {
            return Err(OperationSemanticError::OperandShapeMismatch(tag));
        }
        Ok(ScalarTerm::value(id, count))
    };
    let Some((obligation, goal)) = (match &operation.kind {
        OperationKind::ByteSequenceRead {
            index,
            length,
            obligation,
            ..
        }
        | OperationKind::ByteSequenceWrite {
            index,
            length,
            obligation,
            ..
        } => {
            let tag = OperationSemanticTag::for_operation(&operation.kind);
            let width = byte_sequence_access_width(operation, types)
                .ok_or(OperationSemanticError::OperandShapeMismatch(tag))?;
            let index_term = value(*index, tag)?;
            let length_term = value(*length, tag)?;
            let goal = if width == 1 {
                Proposition::LessThan(index_term, length_term)
            } else {
                // Use unbounded integer-math addition so `index + width <= length`
                // cannot silently wrap in `u64` near `u64::MAX`.
                let embedded_index = IntegerMathTerm::embed(index_term)
                    .ok_or(OperationSemanticError::OperandShapeMismatch(tag))?;
                let embedded_length = IntegerMathTerm::embed(length_term)
                    .ok_or(OperationSemanticError::OperandShapeMismatch(tag))?;
                let end = IntegerMathTerm::Add(
                    Box::new(embedded_index),
                    Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(
                        u128::from(width),
                    ))),
                );
                Proposition::IntegerMathLessOrEqual(end, embedded_length)
            };
            Some((*obligation, goal))
        }
        OperationKind::StructuralByteSequenceFieldRead {
            index,
            length,
            obligation,
            ..
        }
        | OperationKind::ElementViewRead {
            index,
            length,
            obligation,
            ..
        }
        | OperationKind::ElementViewWrite {
            index,
            length,
            obligation,
            ..
        } => {
            let tag = OperationSemanticTag::for_operation(&operation.kind);
            Some((
                *obligation,
                Proposition::LessThan(value(*index, tag)?, value(*length, tag)?),
            ))
        }
        OperationKind::ByteSequenceSubslice {
            start,
            end,
            length,
            obligation,
            ..
        }
        | OperationKind::ElementViewSubslice {
            start,
            end,
            length,
            obligation,
            ..
        } => {
            let tag = OperationSemanticTag::for_operation(&operation.kind);
            let (start, end, length) =
                (value(*start, tag)?, value(*end, tag)?, value(*length, tag)?);
            Some((
                *obligation,
                Proposition::Conjunction(vec![
                    Proposition::LessOrEqual(start, end.clone()),
                    Proposition::LessOrEqual(end, length),
                ]),
            ))
        }
        OperationKind::ElementViewFixedArray {
            length,
            extent,
            obligation,
            ..
        } => {
            let tag = OperationSemanticTag::for_operation(&operation.kind);
            Some((
                *obligation,
                Proposition::Equal(
                    value(*length, tag)?,
                    ScalarTerm::integer(
                        u64_type,
                        semantic_vocabulary::IntegerValue::Unsigned(u128::from(*extent)),
                    )
                    .map_err(OperationSemanticError::InvalidProposition)?,
                ),
            ))
        }
        _ => None,
    }) else {
        return Ok(None);
    };
    Ok(Some((obligation, goal)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{OperationId, PlaceId, ValueId};
    use terminal_psi::{OperationResult, StructuralAccess, StructuralArgument};

    struct StaticValueTypes(Vec<(ValueId, ScalarType)>);

    impl ValueTypes for StaticValueTypes {
        fn value_type(&self, id: ValueId) -> Option<ScalarType> {
            self.0
                .iter()
                .find_map(|&(stored, scalar_type)| (stored == id).then_some(scalar_type))
        }
    }

    #[test]
    fn element_view_write_safety_goal_requires_u64_index_below_length() {
        let u64_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid"));
        let u32_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).expect("u32 is valid"));
        let index_id = ValueId::new(1).expect("nonzero value id");
        let value_id = ValueId::new(2).expect("nonzero value id");
        let length_id = ValueId::new(3).expect("nonzero value id");
        let obligation = ObligationId::new(7).expect("nonzero obligation id");
        let operation = Operation {
            id: OperationId::new(1).expect("nonzero operation id"),
            kind: OperationKind::ElementViewWrite {
                destination: StructuralArgument::whole(
                    PlaceId::new(1).expect("nonzero place id"),
                    StructuralAccess::MutableBorrow,
                ),
                path: Vec::new(),
                index: index_id,
                value: value_id,
                length: length_id,
                obligation,
            },
            result: OperationResult::Unit,
            required_contract: None,
            static_reach_binding: None,
            suspension_crossing: None,
        };

        // Positive: u64 index and length yield exact `index < length` goal with owning obligation.
        let valid_types = StaticValueTypes(vec![
            (index_id, u64_type),
            (value_id, u32_type),
            (length_id, u64_type),
        ]);
        let (owned_obligation, goal) = operation_safety_goal(&operation, &valid_types)
            .expect("valid ElementViewWrite must succeed")
            .expect("ElementViewWrite must own a safety obligation");
        assert_eq!(owned_obligation, obligation);
        assert_eq!(
            goal,
            Proposition::LessThan(
                ScalarTerm::value(index_id, u64_type),
                ScalarTerm::value(length_id, u64_type),
            )
        );

        // Negative: non-u64 index fails closed with OperandShapeMismatch.
        let bad_types = StaticValueTypes(vec![
            (index_id, u32_type),
            (value_id, u32_type),
            (length_id, u64_type),
        ]);
        assert!(matches!(
            operation_safety_goal(&operation, &bad_types),
            Err(OperationSemanticError::OperandShapeMismatch(_))
        ));
    }
}
