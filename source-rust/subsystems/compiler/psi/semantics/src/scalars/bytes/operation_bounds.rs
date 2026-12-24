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
