// Checks single-step correlated inverse witnesses where `target` is an exact add, subtract, or multiply whose root is defined by the inverse operation against an endpoint.

use super::*;
use std::borrow::Cow;

enum CorrelatedKind {
    Add,
    Subtract,
    Multiply,
}

pub(super) fn check_correlated_witness(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    witness: &IntegerAffineWitness,
) -> Result<Option<CheckedIntegerAffineForm>, IntegerAffineWitnessError> {
    let (scalar_type, left, right, inner, kind): (
        &IntegerType,
        &ScalarTerm,
        &ScalarTerm,
        TermMatcher,
        CorrelatedKind,
    ) = if let Some((scalar_type, left, right)) = exact_integer_add(&witness.target) {
        (
            scalar_type,
            left,
            right,
            exact_integer_subtract,
            CorrelatedKind::Add,
        )
    } else if let Some((scalar_type, left, right)) = exact_integer_subtract(&witness.target) {
        (
            scalar_type,
            left,
            right,
            exact_integer_add,
            CorrelatedKind::Subtract,
        )
    } else if let Some((scalar_type, left, right)) = exact_integer_multiply(&witness.target) {
        (
            scalar_type,
            left,
            right,
            exact_integer_divide,
            CorrelatedKind::Multiply,
        )
    } else {
        return Ok(None);
    };
    if !scalar_type.is_computational()
        || direct_math_leaf(left, *scalar_type).is_none()
        || direct_math_leaf(right, *scalar_type).is_none()
        || witness.root.scalar_type() != ScalarType::Integer(*scalar_type)
    {
        return Ok(None);
    }
    let Some((expression, landing)) = (match (
        witness.definition_axioms.as_slice(),
        witness.literal_axioms.as_slice(),
    ) {
        ([], []) => Some((&witness.root, None)),
        ([index], [landing]) if matches!(witness.root, ScalarTerm::Value { .. }) => {
            let axiom = checked_axiom(context, semantic_axioms, *index)?;
            let Proposition::Equal(equal_left, equal_right) = axiom else {
                return Ok(None);
            };
            let expression = if equal_left == &witness.root {
                equal_right
            } else if equal_right == &witness.root {
                equal_left
            } else {
                return Ok(None);
            };
            Some((expression, Some((*index, *landing))))
        }
        _ => None,
    }) else {
        return Ok(None);
    };
    let Some((inner_type, endpoint, inner_right)) = inner(expression) else {
        return Ok(None);
    };
    if inner_type != scalar_type || inner_right != right {
        return Ok(None);
    }
    let endpoint = if let Some((index, Some(landing_index))) = landing {
        if endpoint.integer_big().is_some() {
            return Ok(None);
        }
        let landed = landed_integer(context, semantic_axioms, index, landing_index)?;
        if landed.term != endpoint
            || landed.literal.scalar_type().as_integer() != Some(*scalar_type)
        {
            return Ok(None);
        }
        landed.literal
    } else {
        Cow::Borrowed(endpoint)
    };
    let endpoint_step = match kind {
        CorrelatedKind::Add => {
            if direct_math_leaf(endpoint.as_ref(), *scalar_type).is_none() {
                return Ok(None);
            }
            CheckedIntegerEndpointStep::CorrelatedAdd {
                endpoint: endpoint.into_owned(),
            }
        }
        CorrelatedKind::Subtract => {
            let Some(step) = carrier_step(
                endpoint.as_ref(),
                *scalar_type,
                CheckedIntegerEndpointStep::CorrelatedSubtractLower,
                CheckedIntegerEndpointStep::CorrelatedSubtractUpper,
            ) else {
                return Ok(None);
            };
            step
        }
        CorrelatedKind::Multiply => {
            let Some(step) = carrier_step(
                endpoint.as_ref(),
                *scalar_type,
                CheckedIntegerEndpointStep::CorrelatedMultiplyMinimum,
                CheckedIntegerEndpointStep::CorrelatedMultiplyMaximum,
            ) else {
                return Ok(None);
            };
            step
        }
    };
    validate_witness_terms(context, witness)?;
    Ok(Some(CheckedIntegerAffineForm {
        root: witness.root.clone(),
        target: witness.target.clone(),
        integer_type: *scalar_type,
        coefficient: 1,
        offset: 0,
        endpoint_steps: vec![endpoint_step],
    }))
}

fn carrier_step(
    endpoint: &ScalarTerm,
    integer: IntegerType,
    minimum: CheckedIntegerEndpointStep,
    maximum: CheckedIntegerEndpointStep,
) -> Option<CheckedIntegerEndpointStep> {
    let (actual, value) = endpoint.integer_value()?;
    if actual != integer {
        return None;
    }
    if Some(value) == integer.minimum_value() {
        Some(minimum)
    } else if Some(value) == integer.maximum_value() {
        Some(maximum)
    } else {
        None
    }
}
