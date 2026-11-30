use super::*;

fn check_correlated_witness(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    witness: &IntegerAffineWitness,
    outer: TermMatcher,
    inner: TermMatcher,
    endpoint_step: impl FnOnce(ScalarTerm, IntegerType) -> Option<CheckedIntegerEndpointStep>,
) -> Result<Option<CheckedIntegerAffineForm>, IntegerAffineWitnessError> {
    let Some((scalar_type, left, right)) = outer(&witness.target) else {
        return Ok(None);
    };
    if scalar_type.carrier() != IntegerCarrier::Fixed
        || direct_math_leaf(left, *scalar_type).is_none()
        || direct_math_leaf(right, *scalar_type).is_none()
        || witness.root.scalar_type() != ScalarType::Integer(*scalar_type)
    {
        return Ok(None);
    }
    let (expression, landing) = match (
        witness.definition_axioms.as_slice(),
        witness.literal_axioms.as_slice(),
    ) {
        ([], []) => (&witness.root, None),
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
            (expression, Some((*index, *landing)))
        }
        _ => return Ok(None),
    };
    let Some((inner_type, endpoint, inner_right)) = inner(expression) else {
        return Ok(None);
    };
    if inner_type != scalar_type || inner_right != right {
        return Ok(None);
    }
    let endpoint = if let Some((index, Some(landing_index))) = landing {
        if endpoint.integer_value().is_some() {
            return Ok(None);
        }
        let landed = landed_integer(context, semantic_axioms, index, landing_index)?;
        if landed.term != *endpoint || landed.integer_type != *scalar_type {
            return Ok(None);
        }
        ScalarTerm::integer(*scalar_type, landed.value)
            .map_err(|_| IntegerAffineWitnessError::TargetTypeMismatch)?
    } else {
        endpoint.clone()
    };
    let Some(endpoint_step) = endpoint_step(endpoint, *scalar_type) else {
        return Ok(None);
    };
    Ok(Some(CheckedIntegerAffineForm {
        root: witness.root.clone(),
        target: witness.target.clone(),
        integer_type: *scalar_type,
        coefficient: 1,
        offset: 0,
        endpoint_steps: vec![endpoint_step],
    }))
}

pub(super) fn check_correlated_add_witness(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    witness: &IntegerAffineWitness,
) -> Result<Option<CheckedIntegerAffineForm>, IntegerAffineWitnessError> {
    check_correlated_witness(
        context,
        semantic_axioms,
        witness,
        exact_integer_add,
        exact_integer_subtract,
        |endpoint, integer| {
            direct_math_leaf(&endpoint, integer)?;
            Some(CheckedIntegerEndpointStep::CorrelatedAdd { endpoint })
        },
    )
}

fn carrier_step(
    endpoint: ScalarTerm,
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

pub(super) fn check_correlated_subtract_witness(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    witness: &IntegerAffineWitness,
) -> Result<Option<CheckedIntegerAffineForm>, IntegerAffineWitnessError> {
    check_correlated_witness(
        context,
        semantic_axioms,
        witness,
        exact_integer_subtract,
        exact_integer_add,
        |endpoint, integer| {
            carrier_step(
                endpoint,
                integer,
                CheckedIntegerEndpointStep::CorrelatedSubtractLower,
                CheckedIntegerEndpointStep::CorrelatedSubtractUpper,
            )
        },
    )
}

pub(super) fn check_correlated_multiply_witness(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    witness: &IntegerAffineWitness,
) -> Result<Option<CheckedIntegerAffineForm>, IntegerAffineWitnessError> {
    check_correlated_witness(
        context,
        semantic_axioms,
        witness,
        exact_integer_multiply,
        exact_integer_divide,
        |endpoint, integer| {
            carrier_step(
                endpoint,
                integer,
                CheckedIntegerEndpointStep::CorrelatedMultiplyMinimum,
                CheckedIntegerEndpointStep::CorrelatedMultiplyMaximum,
            )
        },
    )
}
