use crate::integer_rules::fixed_integer::fixed_integer_as_i128;
use crate::integer_rules::integer_affine::bound_mapping::direct_math_leaf;
use crate::term_matchers::*;
use bignum::BigInt;
use semantic_vocabulary::{
    IntegerCarrier, IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext,
    ScalarTerm, ScalarType,
};
use terminal_psi::IntegerAffineWitness;

mod correlated;
mod definitions;
use correlated::*;
use definitions::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedIntegerAffineForm {
    pub(crate) root: ScalarTerm,
    pub(crate) target: ScalarTerm,
    pub(crate) integer_type: IntegerType,
    pub(crate) coefficient: i128,
    pub(crate) offset: i128,
    pub(crate) endpoint_steps: Vec<CheckedIntegerEndpointStep>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum CheckedIntegerEndpointStep {
    Add(i128),
    Subtract(i128),
    Multiply(i128),
    Divide(i128),
    Remainder(i128),
    ShiftLeft(u32),
    ShiftRight(u32),
    SaturatingAdd(i128),
    WrappingAdd {
        operand: ScalarTerm,
        literal: i128,
    },
    WrappingAddBackward {
        operand: ScalarTerm,
        literal: i128,
    },
    BitwiseAndMask(BigInt),
    BitwiseOrLiteralImage(BigInt),
    CorrelatedAdd {
        endpoint: ScalarTerm,
    },
    CorrelatedSubtractLower,
    CorrelatedSubtractUpper,
    CorrelatedUnsignedSubtract,
    CorrelatedUnsignedRemainder,
    /// A signed exact remainder rooted at its positive divisor, requiring
    /// `0 <= dividend && 0 < divisor` to conclude `result < divisor`.
    CorrelatedSignedRemainder {
        dividend: ScalarTerm,
    },
    /// An exact remainder by `divisor`, a value no literal fixes, rooted
    /// at its dividend (`remainder::check_dividend_witness`).
    RemainderWithinDividend {
        divisor: ScalarTerm,
    },
    /// An exact quotient by `divisor`, a value, rooted at its dividend
    /// (`remainder::check_dividend_witness`).
    QuotientAtMostDividend {
        divisor: ScalarTerm,
    },
    /// An exact remainder of a polynomial multiple of its literal divisor
    /// (`remainder::check_multiple_witness`).
    MultipleRemainder {
        required_bounds: Vec<Proposition>,
    },
    CorrelatedMultiplyMinimum,
    CorrelatedMultiplyMaximum,
}

impl CheckedIntegerEndpointStep {
    pub(crate) fn preserves_strict_endpoint(&self) -> bool {
        matches!(
            self,
            Self::Add(_)
                | Self::Subtract(_)
                | Self::WrappingAdd { .. }
                | Self::WrappingAddBackward { .. }
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct LandedInteger {
    term: ScalarTerm,
    literal: ScalarTerm,
}

impl CheckedIntegerAffineForm {
    pub const fn integer_type(&self) -> IntegerType {
        self.integer_type
    }

    pub const fn coefficient(&self) -> i128 {
        self.coefficient
    }

    pub const fn offset(&self) -> i128 {
        self.offset
    }

    pub const fn root(&self) -> &ScalarTerm {
        &self.root
    }

    pub const fn target(&self) -> &ScalarTerm {
        &self.target
    }

    /// Whether this is the provisional remainder-within-dividend form,
    /// which an acceptance records under its own rule row.
    pub(crate) fn is_remainder_within_dividend(&self) -> bool {
        matches!(
            self.endpoint_steps.as_slice(),
            [CheckedIntegerEndpointStep::RemainderWithinDividend { .. }]
        )
    }

    /// Whether this is the provisional quotient-at-most-dividend form.
    pub(crate) fn is_quotient_at_most_dividend(&self) -> bool {
        matches!(
            self.endpoint_steps.as_slice(),
            [CheckedIntegerEndpointStep::QuotientAtMostDividend { .. }]
        )
    }

    /// Whether this form and child are the provisional
    /// bitwise-within-prefix form (`bitwise_prefix::map`).
    pub(crate) fn is_bitwise_within_prefix(&self, root_bound: &Proposition) -> bool {
        super::bitwise_prefix::applies(self, root_bound)
    }

    /// Whether this is the provisional integer-multiple remainder form.
    pub(crate) fn is_multiple_remainder(&self) -> bool {
        self.multiple_remainder_bounds().is_some()
    }

    /// The carrier bounds and factor divisibility premises this witness needs
    /// to establish that the remainder is zero.
    pub fn multiple_remainder_bounds(&self) -> Option<&[Proposition]> {
        match self.endpoint_steps.as_slice() {
            [CheckedIntegerEndpointStep::MultipleRemainder { required_bounds }] => {
                Some(required_bounds.as_slice())
            }
            _ => None,
        }
    }
}

fn identity_ring_target(target: &ScalarTerm, root: &ScalarTerm) -> Option<IntegerType> {
    let (integer_type, left, right) = match target {
        ScalarTerm::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerMultiply {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerMultiply {
            scalar_type,
            left,
            right,
        } if left.as_ref() == root || right.as_ref() == root => (*scalar_type, left, right),
        ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } if left.as_ref() == root => (*scalar_type, left, right),
        // Two-variable policy add/subtract, exact division and remainder use the direct
        // multi-bound routes; a literal second operand stays on the single-step
        // endpoint chain.
        ScalarTerm::WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerSubtract {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerSubtract {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::ExactIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerRemainder {
            scalar_type,
            left,
            right,
        } if left.as_ref() == root
            && matches!(left.as_ref(), ScalarTerm::Value { .. })
            && matches!(right.as_ref(), ScalarTerm::Value { .. }) =>
        {
            (*scalar_type, left, right)
        }
        _ => return None,
    };
    (integer_type.is_computational()
        && direct_math_leaf(left, integer_type).is_some()
        && direct_math_leaf(right, integer_type).is_some())
    .then_some(integer_type)
}

fn trivial_affine_form(
    witness: &IntegerAffineWitness,
    integer_type: IntegerType,
) -> CheckedIntegerAffineForm {
    CheckedIntegerAffineForm {
        root: witness.root.clone(),
        target: witness.target.clone(),
        integer_type,
        coefficient: 1,
        offset: 0,
        endpoint_steps: Vec::new(),
    }
}

pub fn check_integer_affine_witness(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    witness: &IntegerAffineWitness,
) -> Result<CheckedIntegerAffineForm, IntegerAffineWitnessError> {
    check_integer_affine_witness_with_premise(context, semantic_axioms, witness, None)
}

pub fn check_integer_affine_witness_with_premise(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    witness: &IntegerAffineWitness,
    root_bound: Option<&Proposition>,
) -> Result<CheckedIntegerAffineForm, IntegerAffineWitnessError> {
    if let Some(form) = super::remainder::check_witness(context, semantic_axioms, witness)? {
        return Ok(form);
    }
    if let Some(form) = super::remainder::check_dividend_witness(context, semantic_axioms, witness)?
    {
        return Ok(form);
    }
    if let Some(form) =
        super::remainder::check_multiple_witness(context, semantic_axioms, witness, root_bound)?
    {
        return Ok(form);
    }
    if let Some(form) = super::bitwise_prefix::check_direct_witness(context, witness)? {
        return Ok(form);
    }
    if let Some(form) = check_correlated_add_witness(context, semantic_axioms, witness)? {
        return Ok(form);
    }
    if let Some(form) = check_correlated_subtract_witness(context, semantic_axioms, witness)? {
        return Ok(form);
    }
    if let Some(form) = check_correlated_multiply_witness(context, semantic_axioms, witness)? {
        return Ok(form);
    }
    if witness.definition_axioms.is_empty()
        && witness.literal_axioms.is_empty()
        && let ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        } = &witness.target
        && scalar_type.is_computational()
        && matches!(witness.root, ScalarTerm::Value { .. })
        && left.as_ref() == &witness.root
        && matches!(right.as_ref(), ScalarTerm::Integer { .. })
        && let Some((divisor, _)) = signed_literal(right, *scalar_type, None)
        && (scalar_type.sign() == IntegerSign::Unsigned || divisor != -1)
    {
        context
            .validate(&Proposition::Equal(
                witness.root.clone(),
                witness.target.clone(),
            ))
            .map_err(IntegerAffineWitnessError::MalformedProposition)?;
        if divisor == 0 {
            return Err(IntegerAffineWitnessError::ZeroDivisionLiteral);
        }
        return Ok(CheckedIntegerAffineForm {
            root: witness.root.clone(),
            target: witness.target.clone(),
            integer_type: *scalar_type,
            coefficient: 1,
            offset: 0,
            endpoint_steps: vec![CheckedIntegerEndpointStep::Remainder(divisor)],
        });
    }
    if witness.definition_axioms.is_empty()
        && witness.literal_axioms.is_empty()
        && let ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } = &witness.target
        && scalar_type.is_computational()
        && scalar_type.sign() == IntegerSign::Unsigned
        && right.as_ref() == &witness.root
        && left.as_ref() != right.as_ref()
        && direct_math_leaf(left, *scalar_type).is_some()
        && direct_math_leaf(right, *scalar_type).is_some()
    {
        return Ok(CheckedIntegerAffineForm {
            root: witness.root.clone(),
            target: witness.target.clone(),
            integer_type: *scalar_type,
            coefficient: 1,
            offset: 0,
            endpoint_steps: vec![CheckedIntegerEndpointStep::CorrelatedUnsignedSubtract],
        });
    }
    if witness.definition_axioms.is_empty()
        && witness.literal_axioms.is_empty()
        && let Some(integer_type) = identity_ring_target(&witness.target, &witness.root)
    {
        return Ok(trivial_affine_form(witness, integer_type));
    }
    if witness.definition_axioms.is_empty()
        && witness.literal_axioms.is_empty()
        && let ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            count_type,
            value,
            ..
        }
        | ScalarTerm::ExactIntegerShiftRight {
            value_type,
            count_type,
            value,
            ..
        } = &witness.target
        && value.as_ref() == &witness.root
        && value_type.carrier() == IntegerCarrier::Fixed
        && count_type.carrier() == IntegerCarrier::Fixed
    {
        return Ok(trivial_affine_form(witness, *value_type));
    }
    if !matches!(witness.root, ScalarTerm::Value { .. }) {
        return Err(IntegerAffineWitnessError::RootNotValue);
    }
    let Some(integer_type) = witness.root.scalar_type().as_integer() else {
        return Err(IntegerAffineWitnessError::RootNotInteger);
    };
    if !integer_type.is_computational() {
        return Err(IntegerAffineWitnessError::UnsupportedCarrier(integer_type));
    }
    if witness.target.scalar_type() != ScalarType::Integer(integer_type) {
        return Err(IntegerAffineWitnessError::TargetTypeMismatch);
    }
    if witness.definition_axioms.is_empty()
        && apply_expression_target(&witness.target, &witness.root, integer_type, 1, 0).is_none()
    {
        return Err(IntegerAffineWitnessError::EmptyDefinitionChain);
    }
    if witness.literal_axioms.len() != witness.definition_axioms.len() {
        return Err(IntegerAffineWitnessError::LiteralAxiomCountMismatch);
    }
    if witness
        .definition_axioms
        .windows(2)
        .any(|indices| indices[0] >= indices[1])
    {
        return Err(IntegerAffineWitnessError::NonCanonicalDefinitionOrder);
    }

    let mut current = witness.root.clone();
    let mut coefficient = 1_i128;
    let mut offset = 0_i128;
    let mut endpoint_steps = Vec::with_capacity(witness.definition_axioms.len());
    for (&index, &literal_index) in witness
        .definition_axioms
        .iter()
        .zip(&witness.literal_axioms)
    {
        let proposition = checked_axiom(context, semantic_axioms, index)?;
        let Proposition::Equal(left, right) = proposition else {
            return Err(IntegerAffineWitnessError::DefinitionNotEquality(index));
        };
        let landed = literal_index
            .map(|literal_index| landed_integer(context, semantic_axioms, index, literal_index))
            .transpose()?;
        let candidates = [
            both_orientations(left, right, |first, second| {
                apply_definition(
                    first,
                    second,
                    &current,
                    integer_type,
                    coefficient,
                    offset,
                    landed.as_ref(),
                )
            }),
            both_orientations(left, right, |first, second| {
                apply_shift_definition(
                    first,
                    second,
                    &current,
                    integer_type,
                    landed.as_ref(),
                    index,
                )
            }),
            both_orientations(left, right, |first, second| {
                apply_wrapping_add_inverse(
                    first,
                    second,
                    &current,
                    integer_type,
                    coefficient,
                    offset,
                    landed.as_ref(),
                    index,
                )
            }),
            both_orientations(left, right, |first, second| {
                apply_exact_add_inverse(
                    first,
                    second,
                    &current,
                    integer_type,
                    coefficient,
                    offset,
                    landed.as_ref(),
                    index,
                )
            }),
        ]
        .into_iter()
        .flat_map(|orientations| orientations.into_iter().flatten())
        .collect::<Vec<_>>();
        let (next, next_coefficient, next_offset, used_landing, endpoint_step) =
            match candidates.as_slice() {
                [next] => next.clone()?,
                [] => return Err(IntegerAffineWitnessError::DefinitionShapeMismatch(index)),
                _ => {
                    return Err(IntegerAffineWitnessError::AmbiguousDefinition(index));
                }
            };
        if landed.is_some() != used_landing {
            return Err(IntegerAffineWitnessError::UnusedLiteralAxiom(index));
        }
        current = next;
        coefficient = next_coefficient;
        offset = next_offset;
        endpoint_steps.push(endpoint_step);
    }
    if current != witness.target {
        let (next_coefficient, next_offset, endpoint_step) =
            apply_expression_target(&witness.target, &current, integer_type, coefficient, offset)
                .ok_or(IntegerAffineWitnessError::TargetMismatch)??;
        coefficient = next_coefficient;
        offset = next_offset;
        endpoint_steps.push(endpoint_step);
    }
    Ok(CheckedIntegerAffineForm {
        root: witness.root.clone(),
        target: witness.target.clone(),
        integer_type,
        coefficient,
        offset,
        endpoint_steps,
    })
}

fn policy_add_step(
    expression: &ScalarTerm,
    operand: &ScalarTerm,
    literal: i128,
) -> CheckedIntegerEndpointStep {
    if matches!(
        expression,
        ScalarTerm::SaturatingIntegerAdd { .. } | ScalarTerm::SaturatingIntegerSubtract { .. }
    ) {
        CheckedIntegerEndpointStep::SaturatingAdd(literal)
    } else {
        CheckedIntegerEndpointStep::WrappingAdd {
            operand: operand.clone(),
            literal,
        }
    }
}

fn apply_expression_target(
    target: &ScalarTerm,
    current: &ScalarTerm,
    integer_type: IntegerType,
    coefficient: i128,
    offset: i128,
) -> Option<Result<(i128, i128, CheckedIntegerEndpointStep), IntegerAffineWitnessError>> {
    if let Some(step) = literal_bitwise_step(target, current, integer_type, None) {
        return Some(step.map(|(_, step)| (coefficient, offset, step)));
    }
    let (operand, literal) = match target {
        ScalarTerm::WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerAdd {
            scalar_type,
            left,
            right,
        } if *scalar_type == integer_type && left.as_ref() == current => {
            (left, signed_literal(right, integer_type, None)?.0)
        }
        ScalarTerm::WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerAdd {
            scalar_type,
            left,
            right,
        } if *scalar_type == integer_type && right.as_ref() == current => {
            (right, signed_literal(left, integer_type, None)?.0)
        }
        ScalarTerm::WrappingIntegerSubtract {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerSubtract {
            scalar_type,
            left,
            right,
        } if *scalar_type == integer_type && left.as_ref() == current => {
            let (literal, _) = signed_literal(right, integer_type, None)?;
            (left, literal.checked_neg()?)
        }
        _ => return None,
    };
    Some(
        offset
            .checked_add(literal)
            .map(|offset| {
                (
                    coefficient,
                    offset,
                    policy_add_step(target, operand, literal),
                )
            })
            .ok_or(IntegerAffineWitnessError::CoefficientOverflow),
    )
}

fn literal_operand<'a>(
    term: &'a ScalarTerm,
    landed: Option<&'a LandedInteger>,
) -> (&'a ScalarTerm, bool) {
    match landed {
        Some(landing) if landing.term == *term => (&landing.literal, true),
        _ => (term, false),
    }
}

fn signed_literal(
    term: &ScalarTerm,
    integer_type: IntegerType,
    landed: Option<&LandedInteger>,
) -> Option<(i128, bool)> {
    let (literal, used_landing) = literal_operand(term, landed);
    Some((fixed_integer_as_i128(literal, integer_type)?, used_landing))
}

fn landed_integer(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    definition_index: usize,
    literal_index: usize,
) -> Result<LandedInteger, IntegerAffineWitnessError> {
    if literal_index >= definition_index {
        return Err(IntegerAffineWitnessError::LiteralAxiomNotPrior {
            definition: definition_index,
            literal: literal_index,
        });
    }
    let proposition = checked_axiom(context, semantic_axioms, literal_index)?;
    let Proposition::Equal(left, right) = proposition else {
        return Err(IntegerAffineWitnessError::LiteralAxiomNotEquality(
            literal_index,
        ));
    };
    for (value, term) in [(left, right), (right, left)] {
        if !matches!(value, ScalarTerm::Value { .. }) {
            continue;
        }
        let literal = match term {
            semantic_vocabulary::scalar_integer_literal!() => term.clone(),
            _ => {
                let Some((integer, value)) = term.integer_big() else {
                    continue;
                };
                ScalarTerm::integer_literal(integer, value).map_err(|_| {
                    IntegerAffineWitnessError::LiteralAxiomShapeMismatch(literal_index)
                })?
            }
        };
        return Ok(LandedInteger {
            term: value.clone(),
            literal,
        });
    }
    Err(IntegerAffineWitnessError::LiteralAxiomShapeMismatch(
        literal_index,
    ))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntegerAffineWitnessError {
    RootNotValue,
    RootNotInteger,
    UnsupportedCarrier(IntegerType),
    TargetTypeMismatch,
    EmptyDefinitionChain,
    LiteralAxiomCountMismatch,
    NonCanonicalDefinitionOrder,
    UnknownSemanticAxiom(usize),
    MalformedProposition(semantic_vocabulary::PropositionError),
    DefinitionNotEquality(usize),
    LiteralAxiomNotPrior { definition: usize, literal: usize },
    LiteralAxiomNotEquality(usize),
    LiteralAxiomShapeMismatch(usize),
    UnusedLiteralAxiom(usize),
    DefinitionShapeMismatch(usize),
    AmbiguousDefinition(usize),
    CoefficientOverflow,
    ZeroDivisionLiteral,
    NegativeBitwiseAndMask,
    NegativeBitwiseOrSibling,
    ShiftCountNotLanded(usize),
    ShiftCountOutsideValueWidth(usize),
    TargetMismatch,
}

crate::debug_display!(IntegerAffineWitnessError);
crate::checked_axiom!(IntegerAffineWitnessError);

impl std::error::Error for IntegerAffineWitnessError {}
