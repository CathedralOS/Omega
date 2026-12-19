// Integer affine witness checker: validates an `IntegerAffineWitness` against
// the proposition context and cited semantic axioms, producing a
// `CheckedIntegerAffineForm` with its normalized `(coefficient, offset)` and
// ordered `endpoint_steps`.
//
// We check witnesses in a fixed precedence order: specialized remainder,
// bitwise-prefix, and correlated-inverse routes run first; empty-chain
// witnesses next check direct in-place remainder, unsigned subtraction,
// two-variable ring/shift identity targets, or single-step wrapping/saturating
// expressions; non-empty chains replay strictly ascending equality axioms in
// `definition_axioms` with 1:1 aligned optional prior `literal_axioms` landings,
// optionally followed by one trailing in-place expression step to reach
// `witness.target`.

// Scope boundary: this module only certifies the structural relationship
// between `root` and `target` (the affine form and its endpoint-step sequence).
// Transporting concrete bounds or deriving unconditional truth bounds belongs
// to `bound_mapping` and `truth_bounds`; multi-step cast, shift, and
// correlated forbidden-root chains have their own dedicated checkers under
// `integer_rules`.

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
    pub(crate) root: ScalarTerm, // Value or admitted expression root of the verified chain.
    pub(crate) target: ScalarTerm, // Final value or in-place expression reached by the chain.
    pub(crate) integer_type: IntegerType, // Shared computational integer carrier across all steps.
    pub(crate) coefficient: i128, // Accumulated linear scale from `root` to `target` (1 for non-linear routes).
    pub(crate) offset: i128, // Accumulated linear offset from `root` to `target` (0 for non-linear routes).
    pub(crate) endpoint_steps: Vec<CheckedIntegerEndpointStep>, // Ordered per-step transformers replayed during bound mapping.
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
struct LandedInteger<'a> {
    term: &'a ScalarTerm, // `ScalarTerm::Value` bound by a prior literal equality axiom.
    literal: std::borrow::Cow<'a, ScalarTerm>, // Normalized integer literal the prior axiom equates `term` to.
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
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => return None,
    };
    (integer_type.is_computational()
        && direct_math_leaf(left, integer_type).is_some()
        && direct_math_leaf(right, integer_type).is_some())
    .then_some(integer_type)
}

fn validate_witness_terms(
    context: &PropositionContext,
    witness: &IntegerAffineWitness,
) -> Result<(), IntegerAffineWitnessError> {
    context
        .validate(&Proposition::Equal(
            witness.root.clone(),
            witness.target.clone(),
        ))
        .map_err(IntegerAffineWitnessError::MalformedProposition)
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
    if let Some(form) = check_correlated_witness(context, semantic_axioms, witness)? {
        return Ok(form);
    }
    if witness.definition_axioms.is_empty() && witness.literal_axioms.is_empty() {
        if let ScalarTerm::ExactIntegerRemainder {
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
            validate_witness_terms(context, witness)?;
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
        if let ScalarTerm::ExactIntegerSubtract {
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
            validate_witness_terms(context, witness)?;
            return Ok(CheckedIntegerAffineForm {
                root: witness.root.clone(),
                target: witness.target.clone(),
                integer_type: *scalar_type,
                coefficient: 1,
                offset: 0,
                endpoint_steps: vec![CheckedIntegerEndpointStep::CorrelatedUnsignedSubtract],
            });
        }
        if let Some(integer_type) = identity_ring_target(&witness.target, &witness.root) {
            validate_witness_terms(context, witness)?;
            return Ok(trivial_affine_form(witness, integer_type));
        }
        if let ScalarTerm::ExactIntegerShiftLeft {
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
            validate_witness_terms(context, witness)?;
            return Ok(trivial_affine_form(witness, *value_type));
        }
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
    if witness.definition_axioms.is_empty() {
        let expression_step =
            apply_expression_target(&witness.target, &witness.root, integer_type, 1, 0)
                .ok_or(IntegerAffineWitnessError::EmptyDefinitionChain)?;
        if !witness.literal_axioms.is_empty() {
            return Err(IntegerAffineWitnessError::LiteralAxiomCountMismatch);
        }
        let (coefficient, offset, endpoint_step) = expression_step?;
        validate_witness_terms(context, witness)?;
        return Ok(CheckedIntegerAffineForm {
            root: witness.root.clone(),
            target: witness.target.clone(),
            integer_type,
            coefficient,
            offset,
            endpoint_steps: vec![endpoint_step],
        });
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

    let mut current: &ScalarTerm = &witness.root;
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
        let (next, next_coefficient, next_offset, used_landing, endpoint_step) =
            match_definition_equality(
                left,
                right,
                current,
                integer_type,
                coefficient,
                offset,
                landed.as_ref(),
                index,
            )?;
        if landed.is_some() != used_landing {
            return Err(IntegerAffineWitnessError::UnusedLiteralAxiom(index));
        }
        current = next;
        coefficient = next_coefficient;
        offset = next_offset;
        endpoint_steps.push(endpoint_step);
    }
    if current != &witness.target {
        let (next_coefficient, next_offset, endpoint_step) =
            apply_expression_target(&witness.target, current, integer_type, coefficient, offset)
                .ok_or(IntegerAffineWitnessError::TargetMismatch)??;
        validate_witness_terms(context, witness)?;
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
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => return None,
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
    landed: Option<&'a LandedInteger<'a>>,
) -> (&'a ScalarTerm, bool) {
    match landed {
        Some(landing) if landing.term == term => (landing.literal.as_ref(), true),
        _ => (term, false),
    }
}

fn signed_literal(
    term: &ScalarTerm,
    integer_type: IntegerType,
    landed: Option<&LandedInteger<'_>>,
) -> Option<(i128, bool)> {
    let (literal, used_landing) = literal_operand(term, landed);
    Some((fixed_integer_as_i128(literal, integer_type)?, used_landing))
}

fn landed_integer<'a>(
    context: &PropositionContext,
    semantic_axioms: &'a [Proposition],
    definition_index: usize,
    literal_index: usize,
) -> Result<LandedInteger<'a>, IntegerAffineWitnessError> {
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
            semantic_vocabulary::scalar_integer_literal!() => std::borrow::Cow::Borrowed(term),
            semantic_vocabulary::ScalarTerm::DeclarationApplication { .. }
            | semantic_vocabulary::ScalarTerm::Application { .. }
            | semantic_vocabulary::ScalarTerm::StructuralRead { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(_)
            | semantic_vocabulary::ScalarTerm::Value { .. }
            | semantic_vocabulary::ScalarTerm::BooleanField { .. }
            | semantic_vocabulary::ScalarTerm::IntegerField { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatField { .. }
            | semantic_vocabulary::ScalarTerm::ViewExtent { .. }
            | semantic_vocabulary::ScalarTerm::Boolean(_)
            | semantic_vocabulary::ScalarTerm::BooleanNot { .. }
            | semantic_vocabulary::ScalarTerm::BooleanEqual { .. }
            | semantic_vocabulary::ScalarTerm::IntegerEqual { .. }
            | semantic_vocabulary::ScalarTerm::IntegerLessThan { .. }
            | semantic_vocabulary::ScalarTerm::IntegerLessOrEqual { .. }
            | semantic_vocabulary::ScalarTerm::IntegerBitwiseAnd { .. }
            | semantic_vocabulary::ScalarTerm::IntegerBitwiseNot { .. }
            | semantic_vocabulary::ScalarTerm::IntegerWiden { .. }
            | semantic_vocabulary::ScalarTerm::IntegerExactCast { .. }
            | semantic_vocabulary::ScalarTerm::IntegerBitwiseOr { .. }
            | semantic_vocabulary::ScalarTerm::IntegerBitwiseXor { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftLeft { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftRight { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerShiftLeft { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerShiftRight { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerAdd { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerSubtract { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerMultiply { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerDivide { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerRemainder { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerDivide { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerRemainder { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerDivide { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerRemainder { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerAdd { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerAdd { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerSubtract { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerSubtract { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerMultiply { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerMultiply { .. }
            | semantic_vocabulary::ScalarTerm::ByteSequencePredicate { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatBits { .. } => {
                let Some((integer, value)) = term.integer_big() else {
                    continue;
                };
                std::borrow::Cow::Owned(ScalarTerm::integer_literal(integer, value).map_err(
                    |_| IntegerAffineWitnessError::LiteralAxiomShapeMismatch(literal_index),
                )?)
            }
        };
        return Ok(LandedInteger {
            term: value,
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

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, ScalarTerm, ScalarType, ValueId,
    };

    fn u32_type() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 32).unwrap()
    }

    fn u32_value(id: u64) -> ScalarTerm {
        ScalarTerm::Value {
            id: ValueId::new(id).unwrap(),
            scalar_type: ScalarType::Integer(u32_type()),
        }
    }

    fn context_with_first_value() -> PropositionContext {
        PropositionContext::from_value_types([(
            ValueId::new(1).unwrap(),
            ScalarType::Integer(u32_type()),
        )])
        .unwrap()
    }

    #[test]
    fn direct_and_correlated_affine_witnesses_reject_undeclared_or_malformed_terms() {
        let context = context_with_first_value();
        let declared = u32_value(1);
        let undeclared = u32_value(2);

        // 1. Direct CorrelatedUnsignedSubtract with undeclared left operand.
        let subtract_witness = IntegerAffineWitness {
            root: declared.clone(),
            target: ScalarTerm::ExactIntegerSubtract {
                scalar_type: u32_type(),
                left: Box::new(undeclared.clone()),
                right: Box::new(declared.clone()),
            },
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        };
        assert!(matches!(
            check_integer_affine_witness(&context, &[], &subtract_witness),
            Err(IntegerAffineWitnessError::MalformedProposition(_))
        ));

        // 2. Direct identity_ring_target (exact add) with undeclared right operand.
        let ring_witness = IntegerAffineWitness {
            root: declared.clone(),
            target: ScalarTerm::ExactIntegerAdd {
                scalar_type: u32_type(),
                left: Box::new(declared.clone()),
                right: Box::new(undeclared.clone()),
            },
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        };
        assert!(matches!(
            check_integer_affine_witness(&context, &[], &ring_witness),
            Err(IntegerAffineWitnessError::MalformedProposition(_))
        ));

        // 3. Direct ExactIntegerShiftLeft with undeclared count operand.
        let shift_witness = IntegerAffineWitness {
            root: declared.clone(),
            target: ScalarTerm::ExactIntegerShiftLeft {
                value_type: u32_type(),
                count_type: u32_type(),
                value: Box::new(declared.clone()),
                count: Box::new(undeclared.clone()),
            },
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        };
        assert!(matches!(
            check_integer_affine_witness(&context, &[], &shift_witness),
            Err(IntegerAffineWitnessError::MalformedProposition(_))
        ));

        // 4. Direct wrapping expression target with undeclared root.
        let wrapping_witness = IntegerAffineWitness {
            root: undeclared.clone(),
            target: ScalarTerm::WrappingIntegerAdd {
                scalar_type: u32_type(),
                left: Box::new(undeclared.clone()),
                right: Box::new(ScalarTerm::Integer {
                    scalar_type: u32_type(),
                    value: IntegerValue::Unsigned(1),
                }),
            },
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        };
        assert!(matches!(
            check_integer_affine_witness(&context, &[], &wrapping_witness),
            Err(IntegerAffineWitnessError::MalformedProposition(_))
        ));

        // 5. Direct correlated inverse witness with undeclared operand.
        let correlated_witness = IntegerAffineWitness {
            root: ScalarTerm::ExactIntegerSubtract {
                scalar_type: u32_type(),
                left: Box::new(ScalarTerm::Integer {
                    scalar_type: u32_type(),
                    value: IntegerValue::Unsigned(10),
                }),
                right: Box::new(undeclared.clone()),
            },
            target: ScalarTerm::ExactIntegerAdd {
                scalar_type: u32_type(),
                left: Box::new(declared),
                right: Box::new(undeclared),
            },
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        };
        assert!(matches!(
            check_integer_affine_witness(&context, &[], &correlated_witness),
            Err(IntegerAffineWitnessError::MalformedProposition(_))
        ));
    }
}
