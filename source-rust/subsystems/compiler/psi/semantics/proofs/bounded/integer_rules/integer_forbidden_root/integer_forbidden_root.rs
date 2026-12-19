// Correlated forbidden-root witness checker for signed fixed native integer
// division: proves that an exact dividend and divisor defined as two affine
// chains from the same signed machine-parameter root either avoid all forbidden
// division roots (`divisor == 0`, or `divisor == -1` with `dividend == MIN`)
// across the root's tight signature interval, or hit forbidden roots at every
// integer in that interval (justifying `Proposition::Falsehood`).
//
// We replay each branch backward from `target` to `root` against the latest
// non-stale equality axioms in `semantic_axioms[..definition_axiom_count]`,
// require `dividend` axioms to strictly precede `divisor` axioms, scan
// `semantic_axioms[definition_axiom_count..]` for the tightest lower/upper
// literal bounds on `root`, solve the two linear root equations in `i128`, and
// verify the witness conclusion against the forbidden-root count. When zero
// forbidden roots fall in the interval,
// `check_integer_correlated_forbidden_root_conversion` certifies the 3-way
// safe-division disjunction (`divisor <= -2 || 1 <= divisor || (divisor <= -1 && MIN + 1 <= dividend)`).

// Scope boundary: restricted to signed fixed native (8/16/32/64-bit) roots that
// appear in `machine_parameter_values`, with non-constant exact affine branches
// (`+`, `-`, `*`) and tight literal bounds on both sides. Unsigned carriers,
// wrapping/saturating operations, and partially unsafe intervals are rejected.

// Provenance: unit tests live in `tests.rs`.

pub use terminal_psi::{
    CorrelatedAffineBranchWitness, CorrelatedAffineStepWitness,
    IntegerCorrelatedForbiddenRootWitness,
};

use crate::integer_rules::fixed_integer::{
    fixed_integer_as_i128, fixed_native, fixed_native_interval,
};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
    ScalarType, ValueId,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedIntegerCorrelatedForbiddenRoots {
    integer_type: IntegerType, // Signed fixed native carrier shared by `root`, `dividend`, and `divisor`.
    root: ScalarTerm, // Machine-parameter `ScalarTerm::Value` shared by both affine branches.
    dividend: ScalarTerm, // Final value of the dividend branch.
    divisor: ScalarTerm, // Final value of the divisor branch.
    dividend_coefficient: i128, // Nonzero linear slope of `dividend` in `root`.
    dividend_offset: i128, // Linear constant offset of `dividend` in `root`.
    divisor_coefficient: i128, // Nonzero linear slope of `divisor` in `root`.
    divisor_offset: i128, // Linear constant offset of `divisor` in `root`.
    lower_bound_axiom: usize, // Index in `semantic_axioms` of the tightest lower bound on `root`.
    upper_bound_axiom: usize, // Index in `semantic_axioms` of the tightest upper bound on `root`.
    interval: (i128, i128), // Closed `[min, max]` interval established by those two bounds (`min <= max`).
    forbidden_roots: [i128; 2], // Sorted distinct forbidden roots inside `interval`; only `..forbidden_root_count` is valid.
    forbidden_root_count: u8,   // Number of active entries in `forbidden_roots` (0, 1, or 2).
    conclusion: Proposition, // Either `lower && upper` (when 0 forbidden roots) or `Falsehood` (when every point is forbidden).
}

impl CheckedIntegerCorrelatedForbiddenRoots {
    pub const fn integer_type(&self) -> IntegerType {
        self.integer_type
    }

    pub const fn root(&self) -> &ScalarTerm {
        &self.root
    }

    pub const fn dividend(&self) -> &ScalarTerm {
        &self.dividend
    }

    pub const fn divisor(&self) -> &ScalarTerm {
        &self.divisor
    }

    #[cfg(test)]
    pub const fn dividend_form(&self) -> (i128, i128) {
        (self.dividend_coefficient, self.dividend_offset)
    }

    #[cfg(test)]
    pub const fn divisor_form(&self) -> (i128, i128) {
        (self.divisor_coefficient, self.divisor_offset)
    }

    pub const fn bound_axioms(&self) -> (usize, usize) {
        (self.lower_bound_axiom, self.upper_bound_axiom)
    }

    pub const fn interval(&self) -> (i128, i128) {
        self.interval
    }

    pub fn forbidden_roots(&self) -> &[i128] {
        &self.forbidden_roots[..usize::from(self.forbidden_root_count)]
    }

    pub const fn conclusion(&self) -> &Proposition {
        &self.conclusion
    }
}

fn insert_forbidden_root(roots: &mut [i128; 2], count: &mut u8, root: i128) {
    match *count {
        0 => {
            roots[0] = root;
            *count = 1;
        }
        1 => match root.cmp(&roots[0]) {
            std::cmp::Ordering::Equal => {}
            std::cmp::Ordering::Less => {
                roots[1] = roots[0];
                roots[0] = root;
                *count = 2;
            }
            std::cmp::Ordering::Greater => {
                roots[1] = root;
                *count = 2;
            }
        },
        _ => unreachable!("at most two affine forbidden roots exist"),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CheckedBranch {
    integer_type: IntegerType, // Signed fixed native carrier of the branch.
    coefficient: i128,         // Composed linear slope from `root` to `target`.
    offset: i128,              // Composed linear offset from `root` to `target`.
    first_axiom: usize, // Earliest `definition_axiom` index in the branch (steps are strictly ascending).
    last_axiom: usize,  // Latest `definition_axiom` index in the branch.
}

pub fn check_integer_correlated_forbidden_root_witness(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    machine_parameter_values: &[ValueId],
    witness: &IntegerCorrelatedForbiddenRootWitness,
) -> Result<CheckedIntegerCorrelatedForbiddenRoots, IntegerCorrelatedForbiddenRootWitnessError> {
    if witness.definition_axiom_count > semantic_axioms.len() {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::InvalidDefinitionBoundary);
    }
    let dividend = check_branch(
        context,
        semantic_axioms,
        machine_parameter_values,
        witness.definition_axiom_count,
        &witness.dividend,
        CorrelatedAffineBranch::Dividend,
    )?;
    let divisor = check_branch(
        context,
        semantic_axioms,
        machine_parameter_values,
        witness.definition_axiom_count,
        &witness.divisor,
        CorrelatedAffineBranch::Divisor,
    )?;
    if dividend.integer_type != divisor.integer_type {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::BranchTypeMismatch);
    }
    if witness.dividend.root != witness.divisor.root {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::RootMismatch);
    }
    if dividend.coefficient == 0 || divisor.coefficient == 0 {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::ConstantBranch);
    }
    // Both branches are already verified strictly ascending, so `dividend.last < divisor.first`
    // implies strict ordering and disjointness in O(1).
    if dividend.last_axiom >= divisor.first_axiom {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::BranchOrderMismatch);
    }

    let integer_type = dividend.integer_type;
    let bounds = selected_signature_bounds(
        context,
        semantic_axioms,
        witness.definition_axiom_count,
        &witness.dividend.root,
        integer_type,
    )?;
    if witness.lower_bound_axiom != bounds.lower_axiom
        || witness.upper_bound_axiom != bounds.upper_axiom
    {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::BoundIdentityMismatch);
    }

    let mut forbidden_roots = [0i128; 2];
    let mut forbidden_root_count = 0u8;
    if let Some(root) = affine_equation_root(divisor.coefficient, divisor.offset, 0)?
        && in_interval(root, bounds.interval)
    {
        insert_forbidden_root(&mut forbidden_roots, &mut forbidden_root_count, root);
    }
    if let Some(root) = affine_equation_root(divisor.coefficient, divisor.offset, -1)?
        && in_interval(root, bounds.interval)
        && affine_value(dividend.coefficient, dividend.offset, root)? == bounds.carrier_minimum
    {
        insert_forbidden_root(&mut forbidden_roots, &mut forbidden_root_count, root);
    }
    let interval_size = bounds
        .interval
        .1
        .checked_sub(bounds.interval.0)
        .and_then(|span| span.checked_add(1))
        .ok_or(IntegerCorrelatedForbiddenRootWitnessError::ArithmeticOverflow)?;
    let conclusion_matches = if forbidden_root_count == 0 {
        matches!(
            &witness.conclusion,
            Proposition::Conjunction(parts)
                if parts.len() == 2 && &parts[0] == bounds.lower && &parts[1] == bounds.upper
        )
    } else if interval_size == i128::from(forbidden_root_count) {
        witness.conclusion == Proposition::Falsehood
    } else {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::PartiallyUnsafeInterval);
    };
    if !conclusion_matches {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::ConclusionMismatch);
    }
    context
        .validate(&witness.conclusion)
        .map_err(IntegerCorrelatedForbiddenRootWitnessError::MalformedProposition)?;

    Ok(CheckedIntegerCorrelatedForbiddenRoots {
        integer_type,
        root: witness.dividend.root.clone(),
        dividend: witness.dividend.target.clone(),
        divisor: witness.divisor.target.clone(),
        dividend_coefficient: dividend.coefficient,
        dividend_offset: dividend.offset,
        divisor_coefficient: divisor.coefficient,
        divisor_offset: divisor.offset,
        lower_bound_axiom: bounds.lower_axiom,
        upper_bound_axiom: bounds.upper_axiom,
        interval: bounds.interval,
        forbidden_roots,
        forbidden_root_count,
        conclusion: witness.conclusion.clone(),
    })
}

pub fn check_integer_correlated_forbidden_root_conversion(
    checked: &CheckedIntegerCorrelatedForbiddenRoots,
    conclusion: &Proposition,
) -> Result<(), IntegerCorrelatedForbiddenRootConversionError> {
    if checked.forbidden_root_count != 0 {
        return Err(IntegerCorrelatedForbiddenRootConversionError::ForbiddenRoots);
    }
    let Proposition::Disjunction(branches) = conclusion else {
        return Err(IntegerCorrelatedForbiddenRootConversionError::ConclusionMismatch);
    };
    if branches.len() != 3 {
        return Err(IntegerCorrelatedForbiddenRootConversionError::ConclusionMismatch);
    }
    let integer_type = checked.integer_type;
    let minimum_plus_one = match integer_type.minimum_value() {
        Some(IntegerValue::Signed(minimum)) => IntegerValue::Signed(
            minimum
                .checked_add(1)
                .expect("fixed signed minimum has a successor"),
        ),
        Some(IntegerValue::Unsigned(_)) | None => {
            unreachable!("checked correlated roots are signed and of a native width")
        }
    };
    let integer = |value| {
        ScalarTerm::integer(integer_type, value)
            .expect("checked signed fixed literal belongs to its carrier")
    };
    let neg_two = integer(IntegerValue::Signed(-2));
    let pos_one = integer(IntegerValue::Signed(1));
    let neg_one = integer(IntegerValue::Signed(-1));
    let min_plus_one = integer(minimum_plus_one);
    let matches_expected = matches!(&branches[0], Proposition::LessOrEqual(l, r) if l == &checked.divisor && r == &neg_two)
        && matches!(&branches[1], Proposition::LessOrEqual(l, r) if l == &pos_one && r == &checked.divisor)
        && matches!(
            &branches[2],
            Proposition::Conjunction(conjuncts)
                if conjuncts.len() == 2
                    && matches!(&conjuncts[0], Proposition::LessOrEqual(l, r) if l == &checked.divisor && r == &neg_one)
                    && matches!(&conjuncts[1], Proposition::LessOrEqual(l, r) if l == &min_plus_one && r == &checked.dividend)
        );
    matches_expected
        .then_some(())
        .ok_or(IntegerCorrelatedForbiddenRootConversionError::ConclusionMismatch)
}

fn check_branch(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    machine_parameter_values: &[ValueId],
    definition_axiom_count: usize,
    witness: &CorrelatedAffineBranchWitness,
    branch: CorrelatedAffineBranch,
) -> Result<CheckedBranch, IntegerCorrelatedForbiddenRootWitnessError> {
    let ScalarTerm::Value {
        id,
        scalar_type: ScalarType::Integer(integer_type),
    } = witness.root
    else {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::RootNotSignedNative(branch));
    };
    if !machine_parameter_values.contains(&id)
        || !fixed_native(integer_type)
        || integer_type.sign() != IntegerSign::Signed
        || witness.target.scalar_type() != ScalarType::Integer(integer_type)
    {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::RootNotSignedNative(branch));
    }
    if witness.steps.is_empty() {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::EmptyBranch(
            branch,
        ));
    }
    if witness
        .steps
        .windows(2)
        .any(|steps| steps[0].definition_axiom >= steps[1].definition_axiom)
    {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::NonCanonicalBranchOrder(branch));
    }

    let mut current: &ScalarTerm = &witness.target;
    let mut prior = definition_axiom_count;
    let mut coefficient = 1_i128;
    let mut offset = 0_i128;
    for step in witness.steps.iter().rev() {
        let index = step.definition_axiom;
        if index >= prior {
            return Err(
                IntegerCorrelatedForbiddenRootWitnessError::NonCanonicalBranchOrder(branch),
            );
        }
        let is_target_def = matches!(
            &semantic_axioms[index],
            Proposition::Equal(left, _) if left == current
        );
        if !is_target_def
            || semantic_axioms[index + 1..prior].iter().any(
                |proposition| matches!(proposition, Proposition::Equal(left, _) if left == current),
            )
        {
            return Err(
                IntegerCorrelatedForbiddenRootWitnessError::StaleDefinition { branch, index },
            );
        }
        let proposition = checked_axiom(context, semantic_axioms, index)?;
        let Proposition::Equal(_, expression) = proposition else {
            return Err(
                IntegerCorrelatedForbiddenRootWitnessError::DefinitionShape { branch, index },
            );
        };
        let (next, sibling, nested_coefficient, nested_offset) = match expression {
            ScalarTerm::ExactIntegerAdd {
                scalar_type,
                left,
                right,
            } if *scalar_type == integer_type => (left, right, 1_i128, false),
            ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left,
                right,
            } if *scalar_type == integer_type => (left, right, 1_i128, true),
            ScalarTerm::ExactIntegerMultiply {
                scalar_type,
                left,
                right,
            } if *scalar_type == integer_type => (left, right, 0_i128, false),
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
            | ScalarTerm::IeeeFloatBits { .. } => {
                return Err(
                    IntegerCorrelatedForbiddenRootWitnessError::DefinitionShape { branch, index },
                );
            }
        };
        if known_landed_literal(semantic_axioms, index, integer_type, next).is_some() {
            return Err(
                IntegerCorrelatedForbiddenRootWitnessError::ConstantBranchPath { branch, index },
            );
        }
        let literal = landed_literal(
            context,
            semantic_axioms,
            index,
            step.literal_axiom,
            integer_type,
            sibling,
        )?;
        let (step_coefficient, step_offset) =
            if matches!(expression, ScalarTerm::ExactIntegerMultiply { .. }) {
                (literal, 0)
            } else if nested_offset {
                (
                    nested_coefficient,
                    literal
                        .checked_neg()
                        .ok_or(IntegerCorrelatedForbiddenRootWitnessError::ArithmeticOverflow)?,
                )
            } else {
                (nested_coefficient, literal)
            };
        offset = step_offset
            .checked_mul(coefficient)
            .and_then(|nested| nested.checked_add(offset))
            .ok_or(IntegerCorrelatedForbiddenRootWitnessError::ArithmeticOverflow)?;
        coefficient = coefficient
            .checked_mul(step_coefficient)
            .ok_or(IntegerCorrelatedForbiddenRootWitnessError::ArithmeticOverflow)?;
        current = next.as_ref();
        prior = index;
    }
    if current != &witness.root {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::BranchRootDrift(
            branch,
        ));
    }
    Ok(CheckedBranch {
        integer_type,
        coefficient,
        offset,
        first_axiom: witness.steps[0].definition_axiom,
        last_axiom: witness.steps[witness.steps.len() - 1].definition_axiom,
    })
}

fn known_landed_literal(
    semantic_axioms: &[Proposition],
    prior_axiom_count: usize,
    integer_type: IntegerType,
    term: &ScalarTerm,
) -> Option<i128> {
    signed_literal(term, integer_type).or_else(|| {
        semantic_axioms[..prior_axiom_count].iter().rev().find_map(
            |proposition| match proposition {
                Proposition::Equal(left, right) if left == term => {
                    signed_literal(right, integer_type)
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => None,
            },
        )
    })
}

fn landed_literal(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    definition_axiom: usize,
    literal_axiom: Option<usize>,
    integer_type: IntegerType,
    term: &ScalarTerm,
) -> Result<i128, IntegerCorrelatedForbiddenRootWitnessError> {
    if let Some(value) = signed_literal(term, integer_type) {
        if literal_axiom.is_some() {
            return Err(
                IntegerCorrelatedForbiddenRootWitnessError::UnexpectedLiteralAxiom(
                    definition_axiom,
                ),
            );
        }
        return Ok(value);
    }
    let selected = literal_axiom
        .ok_or(IntegerCorrelatedForbiddenRootWitnessError::MissingLiteralAxiom(definition_axiom))?;
    if selected >= definition_axiom {
        return Err(
            IntegerCorrelatedForbiddenRootWitnessError::LiteralAxiomNotPrior {
                definition_axiom,
                literal_axiom: selected,
            },
        );
    }
    let latest = semantic_axioms[..definition_axiom]
        .iter()
        .enumerate()
        .rev()
        .find_map(|(index, proposition)| match proposition {
            Proposition::Equal(left, right) if left == term => {
                signed_literal(right, integer_type).map(|value| (index, value))
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => None,
        });
    let Some((index, value)) = latest else {
        return Err(
            IntegerCorrelatedForbiddenRootWitnessError::MissingLiteralAxiom(definition_axiom),
        );
    };
    if index != selected {
        return Err(
            IntegerCorrelatedForbiddenRootWitnessError::LiteralIdentityMismatch(definition_axiom),
        );
    }
    checked_axiom(context, semantic_axioms, selected)?;
    Ok(value)
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SelectedBounds<'a> {
    lower_axiom: usize, // Index of the tightest `lit <= root` axiom strictly above `carrier_minimum`.
    upper_axiom: usize, // Index of the tightest `root <= lit` axiom strictly below carrier maximum.
    lower: &'a Proposition, // Reference to the selected lower-bound proposition.
    upper: &'a Proposition, // Reference to the selected upper-bound proposition.
    interval: (i128, i128), // Tightest closed `(min, max)` interval with `min <= max`.
    carrier_minimum: i128, // Minimum representable value of the signed carrier (checked for `MIN / -1`).
}

fn selected_signature_bounds<'a>(
    context: &PropositionContext,
    semantic_axioms: &'a [Proposition],
    definition_axiom_count: usize,
    root: &ScalarTerm,
    integer_type: IntegerType,
) -> Result<SelectedBounds<'a>, IntegerCorrelatedForbiddenRootWitnessError> {
    let (carrier_minimum, mut maximum) = carrier_interval(integer_type)?;
    let mut minimum = carrier_minimum;
    let mut lower = None;
    let mut upper = None;
    for (index, proposition) in semantic_axioms
        .iter()
        .enumerate()
        .skip(definition_axiom_count)
    {
        let Proposition::LessOrEqual(left, right) = proposition else {
            continue;
        };
        if right == root
            && let Some(candidate) = signed_literal(left, integer_type)
            && candidate > minimum
        {
            context
                .validate(proposition)
                .map_err(IntegerCorrelatedForbiddenRootWitnessError::MalformedProposition)?;
            minimum = candidate;
            lower = Some((index, proposition));
        } else if left == root
            && let Some(candidate) = signed_literal(right, integer_type)
            && candidate < maximum
        {
            context
                .validate(proposition)
                .map_err(IntegerCorrelatedForbiddenRootWitnessError::MalformedProposition)?;
            maximum = candidate;
            upper = Some((index, proposition));
        }
    }
    if minimum > maximum {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::InconsistentBounds);
    }
    let (lower_axiom, lower) =
        lower.ok_or(IntegerCorrelatedForbiddenRootWitnessError::MissingTightBounds)?;
    let (upper_axiom, upper) =
        upper.ok_or(IntegerCorrelatedForbiddenRootWitnessError::MissingTightBounds)?;
    Ok(SelectedBounds {
        lower_axiom,
        upper_axiom,
        lower,
        upper,
        interval: (minimum, maximum),
        carrier_minimum,
    })
}

crate::checked_axiom!(IntegerCorrelatedForbiddenRootWitnessError);

fn signed_literal(term: &ScalarTerm, integer_type: IntegerType) -> Option<i128> {
    (integer_type.sign() == IntegerSign::Signed)
        .then(|| fixed_integer_as_i128(term, integer_type))
        .flatten()
}

fn carrier_interval(
    integer_type: IntegerType,
) -> Result<(i128, i128), IntegerCorrelatedForbiddenRootWitnessError> {
    if integer_type.sign() != IntegerSign::Signed {
        return Err(IntegerCorrelatedForbiddenRootWitnessError::UnsupportedCarrier(integer_type));
    }
    fixed_native_interval(integer_type)
        .ok_or(IntegerCorrelatedForbiddenRootWitnessError::UnsupportedCarrier(integer_type))
}

fn affine_equation_root(
    coefficient: i128,
    offset: i128,
    target: i128,
) -> Result<Option<i128>, IntegerCorrelatedForbiddenRootWitnessError> {
    let numerator = target
        .checked_sub(offset)
        .ok_or(IntegerCorrelatedForbiddenRootWitnessError::ArithmeticOverflow)?;
    if numerator
        .checked_rem(coefficient)
        .ok_or(IntegerCorrelatedForbiddenRootWitnessError::ArithmeticOverflow)?
        != 0
    {
        return Ok(None);
    }
    numerator
        .checked_div(coefficient)
        .ok_or(IntegerCorrelatedForbiddenRootWitnessError::ArithmeticOverflow)
        .map(Some)
}

fn affine_value(
    coefficient: i128,
    offset: i128,
    root: i128,
) -> Result<i128, IntegerCorrelatedForbiddenRootWitnessError> {
    coefficient
        .checked_mul(root)
        .and_then(|value| value.checked_add(offset))
        .ok_or(IntegerCorrelatedForbiddenRootWitnessError::ArithmeticOverflow)
}

fn in_interval(value: i128, interval: (i128, i128)) -> bool {
    value >= interval.0 && value <= interval.1
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CorrelatedAffineBranch {
    Dividend,
    Divisor,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntegerCorrelatedForbiddenRootWitnessError {
    InvalidDefinitionBoundary,
    RootNotSignedNative(CorrelatedAffineBranch),
    EmptyBranch(CorrelatedAffineBranch),
    NonCanonicalBranchOrder(CorrelatedAffineBranch),
    UnknownSemanticAxiom(usize),
    MalformedProposition(semantic_vocabulary::PropositionError),
    StaleDefinition {
        branch: CorrelatedAffineBranch,
        index: usize,
    },
    DefinitionShape {
        branch: CorrelatedAffineBranch,
        index: usize,
    },
    ConstantBranchPath {
        branch: CorrelatedAffineBranch,
        index: usize,
    },
    MissingLiteralAxiom(usize),
    UnexpectedLiteralAxiom(usize),
    LiteralAxiomNotPrior {
        definition_axiom: usize,
        literal_axiom: usize,
    },
    LiteralIdentityMismatch(usize),
    BranchRootDrift(CorrelatedAffineBranch),
    BranchTypeMismatch,
    RootMismatch,
    ConstantBranch,
    BranchOrderMismatch,
    UnsupportedCarrier(IntegerType),
    MissingTightBounds,
    InconsistentBounds,
    BoundIdentityMismatch,
    ArithmeticOverflow,
    PartiallyUnsafeInterval,
    ConclusionMismatch,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntegerCorrelatedForbiddenRootConversionError {
    ForbiddenRoots,
    ConclusionMismatch,
}

crate::debug_display!(IntegerCorrelatedForbiddenRootConversionError);

impl std::error::Error for IntegerCorrelatedForbiddenRootConversionError {}

crate::debug_display!(IntegerCorrelatedForbiddenRootWitnessError);

impl std::error::Error for IntegerCorrelatedForbiddenRootWitnessError {}

#[cfg(test)]
mod tests;
