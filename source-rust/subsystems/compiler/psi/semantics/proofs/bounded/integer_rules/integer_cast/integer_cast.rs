// Integer cast-chain witness checker and bound transport: validates an
// `IntegerCastChainWitness` over strictly ascending `IntegerExactCast` and
// `IntegerWiden` equality axioms and checks that bounds transport unchanged
// across the resulting `CheckedIntegerCastChain`.
//
// Each step must link `current` to a fresh `ScalarTerm::Value` (acyclic with
// respect to both previously visited targets and any `ValueId` nested inside
// `witness.root`) while intersecting each carrier's `[min, max]` interval into
// `surviving_root_interval`. Exact casts must be strictly partial (or target a
// parameter width); widenings must be strict widens. Because every step
// preserves the mathematical integer value, `check_integer_cast_bound_conversion`
// accepts matching mathematical order relations or equal fixed-carrier literals,
// and `integer_cast_truth_bounds` projects `surviving_root_interval` onto the
// target carrier.

// Scope boundary: only fixed native (8/16/32/64-bit) non-address carriers,
// unbounded integer carriers, and exact casts into parameter widths are
// admitted here. Lossy/wrapping casts and address carriers are rejected, and
// multi-step arithmetic chains belong to `integer_affine`.

// Provenance: unit tests live in `tests.rs` (value roots, carrier intersections,
// cycle/order rejections) and `expression_roots.rs` (admitted expression roots).

pub use terminal_psi::IntegerCastChainWitness;

use crate::integer_rules::fixed_integer::{
    fixed_integer_as_i128, fixed_integer_term, fixed_native_interval,
};
use semantic_vocabulary::{
    IntegerMathTerm, IntegerType, Proposition, PropositionContext, ScalarTerm, ScalarType,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedIntegerCastChain {
    root: ScalarTerm,              // Starting value or expression of the cast chain.
    target: ScalarTerm,            // Final `ScalarTerm::Value` produced by the last cast axiom.
    carriers: Vec<IntegerType>, // Sequence of carriers from `root` through every step (`len == definition_axioms.len() + 1`).
    definition_axioms: Vec<usize>, // Strictly ascending indices into `semantic_axioms`.
    surviving_root_interval: Option<(i128, i128)>, // Non-empty intersection of all bounded carrier intervals along the chain, if both endpoints are finite.
}

impl CheckedIntegerCastChain {
    pub const fn root(&self) -> &ScalarTerm {
        &self.root
    }

    pub const fn target(&self) -> &ScalarTerm {
        &self.target
    }

    pub fn carriers(&self) -> &[IntegerType] {
        &self.carriers
    }

    pub fn definition_axioms(&self) -> &[usize] {
        &self.definition_axioms
    }

    pub const fn surviving_root_interval(&self) -> Option<(i128, i128)> {
        self.surviving_root_interval
    }
}

pub fn check_integer_cast_chain_witness(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    witness: &IntegerCastChainWitness,
) -> Result<CheckedIntegerCastChain, IntegerCastChainWitnessError> {
    let Some(root_type) = witness.root.scalar_type().as_integer() else {
        return Err(IntegerCastChainWitnessError::RootNotInteger);
    };
    let Some(root_interval) = cast_chain_interval(root_type) else {
        return Err(IntegerCastChainWitnessError::UnsupportedCarrier(root_type));
    };
    // Only declared values and structural reads inherit their carrier's
    // `[min, max]` interval without an explicit `root_bound`; an expression
    // root (such as an exact subtraction) can denote outside `root_type`.
    let (mut interval_min, mut interval_max) = if matches!(
        witness.root,
        ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }
    ) {
        root_interval
    } else {
        (None, None)
    };
    if witness.definition_axioms.is_empty() {
        return Err(IntegerCastChainWitnessError::EmptyCastChain);
    }
    if witness
        .definition_axioms
        .windows(2)
        .any(|indices| indices[0] >= indices[1])
    {
        return Err(IntegerCastChainWitnessError::NonCanonicalDefinitionOrder);
    }

    let mut current: &ScalarTerm = &witness.root;
    let mut current_type = root_type;
    let mut carriers = Vec::with_capacity(witness.definition_axioms.len() + 1);
    carriers.push(root_type);
    // Most cast chains have only a few hops, so we track visited target IDs in
    // a 16-element stack array before spilling to `seen_overflow`.
    let mut seen_inline = [0_u64; 16];
    let mut seen_inline_len = 0_usize;
    let mut seen_overflow = Vec::new();
    for &index in &witness.definition_axioms {
        let proposition = checked_axiom(context, semantic_axioms, index)?;
        let Proposition::Equal(next, definition) = proposition else {
            return Err(IntegerCastChainWitnessError::DefinitionNotEquality(index));
        };
        let ScalarTerm::Value { id: next_id, .. } = next else {
            return Err(IntegerCastChainWitnessError::DefinitionTargetNotValue(
                index,
            ));
        };
        let (source_type, target_type, operand, exact_cast) = match definition {
            ScalarTerm::IntegerExactCast {
                source_type,
                target_type,
                operand,
            } => (source_type, target_type, operand, true),
            ScalarTerm::IntegerWiden {
                source_type,
                target_type,
                operand,
            } => (source_type, target_type, operand, false),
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
                return Err(IntegerCastChainWitnessError::DefinitionNotExactCast(index));
            }
        };
        if operand.as_ref() != current
            || *source_type != current_type
            || next.scalar_type() != ScalarType::Integer(*target_type)
        {
            return Err(IntegerCastChainWitnessError::CastChainMismatch(index));
        }
        if exact_cast && !partial_cast(*source_type, *target_type) {
            return Err(IntegerCastChainWitnessError::NonPartialCastEdge {
                index,
                source: *source_type,
                target: *target_type,
            });
        }
        if !exact_cast && !strict_widen(*source_type, *target_type) {
            return Err(IntegerCastChainWitnessError::InvalidWidenEdge {
                index,
                source: *source_type,
                target: *target_type,
            });
        }
        let next_raw = next_id.get();
        if seen_inline[..seen_inline_len].contains(&next_raw)
            || seen_overflow.contains(&next_raw)
            || witness.root.any_value_id(|root_id| root_id == *next_id)
        {
            return Err(IntegerCastChainWitnessError::CyclicValue(index));
        }
        // A parameter width has no interval to narrow by: its values
        // are this chain's root's own, which the mathematical form below
        // carries unchanged.
        if parameter_width_target(*source_type, *target_type) {
            if !exact_cast {
                return Err(IntegerCastChainWitnessError::InvalidWidenEdge {
                    index,
                    source: *source_type,
                    target: *target_type,
                });
            }
        } else {
            let (target_min, target_max) = cast_chain_interval(*target_type).ok_or(
                IntegerCastChainWitnessError::UnsupportedCarrier(*target_type),
            )?;
            interval_min = match (interval_min, target_min) {
                (Some(current_min), Some(next_min)) => Some(current_min.max(next_min)),
                (current_min, next_min) => current_min.or(next_min),
            };
            interval_max = match (interval_max, target_max) {
                (Some(current_max), Some(next_max)) => Some(current_max.min(next_max)),
                (current_max, next_max) => current_max.or(next_max),
            };
        }
        current = next;
        current_type = *target_type;
        carriers.push(*target_type);
        if seen_inline_len < seen_inline.len() {
            seen_inline[seen_inline_len] = next_raw;
            seen_inline_len += 1;
        } else {
            seen_overflow.push(next_raw);
        }
    }
    if current != &witness.target {
        return Err(IntegerCastChainWitnessError::TargetMismatch);
    }

    let surviving_root_interval = match (interval_min, interval_max) {
        (Some(minimum), Some(maximum)) if minimum <= maximum => Some((minimum, maximum)),
        _ => None,
    };

    Ok(CheckedIntegerCastChain {
        root: witness.root.clone(),
        target: witness.target.clone(),
        carriers,
        definition_axioms: witness.definition_axioms.clone(),
        surviving_root_interval,
    })
}

fn cast_chain_interval(integer_type: IntegerType) -> Option<(Option<i128>, Option<i128>)> {
    if let Some((minimum, maximum)) = fixed_native_interval(integer_type) {
        return Some((Some(minimum), Some(maximum)));
    }
    if integer_type.is_unbounded() {
        return Some(match integer_type.sign() {
            semantic_vocabulary::IntegerSign::Signed => (None, None),
            semantic_vocabulary::IntegerSign::Unsigned => (Some(0), None),
        });
    }
    None
}

/// An exact conversion from a fixed native carrier into a parameter
/// width: how a literal lands there. Its bound is only ever carried in
/// the mathematical form, which keeps the root's value.
fn parameter_width_target(source: IntegerType, target: IntegerType) -> bool {
    fixed_native_interval(source).is_some()
        && matches!(
            target.width(),
            Some(semantic_vocabulary::IntegerWidth::Parameter(_))
        )
        && !target.is_address()
        && source.can_exact_cast_to(target)
}

fn partial_cast(source: IntegerType, target: IntegerType) -> bool {
    if parameter_width_target(source, target) {
        return true;
    }
    cast_chain_interval(source).is_some()
        && cast_chain_interval(target).is_some()
        && source != target
        && source.can_exact_cast_to(target)
        && !source.can_widen_to(target)
}

fn strict_widen(source: IntegerType, target: IntegerType) -> bool {
    cast_chain_interval(source).is_some()
        && cast_chain_interval(target).is_some()
        && source != target
        && source.can_widen_to(target)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntegerCastChainWitnessError {
    RootNotInteger,
    UnsupportedCarrier(IntegerType),
    EmptyCastChain,
    NonCanonicalDefinitionOrder,
    UnknownSemanticAxiom(usize),
    MalformedProposition(semantic_vocabulary::PropositionError),
    DefinitionNotEquality(usize),
    DefinitionTargetNotValue(usize),
    DefinitionNotExactCast(usize),
    CastChainMismatch(usize),
    NonPartialCastEdge {
        index: usize,
        source: IntegerType,
        target: IntegerType,
    },
    InvalidWidenEdge {
        index: usize,
        source: IntegerType,
        target: IntegerType,
    },
    CyclicValue(usize),
    TargetMismatch,
}

crate::debug_display!(IntegerCastChainWitnessError);
crate::checked_axiom!(IntegerCastChainWitnessError);

impl std::error::Error for IntegerCastChainWitnessError {}

pub fn check_integer_cast_bound_conversion(
    chain: &CheckedIntegerCastChain,
    root_bound: &Proposition,
    conclusion: &Proposition,
) -> Result<(), IntegerCastBoundConversionError> {
    fn embedded_value(term: &ScalarTerm) -> Option<IntegerMathTerm> {
        let ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(source_type),
        } = term
        else {
            return None;
        };
        Some(IntegerMathTerm::MathValue {
            source_type: *source_type,
            value: *id,
        })
    }
    let mathematical_root = match crate::lift_fixed_integer_relation(root_bound) {
        Some(lifted) => std::borrow::Cow::Owned(lifted),
        None => std::borrow::Cow::Borrowed(root_bound),
    };
    let mathematical_conclusion = match crate::lift_fixed_integer_relation(conclusion) {
        Some(lifted) => std::borrow::Cow::Owned(lifted),
        None => std::borrow::Cow::Borrowed(conclusion),
    };
    if let (
        Some((root_strict, root_left, root_right)),
        Some((target_strict, target_left, target_right)),
    ) = (
        crate::proof::mathematical_order(&mathematical_root),
        crate::proof::mathematical_order(&mathematical_conclusion),
    ) && root_strict == target_strict
    {
        let embedded_root = embedded_value(chain.root());
        let embedded_target = embedded_value(chain.target());
        if (Some(root_left) == embedded_root.as_ref()
            && Some(target_left) == embedded_target.as_ref()
            && root_right == target_right)
            || (Some(root_right) == embedded_root.as_ref()
                && Some(target_right) == embedded_target.as_ref()
                && root_left == target_left)
        {
            return Ok(());
        }
    }
    let Proposition::LessOrEqual(root_left, root_right) = root_bound else {
        return Err(IntegerCastBoundConversionError::RootBoundNotLessOrEqual);
    };
    let (root_literal, root_is_left) = if root_left == chain.root() {
        (root_right, true)
    } else if root_right == chain.root() {
        (root_left, false)
    } else {
        return Err(IntegerCastBoundConversionError::RootBoundMismatch);
    };
    let source_type = chain.carriers()[0];
    let Some(root_value) = fixed_integer_as_i128(root_literal, source_type) else {
        return Err(IntegerCastBoundConversionError::RootBoundNotTypedLiteral);
    };

    let Proposition::LessOrEqual(target_left, target_right) = conclusion else {
        return Err(IntegerCastBoundConversionError::ConclusionNotLessOrEqual);
    };
    let target_literal = if root_is_left {
        if target_left != chain.target() {
            return Err(IntegerCastBoundConversionError::ConclusionTargetMismatch);
        }
        target_right
    } else {
        if target_right != chain.target() {
            return Err(IntegerCastBoundConversionError::ConclusionTargetMismatch);
        }
        target_left
    };
    let target_type = *chain
        .carriers()
        .last()
        .expect("a checked cast chain retains its target carrier");
    let Some(target_value) = fixed_integer_as_i128(target_literal, target_type) else {
        return Err(IntegerCastBoundConversionError::ConclusionNotTypedLiteral);
    };
    if target_value != root_value {
        return Err(IntegerCastBoundConversionError::ConclusionLiteralMismatch);
    }
    Ok(())
}

pub fn integer_cast_truth_bounds(
    chain: &CheckedIntegerCastChain,
) -> Result<Vec<Proposition>, IntegerCastBoundConversionError> {
    let (minimum, maximum) = chain
        .surviving_root_interval()
        .ok_or(IntegerCastBoundConversionError::EmptySurvivingInterval)?;
    let target_type = *chain
        .carriers()
        .last()
        .expect("a checked cast chain retains its target carrier");
    let literal = |value| {
        fixed_integer_term(target_type, value)
            .ok_or(IntegerCastBoundConversionError::ConclusionNotTypedLiteral)
    };
    Ok(vec![
        Proposition::LessOrEqual(literal(minimum)?, chain.target().clone()),
        Proposition::LessOrEqual(chain.target().clone(), literal(maximum)?),
    ])
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntegerCastBoundConversionError {
    RootBoundNotLessOrEqual,
    RootBoundMismatch,
    RootBoundNotTypedLiteral,
    ConclusionNotLessOrEqual,
    ConclusionTargetMismatch,
    ConclusionNotTypedLiteral,
    ConclusionLiteralMismatch,
    EmptySurvivingInterval,
}

crate::debug_display!(IntegerCastBoundConversionError);

impl std::error::Error for IntegerCastBoundConversionError {}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod expression_roots;
