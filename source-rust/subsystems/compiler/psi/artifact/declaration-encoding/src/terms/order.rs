//! Check the order of clauses and operands in encoded propositions.

// Support validator that enforces canonical operand order, flat conjunctions
// and disjunctions, and strictly increasing clause order using checking-identity
// byte keys.

use crate::CodecError;
use crate::terms::proposition::encode_proposition;
use crate::terms::scalar::encode_scalar_term;
use crate::wire::Writer;
use semantic_vocabulary::Proposition;

/// Reusable checking-identity byte buffers shared across canonical ordering checks.
pub struct CanonicalOrderScratch {
    left: Writer,
    right: Writer,
}

impl Default for CanonicalOrderScratch {
    fn default() -> Self {
        Self {
            left: Writer::checking_identity(),
            right: Writer::checking_identity(),
        }
    }
}

pub fn validate_canonical_proposition(proposition: &Proposition) -> Result<(), CodecError> {
    let mut scratch = None;
    validate_canonical_proposition_with_scratch(proposition, &mut scratch)
}

pub fn validate_canonical_proposition_with_order_scratch(
    proposition: &Proposition,
    scratch: &mut CanonicalOrderScratch,
) -> Result<(), CodecError> {
    let mut pair = Some((
        std::mem::take(&mut scratch.left),
        std::mem::take(&mut scratch.right),
    ));
    let result = validate_canonical_proposition_with_scratch(proposition, &mut pair);
    if let Some((left, right)) = pair {
        scratch.left = left;
        scratch.right = right;
    }
    result
}

pub fn canonical_propositions_strictly_increase_with_order_scratch(
    propositions: &[Proposition],
    scratch: &mut CanonicalOrderScratch,
) -> Result<bool, CodecError> {
    canonical_propositions_strictly_increase_with_scratch(
        propositions,
        &mut scratch.left,
        &mut scratch.right,
    )
}

pub(crate) fn validate_canonical_proposition_with_scratch(
    proposition: &Proposition,
    scratch: &mut Option<(Writer, Writer)>,
) -> Result<(), CodecError> {
    // Explicit worklist avoids host-stack overflow on deeply nested propositions;
    // `scratch` reuses two `checking_identity` writers so symbolic widths stay
    // comparable without allocating per equality or clause pair.
    enum Step<'a> {
        Validate(&'a Proposition),
        StrictlyIncreasing(&'a [Proposition], &'static str),
    }
    let mut current = Some(Step::Validate(proposition));
    let mut pending: Vec<Step<'_>> = Vec::new();
    while let Some(step) = current.take().or_else(|| pending.pop()) {
        match step {
            Step::Validate(proposition) => match proposition {
                Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. } => {
                    proposition
                        .validate()
                        .map_err(CodecError::MalformedProposition)?;
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_) => {}
                Proposition::Equal(left, right) => {
                    let (left_writer, right_writer) = scratch.get_or_insert_with(|| {
                        (Writer::checking_identity(), Writer::checking_identity())
                    });
                    left_writer.clear();
                    encode_scalar_term(left_writer, left)?;
                    right_writer.clear();
                    encode_scalar_term(right_writer, right)?;
                    if left_writer.as_bytes() > right_writer.as_bytes() {
                        return Err(CodecError::NonCanonicalOrder("equality operands"));
                    }
                }
                Proposition::LessThan(_, _) | Proposition::LessOrEqual(_, _) => {}
                Proposition::IntegerMathEqual(left, right) => {
                    if left > right {
                        return Err(CodecError::NonCanonicalOrder(
                            "mathematical integer equality operands",
                        ));
                    }
                }
                Proposition::IntegerMathLessThan(_, _)
                | Proposition::IntegerMathLessOrEqual(_, _) => {}
                Proposition::IeeeFloatComparison {
                    kind, left, right, ..
                } => {
                    if kind.is_symmetric() && left > right {
                        return Err(CodecError::NonCanonicalOrder("IEEE equality operands"));
                    }
                }
                Proposition::ScalarIeeeFloatComparison {
                    kind, left, right, ..
                } => {
                    if kind.is_symmetric() && left > right {
                        return Err(CodecError::NonCanonicalOrder(
                            "scalar IEEE equality operands",
                        ));
                    }
                }
                Proposition::StructuralCaseMembership { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {}
                Proposition::DeclarationIdentity(clause) => clause
                    .validate()
                    .map_err(CodecError::MalformedProposition)?,
                Proposition::IsMere(inner)
                | Proposition::Squash(inner)
                | Proposition::Boxed(inner)
                | Proposition::Universal { body: inner, .. } => {
                    current = Some(Step::Validate(inner));
                }
                Proposition::Conjunction(conjuncts) => {
                    if conjuncts
                        .iter()
                        .any(|conjunct| matches!(conjunct, Proposition::Conjunction(_)))
                    {
                        return Err(CodecError::NestedConjunction);
                    }
                    if conjuncts.len() > 1 {
                        pending.push(Step::StrictlyIncreasing(
                            conjuncts,
                            "conjunction propositions",
                        ));
                    }
                    if let Some((first, rest)) = conjuncts.split_first() {
                        for conjunct in rest.iter().rev() {
                            pending.push(Step::Validate(conjunct));
                        }
                        current = Some(Step::Validate(first));
                    }
                }
                Proposition::Disjunction(disjuncts) => {
                    if disjuncts
                        .iter()
                        .any(|disjunct| matches!(disjunct, Proposition::Disjunction(_)))
                    {
                        return Err(CodecError::NestedDisjunction);
                    }
                    if disjuncts.len() > 1 {
                        pending.push(Step::StrictlyIncreasing(
                            disjuncts,
                            "disjunction propositions",
                        ));
                    }
                    if let Some((first, rest)) = disjuncts.split_first() {
                        for disjunct in rest.iter().rev() {
                            pending.push(Step::Validate(disjunct));
                        }
                        current = Some(Step::Validate(first));
                    }
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    pending.push(Step::Validate(conclusion));
                    current = Some(Step::Validate(premise));
                }
                Proposition::ContentConservation(_) => {}
            },
            Step::StrictlyIncreasing(propositions, order_label) => {
                let (previous, current_writer) = scratch.get_or_insert_with(|| {
                    (Writer::checking_identity(), Writer::checking_identity())
                });
                if !canonical_propositions_strictly_increase_with_scratch(
                    propositions,
                    previous,
                    current_writer,
                )? {
                    return Err(CodecError::NonCanonicalOrder(order_label));
                }
            }
        }
    }
    Ok(())
}

fn canonical_propositions_strictly_increase_with_scratch(
    propositions: &[Proposition],
    previous: &mut Writer,
    current: &mut Writer,
) -> Result<bool, CodecError> {
    let Some((first, rest)) = propositions.split_first() else {
        return Ok(true);
    };
    if rest.is_empty() {
        return Ok(true);
    }
    previous.clear();
    encode_proposition(previous, first)?;
    for proposition in rest {
        current.clear();
        encode_proposition(current, proposition)?;
        if previous.as_bytes() >= current.as_bytes() {
            return Ok(false);
        }
        std::mem::swap(previous, current);
    }
    Ok(true)
}

pub fn canonical_propositions_strictly_increase(
    propositions: &[Proposition],
) -> Result<bool, CodecError> {
    if propositions.len() < 2 {
        return Ok(true);
    }
    let mut previous = Writer::checking_identity();
    let mut current = Writer::checking_identity();
    canonical_propositions_strictly_increase_with_scratch(propositions, &mut previous, &mut current)
}
