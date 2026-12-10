//! Check the order of clauses and operands in encoded propositions.
use crate::CodecError;
use crate::terms::proposition::encode_proposition;
use crate::terms::scalar::canonical_scalar_term_order_key;
use crate::wire::Writer;
use semantic_vocabulary::Proposition;

pub fn validate_canonical_proposition(proposition: &Proposition) -> Result<(), CodecError> {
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
                Proposition::Truth | Proposition::Falsehood | Proposition::Atom(_) => {}
                Proposition::Equal(left, right) => {
                    if canonical_scalar_term_order_key(left)?
                        > canonical_scalar_term_order_key(right)?
                    {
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
                if !canonical_propositions_strictly_increase(propositions)? {
                    return Err(CodecError::NonCanonicalOrder(order_label));
                }
            }
        }
    }
    Ok(())
}

pub fn canonical_propositions_strictly_increase(
    propositions: &[Proposition],
) -> Result<bool, CodecError> {
    let Some((first, rest)) = propositions.split_first() else {
        return Ok(true);
    };
    if rest.is_empty() {
        return Ok(true);
    }
    let mut previous = Writer::checking_identity();
    encode_proposition(&mut previous, first)?;
    let mut current = Writer::checking_identity();
    for proposition in rest {
        current.clear();
        encode_proposition(&mut current, proposition)?;
        if previous.as_bytes() >= current.as_bytes() {
            return Ok(false);
        }
        std::mem::swap(&mut previous, &mut current);
    }
    Ok(true)
}
