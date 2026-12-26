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
/// Buffers are allocated lazily on the first equality or multi-clause comparison.
#[derive(Default)]
pub struct CanonicalOrderScratch {
    writers: Option<(Writer, Writer)>,
}

impl CanonicalOrderScratch {
    fn writers(&mut self) -> (&mut Writer, &mut Writer) {
        let (left, right) = self
            .writers
            .get_or_insert_with(|| (Writer::checking_identity(), Writer::checking_identity()));
        (left, right)
    }

    pub fn validate_proposition(&mut self, proposition: &Proposition) -> Result<(), CodecError> {
        // Explicit worklist avoids host-stack overflow on deeply nested propositions;
        // `self` reuses two `checking_identity` writers so symbolic widths stay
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
                        let (left_writer, right_writer) = self.writers();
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
                    if !self.propositions_strictly_increase(propositions)? {
                        return Err(CodecError::NonCanonicalOrder(order_label));
                    }
                }
            }
        }
        Ok(())
    }

    pub fn propositions_strictly_increase(
        &mut self,
        propositions: &[Proposition],
    ) -> Result<bool, CodecError> {
        let Some((first, rest)) = propositions.split_first() else {
            return Ok(true);
        };
        if rest.is_empty() {
            return Ok(true);
        }
        let (previous, current) = self.writers();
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
}

pub fn validate_canonical_proposition(proposition: &Proposition) -> Result<(), CodecError> {
    CanonicalOrderScratch::default().validate_proposition(proposition)
}
