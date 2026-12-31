// Charges the full syntactic shape and bit-width of predicates against a shared
// traversal budget before evaluation.

use semantic_vocabulary::{
    ContentTerm, IntegerMathTerm, Proposition, ScalarTerm, scalar_term_predicate_quint_pattern,
};

/// One traversal budget shared by a group of predicates and any intermediate terms.
#[derive(Clone, Copy)]
pub struct PredicateBudget {
    remaining: usize, // Decremented monotonically from `NODE_LIMIT` (4096); never reset mid-group.
}

const NODE_LIMIT: usize = 4096;
/// Fixed-width integers up to `u4096` produce 4096-bit values, 4097-bit wrap
/// moduli (`2^4096`), and 4098-bit step intermediates (`2 * 2^4096`) during
/// closed wrap-range proofs.
const MAX_LITERAL_BITS: usize = 4104;

impl PredicateBudget {
    /// Returns whether a binary literal of `bits` bits fits within the bounded
    /// denotation literal limit (covering all fixed widths up to 4096 bits plus
    /// wrap-range modulus/quotient-step headroom).
    pub fn admits_literal_bits(bits: usize) -> bool {
        bits <= MAX_LITERAL_BITS
    }
}

impl Default for PredicateBudget {
    fn default() -> Self {
        Self {
            remaining: NODE_LIMIT,
        }
    }
}

impl PredicateBudget {
    #[inline]
    pub fn step(&mut self, depth: usize) -> Result<(), PredicateSizeLimit> {
        // Bound recursion depth independently of total node count so deeply nested
        // chains cannot blow the host stack before exhausting `remaining`.
        if depth >= 64 {
            return Err(PredicateSizeLimit);
        }
        self.count(1)
    }

    // Charge the exact work already spent by `checked` so callers can compose
    // pre-validated predicate groups without re-walking them.
    #[inline]
    pub fn include(&mut self, checked: &Self) -> Result<(), PredicateSizeLimit> {
        self.count(NODE_LIMIT - checked.remaining)
    }

    #[inline]
    fn count(&mut self, count: usize) -> Result<(), PredicateSizeLimit> {
        self.remaining = self
            .remaining
            .checked_sub(count)
            .ok_or(PredicateSizeLimit)?;
        Ok(())
    }

    #[inline]
    fn charge_scalar_leaf_or_walk(
        &mut self,
        value: &ScalarTerm,
        depth: usize,
    ) -> Result<(), PredicateSizeLimit> {
        if matches!(
            value,
            ScalarTerm::Application { .. }
                | ScalarTerm::Value { .. }
                | ScalarTerm::Boolean(_)
                | ScalarTerm::Integer { .. }
                | ScalarTerm::IeeeFloatLiteral(_)
        ) {
            self.step(depth)
        } else {
            self.scalar(value, depth)
        }
    }

    pub fn proposition(
        &mut self,
        value: &Proposition,
        depth: usize,
    ) -> Result<(), PredicateSizeLimit> {
        self.step(depth)?;
        match value {
            semantic_vocabulary::scalar_comparison_operands!(left, right) => {
                self.charge_scalar_leaf_or_walk(left, depth + 1)?;
                self.charge_scalar_leaf_or_walk(right, depth + 1)?;
            }
            semantic_vocabulary::integer_math_comparison_operands!(left, right) => {
                self.mathematical(left, depth + 1)?;
                self.mathematical(right, depth + 1)?;
            }
            Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
                for child in children {
                    self.proposition(child, depth + 1)?;
                }
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                self.proposition(premise, depth + 1)?;
                self.proposition(conclusion, depth + 1)?;
            }
            Proposition::IeeeFloatComparison { left, right, .. } => {
                self.count(left.path().len())?;
                self.count(right.path().len())?;
            }
            Proposition::StructuralCaseMembership { subject, .. } => {
                self.count(subject.path().len())?
            }
            Proposition::DeclarationIdentity(clause) => {
                self.count(clause.values.len())?;
                for value in &clause.values {
                    match &value.operand {
                        semantic_vocabulary::ClauseOperand::Scalar(term) => {
                            self.scalar(term, depth + 1)?
                        }
                        semantic_vocabulary::ClauseOperand::Application { arguments, .. }
                        | semantic_vocabulary::ClauseOperand::MathematicalApplication {
                            arguments,
                            ..
                        }
                        | semantic_vocabulary::ClauseOperand::Construction { arguments, .. } => {
                            self.count(arguments.len())?
                        }
                        semantic_vocabulary::ClauseOperand::CaseTest { .. } => self.count(1)?,
                        semantic_vocabulary::ClauseOperand::ProjectedInput(subject) => {
                            self.count(subject.path.len())?;
                            for index in subject.indices() {
                                self.scalar(index, depth + 1)?;
                            }
                        }
                        semantic_vocabulary::ClauseOperand::Input(subject) => {
                            self.count(subject.path().len())?
                        }
                        semantic_vocabulary::ClauseOperand::Formal(_) => {}
                        semantic_vocabulary::ClauseOperand::FloatMeaning(
                            semantic_vocabulary::FloatMeaningClauseValue::Projection {
                                source, ..
                            },
                        ) => self.scalar(source, depth + 1)?,
                        semantic_vocabulary::ClauseOperand::FloatMeaning(
                            semantic_vocabulary::FloatMeaningClauseValue::Application {
                                operands,
                                ..
                            },
                        ) => {
                            self.count(operands.len())?;
                            for operand in operands {
                                if let semantic_vocabulary::FloatMeaningClauseOperand::Integer(
                                    source,
                                ) = operand
                                {
                                    self.scalar(source, depth + 1)?;
                                }
                            }
                        }
                        semantic_vocabulary::ClauseOperand::ByteContents(contents) => {
                            match contents {
                                semantic_vocabulary::ByteContentsClauseValue::Observation {
                                    path,
                                    ..
                                } => {
                                    self.count(path.len())?;
                                    for index in contents.indices() {
                                        self.scalar(index, depth + 1)?;
                                    }
                                }
                                semantic_vocabulary::ByteContentsClauseValue::Literal(bytes) => {
                                    self.count(bytes.len())?;
                                }
                            }
                        }
                    }
                }
            }
            Proposition::FloatIntegerConversion(clause) => {
                self.scalar(&clause.source, depth + 1)?;
                self.scalar(&clause.result, depth + 1)?;
            }
            Proposition::IeeeFloatIntegerExact { source, .. }
            | Proposition::IntegerIeeeFloatExact { source, .. } => {
                self.scalar(source, depth + 1)?
            }
            Proposition::ContentConservation(value) => {
                self.content(value.left(), depth + 1)?;
                self.content(value.right(), depth + 1)?;
            }
            Proposition::IsMere(inner)
            | Proposition::Squash(inner)
            | Proposition::Boxed(inner)
            | Proposition::Universal { body: inner, .. } => self.proposition(inner, depth + 1)?,
            Proposition::PortWritten { port, byte } => {
                self.scalar(port, depth + 1)?;
                self.scalar(byte, depth + 1)?;
            }
            Proposition::ModelSpecificWritten { index, value } => {
                self.scalar(index, depth + 1)?;
                self.scalar(value, depth + 1)?;
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_) => {}
        }
        Ok(())
    }

    fn content(&mut self, value: &ContentTerm, depth: usize) -> Result<(), PredicateSizeLimit> {
        self.step(depth)?;
        match value {
            ContentTerm::Projection { subject, .. } => self.count(subject.segments.len())?,
            ContentTerm::Separate(children) => {
                for child in children {
                    self.content(child, depth + 1)?;
                }
            }
        }
        Ok(())
    }

    fn mathematical(
        &mut self,
        value: &IntegerMathTerm,
        depth: usize,
    ) -> Result<(), PredicateSizeLimit> {
        self.step(depth)?;
        match value {
            IntegerMathTerm::MathValue { .. } | IntegerMathTerm::IntegerLiteral(_) => Ok(()),
            IntegerMathTerm::Embed(term) => self.scalar(term, depth + 1),
            IntegerMathTerm::Add(left, right)
            | IntegerMathTerm::Subtract(left, right)
            | IntegerMathTerm::Multiply(left, right)
            | IntegerMathTerm::Quotient(left, right)
            | IntegerMathTerm::Remainder(left, right)
            | IntegerMathTerm::ShiftLeft {
                value: left,
                count: right,
            } => {
                self.mathematical(left, depth + 1)?;
                self.mathematical(right, depth + 1)
            }
        }
    }

    pub fn scalar(&mut self, value: &ScalarTerm, depth: usize) -> Result<(), PredicateSizeLimit> {
        self.step(depth)?;
        match value {
            // The kernel forms one binary numeral constructor per magnitude bit.
            ScalarTerm::WideInteger { value, .. } => self.count(value.bit_length())?,
            ScalarTerm::DeclarationApplication { arguments, .. } => {
                for argument in arguments {
                    self.scalar(argument, depth + 1)?;
                }
            }
            ScalarTerm::Application { .. }
            | ScalarTerm::Value { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::Integer { .. }
            | ScalarTerm::IeeeFloatLiteral(_) => {}
            ScalarTerm::StructuralRead { path, .. } => {
                self.count(path.len())?;
                for segment in path {
                    if let semantic_vocabulary::ScalarReadProjection::Index(operand) = segment {
                        self.scalar(operand, depth + 1)?;
                    }
                }
            }
            scalar_term_predicate_quint_pattern!(path, ..) => self.count(path.len())?,
            semantic_vocabulary::scalar_term_unary_operand!(operand) => {
                self.charge_scalar_leaf_or_walk(operand, depth + 1)?
            }
            semantic_vocabulary::scalar_term_binary_operands!(left, right) => {
                self.charge_scalar_leaf_or_walk(left, depth + 1)?;
                self.charge_scalar_leaf_or_walk(right, depth + 1)?;
            }
        }
        Ok(())
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PredicateSizeLimit;

impl std::fmt::Display for PredicateSizeLimit {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("predicate evaluation resource limit exceeded")
    }
}

impl std::error::Error for PredicateSizeLimit {}

pub fn check_predicate_evaluation_size<'input>(
    propositions: impl IntoIterator<Item = &'input Proposition>,
) -> Result<(), PredicateSizeLimit> {
    let mut budget = PredicateBudget::default();
    for proposition in propositions {
        budget.proposition(proposition, 0)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literal_bit_budget_admits_u4096_wrap_modulus_and_refuses_oversized_literals() {
        assert!(PredicateBudget::admits_literal_bits(4096));
        assert!(PredicateBudget::admits_literal_bits(4097));
        assert!(PredicateBudget::admits_literal_bits(MAX_LITERAL_BITS));
        assert!(!PredicateBudget::admits_literal_bits(MAX_LITERAL_BITS + 1));
    }
}
