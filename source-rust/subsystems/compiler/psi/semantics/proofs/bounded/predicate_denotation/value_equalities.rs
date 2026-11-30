use semantic_vocabulary::{IntegerMathTerm, Proposition, ScalarTerm, ScalarType};

use super::{Budget, PredicateDenotationError};

pub(super) struct ValueEqualities<'input> {
    definitions: Vec<(&'input ScalarTerm, &'input ScalarTerm)>,
}

pub(super) fn is_definition_subject(term: &ScalarTerm) -> bool {
    matches!(
        term,
        ScalarTerm::Value { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
    )
}

impl<'input> ValueEqualities<'input> {
    pub(super) fn from_semantic_axioms(
        axioms: impl IntoIterator<Item = &'input Proposition>,
    ) -> Self {
        let mut definitions = Vec::new();
        for axiom in axioms {
            let Some((left, right)) = axiom.as_equal() else {
                continue;
            };
            if !is_definition_subject(left) {
                continue;
            }
            if left != right && !definitions.iter().any(|(subject, _)| *subject == left) {
                definitions.push((left, right));
            }
        }
        Self { definitions }
    }

    pub(super) fn proposition(
        &self,
        original: &Proposition,
        budget: &mut Budget,
        depth: usize,
    ) -> Result<Proposition, PredicateDenotationError> {
        budget.proposition(original, depth)?;
        let mut transported = original.clone();
        let mathematical_equality = matches!(original, Proposition::IntegerMathEqual(..));
        match &mut transported {
            semantic_vocabulary::ordered_comparison_operands!(left, right) => {
                *left = self.scalar(left, budget, depth + 1, &mut Vec::new())?;
                *right = self.scalar(right, budget, depth + 1, &mut Vec::new())?;
            }
            Proposition::ScalarIeeeFloatComparison {
                kind, left, right, ..
            } => {
                *left = self.scalar(left, budget, depth + 1, &mut Vec::new())?;
                *right = self.scalar(right, budget, depth + 1, &mut Vec::new())?;
                if kind.is_symmetric() && left > right {
                    std::mem::swap(left, right);
                }
            }
            Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
                for child in children {
                    *child = self.proposition(child, budget, depth + 1)?;
                }
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                **premise = self.proposition(premise, budget, depth + 1)?;
                **conclusion = self.proposition(conclusion, budget, depth + 1)?;
            }
            semantic_vocabulary::integer_math_comparison_operands!(left, right) => {
                *left = self.mathematical(left, budget, depth + 1)?;
                *right = self.mathematical(right, budget, depth + 1)?;
                // Expanding a value into its exact expression can reverse
                // equality's canonical operand order. Restore that order
                // before validating the substituted proposition.
                if mathematical_equality && left > right {
                    std::mem::swap(left, right);
                }
            }
            Proposition::FloatIntegerConversion(clause) => {
                clause.source = self.scalar(&clause.source, budget, depth + 1, &mut Vec::new())?;
                clause.result = self.scalar(&clause.result, budget, depth + 1, &mut Vec::new())?;
            }
            Proposition::IeeeFloatIntegerExact { source, .. }
            | Proposition::IntegerIeeeFloatExact { source, .. } => {
                *source = self.scalar(source, budget, depth + 1, &mut Vec::new())?;
            }
            Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
                *clause = clause.map_float_sources(|source| {
                    self.scalar(source, budget, depth + 1, &mut Vec::new())
                })?;
            }
            Proposition::DeclarationIdentity(clause) => {
                for value in &mut clause.values {
                    if let semantic_vocabulary::ClauseOperand::Scalar(term) = &mut value.operand {
                        *term = self.scalar(term, budget, depth + 1, &mut Vec::new())?;
                    }
                }
            }
            Proposition::IsMere(inner)
            | Proposition::Squash(inner)
            | Proposition::Boxed(inner)
            | Proposition::Universal { body: inner, .. } => {
                **inner = self.proposition(inner, budget, depth + 1)?;
            }
            Proposition::IeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::ContentConservation(_)
            | Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_) => {}
        }
        Ok(transported)
    }

    fn mathematical(
        &self,
        original: &IntegerMathTerm,
        budget: &mut Budget,
        depth: usize,
    ) -> Result<IntegerMathTerm, PredicateDenotationError> {
        budget.step(depth)?;
        Ok(match original {
            IntegerMathTerm::Embed(operand) => {
                let scalar = self.scalar(operand, budget, depth + 1, &mut Vec::new())?;
                if scalar.scalar_type() != operand.scalar_type() {
                    return Err(PredicateDenotationError::InvalidValueEquality);
                }
                crate::proof::integer_math_normalization::lift_exact_integer_term(&scalar)
                    .or_else(|| IntegerMathTerm::embed(scalar))
                    .ok_or(PredicateDenotationError::InvalidValueEquality)?
            }
            IntegerMathTerm::MathValue { source_type, value } => {
                let scalar = self.scalar(
                    &ScalarTerm::value(*value, ScalarType::Integer(*source_type)),
                    budget,
                    depth + 1,
                    &mut Vec::new(),
                )?;
                if scalar.scalar_type() != ScalarType::Integer(*source_type) {
                    return Err(PredicateDenotationError::InvalidValueEquality);
                }
                crate::proof::integer_math_normalization::lift_exact_integer_term(&scalar)
                    .or_else(|| IntegerMathTerm::embed(scalar))
                    .ok_or(PredicateDenotationError::InvalidValueEquality)?
            }
            IntegerMathTerm::IntegerLiteral(_) => original.clone(),
            IntegerMathTerm::Add(left, right) => IntegerMathTerm::Add(
                Box::new(self.mathematical(left, budget, depth + 1)?),
                Box::new(self.mathematical(right, budget, depth + 1)?),
            ),
            IntegerMathTerm::Subtract(left, right) => IntegerMathTerm::Subtract(
                Box::new(self.mathematical(left, budget, depth + 1)?),
                Box::new(self.mathematical(right, budget, depth + 1)?),
            ),
            IntegerMathTerm::Multiply(left, right) => IntegerMathTerm::Multiply(
                Box::new(self.mathematical(left, budget, depth + 1)?),
                Box::new(self.mathematical(right, budget, depth + 1)?),
            ),
            IntegerMathTerm::ShiftLeft { value, count } => IntegerMathTerm::ShiftLeft {
                value: Box::new(self.mathematical(value, budget, depth + 1)?),
                count: Box::new(self.mathematical(count, budget, depth + 1)?),
            },
        })
    }

    fn scalar(
        &self,
        original: &ScalarTerm,
        budget: &mut Budget,
        depth: usize,
        active: &mut Vec<usize>,
    ) -> Result<ScalarTerm, PredicateDenotationError> {
        budget.scalar(original, depth)?;
        if let Some((position, (_, definition))) = self
            .definitions
            .iter()
            .enumerate()
            .find(|(_, (subject, _))| *subject == original)
        {
            if active.contains(&position) {
                return Err(PredicateDenotationError::CyclicValueEquality);
            }
            active.push(position);
            let result = self.scalar(definition, budget, depth + 1, active)?;
            active.pop();
            return Ok(result);
        }
        let mut transported = original.clone();
        match &mut transported {
            ScalarTerm::StructuralRead { .. } => {
                for operand in transported.operands_mut() {
                    *operand = self.scalar(operand, budget, depth + 1, active)?;
                }
            }
            super::scalar_term_unary_operand!(operand) => {
                **operand = self.scalar(operand, budget, depth + 1, active)?;
            }
            super::scalar_term_binary_operands!(left, right) => {
                **left = self.scalar(left, budget, depth + 1, active)?;
                **right = self.scalar(right, budget, depth + 1, active)?;
            }
            ScalarTerm::DeclarationApplication { .. } => {
                return Err("a declaration application requires its mathematical signature".into());
            }
            ScalarTerm::Application { .. }
            | ScalarTerm::Value { .. }
            | semantic_vocabulary::scalar_term_predicate_quint_pattern!(..)
            | ScalarTerm::Boolean(_)
            | semantic_vocabulary::scalar_integer_literal!()
            | ScalarTerm::IeeeFloatLiteral(_) => {}
        }
        Ok(transported)
    }
}
