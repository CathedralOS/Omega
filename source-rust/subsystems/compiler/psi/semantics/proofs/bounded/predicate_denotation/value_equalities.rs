use semantic_vocabulary::{IntegerMathTerm, Proposition, ScalarTerm, ScalarType, ValueId};

use super::{Budget, PredicateDenotationError};

pub(super) struct ValueEqualities<'input> {
    definitions: Vec<(&'input ScalarTerm, &'input ScalarTerm)>,
    value_defs: Vec<(ValueId, usize)>,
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
        let mut definitions: Vec<(&'input ScalarTerm, &'input ScalarTerm)> = Vec::new();
        let mut value_defs: Vec<(ValueId, usize)> = Vec::new();
        for axiom in axioms {
            let Some((left, right)) = axiom.as_equal() else {
                continue;
            };
            if !is_definition_subject(left) {
                continue;
            }
            if left == right {
                continue;
            }
            if let ScalarTerm::Value { id, .. } = *left {
                if value_defs
                    .iter()
                    .any(|&(seen_id, pos)| seen_id == id && definitions[pos].0 == left)
                {
                    continue;
                }
                let pos = definitions.len();
                definitions.push((left, right));
                value_defs.push((id, pos));
            } else if !definitions.iter().any(|(subject, _)| *subject == left) {
                definitions.push((left, right));
            }
        }
        value_defs.sort_unstable();
        Self {
            definitions,
            value_defs,
        }
    }

    fn lookup(&self, original: &ScalarTerm) -> Option<(usize, &'input ScalarTerm)> {
        if let ScalarTerm::Value { id, .. } = *original {
            let start = self.value_defs.partition_point(|&(seen, _)| seen < id);
            for &(seen, pos) in &self.value_defs[start..] {
                if seen != id {
                    break;
                }
                if self.definitions[pos].0 == original {
                    return Some((pos, self.definitions[pos].1));
                }
            }
            return None;
        }
        if !is_definition_subject(original) {
            return None;
        }
        self.definitions
            .iter()
            .enumerate()
            .find(|(_, (subject, _))| *subject == original)
            .map(|(pos, (_, def))| (pos, *def))
    }

    pub(super) fn proposition_with_changed(
        &self,
        original: &Proposition,
        budget: &mut Budget,
        depth: usize,
    ) -> Result<(Proposition, bool), PredicateDenotationError> {
        let mut transported = original.clone();
        let mut active = Vec::new();
        let changed = self.proposition_in_place(&mut transported, budget, depth, &mut active)?;
        Ok((transported, changed))
    }

    fn proposition_in_place(
        &self,
        transported: &mut Proposition,
        budget: &mut Budget,
        depth: usize,
        active: &mut Vec<usize>,
    ) -> Result<bool, PredicateDenotationError> {
        budget.proposition(transported, depth)?;
        let mathematical_equality = matches!(transported, Proposition::IntegerMathEqual(..));
        let mut changed = false;
        match transported {
            semantic_vocabulary::ordered_comparison_operands!(left, right) => {
                changed |= self.scalar_in_place(left, budget, depth + 1, active)?;
                changed |= self.scalar_in_place(right, budget, depth + 1, active)?;
            }
            Proposition::ScalarIeeeFloatComparison {
                kind, left, right, ..
            } => {
                changed |= self.scalar_in_place(left, budget, depth + 1, active)?;
                changed |= self.scalar_in_place(right, budget, depth + 1, active)?;
                if kind.is_symmetric() && left > right {
                    std::mem::swap(left, right);
                    changed = true;
                }
            }
            Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
                for child in children {
                    changed |= self.proposition_in_place(child, budget, depth + 1, active)?;
                }
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                changed |= self.proposition_in_place(premise, budget, depth + 1, active)?;
                changed |= self.proposition_in_place(conclusion, budget, depth + 1, active)?;
            }
            semantic_vocabulary::integer_math_comparison_operands!(left, right) => {
                let (new_left, lc) = self.mathematical(left, budget, depth + 1, active)?;
                let (new_right, rc) = self.mathematical(right, budget, depth + 1, active)?;
                if lc {
                    *left = new_left;
                    changed = true;
                }
                if rc {
                    *right = new_right;
                    changed = true;
                }
                // Expanding a value into its exact expression can reverse
                // equality's canonical operand order. Restore that order
                // before validating the substituted proposition.
                if mathematical_equality && left > right {
                    std::mem::swap(left, right);
                    changed = true;
                }
            }
            Proposition::FloatIntegerConversion(clause) => {
                changed |= self.scalar_in_place(&mut clause.source, budget, depth + 1, active)?;
                changed |= self.scalar_in_place(&mut clause.result, budget, depth + 1, active)?;
            }
            Proposition::IeeeFloatIntegerExact { source, .. }
            | Proposition::IntegerIeeeFloatExact { source, .. } => {
                changed |= self.scalar_in_place(source, budget, depth + 1, active)?;
            }
            Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
                let mut any = false;
                let mapped = clause.map_float_sources(|source| {
                    let mut owned = source.clone();
                    let c = self.scalar_in_place(&mut owned, budget, depth + 1, active)?;
                    any |= c;
                    Ok::<_, PredicateDenotationError>(owned)
                })?;
                if any {
                    *clause = mapped;
                    changed = true;
                }
            }
            Proposition::DeclarationIdentity(clause) => {
                for value in &mut clause.values {
                    if let semantic_vocabulary::ClauseOperand::Scalar(term) = &mut value.operand {
                        changed |= self.scalar_in_place(term, budget, depth + 1, active)?;
                    }
                }
            }
            Proposition::IsMere(inner)
            | Proposition::Squash(inner)
            | Proposition::Boxed(inner)
            | Proposition::Universal { body: inner, .. } => {
                changed |= self.proposition_in_place(inner, budget, depth + 1, active)?;
            }
            Proposition::PortWritten { port, byte } => {
                changed |= self.scalar_in_place(port, budget, depth + 1, active)?;
                changed |= self.scalar_in_place(byte, budget, depth + 1, active)?;
            }
            Proposition::ModelSpecificWritten { index, value } => {
                changed |= self.scalar_in_place(index, budget, depth + 1, active)?;
                changed |= self.scalar_in_place(value, budget, depth + 1, active)?;
            }
            Proposition::IeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::ContentConservation(_)
            | Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_) => {}
        }
        Ok(changed)
    }

    fn mathematical(
        &self,
        original: &IntegerMathTerm,
        budget: &mut Budget,
        depth: usize,
        active: &mut Vec<usize>,
    ) -> Result<(IntegerMathTerm, bool), PredicateDenotationError> {
        budget.step(depth)?;
        Ok(match original {
            IntegerMathTerm::Embed(operand) => {
                let mut scalar = (**operand).clone();
                let changed = self.scalar_in_place(&mut scalar, budget, depth + 1, active)?;
                if scalar.scalar_type() != operand.scalar_type() {
                    return Err(PredicateDenotationError::InvalidValueEquality);
                }
                let term =
                    crate::proof::integer_math_normalization::lift_exact_integer_term(&scalar)
                        .or_else(|| IntegerMathTerm::embed(scalar))
                        .ok_or(PredicateDenotationError::InvalidValueEquality)?;
                let any = changed || &term != original;
                (term, any)
            }
            IntegerMathTerm::MathValue { source_type, value } => {
                let mut scalar = ScalarTerm::value(*value, ScalarType::Integer(*source_type));
                let changed = self.scalar_in_place(&mut scalar, budget, depth + 1, active)?;
                if scalar.scalar_type() != ScalarType::Integer(*source_type) {
                    return Err(PredicateDenotationError::InvalidValueEquality);
                }
                let term =
                    crate::proof::integer_math_normalization::lift_exact_integer_term_with_applications(
                        &scalar,
                    )
                    .or_else(|| IntegerMathTerm::embed(scalar))
                    .ok_or(PredicateDenotationError::InvalidValueEquality)?;
                let any = changed || &term != original;
                (term, any)
            }
            IntegerMathTerm::IntegerLiteral(_) => (original.clone(), false),
            IntegerMathTerm::Add(left, right) => {
                let (l, lc) = self.mathematical(left, budget, depth + 1, active)?;
                let (r, rc) = self.mathematical(right, budget, depth + 1, active)?;
                (IntegerMathTerm::Add(Box::new(l), Box::new(r)), lc || rc)
            }
            IntegerMathTerm::Subtract(left, right) => {
                let (l, lc) = self.mathematical(left, budget, depth + 1, active)?;
                let (r, rc) = self.mathematical(right, budget, depth + 1, active)?;
                (
                    IntegerMathTerm::Subtract(Box::new(l), Box::new(r)),
                    lc || rc,
                )
            }
            IntegerMathTerm::Multiply(left, right) => {
                let (l, lc) = self.mathematical(left, budget, depth + 1, active)?;
                let (r, rc) = self.mathematical(right, budget, depth + 1, active)?;
                (
                    IntegerMathTerm::Multiply(Box::new(l), Box::new(r)),
                    lc || rc,
                )
            }
            IntegerMathTerm::ShiftLeft { value, count } => {
                let (v, vc) = self.mathematical(value, budget, depth + 1, active)?;
                let (c, cc) = self.mathematical(count, budget, depth + 1, active)?;
                (
                    IntegerMathTerm::ShiftLeft {
                        value: Box::new(v),
                        count: Box::new(c),
                    },
                    vc || cc,
                )
            }
            IntegerMathTerm::Quotient(left, right) => {
                let (l, lc) = self.mathematical(left, budget, depth + 1, active)?;
                let (r, rc) = self.mathematical(right, budget, depth + 1, active)?;
                (
                    IntegerMathTerm::Quotient(Box::new(l), Box::new(r)),
                    lc || rc,
                )
            }
            IntegerMathTerm::Remainder(left, right) => {
                let (l, lc) = self.mathematical(left, budget, depth + 1, active)?;
                let (r, rc) = self.mathematical(right, budget, depth + 1, active)?;
                (
                    IntegerMathTerm::Remainder(Box::new(l), Box::new(r)),
                    lc || rc,
                )
            }
        })
    }

    fn scalar_in_place(
        &self,
        transported: &mut ScalarTerm,
        budget: &mut Budget,
        depth: usize,
        active: &mut Vec<usize>,
    ) -> Result<bool, PredicateDenotationError> {
        budget.scalar(transported, depth)?;
        if let Some((position, definition)) = self.lookup(transported) {
            if active.contains(&position) {
                return Err(PredicateDenotationError::CyclicValueEquality);
            }
            active.push(position);
            let mut replacement = definition.clone();
            let result = self.scalar_in_place(&mut replacement, budget, depth + 1, active);
            active.pop();
            result?;
            *transported = replacement;
            return Ok(true);
        }
        let mut changed = false;
        match transported {
            ScalarTerm::StructuralRead { .. } => {
                for operand in transported.operands_mut() {
                    changed |= self.scalar_in_place(operand, budget, depth + 1, active)?;
                }
            }
            super::scalar_term_unary_operand!(operand) => {
                changed |= self.scalar_in_place(operand, budget, depth + 1, active)?;
            }
            super::scalar_term_binary_operands!(left, right) => {
                changed |= self.scalar_in_place(left, budget, depth + 1, active)?;
                changed |= self.scalar_in_place(right, budget, depth + 1, active)?;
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
        Ok(changed)
    }
}
