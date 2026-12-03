use arena::BuildIndexHasher;
use semantic_vocabulary::{IntegerMathTerm, Proposition, ScalarTerm, ScalarType, ValueId};
use std::collections::HashMap;

use super::{Budget, PredicateDenotationError};

const HASH_INDEX_THRESHOLD: usize = 8;
const DENSE_VALUE_ID_LIMIT: usize = 4096;

pub(super) trait EqualityLookup {
    fn lookup(&self, original: &ScalarTerm) -> Option<(usize, &ScalarTerm)>;
}

pub(super) struct ValueEqualities<'input> {
    definitions: Vec<(&'input ScalarTerm, &'input ScalarTerm)>,
    value_defs: Vec<(ValueId, usize)>,
    other_defs: Vec<usize>,
    other_map: Option<HashMap<&'input ScalarTerm, usize, BuildIndexHasher>>,
}

/// Owned, pre-indexed equation table for callers that reuse a fixed set of
/// checked equations across many queries without re-validating or re-indexing.
pub(super) struct OwnedValueEqualities {
    equations: Box<[Proposition]>,
    def_eq_indices: Box<[usize]>,
    value_defs: Box<[(ValueId, usize)]>,
    other_defs: Box<[usize]>,
}

impl OwnedValueEqualities {
    pub(super) fn from_checked_equations(equations: Vec<Proposition>) -> Self {
        let equations = equations.into_boxed_slice();
        let mut def_eq_indices: Vec<usize> = Vec::new();
        let mut value_defs: Vec<(ValueId, usize)> = Vec::new();
        let mut value_dense: Vec<usize> = Vec::new();
        let mut other_defs: Vec<usize> = Vec::new();
        let mut other_seen: Option<HashMap<&ScalarTerm, usize, BuildIndexHasher>> = None;

        for (eq_idx, axiom) in equations.iter().enumerate() {
            let Some((left, right)) = axiom.as_equal() else {
                continue;
            };
            if !is_definition_subject(left) || left == right {
                continue;
            }
            if let ScalarTerm::Value { id, .. } = *left {
                let raw = usize::try_from(id.get()).ok();
                let duplicate = if let Some(slot) = raw.filter(|&r| r < value_dense.len()) {
                    let first_pos = value_dense[slot];
                    first_pos != usize::MAX
                        && (equations[def_eq_indices[first_pos]]
                            .as_equal()
                            .map(|(l, _)| l)
                            == Some(left)
                            || value_defs.iter().any(|&(seen_id, pos)| {
                                seen_id == id
                                    && equations[def_eq_indices[pos]].as_equal().map(|(l, _)| l)
                                        == Some(left)
                            }))
                } else {
                    value_defs.iter().any(|&(seen_id, pos)| {
                        seen_id == id
                            && equations[def_eq_indices[pos]].as_equal().map(|(l, _)| l)
                                == Some(left)
                    })
                };
                if duplicate {
                    continue;
                }
                let pos = def_eq_indices.len();
                def_eq_indices.push(eq_idx);
                value_defs.push((id, pos));
                if let Some(slot) = raw.filter(|&r| r < DENSE_VALUE_ID_LIMIT) {
                    if slot >= value_dense.len() {
                        value_dense.resize(slot + 1, usize::MAX);
                    }
                    if value_dense[slot] == usize::MAX {
                        value_dense[slot] = pos;
                    }
                }
            } else {
                let duplicate = if let Some(seen) = &other_seen {
                    seen.contains_key(left)
                } else {
                    other_defs.iter().any(|&pos| {
                        equations[def_eq_indices[pos]].as_equal().map(|(l, _)| l) == Some(left)
                    })
                };
                if duplicate {
                    continue;
                }
                let pos = def_eq_indices.len();
                def_eq_indices.push(eq_idx);
                other_defs.push(pos);
                if let Some(seen) = &mut other_seen {
                    seen.insert(left, pos);
                } else if other_defs.len() >= HASH_INDEX_THRESHOLD {
                    let mut map =
                        HashMap::with_capacity_and_hasher(other_defs.len() * 2, BuildIndexHasher);
                    for &seen_pos in &other_defs {
                        if let Some((subject, _)) = equations[def_eq_indices[seen_pos]].as_equal() {
                            map.insert(subject, seen_pos);
                        }
                    }
                    other_seen = Some(map);
                }
            }
        }
        value_defs.sort_unstable();
        Self {
            equations,
            def_eq_indices: def_eq_indices.into_boxed_slice(),
            value_defs: value_defs.into_boxed_slice(),
            other_defs: other_defs.into_boxed_slice(),
        }
    }
}

impl EqualityLookup for OwnedValueEqualities {
    fn lookup(&self, original: &ScalarTerm) -> Option<(usize, &ScalarTerm)> {
        if let ScalarTerm::Value { id, .. } = *original {
            let start = self.value_defs.partition_point(|&(seen, _)| seen < id);
            for &(seen, pos) in &self.value_defs[start..] {
                if seen != id {
                    break;
                }
                if let Some((subject, def)) = self.equations[self.def_eq_indices[pos]].as_equal()
                    && subject == original
                {
                    return Some((pos, def));
                }
            }
            return None;
        }
        if !is_definition_subject(original) {
            return None;
        }
        for &pos in &self.other_defs {
            if let Some((subject, def)) = self.equations[self.def_eq_indices[pos]].as_equal()
                && subject == original
            {
                return Some((pos, def));
            }
        }
        None
    }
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
        let mut value_dense: Vec<usize> = Vec::new();
        let mut other_defs: Vec<usize> = Vec::new();
        let mut other_map: Option<HashMap<&'input ScalarTerm, usize, BuildIndexHasher>> = None;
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
                let raw = usize::try_from(id.get()).ok();
                let duplicate = if let Some(slot) = raw.filter(|&r| r < value_dense.len()) {
                    let first_pos = value_dense[slot];
                    first_pos != usize::MAX
                        && (definitions[first_pos].0 == left
                            || value_defs
                                .iter()
                                .any(|&(seen_id, pos)| seen_id == id && definitions[pos].0 == left))
                } else {
                    value_defs
                        .iter()
                        .any(|&(seen_id, pos)| seen_id == id && definitions[pos].0 == left)
                };
                if duplicate {
                    continue;
                }
                let pos = definitions.len();
                definitions.push((left, right));
                value_defs.push((id, pos));
                if let Some(slot) = raw.filter(|&r| r < DENSE_VALUE_ID_LIMIT) {
                    if slot >= value_dense.len() {
                        value_dense.resize(slot + 1, usize::MAX);
                    }
                    if value_dense[slot] == usize::MAX {
                        value_dense[slot] = pos;
                    }
                }
            } else {
                let duplicate = if let Some(map) = &other_map {
                    map.contains_key(left)
                } else {
                    other_defs.iter().any(|&pos| definitions[pos].0 == left)
                };
                if duplicate {
                    continue;
                }
                let pos = definitions.len();
                definitions.push((left, right));
                other_defs.push(pos);
                if let Some(map) = &mut other_map {
                    map.insert(left, pos);
                } else if other_defs.len() >= HASH_INDEX_THRESHOLD {
                    let mut map =
                        HashMap::with_capacity_and_hasher(other_defs.len() * 2, BuildIndexHasher);
                    for &seen_pos in &other_defs {
                        map.insert(definitions[seen_pos].0, seen_pos);
                    }
                    other_map = Some(map);
                }
            }
        }
        value_defs.sort_unstable();
        Self {
            definitions,
            value_defs,
            other_defs,
            other_map,
        }
    }
}

impl EqualityLookup for ValueEqualities<'_> {
    fn lookup(&self, original: &ScalarTerm) -> Option<(usize, &ScalarTerm)> {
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
        if let Some(map) = &self.other_map {
            let &pos = map.get(original)?;
            return Some((pos, self.definitions[pos].1));
        }
        for &pos in &self.other_defs {
            if self.definitions[pos].0 == original {
                return Some((pos, self.definitions[pos].1));
            }
        }
        None
    }
}

pub(super) fn proposition_with_changed(
    equalities: &impl EqualityLookup,
    original: &Proposition,
    budget: &mut Budget,
    depth: usize,
) -> Result<(Proposition, bool), PredicateDenotationError> {
    let mut transported = original.clone();
    let mut active = Vec::new();
    let changed = proposition_in_place(equalities, &mut transported, budget, depth, &mut active)?;
    Ok((transported, changed))
}

fn proposition_in_place(
    equalities: &impl EqualityLookup,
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
            changed |= scalar_in_place(equalities, left, budget, depth + 1, active)?;
            changed |= scalar_in_place(equalities, right, budget, depth + 1, active)?;
        }
        Proposition::ScalarIeeeFloatComparison {
            kind, left, right, ..
        } => {
            changed |= scalar_in_place(equalities, left, budget, depth + 1, active)?;
            changed |= scalar_in_place(equalities, right, budget, depth + 1, active)?;
            if kind.is_symmetric() && left > right {
                std::mem::swap(left, right);
                changed = true;
            }
        }
        Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
            for child in children {
                changed |= proposition_in_place(equalities, child, budget, depth + 1, active)?;
            }
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            changed |= proposition_in_place(equalities, premise, budget, depth + 1, active)?;
            changed |= proposition_in_place(equalities, conclusion, budget, depth + 1, active)?;
        }
        semantic_vocabulary::integer_math_comparison_operands!(left, right) => {
            let (new_left, lc) = mathematical(equalities, left, budget, depth + 1, active)?;
            let (new_right, rc) = mathematical(equalities, right, budget, depth + 1, active)?;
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
            changed |= scalar_in_place(equalities, &mut clause.source, budget, depth + 1, active)?;
            changed |= scalar_in_place(equalities, &mut clause.result, budget, depth + 1, active)?;
        }
        Proposition::IeeeFloatIntegerExact { source, .. }
        | Proposition::IntegerIeeeFloatExact { source, .. } => {
            changed |= scalar_in_place(equalities, source, budget, depth + 1, active)?;
        }
        Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
            let mut any = false;
            let mapped = clause.map_float_sources(|source| {
                let mut owned = source.clone();
                let c = scalar_in_place(equalities, &mut owned, budget, depth + 1, active)?;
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
                    changed |= scalar_in_place(equalities, term, budget, depth + 1, active)?;
                }
            }
        }
        Proposition::IsMere(inner)
        | Proposition::Squash(inner)
        | Proposition::Boxed(inner)
        | Proposition::Universal { body: inner, .. } => {
            changed |= proposition_in_place(equalities, inner, budget, depth + 1, active)?;
        }
        Proposition::PortWritten { port, byte } => {
            changed |= scalar_in_place(equalities, port, budget, depth + 1, active)?;
            changed |= scalar_in_place(equalities, byte, budget, depth + 1, active)?;
        }
        Proposition::ModelSpecificWritten { index, value } => {
            changed |= scalar_in_place(equalities, index, budget, depth + 1, active)?;
            changed |= scalar_in_place(equalities, value, budget, depth + 1, active)?;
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
    equalities: &impl EqualityLookup,
    original: &IntegerMathTerm,
    budget: &mut Budget,
    depth: usize,
    active: &mut Vec<usize>,
) -> Result<(IntegerMathTerm, bool), PredicateDenotationError> {
    budget.step(depth)?;
    Ok(match original {
        IntegerMathTerm::Embed(operand) => {
            let mut scalar = (**operand).clone();
            let changed = scalar_in_place(equalities, &mut scalar, budget, depth + 1, active)?;
            if scalar.scalar_type() != operand.scalar_type() {
                return Err(PredicateDenotationError::InvalidValueEquality);
            }
            let term = crate::proof::integer_math_normalization::lift_exact_integer_term(&scalar)
                .or_else(|| IntegerMathTerm::embed(scalar))
                .ok_or(PredicateDenotationError::InvalidValueEquality)?;
            let any = changed || &term != original;
            (term, any)
        }
        IntegerMathTerm::MathValue { source_type, value } => {
            let mut scalar = ScalarTerm::value(*value, ScalarType::Integer(*source_type));
            let changed = scalar_in_place(equalities, &mut scalar, budget, depth + 1, active)?;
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
            let (l, lc) = mathematical(equalities, left, budget, depth + 1, active)?;
            let (r, rc) = mathematical(equalities, right, budget, depth + 1, active)?;
            (IntegerMathTerm::Add(Box::new(l), Box::new(r)), lc || rc)
        }
        IntegerMathTerm::Subtract(left, right) => {
            let (l, lc) = mathematical(equalities, left, budget, depth + 1, active)?;
            let (r, rc) = mathematical(equalities, right, budget, depth + 1, active)?;
            (
                IntegerMathTerm::Subtract(Box::new(l), Box::new(r)),
                lc || rc,
            )
        }
        IntegerMathTerm::Multiply(left, right) => {
            let (l, lc) = mathematical(equalities, left, budget, depth + 1, active)?;
            let (r, rc) = mathematical(equalities, right, budget, depth + 1, active)?;
            (
                IntegerMathTerm::Multiply(Box::new(l), Box::new(r)),
                lc || rc,
            )
        }
        IntegerMathTerm::ShiftLeft { value, count } => {
            let (v, vc) = mathematical(equalities, value, budget, depth + 1, active)?;
            let (c, cc) = mathematical(equalities, count, budget, depth + 1, active)?;
            (
                IntegerMathTerm::ShiftLeft {
                    value: Box::new(v),
                    count: Box::new(c),
                },
                vc || cc,
            )
        }
        IntegerMathTerm::Quotient(left, right) => {
            let (l, lc) = mathematical(equalities, left, budget, depth + 1, active)?;
            let (r, rc) = mathematical(equalities, right, budget, depth + 1, active)?;
            (
                IntegerMathTerm::Quotient(Box::new(l), Box::new(r)),
                lc || rc,
            )
        }
        IntegerMathTerm::Remainder(left, right) => {
            let (l, lc) = mathematical(equalities, left, budget, depth + 1, active)?;
            let (r, rc) = mathematical(equalities, right, budget, depth + 1, active)?;
            (
                IntegerMathTerm::Remainder(Box::new(l), Box::new(r)),
                lc || rc,
            )
        }
    })
}

fn scalar_in_place(
    equalities: &impl EqualityLookup,
    transported: &mut ScalarTerm,
    budget: &mut Budget,
    depth: usize,
    active: &mut Vec<usize>,
) -> Result<bool, PredicateDenotationError> {
    budget.scalar(transported, depth)?;
    if let Some((position, definition)) = equalities.lookup(transported) {
        if active.contains(&position) {
            return Err(PredicateDenotationError::CyclicValueEquality);
        }
        active.push(position);
        let mut replacement = definition.clone();
        let result = scalar_in_place(equalities, &mut replacement, budget, depth + 1, active);
        active.pop();
        result?;
        *transported = replacement;
        return Ok(true);
    }
    let mut changed = false;
    match transported {
        ScalarTerm::StructuralRead { .. } => {
            for operand in transported.operands_mut() {
                changed |= scalar_in_place(equalities, operand, budget, depth + 1, active)?;
            }
        }
        super::scalar_term_unary_operand!(operand) => {
            changed |= scalar_in_place(equalities, operand, budget, depth + 1, active)?;
        }
        super::scalar_term_binary_operands!(left, right) => {
            changed |= scalar_in_place(equalities, left, budget, depth + 1, active)?;
            changed |= scalar_in_place(equalities, right, budget, depth + 1, active)?;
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
