//! Equalities that follow from the equations among the facts by a linear
//! combination over mathematical integers.
//!
//! The floor leaves out general linear combinations
//! (`wiki/drafts/designs/required_automatic_discharge.md`, "Left out"), and a
//! checker may prove more than the floor. These proofs use only existing
//! certificate rules, so the kernel re-checks every step. Each equation
//! `a == b` used with coefficient `+1` rewrites the current endpoint `T` of an
//! order chain to `b + (T - a)`: the closed-relation primitive orders `T` and
//! `a + (T - a)`, whose ring normal forms agree, and
//! `IntegerMathOrderTranslation` carries `a <= b` to `a + t <= b + t`.
//! Antisymmetry joins the two directions of the goal.

use super::super::*;
use semantic_vocabulary::IntegerMathLiteral;
use std::collections::BTreeMap;

/// Each chain may cite this many equations, each scaled and translated once.
const MAX_CHAIN_EQUATIONS: usize = 32;
const MAX_EQUATIONS: usize = 256;

/// A linear form over mathematical integer atoms: the sum of each atom times
/// its coefficient, plus a constant.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Form {
    atoms: BTreeMap<IntegerMathTerm, i128>,
    constant: i128,
}

impl Form {
    fn of(term: &IntegerMathTerm) -> Option<Self> {
        Some(match term {
            IntegerMathTerm::IntegerLiteral(literal) => Self {
                atoms: BTreeMap::new(),
                constant: literal_value(*literal)?,
            },
            IntegerMathTerm::Add(left, right) => Self::of(left)?.plus(&Self::of(right)?, 1)?,
            IntegerMathTerm::Subtract(left, right) => {
                Self::of(left)?.plus(&Self::of(right)?, -1)?
            }
            IntegerMathTerm::Multiply(left, right) => {
                let (left, right) = (Self::of(left)?, Self::of(right)?);
                if left.atoms.is_empty() {
                    right.scaled(left.constant)?
                } else if right.atoms.is_empty() {
                    left.scaled(right.constant)?
                } else {
                    Self::atom(term)
                }
            }
            IntegerMathTerm::Embed(scalar) => {
                Self::of_scalar(scalar).unwrap_or_else(|| Self::atom(term))
            }
            _ => Self::atom(term),
        })
    }

    fn of_scalar(scalar: &ScalarTerm) -> Option<Self> {
        let exact_ring = |integer: &IntegerType| integer.is_computational();
        match scalar {
            ScalarTerm::IntegerWiden {
                source_type,
                target_type,
                operand,
            } if exact_ring(source_type)
                && exact_ring(target_type)
                && source_type != target_type
                && source_type.can_widen_to(*target_type) =>
            {
                Self::of_scalar(operand)
            }
            // An exact cast keeps the integer between a count and an address
            // too, as the kernel's lift reads it.
            ScalarTerm::IntegerExactCast {
                source_type,
                target_type,
                operand,
            } if (exact_ring(source_type) || source_type.is_address())
                && (exact_ring(target_type) || target_type.is_address())
                && source_type != target_type
                && source_type.can_exact_cast_to(*target_type) =>
            {
                Self::of_scalar(operand)
            }
            ScalarTerm::ExactIntegerAdd {
                scalar_type,
                left,
                right,
            } if exact_ring(scalar_type) => {
                Self::of_scalar(left)?.plus(&Self::of_scalar(right)?, 1)
            }
            ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left,
                right,
            } if exact_ring(scalar_type) => {
                Self::of_scalar(left)?.plus(&Self::of_scalar(right)?, -1)
            }
            ScalarTerm::ExactIntegerMultiply {
                scalar_type,
                left,
                right,
            } if exact_ring(scalar_type) => {
                let (left, right) = (Self::of_scalar(left)?, Self::of_scalar(right)?);
                if left.atoms.is_empty() {
                    right.scaled(left.constant)
                } else if right.atoms.is_empty() {
                    left.scaled(right.constant)
                } else {
                    None
                }
            }
            ScalarTerm::Integer { value, .. } => {
                let constant = match *value {
                    semantic_vocabulary::IntegerValue::Signed(v) => v,
                    semantic_vocabulary::IntegerValue::Unsigned(v) => i128::try_from(v).ok()?,
                };
                Some(Self {
                    atoms: BTreeMap::new(),
                    constant,
                })
            }
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(source_type),
            } if exact_ring(source_type) || source_type.is_address() => {
                Some(Self::atom(&IntegerMathTerm::MathValue {
                    source_type: *source_type,
                    value: *id,
                }))
            }
            _ => None,
        }
    }

    fn atom(term: &IntegerMathTerm) -> Self {
        Self {
            atoms: BTreeMap::from([(term.clone(), 1)]),
            constant: 0,
        }
    }

    /// `self + factor * other`.
    fn plus(mut self, other: &Self, factor: i128) -> Option<Self> {
        for (atom, coefficient) in &other.atoms {
            let entry = self.atoms.entry(atom.clone()).or_insert(0);
            *entry = entry.checked_add(coefficient.checked_mul(factor)?)?;
            if *entry == 0 {
                self.atoms.remove(atom);
            }
        }
        self.constant = self
            .constant
            .checked_add(other.constant.checked_mul(factor)?)?;
        Some(self)
    }

    fn scaled(&self, factor: i128) -> Option<Self> {
        Self::default().plus(self, factor)
    }

    fn is_zero(&self) -> bool {
        self.atoms.is_empty() && self.constant == 0
    }

    /// A term whose ring normal form is this form.
    fn term(&self) -> Option<IntegerMathTerm> {
        let mut term = literal_term(self.constant)?;
        for (atom, coefficient) in &self.atoms {
            let magnitude = literal_term(coefficient.checked_abs()?)?;
            let scaled = if coefficient.unsigned_abs() == 1 {
                atom.clone()
            } else {
                IntegerMathTerm::Multiply(Box::new(magnitude), Box::new(atom.clone()))
            };
            term = if *coefficient > 0 {
                IntegerMathTerm::Add(Box::new(term), Box::new(scaled))
            } else {
                IntegerMathTerm::Subtract(Box::new(term), Box::new(scaled))
            };
        }
        Some(term)
    }
}

fn literal_value(literal: IntegerMathLiteral) -> Option<i128> {
    let magnitude = i128::try_from(literal.magnitude()).ok()?;
    Some(if literal.negative() {
        -magnitude
    } else {
        magnitude
    })
}

fn literal_term(value: i128) -> Option<IntegerMathTerm> {
    IntegerMathLiteral::new(value < 0, value.unsigned_abs())
        .ok()
        .map(IntegerMathTerm::IntegerLiteral)
}

/// Each row keeps the equation it represents as a combination of the input
/// equations. Cross multiplication eliminates a pivot without fractions.
struct Row {
    form: Form,
    uses: Vec<i128>,
}

impl Row {
    /// Eliminate `pivot` from `self` against `previous` by unimodular
    /// Euclidean steps so `previous` keeps `gcd(leading, value)` on `pivot`
    /// without introducing spurious scaling factors into the basis.
    fn reduce_with(&mut self, previous: &mut Row, pivot: &IntegerMathTerm) -> Option<()> {
        while let Some(&value) = self.form.atoms.get(pivot) {
            let leading = previous.form.atoms[pivot];
            if value.unsigned_abs() < leading.unsigned_abs() {
                std::mem::swap(self, previous);
                continue;
            }
            let quotient = value.checked_div(leading)?;
            self.form = self
                .form
                .clone()
                .plus(&previous.form, quotient.checked_neg()?)?;
            for (count, other) in self.uses.iter_mut().zip(&previous.uses) {
                *count = count.checked_sub(other.checked_mul(quotient)?)?;
            }
        }
        Some(())
    }
}

/// Pre-reduced linear system over a `Prover`'s fixed equation facts.
pub(in crate::proofs::prove) struct CachedLinearSystem {
    has_math: bool,
    has_opaque_value_equality: bool,
    values: Vec<usize>,
    has_equalities: bool,
    checked_equalities: Option<OwnedCheckedValueEquations>,
    has_non_value_equality_subject: bool,
    equality_value_ids: Vec<ValueId>,
    equations: Vec<Equation>,
    basis: Vec<(IntegerMathTerm, Row)>,
    all_atoms: Vec<IntegerMathTerm>,
}

pub(in crate::proofs::prove) struct CachedLinearOrderPremises {
    values: Vec<usize>,
    checked: Option<OwnedCheckedValueEquations>,
    premises: Vec<CachedOrderPremise>,
}

struct CachedOrderPremise {
    index: usize,
    prem_math: Proposition,
    subtract_offset: Option<IntegerMathTerm>,
    prem_den: Proposition,
    prem_l: IntegerMathTerm,
    prem_r: IntegerMathTerm,
    prem_l_form: Form,
    prem_r_form: Form,
}

impl CachedLinearSystem {
    fn denoted(
        &self,
        context: &PropositionContext,
        proposition: &Proposition,
    ) -> Option<Proposition> {
        if !self.has_equalities {
            return Some(proposition.clone());
        }
        if !self.has_non_value_equality_subject && self.is_bare_unaffected_relation(proposition) {
            return Some(proposition.clone());
        }
        self.checked_equalities
            .as_ref()?
            .denotation(context, proposition)
            .ok()
    }

    fn is_bare_unaffected_relation(&self, proposition: &Proposition) -> bool {
        let (left, right) = match proposition {
            Proposition::LessOrEqual(l, r)
            | Proposition::LessThan(l, r)
            | Proposition::Equal(l, r) => (l, r),
            _ => return false,
        };
        let unaffected = |term: &ScalarTerm| match term {
            ScalarTerm::Value { id, .. } => self.equality_value_ids.binary_search(id).is_err(),
            ScalarTerm::Integer { .. } => true,
            _ => false,
        };
        unaffected(left) && unaffected(right)
    }

    fn reduce_target(&self, target: &Form) -> Option<(Vec<i128>, i128)> {
        if !target
            .atoms
            .keys()
            .all(|atom| self.all_atoms.binary_search(atom).is_ok())
        {
            return None;
        }
        let mut row = Row {
            form: target.clone(),
            uses: vec![0; self.equations.len()],
        };
        let mut target_scale: i128 = 1;
        for (pivot, previous) in &self.basis {
            let Some(&value) = row.form.atoms.get(pivot) else {
                continue;
            };
            let leading = previous.form.atoms[pivot];
            let (mut a, mut b) = (leading.unsigned_abs(), value.unsigned_abs());
            while b != 0 {
                (a, b) = (b, a % b);
            }
            let divisor = i128::try_from(a).ok()?;
            let scale = leading.checked_div(divisor)?;
            let subtract = value.checked_div(divisor)?;
            row.form = row
                .form
                .scaled(scale)?
                .plus(&previous.form, subtract.checked_neg()?)?;
            target_scale = target_scale.checked_mul(scale)?;
            for (count, other) in row.uses.iter_mut().zip(&previous.uses) {
                *count = count
                    .checked_mul(scale)?
                    .checked_sub(other.checked_mul(subtract)?)?;
            }
        }
        if !row.form.atoms.is_empty() {
            return None;
        }
        if target_scale == 0 || row.form.constant.checked_rem(target_scale)? != 0 {
            return None;
        }
        let residual = row.form.constant.checked_div(target_scale)?;
        let divisor = target_scale.checked_neg()?;
        let coefficients = row
            .uses
            .into_iter()
            .map(|count| {
                if count.checked_rem(divisor)? == 0 {
                    count.checked_div(divisor)
                } else {
                    None
                }
            })
            .collect::<Option<Vec<_>>>()?;
        Some((coefficients, residual))
    }

    fn constant_value(&self, context: &PropositionContext, subject: &ScalarTerm) -> Option<i128> {
        let query = Proposition::Equal(subject.clone(), subject.clone());
        let target = match self.denoted(context, &query) {
            Some(Proposition::Equal(ref denoted_subject, _)) => Form::of_scalar(denoted_subject)?,
            _ => Form::of_scalar(subject)?,
        };
        if target.atoms.is_empty() {
            return Some(target.constant);
        }
        let (_, residual) = self.reduce_target(&target)?;
        Some(residual)
    }

    fn solve_equality(
        &self,
        context: &PropositionContext,
        goal: &Proposition,
    ) -> Option<(
        Proposition,
        IntegerMathTerm,
        IntegerMathTerm,
        Vec<(Equation, i128)>,
        Vec<usize>,
    )> {
        if !self.has_math {
            return None;
        }
        let transported = self.denoted(context, goal)?;
        let (left, right) = match &transported {
            Proposition::Equal(left, right)
                if left.scalar_type() == right.scalar_type()
                    && left
                        .scalar_type()
                        .as_integer()
                        .is_some_and(IntegerType::is_computational) =>
            {
                (
                    IntegerMathTerm::embed(left.clone())?,
                    IntegerMathTerm::embed(right.clone())?,
                )
            }
            Proposition::IntegerMathEqual(left, right) => (left.clone(), right.clone()),
            _ => return None,
        };
        let target = Form::of(&left)?.plus(&Form::of(&right)?, -1)?;
        if target.is_zero() {
            return None;
        }
        let (coefficients, residual) = self.reduce_target(&target)?;
        if residual != 0 {
            return None;
        }
        let selected = self.selected_equations(coefficients)?;
        Some((transported, left, right, selected, self.values.clone()))
    }

    fn selected_equations(&self, coefficients: Vec<i128>) -> Option<Vec<(Equation, i128)>> {
        let used = coefficients
            .iter()
            .filter(|&&coefficient| coefficient != 0)
            .count();
        if !(1..=MAX_CHAIN_EQUATIONS).contains(&used) {
            return None;
        }
        Some(
            self.equations
                .iter()
                .zip(coefficients)
                .filter(|(_, coefficient)| *coefficient != 0)
                .map(|(equation, coefficient)| (equation.clone(), coefficient))
                .collect(),
        )
    }

    fn solve_order(
        &self,
        context: &PropositionContext,
        goal: &Proposition,
        strict: bool,
    ) -> Option<(
        Proposition,
        IntegerMathTerm,
        IntegerMathTerm,
        Vec<(Equation, i128)>,
        Vec<usize>,
    )> {
        let transported = self.denoted(context, goal)?;
        let (left, right) = match &transported {
            Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right)
                if left.scalar_type() == right.scalar_type()
                    && left
                        .scalar_type()
                        .as_integer()
                        .is_some_and(IntegerType::is_computational) =>
            {
                (
                    IntegerMathTerm::embed(left.clone())?,
                    IntegerMathTerm::embed(right.clone())?,
                )
            }
            Proposition::IntegerMathLessOrEqual(left, right)
            | Proposition::IntegerMathLessThan(left, right) => (left.clone(), right.clone()),
            _ => return None,
        };
        let target = Form::of(&left)?.plus(&Form::of(&right)?, -1)?;
        let (coefficients, residual) = self.reduce_target(&target)?;
        if strict {
            if residual >= 0 {
                return None;
            }
        } else if residual > 0 {
            return None;
        }
        let selected = self.selected_equations(coefficients)?;
        Some((transported, left, right, selected, self.values.clone()))
    }
}

/// Build the upper-triangular row-echelon basis of `equations` once so every
/// subsequent target query only reduces one row against `basis`.
fn build_basis(equations: &[Form]) -> Option<Vec<(IntegerMathTerm, Row)>> {
    let mut basis: Vec<(IntegerMathTerm, Row)> = Vec::new();
    for (index, form) in equations.iter().enumerate() {
        let mut row = Row {
            form: form.clone(),
            uses: vec![0; equations.len()],
        };
        row.uses[index] = 1;
        for (pivot, previous) in &mut basis {
            row.reduce_with(previous, pivot)?;
        }
        if let Some((pivot, _)) = row.form.atoms.first_key_value() {
            basis.push((pivot.clone(), row));
        }
    }
    Some(basis)
}

#[cfg(test)]
fn combination(target: &Form, equations: &[Form]) -> Option<Vec<i128>> {
    let basis = build_basis(equations)?;
    let mut all_atoms: Vec<IntegerMathTerm> = basis
        .iter()
        .flat_map(|(_, row)| row.form.atoms.keys().cloned())
        .collect();
    all_atoms.sort();
    all_atoms.dedup();
    let zero = literal_term(0)?;
    let system = CachedLinearSystem {
        has_math: true,
        has_opaque_value_equality: false,
        values: Vec::new(),
        has_equalities: false,
        checked_equalities: None,
        has_non_value_equality_subject: false,
        equality_value_ids: Vec::new(),
        equations: (0..equations.len())
            .map(|fact| Equation {
                left: zero.clone(),
                right: zero.clone(),
                fact,
            })
            .collect(),
        basis,
        all_atoms,
    };
    let (coefficients, residual) = system.reduce_target(target)?;
    (residual == 0).then_some(coefficients)
}

/// One mathematical equation and the fact that supplies its proof.
#[derive(Clone)]
struct Equation {
    left: IntegerMathTerm,
    right: IntegerMathTerm,
    fact: usize,
}

impl Prover<'_> {
    /// Substitute stated equations for operands and factors of a product
    /// equality (or sum/difference relating to a product). The closed integer
    /// kernel compares the expanded products as polynomials. Each substitution
    /// is replayed by congruence, even if a factor is zero.
    pub(in crate::proofs::prove) fn product_equality(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let Proposition::IntegerMathEqual(raw_left, raw_right) = goal else {
            return None;
        };
        if !matches!(raw_left, IntegerMathTerm::Multiply(..))
            && !matches!(raw_right, IntegerMathTerm::Multiply(..))
        {
            return None;
        }
        if self
            .facts
            .iter()
            .filter(|fact| {
                matches!(
                    fact.proposition(),
                    Proposition::IntegerMathEqual(..) | Proposition::Equal(..)
                )
            })
            .nth(MAX_EQUATIONS)
            .is_some()
        {
            return None;
        }
        let values = self.acyclic_value_equalities(false);
        let equalities: Vec<Proposition> = values
            .iter()
            .map(|&index| self.facts[index].proposition().clone())
            .collect();
        let checked = (!equalities.is_empty())
            .then(|| CheckedValueEquations::check(self.context, equalities.iter()).ok());
        let denoted = |_context: &PropositionContext, proposition: &Proposition| match &checked {
            None => Some(proposition.clone()),
            Some(Some(checked)) => checked.denotation(proposition).ok(),
            Some(None) => None,
        };
        let transported = denoted(self.context, goal)?;
        let wrap_transport = |this: &mut Self, proof: ProofNode| -> ProofNode {
            if values.is_empty() {
                return proof;
            }
            let eq_proofs = values
                .iter()
                .map(|&index| this.compound_order_fact_arc(index))
                .collect();
            node(
                goal.clone(),
                ProofRule::ValueEqualityTransport {
                    premise: Arc::new(proof),
                    equalities: eq_proofs,
                },
            )
        };
        if let Some(proof) = self.closed(transported.clone()) {
            return Some(wrap_transport(self, proof));
        }
        let Proposition::IntegerMathEqual(left, right) = &transported else {
            return None;
        };
        let equations = self.linear_equations(&denoted);
        let mut terms = [left.clone(), right.clone()];
        enum ProductStep<'a, E> {
            Direct {
                original: [IntegerMathTerm; 2],
                side: usize,
                equation: &'a E,
            },
            AddOperand {
                original: [IntegerMathTerm; 2],
                side: usize,
                other: IntegerMathTerm,
                equation: &'a E,
            },
            Translate {
                original: [IntegerMathTerm; 2],
                addend: IntegerMathTerm,
            },
        }
        let mut steps = Vec::new();
        let mut translated = false;
        let mut visited: [Vec<IntegerMathTerm>; 2] =
            [vec![terms[0].clone()], vec![terms[1].clone()]];
        let find_replacement = |target: &IntegerMathTerm, seen: &[IntegerMathTerm]| {
            equations
                .iter()
                .find_map(|eq| {
                    (target == &eq.left && !seen.contains(&eq.right)).then_some((eq, &eq.right))
                })
                .or_else(|| {
                    equations.iter().find_map(|eq| {
                        (target == &eq.right
                            && (matches!(target, IntegerMathTerm::Add(..))
                                || !matches!(
                                    eq.left,
                                    IntegerMathTerm::Embed(_) | IntegerMathTerm::MathValue { .. }
                                ))
                            && !seen.contains(&eq.left))
                        .then_some((eq, &eq.left))
                    })
                })
        };
        for _round in 0..12 {
            let mut changed = false;
            for side in 0..terms.len() {
                if let Some((equation, value)) = find_replacement(&terms[side], &visited[side]) {
                    steps.push(ProductStep::Direct {
                        original: terms.clone(),
                        side,
                        equation,
                    });
                    terms[side] = value.clone();
                    visited[side].push(terms[side].clone());
                    changed = true;
                    continue;
                }
                match &terms[side] {
                    IntegerMathTerm::Multiply(first, second) => {
                        if let Some((equation, value)) = find_replacement(first, &[]) {
                            let next =
                                IntegerMathTerm::Multiply(Box::new(value.clone()), second.clone());
                            if !visited[side].contains(&next) {
                                steps.push(ProductStep::Direct {
                                    original: terms.clone(),
                                    side,
                                    equation,
                                });
                                terms[side] = next;
                                visited[side].push(terms[side].clone());
                                changed = true;
                            }
                        } else if let Some((equation, value)) = find_replacement(second, &[]) {
                            let next =
                                IntegerMathTerm::Multiply(first.clone(), Box::new(value.clone()));
                            if !visited[side].contains(&next) {
                                steps.push(ProductStep::Direct {
                                    original: terms.clone(),
                                    side,
                                    equation,
                                });
                                terms[side] = next;
                                visited[side].push(terms[side].clone());
                                changed = true;
                            }
                        }
                    }
                    IntegerMathTerm::Add(first, second) => {
                        if let Some((equation, value)) = find_replacement(first, &[]) {
                            let next =
                                IntegerMathTerm::Add(Box::new(value.clone()), second.clone());
                            if !visited[side].contains(&next) {
                                let other = second.as_ref().clone();
                                steps.push(ProductStep::AddOperand {
                                    original: terms.clone(),
                                    side,
                                    other,
                                    equation,
                                });
                                terms[side] = next;
                                visited[side].push(terms[side].clone());
                                changed = true;
                            }
                        } else if let Some((equation, value)) = find_replacement(second, &[]) {
                            let next = IntegerMathTerm::Add(first.clone(), Box::new(value.clone()));
                            if !visited[side].contains(&next) {
                                let other = first.as_ref().clone();
                                steps.push(ProductStep::AddOperand {
                                    original: terms.clone(),
                                    side,
                                    other,
                                    equation,
                                });
                                terms[side] = next;
                                visited[side].push(terms[side].clone());
                                changed = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
            if !changed && !translated {
                for side in 0..2 {
                    if matches!(
                        terms[side],
                        IntegerMathTerm::Embed(_) | IntegerMathTerm::MathValue { .. }
                    ) && let Some(addend) = equations.iter().find_map(|eq| {
                        let check = |sum: &IntegerMathTerm| match sum {
                            IntegerMathTerm::Add(a, b) if a.as_ref() == &terms[side] => {
                                Some(b.as_ref().clone())
                            }
                            IntegerMathTerm::Add(a, b) if b.as_ref() == &terms[side] => {
                                Some(a.as_ref().clone())
                            }
                            _ => None,
                        };
                        check(&eq.left).or_else(|| check(&eq.right))
                    }) {
                        steps.push(ProductStep::Translate {
                            original: terms.clone(),
                            addend: addend.clone(),
                        });
                        terms[0] = IntegerMathTerm::Add(
                            Box::new(terms[0].clone()),
                            Box::new(addend.clone()),
                        );
                        terms[1] =
                            IntegerMathTerm::Add(Box::new(terms[1].clone()), Box::new(addend));
                        visited[0].push(terms[0].clone());
                        visited[1].push(terms[1].clone());
                        translated = true;
                        changed = true;
                        break;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        if steps.is_empty() {
            return None;
        }
        let order = |terms: &[IntegerMathTerm; 2], reverse: usize| {
            Proposition::IntegerMathLessOrEqual(terms[reverse].clone(), terms[1 - reverse].clone())
        };
        let zero_lit = || {
            IntegerMathTerm::IntegerLiteral(
                semantic_vocabulary::IntegerMathLiteral::from_integer_value(
                    semantic_vocabulary::IntegerValue::Unsigned(0),
                ),
            )
        };
        let mut forward = self.closed(order(&terms, 0))?;
        let mut backward = self.closed(order(&terms, 1))?;
        for step in steps.into_iter().rev() {
            match step {
                ProductStep::Direct {
                    original,
                    side,
                    equation,
                } => {
                    let equality = self.linear_premise(equation, &values)?;
                    let substitute = |relation: ProofNode, reverse: usize| {
                        node(
                            order(&original, reverse),
                            ProofRule::IntegerOrderSubstitution {
                                relation: Box::new(relation),
                                equality: Box::new(equality.clone()),
                                endpoint: side ^ reverse,
                            },
                        )
                    };
                    forward = substitute(forward, 0);
                    backward = substitute(backward, 1);
                }
                ProductStep::AddOperand {
                    original,
                    side,
                    other,
                    equation,
                } => {
                    let equality = self.linear_premise(equation, &values)?;
                    let neg =
                        IntegerMathTerm::Subtract(Box::new(zero_lit()), Box::new(other.clone()));
                    let rewrite_add = |relation: ProofNode, reverse: usize| -> Option<ProofNode> {
                        let endpoint = side ^ reverse;
                        let shifted = translate(relation, neg.clone())?;
                        let (s_lo, s_hi) = ends(&shifted)?;
                        let (rel_lo, rel_hi) = match endpoint {
                            0 => {
                                let new_op = match &original[side] {
                                    IntegerMathTerm::Add(a, b) => {
                                        if a.as_ref() == &other {
                                            if b.as_ref() == &equation.left {
                                                &equation.right
                                            } else {
                                                &equation.left
                                            }
                                        } else if a.as_ref() == &equation.left {
                                            &equation.right
                                        } else {
                                            &equation.left
                                        }
                                    }
                                    _ => return None,
                                };
                                (new_op.clone(), s_hi.clone())
                            }
                            1 => {
                                let new_op = match &original[side] {
                                    IntegerMathTerm::Add(a, b) => {
                                        if a.as_ref() == &other {
                                            if b.as_ref() == &equation.left {
                                                &equation.right
                                            } else {
                                                &equation.left
                                            }
                                        } else if a.as_ref() == &equation.left {
                                            &equation.right
                                        } else {
                                            &equation.left
                                        }
                                    }
                                    _ => return None,
                                };
                                (s_lo.clone(), new_op.clone())
                            }
                            _ => return None,
                        };
                        let into = self.closed(Proposition::IntegerMathLessOrEqual(
                            rel_lo.clone(),
                            s_lo.clone(),
                        ))?;
                        let out = self.closed(Proposition::IntegerMathLessOrEqual(
                            s_hi.clone(),
                            rel_hi.clone(),
                        ))?;
                        let isolated = chain_math(chain_math(into, shifted)?, out)?;
                        let old_op = match &original[side] {
                            IntegerMathTerm::Add(a, b) if a.as_ref() == &other => {
                                b.as_ref().clone()
                            }
                            IntegerMathTerm::Add(a, _) => a.as_ref().clone(),
                            _ => return None,
                        };
                        let sub_goal = match endpoint {
                            0 => Proposition::IntegerMathLessOrEqual(old_op, rel_hi),
                            1 => Proposition::IntegerMathLessOrEqual(rel_lo, old_op),
                            _ => return None,
                        };
                        let substituted = node(
                            sub_goal,
                            ProofRule::IntegerOrderSubstitution {
                                relation: Box::new(isolated),
                                equality: Box::new(equality.clone()),
                                endpoint,
                            },
                        );
                        let restored = translate(substituted, other.clone())?;
                        let (r_lo, r_hi) = ends(&restored)?;
                        let target_lo = &original[reverse];
                        let target_hi = &original[1 - reverse];
                        let into2 = self.closed(Proposition::IntegerMathLessOrEqual(
                            target_lo.clone(),
                            r_lo.clone(),
                        ))?;
                        let out2 = self.closed(Proposition::IntegerMathLessOrEqual(
                            r_hi.clone(),
                            target_hi.clone(),
                        ))?;
                        chain_math(chain_math(into2, restored)?, out2)
                    };
                    forward = rewrite_add(forward, 0)?;
                    backward = rewrite_add(backward, 1)?;
                }
                ProductStep::Translate { original, addend } => {
                    let neg = IntegerMathTerm::Subtract(Box::new(zero_lit()), Box::new(addend));
                    let untranslate = |relation: ProofNode, reverse: usize| {
                        let shifted = translate(relation, neg.clone())?;
                        let (s_lo, s_hi) = ends(&shifted)?;
                        let lo = &original[reverse];
                        let hi = &original[1 - reverse];
                        let into = self.closed(Proposition::IntegerMathLessOrEqual(
                            lo.clone(),
                            s_lo.clone(),
                        ))?;
                        let out = self.closed(Proposition::IntegerMathLessOrEqual(
                            s_hi.clone(),
                            hi.clone(),
                        ))?;
                        chain_math(chain_math(into, shifted)?, out)
                    };
                    forward = untranslate(forward, 0)?;
                    backward = untranslate(backward, 1)?;
                }
            }
        }
        let proof = node(
            transported,
            ProofRule::IntegerOrderAntisymmetry {
                forward: Box::new(forward),
                backward: Box::new(backward),
            },
        );
        Some(wrap_transport(self, proof))
    }

    fn linear_system(&self) -> Option<&CachedLinearSystem> {
        self.linear_system
            .get_or_init(|| self.build_linear_system_with(false).map(Box::new))
            .as_deref()
    }

    fn linear_only_system(&self) -> Option<&CachedLinearSystem> {
        self.linear_only_system
            .get_or_init(|| self.build_linear_system_with(true).map(Box::new))
            .as_deref()
    }

    pub(in crate::proofs::prove) fn linear_constant_u64(
        &self,
        subject: &ScalarTerm,
        extent: u64,
    ) -> Option<u64> {
        let system = self.linear_system()?;
        let value = system.constant_value(self.context, subject).or_else(|| {
            system
                .has_opaque_value_equality
                .then(|| {
                    self.linear_only_system()?
                        .constant_value(self.context, subject)
                })
                .flatten()
        })?;
        u64::try_from(value).ok().filter(|&k| k < extent)
    }

    fn build_linear_system_with(&self, linear_only: bool) -> Option<CachedLinearSystem> {
        let mut count = 0;
        let mut has_math = false;
        for fact in &self.facts {
            match fact.proposition() {
                Proposition::IntegerMathEqual(..) => has_math = true,
                Proposition::Equal(..) => {}
                _ => continue,
            }
            count += 1;
            if count > MAX_EQUATIONS {
                return None;
            }
        }
        if count == 0 {
            return None;
        }
        let values = self.acyclic_value_equalities(linear_only);
        let mut has_non_value_equality_subject = false;
        let mut has_opaque_value_equality = false;
        let mut equality_value_ids = Vec::with_capacity(values.len());
        let mut equalities = Vec::with_capacity(values.len());
        for &index in &values {
            let prop = self.facts[index].proposition();
            if let Proposition::Equal(ScalarTerm::Value { id, .. }, definition) = prop {
                equality_value_ids.push(*id);
                if Form::of_scalar(definition).is_none() {
                    has_opaque_value_equality = true;
                }
            } else {
                has_non_value_equality_subject = true;
            }
            equalities.push(prop.clone());
        }
        equality_value_ids.sort_unstable();
        equality_value_ids.dedup();
        let has_equalities = !equalities.is_empty();
        let checked_equalities = has_equalities
            .then(|| OwnedCheckedValueEquations::check(self.context, equalities).ok())
            .flatten();
        let denoted = |context: &PropositionContext, proposition: &Proposition| {
            if !has_equalities {
                return Some(proposition.clone());
            }
            checked_equalities
                .as_ref()?
                .denotation(context, proposition)
                .ok()
        };
        let equations = self.linear_equations(&denoted);
        if equations.is_empty() {
            return None;
        }
        let forms: Vec<Form> = equations
            .iter()
            .map(|equation| Form::of(&equation.left)?.plus(&Form::of(&equation.right)?, -1))
            .collect::<Option<_>>()?;
        let basis = build_basis(&forms)?;
        if basis.is_empty() {
            return None;
        }
        let mut all_atoms: Vec<IntegerMathTerm> = basis
            .iter()
            .flat_map(|(_, row)| row.form.atoms.keys().cloned())
            .collect();
        all_atoms.sort();
        all_atoms.dedup();
        Some(CachedLinearSystem {
            has_math,
            has_opaque_value_equality,
            values,
            has_equalities,
            checked_equalities,
            has_non_value_equality_subject,
            equality_value_ids,
            equations,
            basis,
            all_atoms,
        })
    }

    /// `goal`, a fixed integer or mathematical equality, from a linear
    /// combination of the equations among the facts. Value equalities among
    /// the facts are substituted into the goal and every equation first, so
    /// an equality of addresses relates the embedded addresses it names.
    pub(in crate::proofs::prove) fn linear_equality(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if !matches!(
            goal,
            Proposition::Equal(..) | Proposition::IntegerMathEqual(..)
        ) {
            return None;
        }
        let (transported, left, right, selected, values) = {
            let system = self.linear_system()?;
            match system.solve_equality(self.context, goal) {
                Some(solution) => solution,
                None if system.has_opaque_value_equality => {
                    let linear_only = self.linear_only_system()?;
                    linear_only.solve_equality(self.context, goal)?
                }
                None => return None,
            }
        };
        let mut used = Vec::with_capacity(selected.len());
        for (equation, coefficient) in &selected {
            used.push((
                equation,
                *coefficient,
                self.linear_premise(equation, &values)?,
            ));
        }
        let forward = self.linear_chain(&left, &right, &used, 1, false)?;
        let backward = self.linear_chain(&right, &left, &used, -1, false)?;
        let proof = match &transported {
            Proposition::Equal(scalar_left, scalar_right) => {
                let assumptions = self.assumptions.len();
                let restated = |proof: ProofNode, left: &ScalarTerm, right: &ScalarTerm| {
                    proof_admission::restate_integer_relation(
                        Proposition::LessOrEqual(left.clone(), right.clone()),
                        proof,
                        assumptions,
                    )
                };
                node(
                    transported.clone(),
                    ProofRule::IntegerOrderAntisymmetry {
                        forward: Box::new(restated(forward, scalar_left, scalar_right)),
                        backward: Box::new(restated(backward, scalar_right, scalar_left)),
                    },
                )
            }
            _ => node(
                transported.clone(),
                ProofRule::IntegerOrderAntisymmetry {
                    forward: Box::new(forward),
                    backward: Box::new(backward),
                },
            ),
        };
        if &transported == goal {
            return Some(proof);
        }
        let equalities = values
            .iter()
            .map(|&index| self.compound_order_fact_arc(index))
            .collect();
        Some(node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise: Arc::new(proof),
                equalities,
            },
        ))
    }

    /// `goal`, a fixed integer or mathematical order (`<=` or `<`), when
    /// `left - right` reduces to a non-positive (or negative for `<`) integer
    /// constant modulo a linear combination of the equations among the facts.
    pub(in crate::proofs::prove) fn linear_order(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let strict = match goal {
            Proposition::LessOrEqual(..) | Proposition::IntegerMathLessOrEqual(..) => false,
            Proposition::LessThan(..) | Proposition::IntegerMathLessThan(..) => true,
            _ => return None,
        };
        let Some((transported, left, right, selected, values)) = (|| {
            let system = self.linear_system()?;
            match system.solve_order(self.context, goal, strict) {
                Some(solution) => Some(solution),
                None if system.has_opaque_value_equality => {
                    let linear_only = self.linear_only_system()?;
                    linear_only.solve_order(self.context, goal, strict)
                }
                None => None,
            }
        })() else {
            if !strict {
                if let Proposition::IntegerMathLessOrEqual(goal_left, goal_right) = goal {
                    let candidates: Vec<(usize, IntegerMathTerm, usize)> = self
                        .facts
                        .iter()
                        .enumerate()
                        .filter_map(|(index, fact)| match fact.proposition() {
                            Proposition::IntegerMathLessOrEqual(prem_left, prem_right)
                                if prem_right == goal_right && prem_left != goal_left =>
                            {
                                Some((index, prem_left.clone(), 0))
                            }
                            Proposition::IntegerMathLessOrEqual(prem_left, prem_right)
                                if prem_left == goal_left && prem_right != goal_right =>
                            {
                                Some((index, prem_right.clone(), 1))
                            }
                            _ => None,
                        })
                        .collect();
                    for (index, prem_term, endpoint) in candidates {
                        let target_term = if endpoint == 0 { goal_left } else { goal_right };
                        if let Some(equality) = self.linear_equality(
                            &Proposition::IntegerMathEqual(prem_term, target_term.clone()),
                        ) {
                            return Some(node(
                                goal.clone(),
                                ProofRule::IntegerOrderSubstitution {
                                    relation: Box::new(self.facts[index].proof(&self.facts)),
                                    equality: Box::new(equality),
                                    endpoint,
                                },
                            ));
                        }
                    }
                }
                if let Some(proof) = self.linear_order_from_premise(goal) {
                    return Some(proof);
                }
            }
            return None;
        };
        let mut used = Vec::with_capacity(selected.len());
        for (equation, coefficient) in &selected {
            used.push((
                equation,
                *coefficient,
                self.linear_premise(equation, &values)?,
            ));
        }
        let proof = self.linear_chain(&left, &right, &used, 1, strict)?;
        let proof = match &transported {
            Proposition::LessOrEqual(..) | Proposition::LessThan(..) => {
                proof_admission::restate_integer_relation(
                    transported.clone(),
                    proof,
                    self.assumptions.len(),
                )
            }
            _ => proof,
        };
        if &transported == goal {
            return Some(proof);
        }
        let equalities = values
            .iter()
            .map(|&index| self.compound_order_fact_arc(index))
            .collect();
        Some(node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise: Arc::new(proof),
                equalities,
            },
        ))
    }

    /// The integer value equalities among the facts that substitute without
    /// a cycle: each defines a subject not yet defined, by a term that does
    /// not reach that subject through the definitions already kept.
    ///
    /// When `linear_only` is set, skip replacing a `ScalarTerm::Value` with a
    /// term `Form::of_scalar` cannot expand (such as a layout `Application` or
    /// `StructuralRead`): substituting that opaque term inside `ExactInteger*`
    /// prevents both `Form::of_scalar` and the kernel's `lift_exact_integer_term`
    /// from expanding the arithmetic, while the equality itself still enters
    /// `linear_equations` as a linear equation.
    fn acyclic_value_equalities(&self, linear_only: bool) -> Vec<usize> {
        let mut kept = Vec::new();
        let mut definitions: std::collections::HashMap<
            &ScalarTerm,
            Vec<ScalarTerm>,
            CandidateHash,
        > = std::collections::HashMap::with_hasher(CandidateHash::default());
        for (index, fact) in self.facts.iter().enumerate() {
            let Proposition::Equal(
                subject @ (ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }),
                definition,
            ) = fact.proposition()
            else {
                continue;
            };
            if subject == definition
                || subject.scalar_type().as_integer().is_none()
                || (linear_only
                    && matches!(subject, ScalarTerm::Value { .. })
                    && Form::of_scalar(definition).is_none())
                || definitions.contains_key(subject)
            {
                continue;
            }
            let mut direct = Vec::new();
            collect_term_subjects(definition, &mut direct);
            let mut seen: std::collections::HashSet<&ScalarTerm, CandidateHash> =
                std::collections::HashSet::with_hasher(CandidateHash::default());
            let mut worklist: Vec<&ScalarTerm> = Vec::with_capacity(direct.len());
            let mut reaches_subject = false;
            for term in &direct {
                if term == subject {
                    reaches_subject = true;
                    break;
                }
                if seen.insert(term) {
                    worklist.push(term);
                }
            }
            while !reaches_subject {
                let Some(term) = worklist.pop() else {
                    break;
                };
                if let Some(uses) = definitions.get(term) {
                    for used in uses {
                        if used == subject {
                            reaches_subject = true;
                            break;
                        }
                        if seen.insert(used) {
                            worklist.push(used);
                        }
                    }
                }
            }
            if reaches_subject {
                continue;
            }
            definitions.insert(subject, direct);
            kept.push(index);
        }
        kept
    }

    /// Every mathematical equation among the facts, and every fixed integer
    /// equality read as one, after substituting the value equalities.
    fn linear_equations(
        &self,
        denoted: &dyn Fn(&PropositionContext, &Proposition) -> Option<Proposition>,
    ) -> Vec<Equation> {
        self.facts
            .iter()
            .enumerate()
            .filter_map(|(fact, premise)| {
                let stated = premise.proposition();
                let lifted;
                let mathematical = match stated {
                    Proposition::IntegerMathEqual(..) => stated,
                    Proposition::Equal(..) => {
                        lifted = proof_admission::lift_fixed_integer_relation(stated)?;
                        &lifted
                    }
                    _ => return None,
                };
                let mut denoted_prop = denoted(self.context, mathematical)?;
                match &mut denoted_prop {
                    Proposition::IntegerMathEqual(left, right) if left != right => {
                        let zero = IntegerMathTerm::literal(
                            semantic_vocabulary::IntegerValue::Unsigned(0),
                        );
                        Some(Equation {
                            left: std::mem::replace(left, zero.clone()),
                            right: std::mem::replace(right, zero),
                            fact,
                        })
                    }
                    _ => None,
                }
            })
            .collect()
    }

    /// Materialize a premise only after elimination selects it for the certificate.
    fn linear_premise(&mut self, equation: &Equation, values: &[usize]) -> Option<ProofNode> {
        let mut proof = self.compound_order_fact(equation.fact);
        if matches!(proof.conclusion, Proposition::Equal(..)) {
            let lifted = proof_admission::lift_fixed_integer_relation(&proof.conclusion)?;
            proof =
                proof_admission::restate_integer_relation(lifted, proof, self.assumptions.len());
        }
        let goal = Proposition::IntegerMathEqual(equation.left.clone(), equation.right.clone());
        if goal == proof.conclusion {
            return Some(proof);
        }
        Some(node(
            goal,
            ProofRule::ValueEqualityTransport {
                premise: Arc::new(proof),
                equalities: values
                    .iter()
                    .map(|&index| self.compound_order_fact_arc(index))
                    .collect(),
            },
        ))
    }

    /// `from <= to` (or `from < to` when `strict`) over mathematical integers,
    /// where `from - to` is `sign` times the combination `coefficients` of
    /// `equations` plus a non-positive (or negative) integer residual.
    fn linear_chain(
        &self,
        from: &IntegerMathTerm,
        to: &IntegerMathTerm,
        equations: &[(&Equation, i128, ProofNode)],
        sign: i128,
        strict: bool,
    ) -> Option<ProofNode> {
        let order = |left: &IntegerMathTerm, right: &IntegerMathTerm| {
            Proposition::IntegerMathLessOrEqual(left.clone(), right.clone())
        };
        let mut chain = self.closed(order(from, from))?;
        let mut end = from.clone();
        for (equation, coefficient, proof) in equations {
            let uses = coefficient.checked_mul(sign)?;
            // `low <= high` from the equation, oriented so that rewriting
            // `low` to `high` subtracts `low - high` from the endpoint.
            let (low, high, endpoint) = if uses > 0 {
                (&equation.left, &equation.right, 1)
            } else {
                (&equation.right, &equation.left, 0)
            };
            let start = &equation.left;
            let reflexive = self.closed(order(start, start))?;
            let relation = node(
                order(low, high),
                ProofRule::IntegerOrderSubstitution {
                    relation: Box::new(reflexive),
                    equality: Box::new(proof.clone()),
                    endpoint,
                },
            );
            // Scale the oriented equation before translating it to the current endpoint.
            let relation = if uses.unsigned_abs() == 1 {
                relation
            } else {
                let factor = literal_term(uses.checked_abs()?)?;
                let nonnegative = self.closed(order(&literal_term(0)?, &factor))?;
                let product = |term: &IntegerMathTerm| {
                    IntegerMathTerm::Multiply(Box::new(factor.clone()), Box::new(term.clone()))
                };
                node(
                    order(&product(low), &product(high)),
                    ProofRule::IntegerMultiplyOrder {
                        nonnegative: Box::new(nonnegative),
                        relation: Box::new(relation),
                    },
                )
            };
            let (scaled_low, _) = ends(&relation)?;
            let offset = Form::of(&end)?.plus(&Form::of(scaled_low)?, -1)?.term()?;
            let translated = translate(relation, offset)?;
            let (shifted_low, shifted_high) = ends(&translated)?;
            let regrouped = self.closed(order(&end, shifted_low))?;
            end = shifted_high.clone();
            chain = chain_math(chain_math(chain, regrouped)?, translated)?;
        }
        let closing = if strict {
            self.closed(Proposition::IntegerMathLessThan(end, to.clone()))?
        } else {
            self.closed(order(&end, to))?
        };
        chain_math(chain, closing)
    }

    fn linear_order_premises(&self) -> Option<&CachedLinearOrderPremises> {
        self.linear_order_premises
            .get_or_init(|| self.build_linear_order_premises().map(Box::new))
            .as_deref()
    }

    fn build_linear_order_premises(&self) -> Option<CachedLinearOrderPremises> {
        let equation_count = self
            .facts
            .iter()
            .filter(|fact| {
                matches!(
                    fact.proposition(),
                    Proposition::IntegerMathEqual(..) | Proposition::Equal(..)
                )
            })
            .take(MAX_EQUATIONS + 1)
            .count();
        if equation_count > MAX_EQUATIONS {
            return None;
        }
        let values = self.acyclic_value_equalities(true);
        let equalities: Vec<Proposition> = values
            .iter()
            .map(|&index| self.facts[index].proposition().clone())
            .collect();
        let checked = (!equalities.is_empty())
            .then(|| OwnedCheckedValueEquations::check(self.context, equalities).ok())
            .flatten();
        if !values.is_empty() && checked.is_none() {
            return None;
        }
        let denoted = |context: &PropositionContext, prop: &Proposition| -> Option<Proposition> {
            match &checked {
                None => Some(prop.clone()),
                Some(checked) => checked.denotation(context, prop).ok(),
            }
        };
        let mut premises = Vec::new();
        for index in 0..self.facts.len() {
            let prop = self.facts[index].proposition();
            let (prem_math, subtract_offset) = match prop {
                Proposition::LessOrEqual(
                    pl,
                    ScalarTerm::ExactIntegerSubtract {
                        scalar_type,
                        left: end,
                        right: off,
                    },
                ) if scalar_type.is_computational()
                    && pl.scalar_type().as_integer() == Some(*scalar_type) =>
                {
                    let Some(pl_m) = IntegerMathTerm::embed(pl.clone()) else {
                        continue;
                    };
                    let Some(end_m) = IntegerMathTerm::embed(end.as_ref().clone()) else {
                        continue;
                    };
                    let Some(off_m) = IntegerMathTerm::embed(off.as_ref().clone()) else {
                        continue;
                    };
                    let shifted = Proposition::IntegerMathLessOrEqual(
                        IntegerMathTerm::Add(Box::new(pl_m), Box::new(off_m.clone())),
                        end_m,
                    );
                    (shifted, Some(off_m))
                }
                Proposition::LessOrEqual(pl, pr)
                    if pl.scalar_type() == pr.scalar_type()
                        && pl
                            .scalar_type()
                            .as_integer()
                            .is_some_and(|ty| ty.is_computational() || ty.is_address()) =>
                {
                    let Some(lifted) = proof_admission::lift_fixed_integer_relation(prop) else {
                        continue;
                    };
                    (lifted, None)
                }
                Proposition::IntegerMathLessOrEqual(..) => (prop.clone(), None),
                _ => continue,
            };
            let Some(prem_den) = denoted(self.context, &prem_math) else {
                continue;
            };
            let Proposition::IntegerMathLessOrEqual(prem_l, prem_r) = &prem_den else {
                continue;
            };
            let Some(prem_l_form) = Form::of(prem_l) else {
                continue;
            };
            let Some(prem_r_form) = Form::of(prem_r) else {
                continue;
            };
            premises.push(CachedOrderPremise {
                index,
                prem_math,
                subtract_offset,
                prem_l: prem_l.clone(),
                prem_r: prem_r.clone(),
                prem_den,
                prem_l_form,
                prem_r_form,
            });
        }
        if premises.is_empty() {
            return None;
        }
        Some(CachedLinearOrderPremises {
            values,
            checked,
            premises,
        })
    }

    /// Prove `goal` (`a <= b`) from a single order premise `pl <= pr` (or
    /// `pl <= end - off`, read as `pl + off <= end`) when both `pl - a` and
    /// `b - pr` reduce to nonnegative linear combinations of nonnegative atoms
    /// after substituting acyclic value definitions.
    fn linear_order_from_premise(&mut self, goal: &Proposition) -> Option<ProofNode> {
        let is_scalar = matches!(goal, Proposition::LessOrEqual(..));
        if !matches!(
            goal,
            Proposition::LessOrEqual(..) | Proposition::IntegerMathLessOrEqual(..)
        ) {
            return None;
        }
        let (transported_goal, goal_l, goal_r, matches_found, values) = {
            let cached = self.linear_order_premises()?;
            let transported_goal = match &cached.checked {
                None => goal.clone(),
                Some(checked) => checked.denotation(self.context, goal).ok()?,
            };
            let goal_math = match &transported_goal {
                Proposition::LessOrEqual(left, right)
                    if left.scalar_type() == right.scalar_type()
                        && left
                            .scalar_type()
                            .as_integer()
                            .is_some_and(|ty| ty.is_computational() || ty.is_address()) =>
                {
                    proof_admission::lift_fixed_integer_relation(&transported_goal)?
                }
                Proposition::IntegerMathLessOrEqual(..) => transported_goal.clone(),
                _ => return None,
            };
            let Proposition::IntegerMathLessOrEqual(goal_l, goal_r) = &goal_math else {
                return None;
            };
            let goal_l_form = Form::of(goal_l)?;
            let goal_r_form = Form::of(goal_r)?;
            let mut matches_found = Vec::new();
            for (pos, premise) in cached.premises.iter().enumerate() {
                let Some(diff_left) = premise.prem_l_form.clone().plus(&goal_l_form, -1) else {
                    continue;
                };
                let Some(diff_right) = goal_r_form.clone().plus(&premise.prem_r_form, -1) else {
                    continue;
                };
                if is_nonnegative_form(&diff_left) && is_nonnegative_form(&diff_right) {
                    matches_found.push((pos, diff_left, diff_right));
                }
            }
            if matches_found.is_empty() {
                return None;
            }
            (
                transported_goal,
                goal_l.clone(),
                goal_r.clone(),
                matches_found,
                cached.values.clone(),
            )
        };

        for (pos, diff_left, diff_right) in matches_found {
            let (index, prem_math, subtract_offset, prem_den, prem_l, prem_r) = {
                let premise = &self.linear_order_premises()?.premises[pos];
                (
                    premise.index,
                    premise.prem_math.clone(),
                    premise.subtract_offset.clone(),
                    premise.prem_den.clone(),
                    premise.prem_l.clone(),
                    premise.prem_r.clone(),
                )
            };
            let Some(left_bridge) = self.prove_nonneg_form_order(&goal_l, &prem_l, &diff_left)
            else {
                continue;
            };
            let Some(right_bridge) = self.prove_nonneg_form_order(&prem_r, &goal_r, &diff_right)
            else {
                continue;
            };
            let raw_prem = self.compound_order_fact(index);
            let mut prem_math_proof = if matches!(raw_prem.conclusion, Proposition::LessOrEqual(..))
            {
                let lifted = proof_admission::lift_fixed_integer_relation(&raw_prem.conclusion)?;
                proof_admission::restate_integer_relation(lifted, raw_prem, self.assumptions.len())
            } else {
                raw_prem
            };
            if let Some(off_m) = subtract_offset {
                let shifted = translate(prem_math_proof, off_m)?;
                let (_, shifted_high) = ends(&shifted)?;
                let Proposition::IntegerMathLessOrEqual(_, end_m) = &prem_math else {
                    return None;
                };
                let into_end = self.closed(Proposition::IntegerMathLessOrEqual(
                    shifted_high.clone(),
                    end_m.clone(),
                ))?;
                prem_math_proof = chain_math(shifted, into_end)?;
            }
            let prem_den_proof = if prem_math_proof.conclusion == prem_den {
                prem_math_proof
            } else {
                let eqs = values
                    .iter()
                    .map(|&idx| self.compound_order_fact_arc(idx))
                    .collect();
                node(
                    prem_den.clone(),
                    ProofRule::ValueEqualityTransport {
                        premise: Arc::new(prem_math_proof),
                        equalities: eqs,
                    },
                )
            };
            let Some(chained) = chain_math(chain_math(left_bridge, prem_den_proof)?, right_bridge)
            else {
                continue;
            };
            let transported_proof = if is_scalar {
                proof_admission::restate_integer_relation(
                    transported_goal.clone(),
                    chained,
                    self.assumptions.len(),
                )
            } else {
                chained
            };
            if &transported_proof.conclusion == goal {
                return Some(transported_proof);
            }
            let eqs = values
                .iter()
                .map(|&idx| self.compound_order_fact_arc(idx))
                .collect();
            return Some(node(
                goal.clone(),
                ProofRule::ValueEqualityTransport {
                    premise: Arc::new(transported_proof),
                    equalities: eqs,
                },
            ));
        }
        None
    }

    fn nonnegative_math_atom(&mut self, atom: &IntegerMathTerm) -> Option<ProofNode> {
        let zero = literal_term(0)?;
        let goal = Proposition::IntegerMathLessOrEqual(zero, atom.clone());
        if let Some(proof) = self.closed(goal.clone()) {
            return Some(proof);
        }
        if let Some(proof) = self.carrier_order(&goal) {
            return Some(proof);
        }
        if let Some(index) = self.exact_fact(&goal) {
            return Some(self.facts[index].proof(&self.facts));
        }
        if let IntegerMathTerm::MathValue { source_type, value } = atom
            && let Some(bound) = self.bound(*value, Direction::Lower)
            && bound
                .literal
                .compare(*source_type, &source_type.zero().into())
                != Some(Ordering::Less)
        {
            let zero_scalar = ScalarTerm::integer(*source_type, source_type.zero()).ok()?;
            let bound_scalar = bound.literal.scalar(*source_type)?;
            let bridge = self.closed(Proposition::LessOrEqual(zero_scalar, bound_scalar))?;
            let zero_le = chain(bridge, bound.proof).ok()?;
            return Some(proof_admission::restate_integer_relation(
                goal,
                zero_le,
                self.assumptions.len(),
            ));
        }
        None
    }

    fn prove_nonneg_form_order(
        &mut self,
        base: &IntegerMathTerm,
        target: &IntegerMathTerm,
        form: &Form,
    ) -> Option<ProofNode> {
        if form.is_zero() {
            return self.closed(Proposition::IntegerMathLessOrEqual(
                base.clone(),
                target.clone(),
            ));
        }
        let zero = literal_term(0)?;
        let mut cur_term = literal_term(form.constant)?;
        let mut nonneg_proof = self.closed(Proposition::IntegerMathLessOrEqual(
            zero.clone(),
            cur_term.clone(),
        ))?;
        for (atom, coefficient) in &form.atoms {
            if *coefficient <= 0 {
                return None;
            }
            let atom_nonneg = self.nonnegative_math_atom(atom)?;
            let (scaled, term_nonneg) = if *coefficient == 1 {
                (atom.clone(), atom_nonneg)
            } else {
                let coeff_lit = literal_term(*coefficient)?;
                let coeff_nonneg = self.closed(Proposition::IntegerMathLessOrEqual(
                    zero.clone(),
                    coeff_lit.clone(),
                ))?;
                let scaled_prod =
                    IntegerMathTerm::Multiply(Box::new(coeff_lit.clone()), Box::new(atom.clone()));
                let mul_zero =
                    IntegerMathTerm::Multiply(Box::new(coeff_lit), Box::new(zero.clone()));
                let step = node(
                    Proposition::IntegerMathLessOrEqual(mul_zero.clone(), scaled_prod.clone()),
                    ProofRule::IntegerMultiplyOrder {
                        nonnegative: Box::new(coeff_nonneg),
                        relation: Box::new(atom_nonneg),
                    },
                );
                let into =
                    self.closed(Proposition::IntegerMathLessOrEqual(zero.clone(), mul_zero))?;
                (scaled_prod, chain_math(into, step)?)
            };
            let shifted = translate(term_nonneg, cur_term.clone())?;
            let (s_lo, s_hi) = ends(&shifted)?;
            let next_term = IntegerMathTerm::Add(Box::new(cur_term.clone()), Box::new(scaled));
            let into = self.closed(Proposition::IntegerMathLessOrEqual(cur_term, s_lo.clone()))?;
            let out = self.closed(Proposition::IntegerMathLessOrEqual(
                s_hi.clone(),
                next_term.clone(),
            ))?;
            let step = chain_math(chain_math(into, shifted)?, out)?;
            nonneg_proof = chain_math(nonneg_proof, step)?;
            cur_term = next_term;
        }
        let shifted = translate(nonneg_proof, base.clone())?;
        let (s_lo, s_hi) = ends(&shifted)?;
        let into = self.closed(Proposition::IntegerMathLessOrEqual(
            base.clone(),
            s_lo.clone(),
        ))?;
        let out = self.closed(Proposition::IntegerMathLessOrEqual(
            s_hi.clone(),
            target.clone(),
        ))?;
        chain_math(chain_math(into, shifted)?, out)
    }
}

fn is_nonnegative_form(form: &Form) -> bool {
    form.constant >= 0 && form.atoms.len() <= 16 && form.atoms.values().all(|&c| c > 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn elimination_requires_whole_uses_even_with_an_exact_rational_solution() {
        let variable = IntegerMathTerm::MathValue {
            source_type: IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64).unwrap(),
            value: ValueId::new(1).unwrap(),
        };
        let unit = Form::atom(&variable);
        let doubled = unit.scaled(2).unwrap();
        assert_eq!(
            combination(&doubled, std::slice::from_ref(&unit)),
            Some(vec![2])
        );
        assert_eq!(combination(&unit, &[doubled]), None);
    }
}
