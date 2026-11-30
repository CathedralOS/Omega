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

/// The most equation uses one chain may take, counting a coefficient of `k`
/// as `k` uses.
const MOST_STEPS: u128 = 32;
const MAX_EQUATIONS: usize = 64;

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
        let exact_ring = |integer: &IntegerType| {
            integer.carrier() == IntegerCarrier::Fixed && !integer.is_address()
        };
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
            ScalarTerm::IntegerExactCast {
                source_type,
                target_type,
                operand,
            } if exact_ring(source_type)
                && exact_ring(target_type)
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
    fn eliminate(&mut self, previous: &Row, pivot: &IntegerMathTerm) -> Option<()> {
        let Some(&value) = self.form.atoms.get(pivot) else {
            return Some(());
        };
        let leading = previous.form.atoms[pivot];
        let (mut a, mut b) = (leading.unsigned_abs(), value.unsigned_abs());
        while b != 0 {
            (a, b) = (b, a % b);
        }
        let divisor = i128::try_from(a).ok()?;
        let scale = leading.checked_div(divisor)?;
        let subtract = value.checked_div(divisor)?;
        self.form = self
            .form
            .scaled(scale)?
            .plus(&previous.form, subtract.checked_neg()?)?;
        for (count, other) in self.uses.iter_mut().zip(&previous.uses) {
            *count = count
                .checked_mul(scale)?
                .checked_sub(other.checked_mul(subtract)?)?;
        }
        Some(())
    }
}

/// Pre-reduced linear system over a `Prover`'s fixed equation facts.
pub(in crate::proofs::prove) struct CachedLinearSystem {
    has_math: bool,
    values: Vec<usize>,
    equalities: Vec<Proposition>,
    has_non_value_equality_subject: bool,
    equality_value_ids: Vec<ValueId>,
    equations: Vec<Equation>,
    basis: Vec<(IntegerMathTerm, Row)>,
    all_atoms: Vec<IntegerMathTerm>,
}

impl CachedLinearSystem {
    fn denoted(
        &self,
        context: &PropositionContext,
        proposition: &Proposition,
    ) -> Option<Proposition> {
        if self.equalities.is_empty() {
            return Some(proposition.clone());
        }
        if !self.has_non_value_equality_subject && self.is_bare_unaffected_relation(proposition) {
            return Some(proposition.clone());
        }
        check_value_equality_denotation(context, proposition, self.equalities.iter()).ok()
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
        for (pivot, previous) in &basis {
            row.eliminate(previous, pivot)?;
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
        values: Vec::new(),
        equalities: Vec::new(),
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
    /// Substitute stated equations for the individual factors of two products.
    /// The closed integer kernel compares the expanded products as polynomials.
    /// Each substitution is replayed by congruence, even if a factor is zero.
    pub(in crate::proofs::prove) fn product_equality(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let Proposition::IntegerMathEqual(
            left @ IntegerMathTerm::Multiply(..),
            right @ IntegerMathTerm::Multiply(..),
        ) = goal
        else {
            return None;
        };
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
        let equations = self.linear_equations(&|_, fact| Some(fact.clone()));
        let mut terms = [left.clone(), right.clone()];
        let mut steps = Vec::new();
        for side in 0..terms.len() {
            for position in 0..2 {
                let IntegerMathTerm::Multiply(first, second) = &terms[side] else {
                    return None;
                };
                let factor = if position == 0 { &**first } else { &**second };
                if !matches!(
                    factor,
                    IntegerMathTerm::MathValue { .. } | IntegerMathTerm::Embed(_)
                ) {
                    continue;
                }
                let replacement = equations.iter().find_map(|eq| {
                    if factor == &eq.left {
                        Some((eq, &eq.right))
                    } else if factor == &eq.right
                        && !matches!(
                            eq.left,
                            IntegerMathTerm::Embed(_) | IntegerMathTerm::MathValue { .. }
                        )
                    {
                        Some((eq, &eq.left))
                    } else {
                        None
                    }
                });
                if let Some((equation, value)) = replacement {
                    let product = if position == 0 {
                        IntegerMathTerm::Multiply(Box::new(value.clone()), second.clone())
                    } else {
                        IntegerMathTerm::Multiply(first.clone(), Box::new(value.clone()))
                    };
                    steps.push((terms.clone(), side, equation));
                    terms[side] = product;
                }
            }
        }
        if steps.is_empty() {
            return None;
        }
        let order = |terms: &[IntegerMathTerm; 2], reverse: usize| {
            Proposition::IntegerMathLessOrEqual(terms[reverse].clone(), terms[1 - reverse].clone())
        };
        let mut forward = self.closed(order(&terms, 0))?;
        let mut backward = self.closed(order(&terms, 1))?;
        for (original, side, equation) in steps.into_iter().rev() {
            let equality = self.linear_premise(equation, &[])?;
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
        Some(node(
            goal.clone(),
            ProofRule::IntegerOrderAntisymmetry {
                forward: Box::new(forward),
                backward: Box::new(backward),
            },
        ))
    }

    fn linear_system(&self) -> Option<&CachedLinearSystem> {
        self.linear_system
            .get_or_init(|| self.build_linear_system().map(Box::new))
            .as_deref()
    }

    fn build_linear_system(&self) -> Option<CachedLinearSystem> {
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
        let values = self.acyclic_value_equalities();
        let mut has_non_value_equality_subject = false;
        let mut equality_value_ids = Vec::with_capacity(values.len());
        let mut equalities = Vec::with_capacity(values.len());
        for &index in &values {
            let prop = self.facts[index].proposition();
            if let Proposition::Equal(ScalarTerm::Value { id, .. }, _) = prop {
                equality_value_ids.push(*id);
            } else {
                has_non_value_equality_subject = true;
            }
            equalities.push(prop.clone());
        }
        equality_value_ids.sort_unstable();
        equality_value_ids.dedup();
        let denoted = |context: &PropositionContext, proposition: &Proposition| {
            if equalities.is_empty() {
                return Some(proposition.clone());
            }
            check_value_equality_denotation(context, proposition, equalities.iter()).ok()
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
            values,
            equalities,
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
            if !system.has_math {
                return None;
            }
            let transported = system.denoted(self.context, goal)?;
            let (left, right) = match &transported {
                Proposition::Equal(left, right)
                    if left.scalar_type() == right.scalar_type()
                        && left.scalar_type().as_integer().is_some_and(|integer| {
                            integer.carrier() == IntegerCarrier::Fixed && !integer.is_address()
                        }) =>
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
            let (coefficients, residual) = system.reduce_target(&target)?;
            if residual != 0 {
                return None;
            }
            let steps = coefficients
                .iter()
                .try_fold(0u128, |sum, c| sum.checked_add(c.unsigned_abs()))?;
            if steps == 0 || steps > MOST_STEPS {
                return None;
            }
            let selected: Vec<(Equation, i128)> = system
                .equations
                .iter()
                .zip(coefficients)
                .filter(|(_, coefficient)| *coefficient != 0)
                .map(|(equation, coefficient)| (equation.clone(), coefficient))
                .collect();
            (transported, left, right, selected, system.values.clone())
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
        let (transported, left, right, selected, values) = {
            let system = self.linear_system()?;
            let transported = system.denoted(self.context, goal)?;
            let (left, right) = match &transported {
                Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right)
                    if left.scalar_type() == right.scalar_type()
                        && left.scalar_type().as_integer().is_some_and(|integer| {
                            integer.carrier() == IntegerCarrier::Fixed && !integer.is_address()
                        }) =>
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
            let (coefficients, residual) = system.reduce_target(&target)?;
            if strict {
                if residual >= 0 {
                    return None;
                }
            } else if residual > 0 {
                return None;
            }
            let steps = coefficients
                .iter()
                .try_fold(0u128, |sum, c| sum.checked_add(c.unsigned_abs()))?;
            if steps == 0 || steps > MOST_STEPS {
                return None;
            }
            let selected: Vec<(Equation, i128)> = system
                .equations
                .iter()
                .zip(coefficients)
                .filter(|(_, coefficient)| *coefficient != 0)
                .map(|(equation, coefficient)| (equation.clone(), coefficient))
                .collect();
            (transported, left, right, selected, system.values.clone())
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
    fn acyclic_value_equalities(&self) -> Vec<usize> {
        let mut kept = Vec::new();
        let mut definitions: Vec<(ScalarTerm, Vec<ScalarTerm>)> = Vec::new();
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
                || definitions.iter().any(|(defined, _)| defined == subject)
            {
                continue;
            }
            let mut reached = Vec::new();
            collect_term_subjects(definition, &mut reached);
            let direct = reached.clone();
            let mut cursor = 0;
            while let Some(term) = reached.get(cursor).cloned() {
                cursor += 1;
                if let Some((_, uses)) = definitions.iter().find(|(defined, _)| *defined == term) {
                    for used in uses {
                        if !reached.contains(used) {
                            reached.push(used.clone());
                        }
                    }
                }
            }
            if reached.contains(subject) {
                continue;
            }
            definitions.push((subject.clone(), direct));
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
                match denoted(self.context, mathematical)? {
                    Proposition::IntegerMathEqual(left, right) if left != right => {
                        Some(Equation { left, right, fact })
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
            for _ in 0..uses.unsigned_abs() {
                let offset = Form::of(&end)?.plus(&Form::of(low)?, -1)?.term()?;
                let translated = translate(relation.clone(), offset)?;
                let (shifted_low, shifted_high) = ends(&translated)?;
                let regrouped = self.closed(order(&end, shifted_low))?;
                end = shifted_high.clone();
                chain = chain_math(chain_math(chain, regrouped)?, translated)?;
            }
        }
        let closing = if strict {
            self.closed(Proposition::IntegerMathLessThan(end, to.clone()))?
        } else {
            self.closed(order(&end, to))?
        };
        chain_math(chain, closing)
    }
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
