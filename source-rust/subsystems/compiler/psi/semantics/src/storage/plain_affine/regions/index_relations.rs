//! Proved scalar equalities and disequalities between array index selectors.
//!
//! Runtime-indexed moves and stores need to know whether two selectors name the
//! same element (`Equal`), two distinct elements (`NotEqual`), or cannot be
//! related (`Unknown`). Every answer comes from exact integer definitions, the
//! machine's entry `requires` clauses, and dominating branch guards; unproved
//! pairs stay `Unknown` and never authorize a read or restoration.

use crate::control_graph::{DominatorTree, checked_dominators};
use semantic_vocabulary::{
    BlockId, IntegerMathTerm as Term, IntegerValue, Proposition, ScalarTerm, ScalarType, ValueId,
};
use std::cmp::Ordering;
use terminal_psi::{
    OperationKind as Op, TerminalMachine, TerminalMachineResult, TerminalModule, Terminator,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IndexSelector {
    Fixed(u64),
    Runtime(ValueId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IndexRelation {
    Equal,
    NotEqual,
    Unknown,
}

#[derive(Clone)]
enum BoolFact {
    Literal(bool),
    Equal(Term, Term),
    Less(Term, Term),
    AtMost(Term, Term),
    Not(Box<BoolFact>),
}

impl BoolFact {
    fn negate(self) -> Self {
        match self {
            Self::Literal(value) => Self::Literal(!value),
            Self::Not(inner) => *inner,
            other => Self::Not(Box::new(other)),
        }
    }

    fn assume(&self, truth: bool, bounds: &mut IndexBounds) {
        match (self, truth) {
            (Self::Not(inner), truth) => inner.assume(!truth, bounds),
            (Self::Equal(a, b), true) => bounds.add_equal(a.clone(), b.clone()),
            (Self::Equal(a, b), false) => bounds.add_not_equal(a.clone(), b.clone()),
            (Self::Less(a, b), true) => bounds.add_strict(a.clone(), b.clone()),
            (Self::Less(a, b), false) => bounds.add_weak(b.clone(), a.clone()),
            (Self::AtMost(a, b), true) => bounds.add_weak(a.clone(), b.clone()),
            (Self::AtMost(a, b), false) => bounds.add_strict(b.clone(), a.clone()),
            (Self::Literal(_), _) => {}
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct IndexBounds {
    /// Representative map for atomic terms known equal (`alias -> rep`), sorted by alias.
    equal: Vec<(Term, Term)>,
    /// Non-atomic equalities (`lhs == rhs`).
    equations: Vec<(Term, Term)>,
    /// Weak order facts (`a <= b`), sorted unique.
    weak: Vec<(Term, Term)>,
    /// Strict order facts (`a < b`), sorted unique.
    strict: Vec<(Term, Term)>,
    /// Explicit disequality facts (`a != b`), sorted unique.
    not_equal: Vec<(Term, Term)>,
}

const MAX_BOUND_FACTS: usize = 512;

fn is_atom(term: &Term) -> bool {
    matches!(
        term,
        Term::MathValue { .. } | Term::Embed(_) | Term::IntegerLiteral(_)
    )
}

fn eval_constant_i128(term: &Term) -> Option<i128> {
    match term {
        Term::IntegerLiteral(literal) => {
            if literal.negative() {
                if literal.magnitude() == (i128::MAX as u128) + 1 {
                    Some(i128::MIN)
                } else {
                    i128::try_from(literal.magnitude()).ok().map(|v| -v)
                }
            } else {
                i128::try_from(literal.magnitude()).ok()
            }
        }
        Term::Add(a, b) => eval_constant_i128(a)?.checked_add(eval_constant_i128(b)?),
        Term::Subtract(a, b) => eval_constant_i128(a)?.checked_sub(eval_constant_i128(b)?),
        Term::Multiply(a, b) => eval_constant_i128(a)?.checked_mul(eval_constant_i128(b)?),
        _ => None,
    }
}

fn eval_constant_u64(term: &Term) -> Option<u64> {
    let value = eval_constant_i128(term)?;
    u64::try_from(value).ok()
}

fn within_budget(a: &Term, b: &Term) -> bool {
    closed_predicates::check_integer_math_term_size(a, b).is_ok()
}

fn embed_scalar(term: &ScalarTerm) -> Option<Term> {
    let embedded = Term::embed(term.clone())?;
    within_budget(&embedded, &embedded).then_some(embedded)
}

impl IndexBounds {
    fn fact_count(&self) -> usize {
        self.equal.len()
            + self.equations.len()
            + self.weak.len()
            + self.strict.len()
            + self.not_equal.len()
    }

    fn representative<'a>(&'a self, term: &'a Term) -> &'a Term {
        let mut current = term;
        for _ in 0..=self.equal.len() {
            match sorted_get(&self.equal, current) {
                Some(next) => current = next,
                None => break,
            }
        }
        current
    }

    fn normalize(&self, term: &Term) -> Term {
        match term {
            Term::Add(a, b) => Term::Add(Box::new(self.normalize(a)), Box::new(self.normalize(b))),
            Term::Subtract(a, b) => {
                Term::Subtract(Box::new(self.normalize(a)), Box::new(self.normalize(b)))
            }
            Term::Multiply(a, b) => {
                Term::Multiply(Box::new(self.normalize(a)), Box::new(self.normalize(b)))
            }
            other => self.representative(other).clone(),
        }
    }

    fn add_equal(&mut self, a: Term, b: Term) {
        if self.fact_count() >= MAX_BOUND_FACTS || !within_budget(&a, &b) {
            return;
        }
        if is_atom(&a) && is_atom(&b) {
            let left = self.representative(&a).clone();
            let right = self.representative(&b).clone();
            if left != right {
                // Keep integer literals as representatives so equal variables
                // collapse to their constant value.
                let (rep, alias) = match (&left, &right) {
                    (Term::IntegerLiteral(_), _) => (left, right),
                    (_, Term::IntegerLiteral(_)) => (right, left),
                    _ if left < right => (left, right),
                    _ => (right, left),
                };
                sorted_set(&mut self.equal, alias, rep);
            }
        } else {
            self.equations.push((a.clone(), b.clone()));
        }
        sorted_pair_insert(&mut self.weak, a.clone(), b.clone());
        sorted_pair_insert(&mut self.weak, b, a);
    }

    fn add_weak(&mut self, a: Term, b: Term) {
        if self.fact_count() >= MAX_BOUND_FACTS || !within_budget(&a, &b) || a == b {
            return;
        }
        if !self.weak.is_empty() && sorted_pair_contains(&self.weak, &b, &a) {
            self.add_equal(a, b);
            return;
        }
        sorted_pair_insert(&mut self.weak, a, b);
    }

    fn add_strict(&mut self, a: Term, b: Term) {
        if self.fact_count() >= MAX_BOUND_FACTS || !within_budget(&a, &b) {
            return;
        }
        sorted_pair_insert(&mut self.strict, a.clone(), b.clone());
        sorted_pair_insert(&mut self.weak, a.clone(), b.clone());
        sorted_pair_insert(&mut self.not_equal, a, b);
    }

    fn add_not_equal(&mut self, a: Term, b: Term) {
        if self.fact_count() >= MAX_BOUND_FACTS || !within_budget(&a, &b) {
            return;
        }
        sorted_pair_insert(&mut self.not_equal, a, b);
    }

    fn assume_proposition(&mut self, proposition: &Proposition, depth: usize) {
        if depth > 32 || self.fact_count() >= MAX_BOUND_FACTS {
            return;
        }
        match proposition {
            Proposition::Conjunction(parts) => {
                for part in parts {
                    self.assume_proposition(part, depth + 1);
                }
            }
            Proposition::Equal(a, b) => {
                if let (Some(a), Some(b)) = (embed_scalar(a), embed_scalar(b)) {
                    self.add_equal(a, b);
                }
            }
            Proposition::IntegerMathEqual(a, b) => self.add_equal(a.clone(), b.clone()),
            Proposition::LessThan(a, b) => {
                if let (Some(a), Some(b)) = (embed_scalar(a), embed_scalar(b)) {
                    self.add_strict(a, b);
                }
            }
            Proposition::IntegerMathLessThan(a, b) => self.add_strict(a.clone(), b.clone()),
            Proposition::LessOrEqual(a, b) => {
                if let (Some(a), Some(b)) = (embed_scalar(a), embed_scalar(b)) {
                    self.add_weak(a, b);
                }
            }
            Proposition::IntegerMathLessOrEqual(a, b) => self.add_weak(a.clone(), b.clone()),
            Proposition::Implication {
                premise,
                conclusion,
            } if matches!(**conclusion, Proposition::Falsehood) => {
                self.assume_negated(premise);
            }
            // Ordered `a != b` lowers to `a < b || b < a`.
            Proposition::Disjunction(parts) => {
                if let Some((a, b)) = disequality_from_disjunction(parts) {
                    self.add_not_equal(a, b);
                }
            }
            _ => {}
        }
    }

    fn assume_negated(&mut self, proposition: &Proposition) {
        match proposition {
            Proposition::Equal(a, b) => {
                if let (Some(a), Some(b)) = (embed_scalar(a), embed_scalar(b)) {
                    self.add_not_equal(a, b);
                }
            }
            Proposition::IntegerMathEqual(a, b) => self.add_not_equal(a.clone(), b.clone()),
            Proposition::LessThan(a, b) => {
                if let (Some(a), Some(b)) = (embed_scalar(a), embed_scalar(b)) {
                    self.add_weak(b, a);
                }
            }
            Proposition::IntegerMathLessThan(a, b) => self.add_weak(b.clone(), a.clone()),
            Proposition::LessOrEqual(a, b) => {
                if let (Some(a), Some(b)) = (embed_scalar(a), embed_scalar(b)) {
                    self.add_strict(b, a);
                }
            }
            Proposition::IntegerMathLessOrEqual(a, b) => self.add_strict(b.clone(), a.clone()),
            _ => {}
        }
    }

    /// Close weak/strict order transitivity and antisymmetry within budget.
    fn close(&mut self) {
        if self.weak.is_empty() && self.strict.is_empty() {
            return;
        }
        let mut changed = true;
        let mut steps = 0usize;
        let mut weak = Vec::new();
        let mut strict = Vec::new();
        while changed && steps < 16 && self.fact_count() < MAX_BOUND_FACTS {
            changed = false;
            steps += 1;
            weak.clear();
            weak.extend(self.weak.iter().cloned());
            strict.clear();
            strict.extend(self.strict.iter().cloned());
            for (a, b) in &weak {
                if is_atom(a) && is_atom(b) && sorted_pair_contains(&self.weak, b, a) {
                    let before = self.equal.len();
                    self.add_equal(a.clone(), b.clone());
                    changed |= self.equal.len() != before;
                }
                for (c, d) in &weak {
                    if self.fact_count() >= MAX_BOUND_FACTS {
                        return;
                    }
                    if b == c && a != d && !sorted_pair_contains(&self.weak, a, d) {
                        sorted_pair_insert(&mut self.weak, a.clone(), d.clone());
                        changed = true;
                    }
                }
            }
            for (a, b) in &strict {
                for (c, d) in &weak {
                    if self.fact_count() >= MAX_BOUND_FACTS {
                        return;
                    }
                    if b == c && !sorted_pair_contains(&self.strict, a, d) {
                        sorted_pair_insert(&mut self.strict, a.clone(), d.clone());
                        sorted_pair_insert(&mut self.not_equal, a.clone(), d.clone());
                        sorted_pair_insert(&mut self.weak, a.clone(), d.clone());
                        changed = true;
                    }
                    if d == a && !sorted_pair_contains(&self.strict, c, b) {
                        sorted_pair_insert(&mut self.strict, c.clone(), b.clone());
                        sorted_pair_insert(&mut self.not_equal, c.clone(), b.clone());
                        sorted_pair_insert(&mut self.weak, c.clone(), b.clone());
                        changed = true;
                    }
                }
            }
        }
    }

    fn compare_terms(&self, a: &Term, b: &Term) -> IndexRelation {
        let na = self.normalize(a);
        let nb = self.normalize(b);
        if !within_budget(&na, &nb) {
            return IndexRelation::Unknown;
        }
        if let Ok(Some(order)) = proof_admission::compare_integer_math_terms(&na, &nb) {
            return match order {
                Ordering::Equal => IndexRelation::Equal,
                Ordering::Less | Ordering::Greater => IndexRelation::NotEqual,
            };
        }
        if self.equations.is_empty() && self.not_equal.is_empty() && self.strict.is_empty() {
            return IndexRelation::Unknown;
        }
        let diff = Term::Subtract(Box::new(na.clone()), Box::new(nb.clone()));
        let diff_ok = within_budget(&diff, &diff);
        if diff_ok {
            for (lhs, rhs) in &self.equations {
                let nl = self.normalize(lhs);
                let nr = self.normalize(rhs);
                let eq_diff = Term::Subtract(Box::new(nl.clone()), Box::new(nr.clone()));
                if within_budget(&diff, &eq_diff)
                    && matches!(
                        proof_admission::compare_integer_math_terms(&diff, &eq_diff),
                        Ok(Some(Ordering::Equal))
                    )
                {
                    return IndexRelation::Equal;
                }
                let rev_diff = Term::Subtract(Box::new(nr), Box::new(nl));
                if within_budget(&diff, &rev_diff)
                    && matches!(
                        proof_admission::compare_integer_math_terms(&diff, &rev_diff),
                        Ok(Some(Ordering::Equal))
                    )
                {
                    return IndexRelation::Equal;
                }
            }
        }
        for (u, v) in self.not_equal.iter().chain(&self.strict) {
            let nu = self.normalize(u);
            let nv = self.normalize(v);
            if (nu == na && nv == nb) || (nu == nb && nv == na) {
                return IndexRelation::NotEqual;
            }
            if diff_ok {
                let ne_diff = Term::Subtract(Box::new(nu.clone()), Box::new(nv.clone()));
                if within_budget(&diff, &ne_diff)
                    && matches!(
                        proof_admission::compare_integer_math_terms(&diff, &ne_diff),
                        Ok(Some(Ordering::Equal))
                    )
                {
                    return IndexRelation::NotEqual;
                }
                let rev_diff = Term::Subtract(Box::new(nv), Box::new(nu));
                if within_budget(&diff, &rev_diff)
                    && matches!(
                        proof_admission::compare_integer_math_terms(&diff, &rev_diff),
                        Ok(Some(Ordering::Equal))
                    )
                {
                    return IndexRelation::NotEqual;
                }
            }
        }
        IndexRelation::Unknown
    }
}

fn disequality_from_disjunction(parts: &[Proposition]) -> Option<(Term, Term)> {
    let [first, second] = parts else {
        return None;
    };
    let strict_pair = |proposition: &Proposition| match proposition {
        Proposition::LessThan(a, b) => Some((embed_scalar(a)?, embed_scalar(b)?)),
        Proposition::IntegerMathLessThan(a, b) => Some((a.clone(), b.clone())),
        _ => None,
    };
    let (a1, b1) = strict_pair(first)?;
    let (a2, b2) = strict_pair(second)?;
    (a1 == b2 && b1 == a2).then_some((a1, b1))
}

fn substitute_call_term(
    term: &Term,
    bindings: &[(ValueId, Term)],
    result_id: ValueId,
    saw_result: &mut bool,
) -> Option<Term> {
    match term {
        Term::IntegerLiteral(value) => Some(Term::IntegerLiteral(*value)),
        Term::MathValue { value, .. } => {
            if *value == result_id {
                *saw_result = true;
            }
            sorted_get(bindings, value).cloned()
        }
        Term::Embed(scalar) => match scalar.as_ref() {
            ScalarTerm::Value { id, .. } => {
                if *id == result_id {
                    *saw_result = true;
                }
                sorted_get(bindings, id).cloned()
            }
            _ => None,
        },
        Term::Add(left, right) => {
            let a = substitute_call_term(left, bindings, result_id, saw_result)?;
            let b = substitute_call_term(right, bindings, result_id, saw_result)?;
            within_budget(&a, &b).then(|| Term::Add(Box::new(a), Box::new(b)))
        }
        Term::Subtract(left, right) => {
            let a = substitute_call_term(left, bindings, result_id, saw_result)?;
            let b = substitute_call_term(right, bindings, result_id, saw_result)?;
            within_budget(&a, &b).then(|| Term::Subtract(Box::new(a), Box::new(b)))
        }
        Term::Multiply(left, right) => {
            let a = substitute_call_term(left, bindings, result_id, saw_result)?;
            let b = substitute_call_term(right, bindings, result_id, saw_result)?;
            within_budget(&a, &b).then(|| Term::Multiply(Box::new(a), Box::new(b)))
        }
        _ => None,
    }
}

fn substitute_call_pair(
    left: &Term,
    right: &Term,
    bindings: &[(ValueId, Term)],
    result_id: ValueId,
) -> Option<(Term, Term)> {
    let mut saw_result = false;
    let a = substitute_call_term(left, bindings, result_id, &mut saw_result)?;
    let b = substitute_call_term(right, bindings, result_id, &mut saw_result)?;
    (saw_result && within_budget(&a, &b)).then_some((a, b))
}

fn collect_call_ensures_facts(
    proposition: &Proposition,
    depth: usize,
    bindings: &[(ValueId, Term)],
    result_id: ValueId,
    out: &mut Vec<(BoolFact, bool)>,
) {
    if depth > 32 || out.len() >= MAX_BOUND_FACTS {
        return;
    }
    match proposition {
        Proposition::Conjunction(parts) => {
            for part in parts {
                collect_call_ensures_facts(part, depth + 1, bindings, result_id, out);
            }
        }
        Proposition::Equal(a, b) => {
            if let (Some(a), Some(b)) = (embed_scalar(a), embed_scalar(b))
                && let Some((a, b)) = substitute_call_pair(&a, &b, bindings, result_id)
            {
                out.push((BoolFact::Equal(a, b), true));
            }
        }
        Proposition::IntegerMathEqual(a, b) => {
            if let Some((a, b)) = substitute_call_pair(a, b, bindings, result_id) {
                out.push((BoolFact::Equal(a, b), true));
            }
        }
        Proposition::LessThan(a, b) => {
            if let (Some(a), Some(b)) = (embed_scalar(a), embed_scalar(b))
                && let Some((a, b)) = substitute_call_pair(&a, &b, bindings, result_id)
            {
                out.push((BoolFact::Less(a, b), true));
            }
        }
        Proposition::IntegerMathLessThan(a, b) => {
            if let Some((a, b)) = substitute_call_pair(a, b, bindings, result_id) {
                out.push((BoolFact::Less(a, b), true));
            }
        }
        Proposition::LessOrEqual(a, b) => {
            if let (Some(a), Some(b)) = (embed_scalar(a), embed_scalar(b))
                && let Some((a, b)) = substitute_call_pair(&a, &b, bindings, result_id)
            {
                out.push((BoolFact::AtMost(a, b), true));
            }
        }
        Proposition::IntegerMathLessOrEqual(a, b) => {
            if let Some((a, b)) = substitute_call_pair(a, b, bindings, result_id) {
                out.push((BoolFact::AtMost(a, b), true));
            }
        }
        Proposition::Implication {
            premise,
            conclusion,
        } if matches!(**conclusion, Proposition::Falsehood) => match premise.as_ref() {
            Proposition::Equal(a, b) => {
                if let (Some(a), Some(b)) = (embed_scalar(a), embed_scalar(b))
                    && let Some((a, b)) = substitute_call_pair(&a, &b, bindings, result_id)
                {
                    out.push((BoolFact::Equal(a, b), false));
                }
            }
            Proposition::IntegerMathEqual(a, b) => {
                if let Some((a, b)) = substitute_call_pair(a, b, bindings, result_id) {
                    out.push((BoolFact::Equal(a, b), false));
                }
            }
            Proposition::LessThan(a, b) => {
                if let (Some(a), Some(b)) = (embed_scalar(a), embed_scalar(b))
                    && let Some((a, b)) = substitute_call_pair(&a, &b, bindings, result_id)
                {
                    out.push((BoolFact::Less(a, b), false));
                }
            }
            Proposition::IntegerMathLessThan(a, b) => {
                if let Some((a, b)) = substitute_call_pair(a, b, bindings, result_id) {
                    out.push((BoolFact::Less(a, b), false));
                }
            }
            Proposition::LessOrEqual(a, b) => {
                if let (Some(a), Some(b)) = (embed_scalar(a), embed_scalar(b))
                    && let Some((a, b)) = substitute_call_pair(&a, &b, bindings, result_id)
                {
                    out.push((BoolFact::AtMost(a, b), false));
                }
            }
            Proposition::IntegerMathLessOrEqual(a, b) => {
                if let Some((a, b)) = substitute_call_pair(a, b, bindings, result_id) {
                    out.push((BoolFact::AtMost(a, b), false));
                }
            }
            _ => {}
        },
        Proposition::Disjunction(parts) => {
            if let Some((a, b)) = disequality_from_disjunction(parts)
                && let Some((a, b)) = substitute_call_pair(&a, &b, bindings, result_id)
            {
                out.push((BoolFact::Equal(a, b), false));
            }
        }
        _ => {}
    }
}

#[derive(Clone, Copy)]
enum ValueDef {
    Parameter,
    Block(BlockId),
}

fn sorted_get<'a, K: Ord, V>(rows: &'a [(K, V)], key: &K) -> Option<&'a V> {
    rows.binary_search_by_key(&key, |(k, _)| k)
        .ok()
        .map(|position| &rows[position].1)
}

fn sorted_set<K: Ord, V>(rows: &mut Vec<(K, V)>, key: K, value: V) {
    if rows.last().is_some_and(|(last, _)| *last < key) {
        rows.push((key, value));
        return;
    }
    match rows.binary_search_by_key(&&key, |(k, _)| k) {
        Ok(position) => rows[position].1 = value,
        Err(position) => rows.insert(position, (key, value)),
    }
}

fn sorted_pair_contains<K: Ord>(rows: &[(K, K)], a: &K, b: &K) -> bool {
    rows.binary_search_by(|(x, y)| x.cmp(a).then_with(|| y.cmp(b)))
        .is_ok()
}

fn sorted_pair_insert<K: Ord>(rows: &mut Vec<(K, K)>, a: K, b: K) -> bool {
    if rows
        .last()
        .is_some_and(|(last_a, last_b)| last_a.cmp(&a).then_with(|| last_b.cmp(&b)).is_lt())
    {
        rows.push((a, b));
        return true;
    }
    match rows.binary_search_by(|(x, y)| x.cmp(&a).then_with(|| y.cmp(&b))) {
        Ok(_) => false,
        Err(position) => {
            rows.insert(position, (a, b));
            true
        }
    }
}

pub struct IndexRelations {
    dominators: Option<DominatorTree>,
    /// Where each scalar `ValueId` is defined (sorted by `ValueId`).
    definitions: Vec<(ValueId, ValueDef)>,
    /// Exact integer term for each integer `ValueId`, expanded through
    /// checked exact arithmetic in the same machine (sorted by `ValueId`).
    terms: Vec<(ValueId, Term)>,
    /// Entry-level bounds from `machine.contract.requires`.
    entry_bounds: IndexBounds,
    /// Per-block closed bounds when dominating branch guards add facts beyond
    /// `entry_bounds`, indexed by `block.id.get() - 1`.
    block_bounds: Vec<Option<IndexBounds>>,
}

impl IndexRelations {
    pub fn new(machine: &TerminalMachine) -> Self {
        Self::with_module(machine, None)
    }

    pub fn with_module(machine: &TerminalMachine, module: Option<&TerminalModule>) -> Self {
        let dominators = checked_dominators(machine).ok();
        let mut definitions = Vec::new();
        let mut scalar_types = Vec::new();
        for value in &machine.parameters {
            definitions.push((value.id, ValueDef::Parameter));
            scalar_types.push((value.id, value.scalar_type));
        }
        for block in &machine.blocks {
            for value in &block.parameters {
                definitions.push((value.id, ValueDef::Block(block.id)));
                scalar_types.push((value.id, value.scalar_type));
            }
            for operation in &block.operations {
                if let Some(result) = operation.result.as_scalar() {
                    definitions.push((result.id, ValueDef::Block(block.id)));
                    scalar_types.push((result.id, result.scalar_type));
                }
            }
        }
        if definitions.len() > 1 {
            definitions.sort_unstable_by_key(|(id, _)| *id);
            definitions.dedup_by_key(|(id, _)| *id);
        }
        if scalar_types.len() > 1 {
            scalar_types.sort_unstable_by_key(|(id, _)| *id);
            scalar_types.dedup_by_key(|(id, _)| *id);
        }

        let mut terms: Vec<(ValueId, Term)> = Vec::new();
        for &(id, ty) in &scalar_types {
            if matches!(ty, ScalarType::Integer(_))
                && let Some(embedded) = Term::embed(ScalarTerm::value(id, ty))
            {
                terms.push((id, embedded));
            }
        }
        let mut booleans: Vec<(ValueId, BoolFact)> = Vec::new();
        for _ in 0..2 {
            for block in &machine.blocks {
                for operation in &block.operations {
                    let Some(result) = operation.result.as_scalar() else {
                        continue;
                    };
                    match &operation.kind {
                        Op::IntegerConstant { value } => {
                            sorted_set(&mut terms, result.id, Term::literal(*value));
                        }
                        Op::IntegerWiden { operand } | Op::IntegerExactCast { operand, .. } => {
                            if let Some(term) = sorted_get(&terms, operand).cloned() {
                                sorted_set(&mut terms, result.id, term);
                            }
                        }
                        Op::ExactIntegerAdd { left, right, .. } => {
                            if let (Some(a), Some(b)) = (
                                sorted_get(&terms, left).cloned(),
                                sorted_get(&terms, right).cloned(),
                            ) && within_budget(&a, &b)
                            {
                                let combined = Term::Add(Box::new(a), Box::new(b));
                                if within_budget(&combined, &combined) {
                                    sorted_set(&mut terms, result.id, combined);
                                }
                            }
                        }
                        Op::ExactIntegerSubtract { left, right, .. } => {
                            if let (Some(a), Some(b)) = (
                                sorted_get(&terms, left).cloned(),
                                sorted_get(&terms, right).cloned(),
                            ) && within_budget(&a, &b)
                            {
                                let combined = Term::Subtract(Box::new(a), Box::new(b));
                                if within_budget(&combined, &combined) {
                                    sorted_set(&mut terms, result.id, combined);
                                }
                            }
                        }
                        Op::ExactIntegerMultiply { left, right, .. } => {
                            if let (Some(a), Some(b)) = (
                                sorted_get(&terms, left).cloned(),
                                sorted_get(&terms, right).cloned(),
                            ) && within_budget(&a, &b)
                            {
                                let combined = Term::Multiply(Box::new(a), Box::new(b));
                                if within_budget(&combined, &combined) {
                                    sorted_set(&mut terms, result.id, combined);
                                }
                            }
                        }
                        Op::BooleanConstant { value } => {
                            sorted_set(&mut booleans, result.id, BoolFact::Literal(*value));
                        }
                        Op::BooleanNot { operand } => {
                            if let Some(fact) = sorted_get(&booleans, operand).cloned() {
                                sorted_set(&mut booleans, result.id, fact.negate());
                            }
                        }
                        Op::BooleanEqual { left, right } => {
                            if let (Some(a), Some(b)) = (
                                sorted_get(&booleans, left).cloned(),
                                sorted_get(&booleans, right).cloned(),
                            ) {
                                let combined = match (a, b) {
                                    (BoolFact::Literal(true), other)
                                    | (other, BoolFact::Literal(true)) => Some(other),
                                    (BoolFact::Literal(false), other)
                                    | (other, BoolFact::Literal(false)) => Some(other.negate()),
                                    _ => None,
                                };
                                if let Some(fact) = combined {
                                    sorted_set(&mut booleans, result.id, fact);
                                }
                            }
                        }
                        Op::IntegerEqual { left, right } => {
                            if let (Some(a), Some(b)) = (
                                sorted_get(&terms, left).cloned(),
                                sorted_get(&terms, right).cloned(),
                            ) {
                                sorted_set(&mut booleans, result.id, BoolFact::Equal(a, b));
                            }
                        }
                        Op::IntegerLessThan { left, right } => {
                            if let (Some(a), Some(b)) = (
                                sorted_get(&terms, left).cloned(),
                                sorted_get(&terms, right).cloned(),
                            ) {
                                sorted_set(&mut booleans, result.id, BoolFact::Less(a, b));
                            }
                        }
                        Op::IntegerLessOrEqual { left, right } => {
                            if let (Some(a), Some(b)) = (
                                sorted_get(&terms, left).cloned(),
                                sorted_get(&terms, right).cloned(),
                            ) {
                                sorted_set(&mut booleans, result.id, BoolFact::AtMost(a, b));
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        let block_count = machine.blocks.len();
        let slot_of = |block: BlockId| {
            usize::try_from(block.get())
                .ok()
                .and_then(|raw| raw.checked_sub(1))
                .filter(|slot| *slot < block_count)
        };
        let mut incoming_count = vec![0usize; block_count];
        for block in &machine.blocks {
            for target in block.terminator.successor_target_iter() {
                if let Some(slot) = slot_of(target) {
                    incoming_count[slot] += 1;
                }
            }
        }
        let mut raw_edge_facts: Vec<(usize, BoolFact, bool)> = Vec::new();
        if let Some(module) = module {
            let mut machines_by_id: Option<
                Vec<(semantic_vocabulary::MachineId, &TerminalMachine)>,
            > = None;
            let mut call_facts: Vec<(BoolFact, bool)> = Vec::new();
            for block in &machine.blocks {
                let Some(slot) = slot_of(block.id) else {
                    continue;
                };
                for operation in &block.operations {
                    let Some(result) = operation.result.as_scalar() else {
                        continue;
                    };
                    let (callee_id, arguments): (_, &[_]) = match &operation.kind {
                        Op::Call {
                            callee, arguments, ..
                        }
                        | Op::CallStructuralScalar {
                            callee, arguments, ..
                        } => (*callee, arguments),
                        _ => continue,
                    };
                    let sorted_machines = machines_by_id.get_or_insert_with(|| {
                        let mut list: Vec<_> = module
                            .machines
                            .iter()
                            .map(|candidate| (candidate.id, candidate))
                            .collect();
                        if list.len() > 1 && !list.is_sorted_by_key(|&(id, _)| id) {
                            list.sort_unstable_by_key(|&(id, _)| id);
                        }
                        list
                    });
                    let Ok(pos) = sorted_machines.binary_search_by_key(&callee_id, |&(id, _)| id)
                    else {
                        continue;
                    };
                    if (pos > 0 && sorted_machines[pos - 1].0 == callee_id)
                        || (pos + 1 < sorted_machines.len()
                            && sorted_machines[pos + 1].0 == callee_id)
                    {
                        continue;
                    }
                    let callee = sorted_machines[pos].1;
                    let TerminalMachineResult::Scalar(signature) = &callee.result else {
                        continue;
                    };
                    if callee.contract.ensures.is_empty()
                        || signature.scalar_type != result.scalar_type
                        || arguments.len() != callee.parameters.len()
                    {
                        continue;
                    }
                    let Some(result_term) = sorted_get(&terms, &result.id).cloned() else {
                        continue;
                    };
                    let mut bindings: Vec<(ValueId, Term)> = Vec::new();
                    sorted_set(&mut bindings, signature.id, result_term);
                    let mut valid = true;
                    for (formal, actual) in callee.parameters.iter().zip(arguments) {
                        if sorted_get(&scalar_types, actual).copied() != Some(formal.scalar_type) {
                            valid = false;
                            break;
                        }
                        if let Some(arg_term) = sorted_get(&terms, actual).cloned() {
                            sorted_set(&mut bindings, formal.id, arg_term);
                        }
                    }
                    if !valid {
                        continue;
                    }
                    call_facts.clear();
                    for clause in &callee.contract.ensures {
                        collect_call_ensures_facts(
                            &clause.proposition,
                            0,
                            &bindings,
                            signature.id,
                            &mut call_facts,
                        );
                    }
                    for (fact, truth) in call_facts.drain(..) {
                        raw_edge_facts.push((slot, fact, truth));
                    }
                }
            }
        }
        let record_block_args = |raw_edge_facts: &mut Vec<(usize, BoolFact, bool)>,
                                 target: BlockId,
                                 arguments: &[ValueId]| {
            let Some(slot) = slot_of(target) else {
                return;
            };
            if incoming_count[slot] != 1 {
                return;
            }
            let Some(destination) = machine.blocks.get(slot).filter(|b| b.id == target) else {
                return;
            };
            for (parameter, argument) in destination.parameters.iter().zip(arguments) {
                if let (Some(param_term), Some(arg_term)) = (
                    sorted_get(&terms, &parameter.id).cloned(),
                    sorted_get(&terms, argument).cloned(),
                ) {
                    raw_edge_facts.push((slot, BoolFact::Equal(param_term, arg_term), true));
                }
            }
        };
        for block in &machine.blocks {
            match &block.terminator {
                Terminator::Jump {
                    target, arguments, ..
                } => {
                    record_block_args(&mut raw_edge_facts, *target, arguments);
                }
                Terminator::Conditional {
                    condition,
                    when_true,
                    when_false,
                } => {
                    record_block_args(&mut raw_edge_facts, when_true.target, &when_true.arguments);
                    record_block_args(
                        &mut raw_edge_facts,
                        when_false.target,
                        &when_false.arguments,
                    );
                    if let Some(fact) = sorted_get(&booleans, condition) {
                        if let Some(slot) = slot_of(when_true.target)
                            && incoming_count[slot] == 1
                        {
                            raw_edge_facts.push((slot, fact.clone(), true));
                        }
                        if let Some(slot) = slot_of(when_false.target)
                            && incoming_count[slot] == 1
                        {
                            raw_edge_facts.push((slot, fact.clone(), false));
                        }
                    }
                }
                _ => {}
            }
        }
        let mut block_fact_spans: Vec<(BlockId, usize, usize)> = Vec::new();
        if !raw_edge_facts.is_empty() {
            if raw_edge_facts.len() > 1 && !raw_edge_facts.is_sorted_by_key(|&(slot, _, _)| slot) {
                raw_edge_facts.sort_by_key(|&(slot, _, _)| slot);
            }
            let mut cursor = 0usize;
            while cursor < raw_edge_facts.len() {
                let slot = raw_edge_facts[cursor].0;
                let start = cursor;
                while cursor < raw_edge_facts.len() && raw_edge_facts[cursor].0 == slot {
                    cursor += 1;
                }
                block_fact_spans.push((
                    BlockId::new(slot as u64 + 1).expect("block slot is nonzero"),
                    start,
                    cursor,
                ));
            }
        }
        let mut entry_bounds = IndexBounds::default();
        for clause in &machine.contract.requires {
            entry_bounds.assume_proposition(clause, 0);
        }
        entry_bounds.close();
        let mut block_bounds = Vec::new();
        if !block_fact_spans.is_empty()
            && let Some(doms) = &dominators
        {
            block_bounds.resize(block_count, None);
            for block in &machine.blocks {
                let Some(slot) = slot_of(block.id) else {
                    continue;
                };
                let mut bounds: Option<IndexBounds> = None;
                for &(guarded, start, end) in &block_fact_spans {
                    if doms.dominates(guarded, block.id) {
                        let target = bounds.get_or_insert_with(|| entry_bounds.clone());
                        for (_, fact, truth) in &raw_edge_facts[start..end] {
                            fact.assume(*truth, target);
                        }
                    }
                }
                if let Some(mut closed) = bounds {
                    closed.close();
                    block_bounds[slot] = Some(closed);
                }
            }
        }
        Self {
            dominators,
            definitions,
            terms,
            entry_bounds,
            block_bounds,
        }
    }

    /// Whether `selector`'s SSA definition strictly dominates `target`, so a
    /// vacancy keyed by `selector` still names the same runtime value after
    /// crossing an edge into `target` (never crossing its own redefinition).
    pub fn survives_into(&self, selector: ValueId, target: BlockId) -> bool {
        match sorted_get(&self.definitions, &selector) {
            Some(ValueDef::Parameter) => true,
            Some(ValueDef::Block(def_block)) => {
                *def_block != target
                    && self
                        .dominators
                        .as_ref()
                        .is_some_and(|doms| doms.dominates(*def_block, target))
            }
            None => false,
        }
    }

    /// Whether `selector` holds the same SSA evaluation at both `at_a` and
    /// `at_b`, given the set of block entries `crossed` (indexed by
    /// `block.get() - 1`) that the path between them re-entered.
    pub fn same_evaluation(
        &self,
        selector: ValueId,
        at_a: BlockId,
        at_b: BlockId,
        crossed: &[bool],
    ) -> bool {
        match sorted_get(&self.definitions, &selector) {
            Some(ValueDef::Parameter) => true,
            Some(ValueDef::Block(def_block)) => {
                let slot = usize::try_from(def_block.get())
                    .ok()
                    .and_then(|raw| raw.checked_sub(1));
                slot.is_none_or(|slot| crossed.get(slot).copied() != Some(true))
                    && self.dominators.as_ref().is_some_and(|doms| {
                        doms.dominates(*def_block, at_a) && doms.dominates(*def_block, at_b)
                    })
            }
            None => false,
        }
    }

    fn selector_term(&self, selector: IndexSelector) -> Option<Term> {
        match selector {
            IndexSelector::Fixed(index) => {
                Some(Term::literal(IntegerValue::Unsigned(u128::from(index))))
            }
            IndexSelector::Runtime(id) => sorted_get(&self.terms, &id).cloned(),
        }
    }

    fn bounds_at(&self, block: BlockId) -> &IndexBounds {
        usize::try_from(block.get())
            .ok()
            .and_then(|raw| raw.checked_sub(1))
            .and_then(|slot| self.block_bounds.get(slot))
            .and_then(Option::as_ref)
            .unwrap_or(&self.entry_bounds)
    }

    pub fn fixed_value(&self, block: BlockId, selector: ValueId) -> Option<u64> {
        let term = self.selector_term(IndexSelector::Runtime(selector))?;
        let normalized = self.bounds_at(block).normalize(&term);
        eval_constant_u64(&normalized)
    }

    pub fn relation(
        &self,
        block: BlockId,
        left: IndexSelector,
        right: IndexSelector,
    ) -> IndexRelation {
        if left == right {
            return IndexRelation::Equal;
        }
        if let (IndexSelector::Fixed(a), IndexSelector::Fixed(b)) = (left, right) {
            return if a == b {
                IndexRelation::Equal
            } else {
                IndexRelation::NotEqual
            };
        }
        let (Some(a), Some(b)) = (self.selector_term(left), self.selector_term(right)) else {
            return IndexRelation::Unknown;
        };
        self.bounds_at(block).compare_terms(&a, &b)
    }
}
