//! Proved scalar equalities and disequalities between array index selectors.
//!
//! Runtime-indexed moves and stores need to know whether two selectors name the
//! same element (`Equal`), two distinct elements (`NotEqual`), or cannot be
//! related (`Unknown`). Every answer comes from exact integer definitions, the
//! machine's entry `requires` clauses, call result guarantees, and dominating guards; unproved
//! pairs stay `Unknown` and never authorize a read or restoration.

use crate::control_graph::{DominatorTree, checked_dominators};
use semantic_vocabulary::{
    BlockId, IntegerMathTerm as Term, IntegerValue, Proposition, ScalarTerm, ScalarType, ValueId,
};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use terminal_psi::{OperationKind as Op, TerminalMachine, Terminator};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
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
    /// Representative map for atomic terms known equal (`alias -> rep`).
    equal: BTreeMap<Term, Term>,
    /// Non-atomic equalities (`lhs == rhs`).
    equations: Vec<(Term, Term)>,
    /// Weak order facts (`a <= b`).
    weak: BTreeSet<(Term, Term)>,
    /// Strict order facts (`a < b`).
    strict: BTreeSet<(Term, Term)>,
    /// Explicit disequality facts (`a != b`).
    not_equal: BTreeSet<(Term, Term)>,
}

const MAX_BOUND_FACTS: usize = 512;

fn is_atom(term: &Term) -> bool {
    matches!(
        term,
        Term::MathValue { .. } | Term::Embed(_) | Term::IntegerLiteral(_)
    )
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
            match self.equal.get(current) {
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
                self.equal.insert(alias, rep);
            }
        } else {
            self.equations.push((a.clone(), b.clone()));
        }
        self.weak.insert((a.clone(), b.clone()));
        self.weak.insert((b, a));
    }

    fn add_weak(&mut self, a: Term, b: Term) {
        if self.fact_count() >= MAX_BOUND_FACTS || !within_budget(&a, &b) || a == b {
            return;
        }
        if self.weak.contains(&(b.clone(), a.clone())) {
            self.add_equal(a, b);
            return;
        }
        self.weak.insert((a, b));
    }

    fn add_strict(&mut self, a: Term, b: Term) {
        if self.fact_count() >= MAX_BOUND_FACTS || !within_budget(&a, &b) {
            return;
        }
        self.strict.insert((a.clone(), b.clone()));
        self.weak.insert((a.clone(), b.clone()));
        self.not_equal.insert((a, b));
    }

    fn add_not_equal(&mut self, a: Term, b: Term) {
        if self.fact_count() >= MAX_BOUND_FACTS || !within_budget(&a, &b) {
            return;
        }
        self.not_equal.insert((a, b));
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
        let mut changed = true;
        let mut steps = 0usize;
        while changed && steps < 16 && self.fact_count() < MAX_BOUND_FACTS {
            changed = false;
            steps += 1;
            let weak: Vec<_> = self.weak.iter().cloned().collect();
            let strict: Vec<_> = self.strict.iter().cloned().collect();
            for (a, b) in &weak {
                if self.weak.contains(&(b.clone(), a.clone())) && is_atom(a) && is_atom(b) {
                    let before = self.equal.len();
                    self.add_equal(a.clone(), b.clone());
                    changed |= self.equal.len() != before;
                }
                for (c, d) in &weak {
                    if self.fact_count() >= MAX_BOUND_FACTS {
                        return;
                    }
                    if b == c && a != d && self.weak.insert((a.clone(), d.clone())) {
                        changed = true;
                    }
                }
            }
            for (a, b) in &strict {
                for (c, d) in &weak {
                    if self.fact_count() >= MAX_BOUND_FACTS {
                        return;
                    }
                    if b == c && self.strict.insert((a.clone(), d.clone())) {
                        self.not_equal.insert((a.clone(), d.clone()));
                        self.weak.insert((a.clone(), d.clone()));
                        changed = true;
                    }
                    if d == a && self.strict.insert((c.clone(), b.clone())) {
                        self.not_equal.insert((c.clone(), b.clone()));
                        self.weak.insert((c.clone(), b.clone()));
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
    match rows.binary_search_by_key(&&key, |(k, _)| k) {
        Ok(position) => rows[position].1 = value,
        Err(position) => rows.insert(position, (key, value)),
    }
}

/// Import only a literal proved for this call's own normal result. Other
/// guarantees about its arguments may hold only at the call site.
fn record_constant_call_results(
    module: &terminal_psi::TerminalModule,
    machine: &TerminalMachine,
    terms: &mut Vec<(ValueId, Term)>,
) {
    use crate::descriptor_results::{
        TerminalScalarExpressions,
        scalar_contracts::{MachineScalarValueTypes, terminal_postconditions},
    };
    let mut context = None;
    for op in machine.operations() {
        let Some(result) = op.result.scalar_ref() else {
            continue;
        };
        if op.kind.direct_callee().is_none()
            || !matches!(result.scalar_type, ScalarType::Integer(_))
        {
            continue;
        }
        let (expressions, types, slots) = context.get_or_insert_with(|| {
            (
                TerminalScalarExpressions::new(machine),
                MachineScalarValueTypes::new(machine),
                crate::module_analyses::MachineSlots::new(module).ok(),
            )
        });
        let Some(guarantees) =
            terminal_postconditions(module, machine, op, expressions, types, slots.as_ref(), &[])
        else {
            continue;
        };
        let Some(result_term) = sorted_get(terms, &result.id) else {
            continue;
        };
        let mut bounds = IndexBounds::default();
        for premise in &guarantees.scalar {
            bounds.assume_proposition(premise, 0);
        }
        if let Term::IntegerLiteral(value) = bounds.representative(result_term) {
            sorted_set(terms, result.id, Term::IntegerLiteral(*value));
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

    pub fn with_module(
        machine: &TerminalMachine,
        module: Option<&terminal_psi::TerminalModule>,
    ) -> Self {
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
        definitions.sort_unstable_by_key(|(id, _)| *id);
        definitions.dedup_by_key(|(id, _)| *id);
        scalar_types.sort_unstable_by_key(|(id, _)| *id);
        scalar_types.dedup_by_key(|(id, _)| *id);

        let mut terms: Vec<(ValueId, Term)> = Vec::new();
        for &(id, ty) in &scalar_types {
            if matches!(ty, ScalarType::Integer(_))
                && let Some(embedded) = Term::embed(ScalarTerm::value(id, ty))
            {
                terms.push((id, embedded));
            }
        }
        if let Some(module) = module {
            record_constant_call_results(module, machine, &mut terms);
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
            for target in block.terminator.successor_targets() {
                if let Some(slot) = slot_of(target) {
                    incoming_count[slot] += 1;
                }
            }
        }
        let mut edge_facts_by_slot: Vec<Vec<(BoolFact, bool)>> = vec![Vec::new(); block_count];
        let record_block_args = |edge_facts_by_slot: &mut [Vec<(BoolFact, bool)>],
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
                    edge_facts_by_slot[slot].push((BoolFact::Equal(param_term, arg_term), true));
                }
            }
        };
        for block in &machine.blocks {
            match &block.terminator {
                Terminator::Jump {
                    target, arguments, ..
                } => {
                    record_block_args(&mut edge_facts_by_slot, *target, arguments);
                }
                Terminator::Conditional {
                    condition,
                    when_true,
                    when_false,
                } => {
                    record_block_args(
                        &mut edge_facts_by_slot,
                        when_true.target,
                        &when_true.arguments,
                    );
                    record_block_args(
                        &mut edge_facts_by_slot,
                        when_false.target,
                        &when_false.arguments,
                    );
                    if let Some(fact) = sorted_get(&booleans, condition) {
                        if let Some(slot) = slot_of(when_true.target)
                            && incoming_count[slot] == 1
                        {
                            edge_facts_by_slot[slot].push((fact.clone(), true));
                        }
                        if let Some(slot) = slot_of(when_false.target)
                            && incoming_count[slot] == 1
                        {
                            edge_facts_by_slot[slot].push((fact.clone(), false));
                        }
                    }
                }
                _ => {}
            }
        }
        let block_edge_facts: Vec<_> = edge_facts_by_slot
            .into_iter()
            .enumerate()
            .filter_map(|(slot, facts)| {
                (!facts.is_empty()).then(|| {
                    (
                        BlockId::new(slot as u64 + 1).expect("block slot is nonzero"),
                        facts,
                    )
                })
            })
            .collect();
        let mut entry_bounds = IndexBounds::default();
        for clause in &machine.contract.requires {
            entry_bounds.assume_proposition(clause, 0);
        }
        entry_bounds.close();
        let mut block_bounds = Vec::new();
        if !block_edge_facts.is_empty()
            && let Some(doms) = &dominators
        {
            block_bounds.resize(block_count, None);
            for block in &machine.blocks {
                let Some(slot) = slot_of(block.id) else {
                    continue;
                };
                let mut bounds: Option<IndexBounds> = None;
                for (guarded, facts) in &block_edge_facts {
                    if doms.dominates(*guarded, block.id) {
                        let target = bounds.get_or_insert_with(|| entry_bounds.clone());
                        for (fact, truth) in facts {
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
