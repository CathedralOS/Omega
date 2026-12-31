// Proves scalar equalities and disequalities (`Equal`, `NotEqual`, `Unknown`)
// between array index selectors from exact integer arithmetic, entry `requires`,
// callee `ensures`, and dominating branch guards.

use super::body_view::{BodyView, PlainDominators, op_tag_for_index_relations};
use semantic_vocabulary::{
    BlockId, IntegerMathTerm as Term, IntegerValue, Proposition, ScalarTerm, ScalarType, ValueId,
};
use std::cmp::Ordering;
use terminal_psi::machines::body_slab::{MachineBodySpan, OpTag, TermTag, WaveBodySlab};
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
    Not(std::sync::Arc<BoolFact>),
}

impl BoolFact {
    fn negate(self) -> Self {
        match self {
            Self::Literal(value) => Self::Literal(!value),
            Self::Not(inner) => std::sync::Arc::unwrap_or_clone(inner),
            other => Self::Not(std::sync::Arc::new(other)),
        }
    }

    fn assume(&self, truth: bool, bounds: &mut IndexBounds) {
        match (self, truth) {
            (Self::Not(inner), truth) => inner.assume(!truth, bounds),
            (Self::Equal(left, right), true) => bounds.add_equal(left.clone(), right.clone()),
            (Self::Equal(left, right), false) => bounds.add_not_equal(left.clone(), right.clone()),
            (Self::Less(left, right), true) => bounds.add_strict(left.clone(), right.clone()),
            (Self::Less(left, right), false) => bounds.add_weak(right.clone(), left.clone()),
            (Self::AtMost(left, right), true) => bounds.add_weak(left.clone(), right.clone()),
            (Self::AtMost(left, right), false) => bounds.add_strict(right.clone(), left.clone()),
            (Self::Literal(_), _) => {}
        }
    }
}

fn hash_term(term: &Term) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(term)
}

fn hash_value_id(id: ValueId) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(id)
}

// Inline-first map (`<= 16` entries scanned linearly; promotes to open-addressed
// linear-probing `slots` above `INLINE_LIMIT`).
#[derive(Clone, Default)]
struct AtomRepresentativeMap {
    entries: arena::InlineProbeTable<(Term, Term)>, // `(alias, representative)`.
}

impl AtomRepresentativeMap {
    fn len(&self) -> usize {
        self.entries.len()
    }

    fn get(&self, alias: &Term) -> Option<&Term> {
        let hash = hash_term(alias);
        self.entries
            .get(hash, |(existing_alias, _)| existing_alias == alias)
            .map(|(_, representative)| representative)
    }

    fn set(&mut self, alias: Term, representative: Term) -> bool {
        let hash = hash_term(&alias);
        if let Some((_, existing_rep)) = self
            .entries
            .get_mut(hash, |(existing_alias, _)| existing_alias == &alias)
        {
            *existing_rep = representative;
            return false;
        }
        let _ = self.entries.push_unchecked(hash, (alias, representative));
        true
    }
}

struct ValueTable<V> {
    entries: arena::InlineProbeTable<(ValueId, V)>,
}

impl<V> Default for ValueTable<V> {
    fn default() -> Self {
        Self {
            entries: arena::InlineProbeTable::new(),
        }
    }
}

impl<V> ValueTable<V> {
    fn get(&self, key: ValueId) -> Option<&V> {
        let hash = hash_value_id(key);
        self.entries
            .get(hash, |(entry_key, _)| *entry_key == key)
            .map(|(_, value)| value)
    }

    fn insert_if_absent(&mut self, key: ValueId, value: V) {
        let hash = hash_value_id(key);
        let _ = self
            .entries
            .insert_unique(hash, |(entry_key, _)| *entry_key == key, (key, value));
    }

    fn set(&mut self, key: ValueId, value: V) {
        let hash = hash_value_id(key);
        if let Some((_, existing)) = self
            .entries
            .get_mut(hash, |(entry_key, _)| *entry_key == key)
        {
            *existing = value;
        } else {
            let _ = self.entries.push_unchecked(hash, (key, value));
        }
    }

    fn iter(&self) -> impl Iterator<Item = &(ValueId, V)> {
        self.entries.iter()
    }
}

fn hash_term_pair(left: &Term, right: &Term) -> u64 {
    use std::hash::{BuildHasher as _, Hash as _, Hasher as _};
    let mut hasher = arena::BuildIndexHasher.build_hasher();
    left.hash(&mut hasher);
    right.hash(&mut hasher);
    hasher.finish()
}

/// Inline-first open-addressed set of ordered `(Term, Term)` relation pairs.
#[derive(Clone, Default)]
struct TermPairSet {
    entries: arena::InlineProbeTable<(Term, Term)>,
}

impl TermPairSet {
    fn len(&self) -> usize {
        self.entries.len()
    }

    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn first_pair(&self) -> Option<(&Term, &Term)> {
        self.entries
            .get_by_index(0)
            .map(|(left, right)| (left, right))
    }

    fn iter(&self) -> impl Iterator<Item = (&Term, &Term)> {
        self.entries.iter().map(|(left, right)| (left, right))
    }

    fn contains(&self, left: &Term, right: &Term) -> bool {
        let hash = hash_term_pair(left, right);
        self.entries
            .contains(hash, |(existing_left, existing_right)| {
                existing_left == left && existing_right == right
            })
    }

    fn insert(&mut self, left: Term, right: Term) -> bool {
        let hash = hash_term_pair(&left, &right);
        if self
            .entries
            .contains(hash, |(existing_left, existing_right)| {
                existing_left == &left && existing_right == &right
            })
        {
            return false;
        }
        let _ = self.entries.push_unchecked(hash, (left, right));
        true
    }

    fn replace_from_unique_pairs(&mut self, pairs: impl IntoIterator<Item = (Term, Term)>) {
        self.entries.clear();
        for (left, right) in pairs {
            let hash = hash_term_pair(&left, &right);
            let _ = self.entries.push_unchecked(hash, (left, right));
        }
    }

    fn extend_pairs(&mut self, pairs: impl IntoIterator<Item = (Term, Term)>) {
        for (left, right) in pairs {
            self.insert(left, right);
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct IndexBounds {
    /// Representative map for atomic terms known equal (`alias -> rep`).
    equal: AtomRepresentativeMap,
    /// Non-atomic equalities (`lhs == rhs`).
    equations: Vec<(Term, Term)>,
    /// Weak order facts (`a <= b`).
    weak: TermPairSet,
    /// Strict order facts (`a < b`).
    strict: TermPairSet,
    /// Explicit disequality facts (`a != b`).
    not_equal: TermPairSet,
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
                    i128::try_from(literal.magnitude())
                        .ok()
                        .map(|magnitude| -magnitude)
                }
            } else {
                i128::try_from(literal.magnitude()).ok()
            }
        }
        Term::Add(left, right) => eval_constant_i128(left)?.checked_add(eval_constant_i128(right)?),
        Term::Subtract(left, right) => {
            eval_constant_i128(left)?.checked_sub(eval_constant_i128(right)?)
        }
        Term::Multiply(left, right) => {
            eval_constant_i128(left)?.checked_mul(eval_constant_i128(right)?)
        }
        _ => None,
    }
}

fn eval_constant_u64(term: &Term) -> Option<u64> {
    let value = eval_constant_i128(term)?;
    u64::try_from(value).ok()
}

fn within_budget(left: &Term, right: &Term) -> bool {
    closed_predicates::check_integer_math_term_size(left, right).is_ok()
}

fn embed_scalar(term: &ScalarTerm) -> Option<Term> {
    let embedded = Term::embed(term.clone())?;
    within_budget(&embedded, &embedded).then_some(embedded)
}

fn representative_in<'a>(equal: &'a AtomRepresentativeMap, term: &'a Term) -> &'a Term {
    let mut current = term;
    for _ in 0..=equal.len() {
        match equal.get(current) {
            Some(next) => current = next,
            None => break,
        }
    }
    current
}

fn record_atom_equal(
    equal: &mut AtomRepresentativeMap,
    left_term: &Term,
    right_term: &Term,
) -> bool {
    if !within_budget(left_term, right_term) {
        return false;
    }
    let left_rep = representative_in(equal, left_term).clone();
    let right_rep = representative_in(equal, right_term).clone();
    if left_rep == right_rep {
        return false;
    }
    // Keep integer literals as representatives so equal variables
    // collapse to their constant value.
    let (representative, alias) = match (&left_rep, &right_rep) {
        (Term::IntegerLiteral(_), _) => (left_rep, right_rep),
        (_, Term::IntegerLiteral(_)) => (right_rep, left_rep),
        _ if left_rep < right_rep => (left_rep, right_rep),
        _ => (right_rep, left_rep),
    };
    equal.set(alias, representative)
}

fn build_out_offsets(pairs: &[(u32, u32)], term_count: usize, offsets: &mut Vec<usize>) {
    offsets.clear();
    offsets.resize(term_count + 1, 0);
    for &(source, _) in pairs {
        offsets[source as usize + 1] += 1;
    }
    for term_index in 0..term_count {
        offsets[term_index + 1] += offsets[term_index];
    }
}

fn build_in_csr(
    pairs: &[(u32, u32)],
    term_count: usize,
    offsets: &mut Vec<usize>,
    sources: &mut Vec<u32>,
    write_cursor: &mut Vec<usize>,
) {
    offsets.clear();
    offsets.resize(term_count + 1, 0);
    for &(_, target) in pairs {
        offsets[target as usize + 1] += 1;
    }
    for term_index in 0..term_count {
        offsets[term_index + 1] += offsets[term_index];
    }
    sources.clear();
    sources.resize(pairs.len(), 0);
    write_cursor.clear();
    write_cursor.extend_from_slice(&offsets[..term_count]);
    for &(source, target) in pairs {
        let slot = &mut write_cursor[target as usize];
        sources[*slot] = source;
        *slot += 1;
    }
}

fn csr_contains(pairs: &[(u32, u32)], out_offsets: &[usize], source: u32, target: u32) -> bool {
    let start = out_offsets[source as usize];
    let end = out_offsets[source as usize + 1];
    pairs[start..end]
        .binary_search_by_key(&target, |&(_, candidate)| candidate)
        .is_ok()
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
        representative_in(&self.equal, term)
    }

    fn normalize(&self, term: &Term) -> Term {
        match term {
            Term::Add(left, right) => Term::Add(
                Box::new(self.normalize(left)),
                Box::new(self.normalize(right)),
            ),
            Term::Subtract(left, right) => Term::Subtract(
                Box::new(self.normalize(left)),
                Box::new(self.normalize(right)),
            ),
            Term::Multiply(left, right) => Term::Multiply(
                Box::new(self.normalize(left)),
                Box::new(self.normalize(right)),
            ),
            other => self.representative(other).clone(),
        }
    }

    fn add_equal(&mut self, left: Term, right: Term) {
        if self.fact_count() >= MAX_BOUND_FACTS || !within_budget(&left, &right) {
            return;
        }
        if is_atom(&left) && is_atom(&right) {
            record_atom_equal(&mut self.equal, &left, &right);
        } else {
            self.equations.push((left.clone(), right.clone()));
        }
        self.weak.insert(left.clone(), right.clone());
        self.weak.insert(right, left);
    }

    fn add_weak(&mut self, left: Term, right: Term) {
        if self.fact_count() >= MAX_BOUND_FACTS || !within_budget(&left, &right) || left == right {
            return;
        }
        if !self.weak.is_empty() && self.weak.contains(&right, &left) {
            self.add_equal(left, right);
            return;
        }
        self.weak.insert(left, right);
    }

    fn add_strict(&mut self, left: Term, right: Term) {
        if self.fact_count() >= MAX_BOUND_FACTS || !within_budget(&left, &right) {
            return;
        }
        self.strict.insert(left.clone(), right.clone());
        self.weak.insert(left.clone(), right.clone());
        self.not_equal.insert(left, right);
    }

    fn add_not_equal(&mut self, left: Term, right: Term) {
        if self.fact_count() >= MAX_BOUND_FACTS || !within_budget(&left, &right) {
            return;
        }
        self.not_equal.insert(left, right);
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
            Proposition::Equal(left, right) => {
                if let (Some(left_term), Some(right_term)) =
                    (embed_scalar(left), embed_scalar(right))
                {
                    self.add_equal(left_term, right_term);
                }
            }
            Proposition::IntegerMathEqual(left, right) => {
                self.add_equal(left.clone(), right.clone())
            }
            Proposition::LessThan(left, right) => {
                if let (Some(left_term), Some(right_term)) =
                    (embed_scalar(left), embed_scalar(right))
                {
                    self.add_strict(left_term, right_term);
                }
            }
            Proposition::IntegerMathLessThan(left, right) => {
                self.add_strict(left.clone(), right.clone())
            }
            Proposition::LessOrEqual(left, right) => {
                if let (Some(left_term), Some(right_term)) =
                    (embed_scalar(left), embed_scalar(right))
                {
                    self.add_weak(left_term, right_term);
                }
            }
            Proposition::IntegerMathLessOrEqual(left, right) => {
                self.add_weak(left.clone(), right.clone())
            }
            Proposition::Implication {
                premise,
                conclusion,
            } if matches!(**conclusion, Proposition::Falsehood) => {
                self.assume_negated(premise);
            }
            // Ordered `a != b` lowers to `a < b || b < a`.
            Proposition::Disjunction(parts) => {
                if let Some((left, right)) = disequality_from_disjunction(parts) {
                    self.add_not_equal(left, right);
                }
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {}
        }
    }

    fn assume_negated(&mut self, proposition: &Proposition) {
        match proposition {
            Proposition::Equal(left, right) => {
                if let (Some(left_term), Some(right_term)) =
                    (embed_scalar(left), embed_scalar(right))
                {
                    self.add_not_equal(left_term, right_term);
                }
            }
            Proposition::IntegerMathEqual(left, right) => {
                self.add_not_equal(left.clone(), right.clone())
            }
            Proposition::LessThan(left, right) => {
                if let (Some(left_term), Some(right_term)) =
                    (embed_scalar(left), embed_scalar(right))
                {
                    self.add_weak(right_term, left_term);
                }
            }
            Proposition::IntegerMathLessThan(left, right) => {
                self.add_weak(right.clone(), left.clone())
            }
            Proposition::LessOrEqual(left, right) => {
                if let (Some(left_term), Some(right_term)) =
                    (embed_scalar(left), embed_scalar(right))
                {
                    self.add_strict(right_term, left_term);
                }
            }
            Proposition::IntegerMathLessOrEqual(left, right) => {
                self.add_strict(right.clone(), left.clone())
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {}
        }
    }

    /// Close weak/strict order transitivity and antisymmetry within budget.
    fn close(&mut self) {
        if self.fact_count() >= MAX_BOUND_FACTS
            || (self.weak.len() <= 1 && self.strict.is_empty())
            || (self.weak.len() == 1
                && self.strict.len() == 1
                && self.weak.first_pair() == self.strict.first_pair())
        {
            return;
        }
        let mut unique_terms: Vec<&Term> =
            Vec::with_capacity((self.weak.len() + self.strict.len()) * 2);
        for (left, right) in self.weak.iter().chain(self.strict.iter()) {
            unique_terms.push(left);
            unique_terms.push(right);
        }
        unique_terms.sort_unstable();
        unique_terms.dedup();
        let term_count = unique_terms.len();
        let atom_flags: Vec<bool> = unique_terms.iter().map(|term| is_atom(term)).collect();
        let term_id = |term: &Term| -> u32 {
            unique_terms
                .binary_search(&term)
                .expect("indexed term must exist in unique_terms") as u32
        };

        let mut weak_pairs: Vec<(u32, u32)> = self
            .weak
            .iter()
            .map(|(left, right)| (term_id(left), term_id(right)))
            .collect();
        weak_pairs.sort_unstable();
        let mut strict_pairs: Vec<(u32, u32)> = self
            .strict
            .iter()
            .map(|(left, right)| (term_id(left), term_id(right)))
            .collect();
        strict_pairs.sort_unstable();
        let mut not_equal_pairs: Vec<(u32, u32)> = if strict_pairs.is_empty() {
            Vec::new()
        } else {
            let mut pairs: Vec<(u32, u32)> = self
                .not_equal
                .iter()
                .filter_map(|(left, right)| {
                    let left_id = unique_terms.binary_search(&left).ok()? as u32;
                    let right_id = unique_terms.binary_search(&right).ok()? as u32;
                    Some((left_id, right_id))
                })
                .collect();
            pairs.sort_unstable();
            pairs
        };

        let base_other_facts = self.equations.len() + self.not_equal.len();
        let mut added_not_equal_count = 0usize;
        let mut any_weak_added = false;
        let mut any_strict_added = false;
        let mut added_not_equal_pairs: Vec<(u32, u32)> = Vec::new();

        let mut weak_out_offsets = Vec::with_capacity(term_count + 1);
        let mut weak_in_offsets = Vec::new();
        let mut weak_in_sources = Vec::new();
        let mut weak_in_cursor = Vec::new();
        let mut strict_out_offsets = Vec::new();
        let mut pending_weak: Vec<(u32, u32)> = Vec::new();
        let mut pending_strict: Vec<(u32, u32)> = Vec::new();
        let mut strict_new_weak: Vec<(u32, u32)> = Vec::new();
        let mut strict_new_not_equal: Vec<(u32, u32)> = Vec::new();

        let mut changed = true;
        let mut steps = 0usize;
        while changed && steps < 16 {
            let mut total_facts = self.equal.len()
                + base_other_facts
                + added_not_equal_count
                + weak_pairs.len()
                + strict_pairs.len();
            if total_facts >= MAX_BOUND_FACTS {
                break;
            }
            changed = false;
            steps += 1;

            build_out_offsets(&weak_pairs, term_count, &mut weak_out_offsets);
            pending_weak.clear();
            for &(left_id, right_id) in &weak_pairs {
                if atom_flags[left_id as usize]
                    && atom_flags[right_id as usize]
                    && csr_contains(&weak_pairs, &weak_out_offsets, right_id, left_id)
                    && total_facts < MAX_BOUND_FACTS
                    && record_atom_equal(
                        &mut self.equal,
                        unique_terms[left_id as usize],
                        unique_terms[right_id as usize],
                    )
                {
                    total_facts += 1;
                    changed = true;
                }
                let mid_start = weak_out_offsets[right_id as usize];
                let mid_end = weak_out_offsets[right_id as usize + 1];
                for &(_, target_id) in &weak_pairs[mid_start..mid_end] {
                    if left_id != target_id
                        && !csr_contains(&weak_pairs, &weak_out_offsets, left_id, target_id)
                    {
                        pending_weak.push((left_id, target_id));
                    }
                }
            }

            pending_strict.clear();
            if !strict_pairs.is_empty() {
                build_in_csr(
                    &weak_pairs,
                    term_count,
                    &mut weak_in_offsets,
                    &mut weak_in_sources,
                    &mut weak_in_cursor,
                );
                build_out_offsets(&strict_pairs, term_count, &mut strict_out_offsets);
                for &(left_id, right_id) in &strict_pairs {
                    let right_out_start = weak_out_offsets[right_id as usize];
                    let right_out_end = weak_out_offsets[right_id as usize + 1];
                    for &(_, target_id) in &weak_pairs[right_out_start..right_out_end] {
                        if !csr_contains(&strict_pairs, &strict_out_offsets, left_id, target_id) {
                            pending_strict.push((left_id, target_id));
                        }
                    }
                    let left_in_start = weak_in_offsets[left_id as usize];
                    let left_in_end = weak_in_offsets[left_id as usize + 1];
                    for &source_id in &weak_in_sources[left_in_start..left_in_end] {
                        if !csr_contains(&strict_pairs, &strict_out_offsets, source_id, right_id) {
                            pending_strict.push((source_id, right_id));
                        }
                    }
                }
            }

            let mut budget_exhausted = false;
            if !pending_weak.is_empty() {
                pending_weak.sort_unstable();
                pending_weak.dedup();
                let remaining_budget = MAX_BOUND_FACTS.saturating_sub(total_facts);
                if pending_weak.len() >= remaining_budget {
                    pending_weak.truncate(remaining_budget);
                    budget_exhausted = true;
                }
                if !pending_weak.is_empty() {
                    weak_pairs.extend_from_slice(&pending_weak);
                    weak_pairs.sort_unstable();
                    total_facts += pending_weak.len();
                    any_weak_added = true;
                    changed = true;
                }
            }

            if !budget_exhausted && !pending_strict.is_empty() {
                pending_strict.sort_unstable();
                pending_strict.dedup();
                strict_new_weak.clear();
                strict_new_not_equal.clear();
                let mut accepted_strict = 0usize;
                for &pair in &pending_strict {
                    if total_facts >= MAX_BOUND_FACTS {
                        budget_exhausted = true;
                        break;
                    }
                    strict_pairs.push(pair);
                    total_facts += 1;
                    accepted_strict += 1;
                    if weak_pairs.binary_search(&pair).is_err() {
                        strict_new_weak.push(pair);
                        total_facts += 1;
                    }
                    if not_equal_pairs.binary_search(&pair).is_err() {
                        strict_new_not_equal.push(pair);
                        total_facts += 1;
                    }
                }
                if accepted_strict > 0 {
                    strict_pairs.sort_unstable();
                    any_strict_added = true;
                    changed = true;
                }
                if !strict_new_weak.is_empty() {
                    weak_pairs.extend_from_slice(&strict_new_weak);
                    weak_pairs.sort_unstable();
                    any_weak_added = true;
                }
                if !strict_new_not_equal.is_empty() {
                    not_equal_pairs.extend_from_slice(&strict_new_not_equal);
                    not_equal_pairs.sort_unstable();
                    added_not_equal_pairs.extend_from_slice(&strict_new_not_equal);
                    added_not_equal_count += strict_new_not_equal.len();
                }
            }

            if budget_exhausted {
                break;
            }
        }

        let next_weak = any_weak_added.then(|| {
            weak_pairs
                .iter()
                .map(|&(left_id, right_id)| {
                    (
                        unique_terms[left_id as usize].clone(),
                        unique_terms[right_id as usize].clone(),
                    )
                })
                .collect::<Vec<_>>()
        });
        let next_strict = any_strict_added.then(|| {
            strict_pairs
                .iter()
                .map(|&(left_id, right_id)| {
                    (
                        unique_terms[left_id as usize].clone(),
                        unique_terms[right_id as usize].clone(),
                    )
                })
                .collect::<Vec<_>>()
        });
        let new_not_equal = (!added_not_equal_pairs.is_empty()).then(|| {
            added_not_equal_pairs
                .iter()
                .map(|&(left_id, right_id)| {
                    (
                        unique_terms[left_id as usize].clone(),
                        unique_terms[right_id as usize].clone(),
                    )
                })
                .collect::<Vec<_>>()
        });

        if let Some(next_weak) = next_weak {
            self.weak.replace_from_unique_pairs(next_weak);
        }
        if let Some(next_strict) = next_strict {
            self.strict.replace_from_unique_pairs(next_strict);
        }
        if let Some(new_not_equal) = new_not_equal {
            self.not_equal.extend_pairs(new_not_equal);
        }
    }

    /// A literal need not occur in the order graph. If i < 12 and a
    /// store writes element 15, the weak edge i <= 12 already separates
    /// them. An endpoint itself still needs strict order or disequality.
    fn excludes_fixed_index(&self, selector: &Term, other: &Term) -> bool {
        let Some(index) = eval_constant_i128(other) else {
            return false;
        };
        self.weak.iter().any(|(lower, upper)| {
            let lower = self.representative(lower);
            let upper = self.representative(upper);
            (lower == selector && eval_constant_i128(upper).is_some_and(|end| index > end))
                || (upper == selector
                    && eval_constant_i128(lower).is_some_and(|start| index < start))
        })
    }

    fn compare_terms(&self, left: &Term, right: &Term) -> IndexRelation {
        let normalized_left = self.normalize(left);
        let normalized_right = self.normalize(right);
        if !within_budget(&normalized_left, &normalized_right) {
            return IndexRelation::Unknown;
        }
        if let Ok(Some(order)) =
            proof_admission::compare_integer_math_terms(&normalized_left, &normalized_right)
        {
            return match order {
                Ordering::Equal => IndexRelation::Equal,
                Ordering::Less | Ordering::Greater => IndexRelation::NotEqual,
            };
        }
        if self.excludes_fixed_index(&normalized_left, &normalized_right)
            || self.excludes_fixed_index(&normalized_right, &normalized_left)
        {
            return IndexRelation::NotEqual;
        }
        if self.equations.is_empty() && self.not_equal.is_empty() && self.strict.is_empty() {
            return IndexRelation::Unknown;
        }
        let diff = Term::Subtract(
            Box::new(normalized_left.clone()),
            Box::new(normalized_right.clone()),
        );
        let diff_ok = within_budget(&diff, &diff);
        if diff_ok {
            for (left_operand, right_operand) in &self.equations {
                let normalized_equation_left = self.normalize(left_operand);
                let normalized_equation_right = self.normalize(right_operand);
                let eq_diff = Term::Subtract(
                    Box::new(normalized_equation_left.clone()),
                    Box::new(normalized_equation_right.clone()),
                );
                if within_budget(&diff, &eq_diff)
                    && matches!(
                        proof_admission::compare_integer_math_terms(&diff, &eq_diff),
                        Ok(Some(Ordering::Equal))
                    )
                {
                    return IndexRelation::Equal;
                }
                let rev_diff = Term::Subtract(
                    Box::new(normalized_equation_right),
                    Box::new(normalized_equation_left),
                );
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
        for (first, second) in self.not_equal.iter().chain(self.strict.iter()) {
            let normalized_first = self.normalize(first);
            let normalized_second = self.normalize(second);
            if (normalized_first == normalized_left && normalized_second == normalized_right)
                || (normalized_first == normalized_right && normalized_second == normalized_left)
            {
                return IndexRelation::NotEqual;
            }
            if diff_ok {
                let ne_diff = Term::Subtract(
                    Box::new(normalized_first.clone()),
                    Box::new(normalized_second.clone()),
                );
                if within_budget(&diff, &ne_diff)
                    && matches!(
                        proof_admission::compare_integer_math_terms(&diff, &ne_diff),
                        Ok(Some(Ordering::Equal))
                    )
                {
                    return IndexRelation::NotEqual;
                }
                let rev_diff =
                    Term::Subtract(Box::new(normalized_second), Box::new(normalized_first));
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
        Proposition::LessThan(left, right) => Some((embed_scalar(left)?, embed_scalar(right)?)),
        Proposition::IntegerMathLessThan(left, right) => Some((left.clone(), right.clone())),
        _ => None,
    };
    let (first_left, first_right) = strict_pair(first)?;
    let (second_left, second_right) = strict_pair(second)?;
    (first_left == second_right && first_right == second_left).then_some((first_left, first_right))
}

fn substitute_call_term(
    term: &Term,
    bindings: &ValueTable<Term>,
    result_id: Option<ValueId>,
    saw_result: &mut bool,
) -> Option<Term> {
    match term {
        Term::IntegerLiteral(value) => Some(Term::IntegerLiteral(*value)),
        Term::MathValue { value, .. } => {
            if Some(*value) == result_id {
                *saw_result = true;
            }
            bindings.get(*value).cloned()
        }
        Term::Embed(scalar) => match scalar.as_ref() {
            ScalarTerm::Value { id, .. } => {
                if Some(*id) == result_id {
                    *saw_result = true;
                }
                bindings.get(*id).cloned()
            }
            _ => None,
        },
        Term::Add(left, right) => {
            let substituted_left = substitute_call_term(left, bindings, result_id, saw_result)?;
            let substituted_right = substitute_call_term(right, bindings, result_id, saw_result)?;
            within_budget(&substituted_left, &substituted_right)
                .then(|| Term::Add(Box::new(substituted_left), Box::new(substituted_right)))
        }
        Term::Subtract(left, right) => {
            let substituted_left = substitute_call_term(left, bindings, result_id, saw_result)?;
            let substituted_right = substitute_call_term(right, bindings, result_id, saw_result)?;
            within_budget(&substituted_left, &substituted_right)
                .then(|| Term::Subtract(Box::new(substituted_left), Box::new(substituted_right)))
        }
        Term::Multiply(left, right) => {
            let substituted_left = substitute_call_term(left, bindings, result_id, saw_result)?;
            let substituted_right = substitute_call_term(right, bindings, result_id, saw_result)?;
            within_budget(&substituted_left, &substituted_right)
                .then(|| Term::Multiply(Box::new(substituted_left), Box::new(substituted_right)))
        }
        _ => None,
    }
}

fn substitute_call_pair(
    left: &Term,
    right: &Term,
    bindings: &ValueTable<Term>,
    result_id: Option<ValueId>,
) -> Option<(Term, Term)> {
    // A call contributes only facts about its result. At a block header
    // the bindings already name local SSA values, with no call result.
    let mut saw_result = result_id.is_none();
    let substituted_left = substitute_call_term(left, bindings, result_id, &mut saw_result)?;
    let substituted_right = substitute_call_term(right, bindings, result_id, &mut saw_result)?;
    (saw_result && within_budget(&substituted_left, &substituted_right))
        .then_some((substituted_left, substituted_right))
}

fn collect_index_facts(
    proposition: &Proposition,
    depth: usize,
    bindings: &ValueTable<Term>,
    result_id: Option<ValueId>,
    out: &mut Vec<(BoolFact, bool)>,
) {
    if depth > 32 || out.len() >= MAX_BOUND_FACTS {
        return;
    }
    match proposition {
        Proposition::Conjunction(parts) => {
            for part in parts {
                collect_index_facts(part, depth + 1, bindings, result_id, out);
            }
        }
        Proposition::Equal(left, right) => {
            if let (Some(embedded_left), Some(embedded_right)) =
                (embed_scalar(left), embed_scalar(right))
                && let Some((substituted_left, substituted_right)) =
                    substitute_call_pair(&embedded_left, &embedded_right, bindings, result_id)
            {
                out.push((BoolFact::Equal(substituted_left, substituted_right), true));
            }
        }
        Proposition::IntegerMathEqual(left, right) => {
            if let Some((substituted_left, substituted_right)) =
                substitute_call_pair(left, right, bindings, result_id)
            {
                out.push((BoolFact::Equal(substituted_left, substituted_right), true));
            }
        }
        Proposition::LessThan(left, right) => {
            if let (Some(embedded_left), Some(embedded_right)) =
                (embed_scalar(left), embed_scalar(right))
                && let Some((substituted_left, substituted_right)) =
                    substitute_call_pair(&embedded_left, &embedded_right, bindings, result_id)
            {
                out.push((BoolFact::Less(substituted_left, substituted_right), true));
            }
        }
        Proposition::IntegerMathLessThan(left, right) => {
            if let Some((substituted_left, substituted_right)) =
                substitute_call_pair(left, right, bindings, result_id)
            {
                out.push((BoolFact::Less(substituted_left, substituted_right), true));
            }
        }
        Proposition::LessOrEqual(left, right) => {
            if let (Some(embedded_left), Some(embedded_right)) =
                (embed_scalar(left), embed_scalar(right))
                && let Some((substituted_left, substituted_right)) =
                    substitute_call_pair(&embedded_left, &embedded_right, bindings, result_id)
            {
                out.push((BoolFact::AtMost(substituted_left, substituted_right), true));
            }
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            if let Some((substituted_left, substituted_right)) =
                substitute_call_pair(left, right, bindings, result_id)
            {
                out.push((BoolFact::AtMost(substituted_left, substituted_right), true));
            }
        }
        Proposition::Implication {
            premise,
            conclusion,
        } if matches!(**conclusion, Proposition::Falsehood) => match premise.as_ref() {
            Proposition::Equal(left, right) => {
                if let (Some(embedded_left), Some(embedded_right)) =
                    (embed_scalar(left), embed_scalar(right))
                    && let Some((substituted_left, substituted_right)) =
                        substitute_call_pair(&embedded_left, &embedded_right, bindings, result_id)
                {
                    out.push((BoolFact::Equal(substituted_left, substituted_right), false));
                }
            }
            Proposition::IntegerMathEqual(left, right) => {
                if let Some((substituted_left, substituted_right)) =
                    substitute_call_pair(left, right, bindings, result_id)
                {
                    out.push((BoolFact::Equal(substituted_left, substituted_right), false));
                }
            }
            Proposition::LessThan(left, right) => {
                if let (Some(embedded_left), Some(embedded_right)) =
                    (embed_scalar(left), embed_scalar(right))
                    && let Some((substituted_left, substituted_right)) =
                        substitute_call_pair(&embedded_left, &embedded_right, bindings, result_id)
                {
                    out.push((BoolFact::Less(substituted_left, substituted_right), false));
                }
            }
            Proposition::IntegerMathLessThan(left, right) => {
                if let Some((substituted_left, substituted_right)) =
                    substitute_call_pair(left, right, bindings, result_id)
                {
                    out.push((BoolFact::Less(substituted_left, substituted_right), false));
                }
            }
            Proposition::LessOrEqual(left, right) => {
                if let (Some(embedded_left), Some(embedded_right)) =
                    (embed_scalar(left), embed_scalar(right))
                    && let Some((substituted_left, substituted_right)) =
                        substitute_call_pair(&embedded_left, &embedded_right, bindings, result_id)
                {
                    out.push((BoolFact::AtMost(substituted_left, substituted_right), false));
                }
            }
            Proposition::IntegerMathLessOrEqual(left, right) => {
                if let Some((substituted_left, substituted_right)) =
                    substitute_call_pair(left, right, bindings, result_id)
                {
                    out.push((BoolFact::AtMost(substituted_left, substituted_right), false));
                }
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {}
        },
        Proposition::Disjunction(parts) => {
            if let Some((left, right)) = disequality_from_disjunction(parts)
                && let Some((substituted_left, substituted_right)) =
                    substitute_call_pair(&left, &right, bindings, result_id)
            {
                out.push((BoolFact::Equal(substituted_left, substituted_right), false));
            }
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => {}
    }
}

#[derive(Clone, Copy)]
enum ValueDef {
    Parameter,
    Block(BlockId),
}

pub struct IndexRelations {
    dominators: Option<PlainDominators>,
    /// Where each scalar `ValueId` is defined.
    definitions: ValueTable<ValueDef>,
    /// Exact integer term for each integer `ValueId`, expanded through
    /// checked exact arithmetic in the same machine.
    terms: ValueTable<Term>,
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

    pub fn new_slab(machine: &TerminalMachine, slab: &WaveBodySlab, span: MachineBodySpan) -> Self {
        Self::with_module_slab(machine, slab, span, None)
    }

    pub fn with_module(machine: &TerminalMachine, module: Option<&TerminalModule>) -> Self {
        Self::build(machine, BodyView::Blocks(&machine.blocks), module, &[])
    }

    pub fn with_module_slab(
        machine: &TerminalMachine,
        slab: &WaveBodySlab,
        span: MachineBodySpan,
        module: Option<&TerminalModule>,
    ) -> Self {
        Self::build(machine, BodyView::Slab { slab, span }, module, &[])
    }

    pub(super) fn with_module_body(
        machine: &TerminalMachine,
        body: BodyView<'_>,
        module: Option<&TerminalModule>,
    ) -> Self {
        Self::build(machine, body, module, &[])
    }

    /// For storage proofs whose checker requires every arrival of each
    /// declared block invariant. The initial edge into a loop cannot use
    /// the destination's predicate. Only dominated sources have that fact.
    pub fn with_arrival_obligations(machine: &TerminalMachine, module: &TerminalModule) -> Self {
        Self::with_arrival_obligations_body(machine, BodyView::Blocks(&machine.blocks), module)
    }

    pub fn with_arrival_obligations_slab(
        machine: &TerminalMachine,
        slab: &WaveBodySlab,
        span: MachineBodySpan,
        module: &TerminalModule,
    ) -> Self {
        Self::with_arrival_obligations_body(machine, BodyView::Slab { slab, span }, module)
    }

    fn with_arrival_obligations_body(
        machine: &TerminalMachine,
        body: BodyView<'_>,
        module: &TerminalModule,
    ) -> Self {
        let invariants = &module.proofs.scalar_block_invariants;
        let start = invariants.partition_point(|row| row.machine < machine.id);
        let count = invariants[start..].partition_point(|row| row.machine == machine.id);
        Self::build(
            machine,
            body,
            Some(module),
            &invariants[start..start + count],
        )
    }

    fn build(
        machine: &TerminalMachine,
        body: BodyView<'_>,
        module: Option<&TerminalModule>,
        invariants: &[terminal_psi::ScalarBlockInvariant],
    ) -> Self {
        let dominators = body.checked_dominators(machine.entry).ok();
        let mut definitions = ValueTable::default();
        let mut scalar_types = ValueTable::default();
        // A selector used only by a contract has the same binding lifetime
        // as any other parameter. It needs no executable storage or load.
        for value in machine
            .parameters
            .iter()
            .chain(&machine.contract.erased_scalar_formals)
        {
            definitions.insert_if_absent(value.id, ValueDef::Parameter);
            scalar_types.insert_if_absent(value.id, value.scalar_type);
        }
        let block_count = body.block_count();
        for block_slot in 0..block_count {
            let block_id = body.block_id_at(block_slot);
            for value in body
                .block_parameters(block_slot)
                .iter()
                .chain(body.block_erased_scalar_formals(block_slot))
            {
                definitions.insert_if_absent(value.id, ValueDef::Block(block_id));
                scalar_types.insert_if_absent(value.id, value.scalar_type);
            }
            for op_index in 0..body.block_op_count(block_slot) {
                if let Some(result) = body.op_scalar_result_at(block_slot, op_index) {
                    definitions.insert_if_absent(result.id, ValueDef::Block(block_id));
                    scalar_types.insert_if_absent(result.id, result.scalar_type);
                }
            }
        }

        let mut terms: ValueTable<Term> = ValueTable::default();
        for &(id, ty) in scalar_types.iter() {
            if matches!(ty, ScalarType::Integer(_))
                && let Some(embedded) = Term::embed(ScalarTerm::value(id, ty))
            {
                terms.set(id, embedded);
            }
        }
        let mut booleans: ValueTable<BoolFact> = ValueTable::default();
        for _ in 0..2 {
            for block_slot in 0..block_count {
                for op_index in 0..body.block_op_count(block_slot) {
                    if let Some((_, op_row)) = body.slab_op_row(block_slot, op_index)
                        && (op_row.result_kind != 1
                            || !op_row.op_tag().is_some_and(op_tag_for_index_relations))
                    {
                        continue;
                    }
                    let Ok(operation) = body.op_ref_at(block_slot, op_index) else {
                        continue;
                    };
                    let Some(result) = operation.result.as_scalar() else {
                        continue;
                    };
                    match &operation.kind {
                        Op::IntegerConstant { value } => {
                            terms.set(result.id, Term::literal(*value));
                        }
                        Op::IntegerWiden { operand } | Op::IntegerExactCast { operand, .. } => {
                            if let Some(term) = terms.get(*operand).cloned() {
                                terms.set(result.id, term);
                            }
                        }
                        Op::ExactIntegerAdd { left, right, .. } => {
                            if let (Some(left_term), Some(right_term)) =
                                (terms.get(*left).cloned(), terms.get(*right).cloned())
                                && within_budget(&left_term, &right_term)
                            {
                                let combined = Term::Add(Box::new(left_term), Box::new(right_term));
                                if within_budget(&combined, &combined) {
                                    terms.set(result.id, combined);
                                }
                            }
                        }
                        Op::ExactIntegerSubtract { left, right, .. } => {
                            if let (Some(left_term), Some(right_term)) =
                                (terms.get(*left).cloned(), terms.get(*right).cloned())
                                && within_budget(&left_term, &right_term)
                            {
                                let combined =
                                    Term::Subtract(Box::new(left_term), Box::new(right_term));
                                if within_budget(&combined, &combined) {
                                    terms.set(result.id, combined);
                                }
                            }
                        }
                        Op::ExactIntegerMultiply { left, right, .. } => {
                            if let (Some(left_term), Some(right_term)) =
                                (terms.get(*left).cloned(), terms.get(*right).cloned())
                                && within_budget(&left_term, &right_term)
                            {
                                let combined =
                                    Term::Multiply(Box::new(left_term), Box::new(right_term));
                                if within_budget(&combined, &combined) {
                                    terms.set(result.id, combined);
                                }
                            }
                        }
                        Op::BooleanConstant { value } => {
                            booleans.set(result.id, BoolFact::Literal(*value));
                        }
                        Op::BooleanNot { operand } => {
                            if let Some(fact) = booleans.get(*operand).cloned() {
                                booleans.set(result.id, fact.negate());
                            }
                        }
                        Op::BooleanEqual { left, right } => {
                            if let (Some(left_fact), Some(right_fact)) =
                                (booleans.get(*left).cloned(), booleans.get(*right).cloned())
                            {
                                let combined = match (left_fact, right_fact) {
                                    (BoolFact::Literal(true), other)
                                    | (other, BoolFact::Literal(true)) => Some(other),
                                    (BoolFact::Literal(false), other)
                                    | (other, BoolFact::Literal(false)) => Some(other.negate()),
                                    _ => None,
                                };
                                if let Some(fact) = combined {
                                    booleans.set(result.id, fact);
                                }
                            }
                        }
                        Op::IntegerEqual { left, right } => {
                            if let (Some(left_term), Some(right_term)) =
                                (terms.get(*left).cloned(), terms.get(*right).cloned())
                            {
                                booleans.set(result.id, BoolFact::Equal(left_term, right_term));
                            }
                        }
                        Op::IntegerLessThan { left, right } => {
                            if let (Some(left_term), Some(right_term)) =
                                (terms.get(*left).cloned(), terms.get(*right).cloned())
                            {
                                booleans.set(result.id, BoolFact::Less(left_term, right_term));
                            }
                        }
                        Op::IntegerLessOrEqual { left, right } => {
                            if let (Some(left_term), Some(right_term)) =
                                (terms.get(*left).cloned(), terms.get(*right).cloned())
                            {
                                booleans.set(result.id, BoolFact::AtMost(left_term, right_term));
                            }
                        }
                        Op::CpuSupports { .. }
                        | Op::ActivateTaskRegister { .. }
                        | Op::PackedIntegerUnary { .. }
                        | Op::PackedIntegerBinary { .. }
                        | Op::PackedIntegerTernary { .. }
                        | Op::PackedFloatUnary { .. }
                        | Op::PackedFloatBinary { .. }
                        | Op::PackedFloatTernary { .. }
                        | Op::ReadTaskRegister { .. }
                        | Op::ReloadSegmentDescriptors { .. }
                        | Op::ReadSegmentSelector { .. }
                        | Op::ReadScalarApplication { .. }
                        | Op::EstablishNativeCodeLayout { .. }
                        | Op::MachineAddress { .. }
                        | Op::BorrowAt { .. }
                        | Op::UpgradeMutability { .. }
                        | Op::StorageAddress { .. }
                        | Op::StorageAlignment { .. }
                        | Op::FixedArrayLength { .. }
                        | Op::GlobalDescriptorTable { .. }
                        | Op::FxState { .. }
                        | Op::EstablishAccessReference { .. }
                        | Op::EstablishReference { .. }
                        | Op::ReleaseReference { .. }
                        | Op::EstablishScalarArray { .. }
                        | Op::EstablishActivationClaim { .. }
                        | Op::ReleaseActivationClaim { .. }
                        | Op::SplitActivationClaim { .. }
                        | Op::MergeActivationClaim { .. }
                        | Op::EstablishStructuralArray { .. }
                        | Op::EstablishZeroedStructural { .. }
                        | Op::EstablishStructuralLocal { .. }
                        | Op::EstablishPrimitiveLocal { .. }
                        | Op::PrimitiveScalarRead { .. }
                        | Op::StructuralByteSequenceFieldLength { .. }
                        | Op::StructuralByteSequenceFieldByteStore { .. }
                        | Op::WriteOnlyPrimitiveStore { .. }
                        | Op::ByteSequenceStore { .. }
                        | Op::StructuralByteSequenceFieldStore { .. }
                        | Op::StructuralByteViewFieldStore { .. }
                        | Op::StructuralByteSequenceFieldRead { .. }
                        | Op::StructuralScalarFieldStore { .. }
                        | Op::MoveStructuralField { .. }
                        | Op::StoreStructuralField { .. }
                        | Op::EstablishScalarCase { .. }
                        | Op::EstablishStructuralCase { .. }
                        | Op::StructuralCaseMembership { .. }
                        | Op::MoveStructuralValue { .. }
                        | Op::DecomposeStructuralValue { .. }
                        | Op::TransformContent { .. }
                        | Op::StructuralLeafCopy { .. }
                        | Op::StructuralCaseLeafCopy { .. }
                        | Op::EstablishByteSequenceConcatenation { .. }
                        | Op::EstablishByteSequenceLiteral { .. }
                        | Op::ByteSequenceLength { .. }
                        | Op::ByteSequenceRead { .. }
                        | Op::ByteSequenceWrite { .. }
                        | Op::ByteSequenceSubslice { .. }
                        | Op::ByteSequencePredicate { .. }
                        | Op::ByteSequenceEqual { .. }
                        | Op::EstablishElementView { .. }
                        | Op::EstablishMutableElementView { .. }
                        | Op::ElementViewLength { .. }
                        | Op::ElementViewRead { .. }
                        | Op::ElementViewSubslice { .. }
                        | Op::ElementViewFixedArray { .. }
                        | Op::ElementViewWrite { .. }
                        | Op::EstablishTrivialAffineLocal { .. }
                        | Op::EstablishRecord { .. }
                        | Op::SelectMachine { .. }
                        | Op::CallMachine { .. }
                        | Op::Call { .. }
                        | Op::CallUnit { .. }
                        | Op::CallStructuralScalar { .. }
                        | Op::CallStructural { .. }
                        | Op::CallStructuralWithScalarArguments { .. }
                        | Op::BoundaryCall { .. }
                        | Op::PortWrite { .. }
                        | Op::RegisterAccess { .. }
                        | Op::IeeeFloatConstant { .. }
                        | Op::FloatResultPolicy { .. }
                        | Op::IeeeFloatCompare { .. }
                        | Op::ScalarRepresentationView { .. }
                        | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                        | Op::ScalarStructuralField { .. }
                        | Op::IntegerBitwiseNot { .. }
                        | Op::IntegerBitOp { .. }
                        | Op::IntegerBitwiseAnd { .. }
                        | Op::IntegerBitwiseOr { .. }
                        | Op::IntegerBitwiseXor { .. }
                        | Op::WrappingIntegerShiftLeft { .. }
                        | Op::WrappingIntegerShiftRight { .. }
                        | Op::ExactIntegerShiftLeft { .. }
                        | Op::ExactIntegerShiftRight { .. }
                        | Op::ExactIntegerDivide { .. }
                        | Op::ExactIntegerRemainder { .. }
                        | Op::WrappingIntegerDivide { .. }
                        | Op::WrappingIntegerRemainder { .. }
                        | Op::SaturatingIntegerDivide { .. }
                        | Op::SaturatingIntegerRemainder { .. }
                        | Op::WrappingIntegerAdd { .. }
                        | Op::SaturatingIntegerAdd { .. }
                        | Op::WrappingIntegerSubtract { .. }
                        | Op::SaturatingIntegerSubtract { .. }
                        | Op::WrappingIntegerMultiply { .. }
                        | Op::SaturatingIntegerMultiply { .. }
                        | Op::TrappingInteger { .. }
                        | Op::AtomicAccess { .. }
                        | Op::AtomicFence { .. }
                        | Op::ScalarSelect { .. }
                        | Op::ScalarClassify { .. }
                        | Op::ScalarDeclassify { .. }
                        | Op::ReclassifyStorage { .. } => {}
                    }
                }
            }
        }
        let slot_of = |block: BlockId| {
            usize::try_from(block.get())
                .ok()
                .and_then(|raw| raw.checked_sub(1))
                .filter(|slot| *slot < block_count)
        };
        let mut incoming_count = vec![0usize; block_count];
        for block_slot in 0..block_count {
            let _ = body.visit_successor_targets_at(block_slot, |target| {
                if let Some(slot) = slot_of(target) {
                    incoming_count[slot] += 1;
                }
            });
        }
        let mut raw_edge_facts: Vec<(usize, BoolFact, bool)> = Vec::new();
        // Translate only integer comparisons over available scalar bindings.
        // In particular an indexed read in the same predicate cannot supply
        // its own disjointness proof or become a timeless storage equality.
        let mut header_facts = Vec::new();
        for row in invariants {
            if row.machine == machine.id
                && row.header != machine.entry
                && let Some(slot) = slot_of(row.header)
            {
                collect_index_facts(&row.predicate, 0, &terms, None, &mut header_facts);
                raw_edge_facts.extend(
                    header_facts
                        .drain(..)
                        .map(|(fact, truth)| (slot, fact, truth)),
                );
            }
        }
        if let Some(module) = module {
            let mut machines_by_id: Option<
                Vec<(semantic_vocabulary::MachineId, &TerminalMachine)>,
            > = None;
            let mut call_facts: Vec<(BoolFact, bool)> = Vec::new();
            for block_slot in 0..block_count {
                let block_id = body.block_id_at(block_slot);
                let Some(slot) = slot_of(block_id) else {
                    continue;
                };
                for op_index in 0..body.block_op_count(block_slot) {
                    if let Some((_, op_row)) = body.slab_op_row(block_slot, op_index)
                        && (op_row.result_kind != 1
                            || !matches!(
                                op_row.op_tag(),
                                Some(OpTag::Call | OpTag::CallStructuralScalar)
                            ))
                    {
                        continue;
                    }
                    let Ok(operation) = body.op_ref_at(block_slot, op_index) else {
                        continue;
                    };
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
                        Op::CpuSupports { .. }
                        | Op::ActivateTaskRegister { .. }
                        | Op::PackedIntegerUnary { .. }
                        | Op::PackedIntegerBinary { .. }
                        | Op::PackedIntegerTernary { .. }
                        | Op::PackedFloatUnary { .. }
                        | Op::PackedFloatBinary { .. }
                        | Op::PackedFloatTernary { .. }
                        | Op::ReadTaskRegister { .. }
                        | Op::ReloadSegmentDescriptors { .. }
                        | Op::ReadSegmentSelector { .. }
                        | Op::ReadScalarApplication { .. }
                        | Op::EstablishNativeCodeLayout { .. }
                        | Op::MachineAddress { .. }
                        | Op::BorrowAt { .. }
                        | Op::UpgradeMutability { .. }
                        | Op::StorageAddress { .. }
                        | Op::StorageAlignment { .. }
                        | Op::FixedArrayLength { .. }
                        | Op::GlobalDescriptorTable { .. }
                        | Op::FxState { .. }
                        | Op::EstablishAccessReference { .. }
                        | Op::EstablishReference { .. }
                        | Op::ReleaseReference { .. }
                        | Op::EstablishScalarArray { .. }
                        | Op::EstablishActivationClaim { .. }
                        | Op::ReleaseActivationClaim { .. }
                        | Op::SplitActivationClaim { .. }
                        | Op::MergeActivationClaim { .. }
                        | Op::EstablishStructuralArray { .. }
                        | Op::EstablishZeroedStructural { .. }
                        | Op::EstablishStructuralLocal { .. }
                        | Op::EstablishPrimitiveLocal { .. }
                        | Op::PrimitiveScalarRead { .. }
                        | Op::StructuralByteSequenceFieldLength { .. }
                        | Op::StructuralByteSequenceFieldByteStore { .. }
                        | Op::WriteOnlyPrimitiveStore { .. }
                        | Op::ByteSequenceStore { .. }
                        | Op::StructuralByteSequenceFieldStore { .. }
                        | Op::StructuralByteViewFieldStore { .. }
                        | Op::StructuralByteSequenceFieldRead { .. }
                        | Op::StructuralScalarFieldStore { .. }
                        | Op::MoveStructuralField { .. }
                        | Op::StoreStructuralField { .. }
                        | Op::EstablishScalarCase { .. }
                        | Op::EstablishStructuralCase { .. }
                        | Op::StructuralCaseMembership { .. }
                        | Op::MoveStructuralValue { .. }
                        | Op::DecomposeStructuralValue { .. }
                        | Op::TransformContent { .. }
                        | Op::StructuralLeafCopy { .. }
                        | Op::StructuralCaseLeafCopy { .. }
                        | Op::EstablishByteSequenceConcatenation { .. }
                        | Op::EstablishByteSequenceLiteral { .. }
                        | Op::ByteSequenceLength { .. }
                        | Op::ByteSequenceRead { .. }
                        | Op::ByteSequenceWrite { .. }
                        | Op::ByteSequenceSubslice { .. }
                        | Op::ByteSequencePredicate { .. }
                        | Op::ByteSequenceEqual { .. }
                        | Op::EstablishElementView { .. }
                        | Op::EstablishMutableElementView { .. }
                        | Op::ElementViewLength { .. }
                        | Op::ElementViewRead { .. }
                        | Op::ElementViewSubslice { .. }
                        | Op::ElementViewFixedArray { .. }
                        | Op::ElementViewWrite { .. }
                        | Op::EstablishTrivialAffineLocal { .. }
                        | Op::EstablishRecord { .. }
                        | Op::SelectMachine { .. }
                        | Op::CallMachine { .. }
                        | Op::CallUnit { .. }
                        | Op::CallStructural { .. }
                        | Op::CallStructuralWithScalarArguments { .. }
                        | Op::BoundaryCall { .. }
                        | Op::PortWrite { .. }
                        | Op::RegisterAccess { .. }
                        | Op::IntegerConstant { .. }
                        | Op::BooleanConstant { .. }
                        | Op::IeeeFloatConstant { .. }
                        | Op::FloatResultPolicy { .. }
                        | Op::IeeeFloatCompare { .. }
                        | Op::ScalarRepresentationView { .. }
                        | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                        | Op::ScalarStructuralField { .. }
                        | Op::BooleanNot { .. }
                        | Op::BooleanEqual { .. }
                        | Op::IntegerEqual { .. }
                        | Op::IntegerLessThan { .. }
                        | Op::IntegerLessOrEqual { .. }
                        | Op::IntegerBitwiseNot { .. }
                        | Op::IntegerBitOp { .. }
                        | Op::IntegerWiden { .. }
                        | Op::IntegerExactCast { .. }
                        | Op::IntegerBitwiseAnd { .. }
                        | Op::IntegerBitwiseOr { .. }
                        | Op::IntegerBitwiseXor { .. }
                        | Op::WrappingIntegerShiftLeft { .. }
                        | Op::WrappingIntegerShiftRight { .. }
                        | Op::ExactIntegerShiftLeft { .. }
                        | Op::ExactIntegerShiftRight { .. }
                        | Op::ExactIntegerAdd { .. }
                        | Op::ExactIntegerSubtract { .. }
                        | Op::ExactIntegerMultiply { .. }
                        | Op::ExactIntegerDivide { .. }
                        | Op::ExactIntegerRemainder { .. }
                        | Op::WrappingIntegerDivide { .. }
                        | Op::WrappingIntegerRemainder { .. }
                        | Op::SaturatingIntegerDivide { .. }
                        | Op::SaturatingIntegerRemainder { .. }
                        | Op::WrappingIntegerAdd { .. }
                        | Op::SaturatingIntegerAdd { .. }
                        | Op::WrappingIntegerSubtract { .. }
                        | Op::SaturatingIntegerSubtract { .. }
                        | Op::WrappingIntegerMultiply { .. }
                        | Op::SaturatingIntegerMultiply { .. }
                        | Op::TrappingInteger { .. }
                        | Op::AtomicAccess { .. }
                        | Op::AtomicFence { .. }
                        | Op::ScalarSelect { .. }
                        | Op::ScalarClassify { .. }
                        | Op::ScalarDeclassify { .. }
                        | Op::ReclassifyStorage { .. } => continue,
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
                    let Ok(machine_index) =
                        sorted_machines.binary_search_by_key(&callee_id, |&(id, _)| id)
                    else {
                        continue;
                    };
                    if (machine_index > 0 && sorted_machines[machine_index - 1].0 == callee_id)
                        || (machine_index + 1 < sorted_machines.len()
                            && sorted_machines[machine_index + 1].0 == callee_id)
                    {
                        continue;
                    }
                    let callee = sorted_machines[machine_index].1;
                    let TerminalMachineResult::Scalar(signature) = &callee.result else {
                        continue;
                    };
                    if callee.contract.ensures.is_empty()
                        || signature.scalar_type != result.scalar_type
                        || arguments.len() != callee.parameters.len()
                    {
                        continue;
                    }
                    let Some(result_term) = terms.get(result.id).cloned() else {
                        continue;
                    };
                    let mut bindings: ValueTable<Term> = ValueTable::default();
                    bindings.set(signature.id, result_term);
                    let mut valid = true;
                    for (formal, actual) in callee.parameters.iter().zip(arguments) {
                        if scalar_types.get(*actual).copied() != Some(formal.scalar_type) {
                            valid = false;
                            break;
                        }
                        if let Some(arg_term) = terms.get(*actual).cloned() {
                            bindings.set(formal.id, arg_term);
                        }
                    }
                    if !valid {
                        continue;
                    }
                    call_facts.clear();
                    for clause in &callee.contract.ensures {
                        collect_index_facts(
                            &clause.proposition,
                            0,
                            &bindings,
                            Some(signature.id),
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
            if body.block_at_identity(target) != Some(slot) {
                return;
            }
            for (parameter, argument) in body.block_parameters(slot).iter().zip(arguments) {
                if let (Some(param_term), Some(arg_term)) = (
                    terms.get(parameter.id).cloned(),
                    terms.get(*argument).cloned(),
                ) {
                    raw_edge_facts.push((slot, BoolFact::Equal(param_term, arg_term), true));
                }
            }
        };
        for block_slot in 0..block_count {
            if let Some((_, term_row)) = body.slab_term_row(block_slot)
                && !matches!(
                    term_row.term_tag(),
                    Some(TermTag::Jump | TermTag::Conditional)
                )
            {
                continue;
            }
            let Ok(term) = body.term_ref_at(block_slot) else {
                continue;
            };
            match &*term {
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
                    if let Some(fact) = booleans.get(*condition) {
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
                Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. } => {}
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
            for block_slot in 0..block_count {
                let block_id = body.block_id_at(block_slot);
                let Some(slot) = slot_of(block_id) else {
                    continue;
                };
                let mut bounds: Option<IndexBounds> = None;
                for &(guarded, start, end) in &block_fact_spans {
                    if doms.dominates(guarded, block_id) {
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
        match self.definitions.get(selector) {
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
        match self.definitions.get(selector) {
            Some(ValueDef::Parameter) => true,
            Some(ValueDef::Block(def_block)) => {
                let slot = usize::try_from(def_block.get())
                    .ok()
                    .and_then(|raw| raw.checked_sub(1));
                slot.is_some_and(|slot| crossed.get(slot).copied() == Some(false))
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
            IndexSelector::Runtime(id) => self.terms.get(id).cloned(),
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
        if let (IndexSelector::Fixed(left_index), IndexSelector::Fixed(right_index)) = (left, right)
        {
            return if left_index == right_index {
                IndexRelation::Equal
            } else {
                IndexRelation::NotEqual
            };
        }
        let (Some(left_term), Some(right_term)) =
            (self.selector_term(left), self.selector_term(right))
        else {
            return IndexRelation::Unknown;
        };
        self.bounds_at(block).compare_terms(&left_term, &right_term)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType};

    fn var(raw: u64) -> Term {
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        Term::embed(ScalarTerm::value(
            ValueId::new(raw).unwrap(),
            ScalarType::Integer(integer),
        ))
        .unwrap()
    }

    #[test]
    fn fixed_indices_outside_an_interval_are_disjoint_in_either_order() {
        let fixed = |index| Term::literal(IntegerValue::Unsigned(index));
        let mut bounds = IndexBounds::default();
        bounds.add_weak(fixed(3), var(1));
        bounds.add_strict(var(1), fixed(12));
        bounds.add_not_equal(var(2), fixed(12));
        bounds.close();
        for index in [2, 12, 13, 27] {
            assert_eq!(
                bounds.compare_terms(&var(1), &fixed(index)),
                IndexRelation::NotEqual
            );
            assert_eq!(
                bounds.compare_terms(&fixed(index), &var(1)),
                IndexRelation::NotEqual
            );
        }
        for index in [3, 4, 11] {
            assert_eq!(
                bounds.compare_terms(&var(1), &fixed(index)),
                IndexRelation::Unknown
            );
        }
        assert_eq!(
            bounds.compare_terms(&var(2), &fixed(13)),
            IndexRelation::Unknown
        );
        let mut inclusive = IndexBounds::default();
        inclusive.add_weak(var(1), fixed(12));
        assert_eq!(
            inclusive.compare_terms(&var(1), &fixed(12)),
            IndexRelation::Unknown
        );
        assert_eq!(
            inclusive.compare_terms(&var(1), &fixed(13)),
            IndexRelation::NotEqual
        );
    }

    #[test]
    fn close_propagates_multihop_weak_and_strict_transitivity_and_antisymmetry() {
        // Chain: v1 <= v2 <= v3 < v4 <= v5 <= v6
        let mut bounds = IndexBounds::default();
        bounds.add_weak(var(1), var(2));
        bounds.add_weak(var(2), var(3));
        bounds.add_strict(var(3), var(4));
        bounds.add_weak(var(4), var(5));
        bounds.add_weak(var(5), var(6));
        bounds.close();

        assert!(bounds.weak.iter().all(|(a, b)| bounds.weak.contains(a, b)));
        assert!(
            bounds
                .strict
                .iter()
                .all(|(a, b)| bounds.strict.contains(a, b))
        );
        assert!(
            bounds
                .not_equal
                .iter()
                .all(|(a, b)| bounds.not_equal.contains(a, b))
        );

        // Weak-before-strict and strict-before-weak both compose across multiple hops.
        assert_eq!(
            bounds.compare_terms(&var(1), &var(6)),
            IndexRelation::NotEqual
        );
        assert_eq!(
            bounds.compare_terms(&var(1), &var(4)),
            IndexRelation::NotEqual
        );
        assert_eq!(
            bounds.compare_terms(&var(2), &var(5)),
            IndexRelation::NotEqual
        );
        assert_eq!(
            bounds.compare_terms(&var(3), &var(6)),
            IndexRelation::NotEqual
        );
        assert!(bounds.strict.contains(&var(1), &var(6)));
        assert!(bounds.weak.contains(&var(1), &var(3)));
        assert!(bounds.weak.contains(&var(4), &var(6)));
        // Weak-only pairs remain Unknown for inequality.
        assert_eq!(
            bounds.compare_terms(&var(1), &var(3)),
            IndexRelation::Unknown
        );
        assert_eq!(
            bounds.compare_terms(&var(4), &var(6)),
            IndexRelation::Unknown
        );

        // Multi-hop weak cycle collapses equalities via antisymmetry: v10 <= v11 <= v12 <= v10.
        let mut cycle = IndexBounds::default();
        cycle.add_weak(var(10), var(11));
        cycle.add_weak(var(11), var(12));
        cycle.add_weak(var(12), var(10));
        cycle.close();

        assert_eq!(
            cycle.compare_terms(&var(10), &var(11)),
            IndexRelation::Equal
        );
        assert_eq!(
            cycle.compare_terms(&var(10), &var(12)),
            IndexRelation::Equal
        );
        assert_eq!(
            cycle.compare_terms(&var(11), &var(12)),
            IndexRelation::Equal
        );
    }

    #[test]
    fn value_table_and_atom_representative_map_promote_past_inline_threshold() {
        let mut values = ValueTable::default();
        for step in (1..=36u64).rev() {
            let id = ValueId::new(step).unwrap();
            values.insert_if_absent(id, step * 10);
            values.insert_if_absent(id, 999_999);
        }
        assert!(values.entries.is_promoted());
        assert_eq!(values.get(ValueId::new(7).unwrap()), Some(&70));
        values.set(ValueId::new(7).unwrap(), 777);
        assert_eq!(values.get(ValueId::new(7).unwrap()), Some(&777));
        assert_eq!(values.get(ValueId::new(999).unwrap()), None);

        let mut bounds = IndexBounds::default();
        let literal_zero = Term::literal(IntegerValue::Unsigned(0));
        for step in (1..=24u64).rev() {
            bounds.add_equal(var(step), literal_zero.clone());
        }
        assert!(bounds.equal.entries.is_promoted());
        assert_eq!(bounds.representative(&var(19)), &literal_zero);
        assert_eq!(
            bounds.compare_terms(&var(3), &var(22)),
            IndexRelation::Equal
        );

        let mut pair_set = TermPairSet::default();
        for step in (1..=24u64).rev() {
            assert!(pair_set.insert(var(step), var(step + 1)));
            assert!(!pair_set.insert(var(step), var(step + 1)));
        }
        assert!(pair_set.entries.is_promoted());
        assert_eq!(pair_set.len(), 24);
        assert!(pair_set.contains(&var(1), &var(2)));
        assert!(pair_set.contains(&var(24), &var(25)));
        assert!(!pair_set.contains(&var(2), &var(1)));
    }
}
