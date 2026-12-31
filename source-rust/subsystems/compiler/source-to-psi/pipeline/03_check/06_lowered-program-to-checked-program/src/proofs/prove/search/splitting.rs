// Support for `search`: contradiction search (`unreachable`, `refute`,
// `refute_guard`), unit-propagated disjunction case splits, and in-place
// branch/implication premise refutation.

use super::super::*;

enum SplitSelection {
    Branch(usize, Option<Vec<Option<ProofNode>>>),
    UnitBatch(Vec<(usize, Vec<Option<ProofNode>>)>),
}

/// Stack-inline word-parallel (`u64`) bitset over a machine's dense `ValueId`
/// range (`<= 1024` values live in `[u64; 16]` on the stack with zero heap
/// allocations; larger machines spill cleanly to `Vec<u64>` with no cap).
/// Tracks active word range `[used_lo, used_hi)` so `clear()` and `intersects()`
/// touch only active words and skip disjoint ranges in O(1).
#[derive(Clone)]
enum ValueBitsStorage {
    Inline([u64; 16]),
    Heap(Vec<u64>),
}

#[derive(Clone)]
pub(in crate::proofs::prove) struct InlineValueBits {
    base: u64,
    dense_len: usize,
    words_len: usize,
    used_lo: usize,
    used_hi: usize,
    storage: ValueBitsStorage,
    out_of_range: Vec<ValueId>,
}

impl InlineValueBits {
    #[inline]
    pub(in crate::proofs::prove) fn new(base: u64, dense_len: usize) -> Self {
        let words_len = dense_len.div_ceil(64);
        let storage = if words_len <= 16 {
            ValueBitsStorage::Inline([0u64; 16])
        } else {
            ValueBitsStorage::Heap(vec![0u64; words_len])
        };
        Self {
            base,
            dense_len,
            words_len,
            used_lo: usize::MAX,
            used_hi: 0,
            storage,
            out_of_range: Vec::new(),
        }
    }

    #[inline]
    fn words(&self) -> &[u64] {
        match &self.storage {
            ValueBitsStorage::Inline(buf) => &buf[..self.words_len],
            ValueBitsStorage::Heap(vec) => vec.as_slice(),
        }
    }

    #[inline]
    fn words_mut(&mut self) -> &mut [u64] {
        match &mut self.storage {
            ValueBitsStorage::Inline(buf) => &mut buf[..self.words_len],
            ValueBitsStorage::Heap(vec) => vec.as_mut_slice(),
        }
    }

    #[inline]
    pub(in crate::proofs::prove) fn clear(&mut self) {
        if self.used_lo < self.used_hi {
            let lo = self.used_lo;
            let hi = self.used_hi;
            for word in &mut self.words_mut()[lo..hi] {
                *word = 0;
            }
            self.used_lo = usize::MAX;
            self.used_hi = 0;
        }
        self.out_of_range.clear();
    }

    #[inline]
    pub(in crate::proofs::prove) fn insert(&mut self, id: ValueId) -> bool {
        if let Some(delta) = id.get().checked_sub(self.base)
            && let Ok(offset) = usize::try_from(delta)
            && offset < self.dense_len
        {
            let word_idx = offset >> 6;
            let mask = 1u64 << (offset & 63);
            let slot = &mut self.words_mut()[word_idx];
            let was_set = (*slot & mask) != 0;
            *slot |= mask;
            if !was_set {
                if word_idx < self.used_lo {
                    self.used_lo = word_idx;
                }
                if word_idx + 1 > self.used_hi {
                    self.used_hi = word_idx + 1;
                }
            }
            return !was_set;
        }
        if self.out_of_range.contains(&id) {
            false
        } else {
            self.out_of_range.push(id);
            true
        }
    }

    #[inline]
    pub(in crate::proofs::prove) fn contains(&self, id: ValueId) -> bool {
        if let Some(delta) = id.get().checked_sub(self.base)
            && let Ok(offset) = usize::try_from(delta)
            && offset < self.dense_len
        {
            let word_idx = offset >> 6;
            if word_idx < self.used_lo || word_idx >= self.used_hi {
                return false;
            }
            return (self.words()[word_idx] & (1u64 << (offset & 63))) != 0;
        }
        self.out_of_range.contains(&id)
    }

    /// Word-parallel (`u64`) bitwise intersection test across overlapping active words.
    #[inline]
    pub(in crate::proofs::prove) fn intersects(&self, other: &Self) -> bool {
        debug_assert_eq!(self.base, other.base);
        debug_assert_eq!(self.words_len, other.words_len);
        let lo = self.used_lo.max(other.used_lo);
        let hi = self.used_hi.min(other.used_hi);
        if lo < hi {
            let left = self.words();
            let right = other.words();
            for idx in lo..hi {
                if (left[idx] & right[idx]) != 0 {
                    return true;
                }
            }
        }
        if !self.out_of_range.is_empty() && !other.out_of_range.is_empty() {
            return self
                .out_of_range
                .iter()
                .any(|id| other.out_of_range.contains(id));
        }
        false
    }
}

/// Adaptive bit-parallel subject set matching `proposition_subjects` /
/// `definition_closure`: up to 8 `ValueId`s stay in a compact stack array
/// (zero heap allocations and zero bitset clearing on small obligations),
/// promoting seamlessly to word-parallel `u64` `InlineValueBits` when `> 8`
/// values are inserted. Non-value compound terms live in `other_terms`.
#[derive(Clone)]
enum ValueSetRepr {
    Small { len: u8, ids: [u64; 8] },
    Bits(InlineValueBits),
}

#[derive(Clone)]
struct SubjectBits {
    base: u64,
    dense_len: usize,
    values: ValueSetRepr,
    other_terms: Vec<ScalarTerm>,
}

impl SubjectBits {
    #[inline]
    fn new(base: u64, dense_len: usize) -> Self {
        Self {
            base,
            dense_len,
            values: ValueSetRepr::Small {
                len: 0,
                ids: [0u64; 8],
            },
            other_terms: Vec::new(),
        }
    }

    #[inline]
    fn clear(&mut self) {
        match &mut self.values {
            ValueSetRepr::Small { len, .. } => *len = 0,
            ValueSetRepr::Bits(bits) => bits.clear(),
        }
        self.other_terms.clear();
    }

    #[inline]
    fn insert_value(&mut self, id: ValueId) -> bool {
        let raw = id.get();
        match &mut self.values {
            ValueSetRepr::Small { len, ids } => {
                let count = *len as usize;
                for &existing in &ids[..count] {
                    if existing == raw {
                        return false;
                    }
                }
                if count < 8 {
                    ids[count] = raw;
                    *len = (count + 1) as u8;
                    return true;
                }
                let mut bits = InlineValueBits::new(self.base, self.dense_len);
                for &existing in &ids[..count] {
                    if let Some(vid) = ValueId::new(existing) {
                        bits.insert(vid);
                    }
                }
                let inserted = bits.insert(id);
                self.values = ValueSetRepr::Bits(bits);
                inserted
            }
            ValueSetRepr::Bits(bits) => bits.insert(id),
        }
    }

    #[inline]
    fn intersection_count(&self, other: &Self) -> u8 {
        let count = match (&self.values, &other.values) {
            (
                ValueSetRepr::Small { len, ids },
                ValueSetRepr::Small {
                    len: other_len,
                    ids: other_ids,
                },
            ) => ids[..*len as usize]
                .iter()
                .filter(|id| other_ids[..*other_len as usize].contains(id))
                .count(),
            (ValueSetRepr::Small { len, ids }, ValueSetRepr::Bits(bits))
            | (ValueSetRepr::Bits(bits), ValueSetRepr::Small { len, ids }) => ids[..*len as usize]
                .iter()
                .filter(|&&raw| ValueId::new(raw).is_some_and(|id| bits.contains(id)))
                .count(),
            (ValueSetRepr::Bits(left), ValueSetRepr::Bits(right)) => {
                let shared = (left.used_lo.max(right.used_lo)..left.used_hi.min(right.used_hi))
                    .map(|index| (left.words()[index] & right.words()[index]).count_ones() as usize)
                    .sum::<usize>();
                shared
                    + left
                        .out_of_range
                        .iter()
                        .filter(|id| right.out_of_range.contains(id))
                        .count()
            }
        };
        u8::try_from(
            count
                + self
                    .other_terms
                    .iter()
                    .filter(|term| other.other_terms.contains(term))
                    .count(),
        )
        .unwrap_or(u8::MAX)
    }
    fn intersects(&self, other: &Self) -> bool {
        let values_hit = match (&self.values, &other.values) {
            (
                ValueSetRepr::Small { len: la, ids: ia },
                ValueSetRepr::Small { len: lb, ids: ib },
            ) => {
                let slice_a = &ia[..*la as usize];
                let slice_b = &ib[..*lb as usize];
                slice_a.iter().any(|a| slice_b.contains(a))
            }
            (ValueSetRepr::Small { len, ids }, ValueSetRepr::Bits(bits))
            | (ValueSetRepr::Bits(bits), ValueSetRepr::Small { len, ids }) => ids[..*len as usize]
                .iter()
                .any(|&raw| ValueId::new(raw).is_some_and(|vid| bits.contains(vid))),
            (ValueSetRepr::Bits(a), ValueSetRepr::Bits(b)) => a.intersects(b),
        };
        if values_hit {
            return true;
        }
        if !self.other_terms.is_empty() && !other.other_terms.is_empty() {
            return self
                .other_terms
                .iter()
                .any(|term| other.other_terms.contains(term));
        }
        false
    }
}

fn collect_term_subjects_into_bits(
    term: &ScalarTerm,
    bits: &mut SubjectBits,
    pending: &mut Vec<ValueId>,
) {
    match term {
        semantic_vocabulary::scalar_integer_literal!()
        | ScalarTerm::Boolean(_)
        | ScalarTerm::IeeeFloatLiteral(_) => {
            return;
        }
        ScalarTerm::Value { id, .. } => {
            if bits.insert_value(*id) {
                pending.push(*id);
            }
            return;
        }
        ScalarTerm::Application { .. }
        | ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::ByteSequencePredicate { .. } => {
            if !bits.other_terms.contains(term) {
                bits.other_terms.push(term.clone());
            }
        }
        ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::IeeeFloatBits { .. } => {}
    }
    for operand in term.operands() {
        collect_term_subjects_into_bits(operand, bits, pending);
    }
}

fn collect_proposition_subjects_into_bits(
    proposition: &Proposition,
    bits: &mut SubjectBits,
    pending: &mut Vec<ValueId>,
) {
    proposition.visit_scalar_terms(|term| collect_term_subjects_into_bits(term, bits, pending));
    proposition.visit_integer_math_terms(|term| {
        if let semantic_vocabulary::IntegerMathTerm::MathValue { value, .. } = term
            && bits.insert_value(*value)
        {
            pending.push(*value);
        }
    });
}

impl<'a> Prover<'a> {
    /// `goal` at a point no execution reaches: what is known there is
    /// contradictory, so anything follows (`wiki/spec/proofs/contracts.md`,
    /// "Required automatic discharge": order reasoning includes
    /// "contradiction of an unreachable path"). Each search ends in
    /// `ex_falso`: a closed mathematical comparison proved false, an order
    /// chained with its opposite (`refute`, which needs a literal endpoint),
    /// a taken guard whose negation is provable (`refute_guard`), or a
    /// positive cycle among the valid integer orders (`inconsistent_orders`). This
    /// search is tried last, so a reachable point pays for it only when its
    /// goal is otherwise unproved.
    pub(in crate::proofs::prove) fn is_local_fact(&self, fact: &Fact<'_>) -> bool {
        fact.derives_from_assumption_at_or_after(&self.facts, self.assumptions.original.len())
    }

    pub(in crate::proofs::prove) fn unreachable(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        self.unreachable_with_scope(goal, false)
    }

    pub(in crate::proofs::prove) fn unreachable_with_scope(
        &mut self,
        goal: &Proposition,
        local_only: bool,
    ) -> Option<ProofNode> {
        if std::mem::replace(&mut self.refuting, true) {
            return None;
        }
        if !local_only && let Some(cached) = &self.contradiction_result {
            self.refuting = false;
            return cached.as_deref().map(|absurd| {
                if *goal == Proposition::Falsehood {
                    absurd.clone()
                } else {
                    ex_falso(absurd.clone(), goal)
                }
            });
        }
        if !local_only && self.speculative_step_limit.is_some() && self.speculative_no_contradiction
        {
            self.refuting = false;
            return None;
        }
        #[cfg(test)]
        {
            self.activity.contradiction_searches += 1;
        }
        let absurd = if local_only {
            self.contradiction(goal, true)
        } else {
            let found = self.contradiction(&Proposition::Falsehood, false);
            if !self.steps_exhausted {
                self.contradiction_result =
                    Some(found.as_ref().map(|node| std::sync::Arc::new(node.clone())));
            } else if self.speculative_step_limit.is_some() && found.is_none() {
                self.speculative_no_contradiction = true;
            }
            found.map(|node| {
                if *goal == Proposition::Falsehood {
                    node
                } else {
                    ex_falso(node, goal)
                }
            })
        };
        self.refuting = false;
        absurd
    }

    /// Detect contradictions among active `ByteContents` facts:
    /// 1. A negated equality (`ByteContents(a, b) => Falsehood`, direct or guarded
    ///    by a proved scalar condition) whose positive equality `a == b` follows
    ///    from active `ByteContents` equalities (including reflexivity).
    /// 2. Two distinct byte-sequence literals connected by active `ByteContents`
    ///    equalities (`Literal(a) == Literal(b)` with `a != b`), refuted by the
    ///    kernel's `PrimitiveJudgment::ClosedIntegerRelation`.
    pub(in crate::proofs::prove) fn refute_byte_contents(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let edges = self.collect_byte_contents_edges();
        let fact_count = self.facts.len();
        for index in 0..fact_count {
            let Proposition::Implication {
                premise,
                conclusion,
            } = self.facts[index].proposition()
            else {
                continue;
            };
            if matches!(conclusion.as_ref(), Proposition::Falsehood)
                && let Proposition::DeclarationIdentity(clause) = premise.as_ref()
                && let Some((left, right)) = clause.byte_contents_pair()
            {
                let left = left.clone();
                let right = right.clone();
                if let Some(eq_proof) = Self::prove_byte_contents_from_edges(&left, &right, &edges)
                {
                    let absurd = node(
                        Proposition::Falsehood,
                        ProofRule::ImplicationElimination {
                            implication: self.facts[index].proof_arc(&self.facts),
                            premise: Arc::new(eq_proof),
                        },
                    );
                    return Some(ex_falso(absurd, goal));
                }
            } else if let Proposition::Implication {
                premise: inner_premise,
                conclusion: inner_conclusion,
            } = conclusion.as_ref()
                && matches!(inner_conclusion.as_ref(), Proposition::Falsehood)
                && let Proposition::DeclarationIdentity(clause) = inner_premise.as_ref()
                && let Some((left, right)) = clause.byte_contents_pair()
            {
                let left = left.clone();
                let right = right.clone();
                let guard = premise.as_ref().clone();
                let inner_neg = conclusion.as_ref().clone();
                let Some(eq_proof) = Self::prove_byte_contents_from_edges(&left, &right, &edges)
                else {
                    continue;
                };
                let guard_proof = if let Some(exact) = self.exact_fact(&guard) {
                    Some(self.facts[exact].proof(&self.facts))
                } else if matches!(guard, Proposition::Equal(..)) {
                    self.prove_direct_subgoal(&guard).ok()
                } else {
                    None
                };
                if let Some(guard_proof) = guard_proof {
                    let neg_proof = node(
                        inner_neg,
                        ProofRule::ImplicationElimination {
                            implication: self.facts[index].proof_arc(&self.facts),
                            premise: Arc::new(guard_proof),
                        },
                    );
                    let absurd = node(
                        Proposition::Falsehood,
                        ProofRule::ImplicationElimination {
                            implication: Arc::new(neg_proof),
                            premise: Arc::new(eq_proof),
                        },
                    );
                    return Some(ex_falso(absurd, goal));
                }
            }
        }
        let mut literals: Vec<semantic_vocabulary::ByteContentsClauseValue> = Vec::new();
        for (left, right, _) in &edges {
            for side in [left, right] {
                if matches!(
                    side,
                    semantic_vocabulary::ByteContentsClauseValue::Literal(_)
                ) && !literals.iter().any(|existing| existing == side)
                {
                    literals.push(side.clone());
                }
            }
        }
        for first_index in 0..literals.len() {
            for second_index in (first_index + 1)..literals.len() {
                let first = &literals[first_index];
                let second = &literals[second_index];
                if let Some(eq_proof) = Self::prove_byte_contents_from_edges(first, second, &edges)
                {
                    let neg_prop = Proposition::Implication {
                        premise: Box::new(eq_proof.conclusion.clone()),
                        conclusion: Box::new(Proposition::Falsehood),
                    };
                    let neg_proof = primitive(neg_prop, PrimitiveJudgment::ClosedIntegerRelation);
                    let absurd = node(
                        Proposition::Falsehood,
                        ProofRule::ImplicationElimination {
                            implication: Arc::new(neg_proof),
                            premise: Arc::new(eq_proof),
                        },
                    );
                    return Some(ex_falso(absurd, goal));
                }
            }
        }
        None
    }

    pub(in crate::proofs::prove) fn contradiction(
        &mut self,
        goal: &Proposition,
        local_only: bool,
    ) -> Option<ProofNode> {
        if let Some(absurd) = self
            .refute_closed_relation(goal, local_only)
            .or_else(|| self.refute_byte_contents(goal))
            .or_else(|| {
                (!local_only)
                    .then(|| self.refute_ieee_relations(goal))
                    .flatten()
            })
        {
            return Some(absurd);
        }
        // Facts stay fixed during this search. Build a candidate's proof
        // only after its opposite succeeds; a failed search cannot use it.
        // In child case-split branches, test newly introduced local facts
        // first before scanning inherited parent facts so dead arms close
        // without re-probing every parent order and guard.
        let non_axiom_count = self.bound_facts().non_axiom_facts().len();
        let mut local_has_order = false;
        let check_pass = |prover: &mut Self,
                          want_local: Option<bool>,
                          local_has_order: &mut bool|
         -> Option<ProofNode> {
            for fact_slot in 0..non_axiom_count {
                if prover.steps_exhausted {
                    return None;
                }
                let index = prover.bound_facts().non_axiom_facts()[fact_slot];
                let fact = &prover.facts[index];
                if let Some(expected_local) = want_local
                    && prover.is_local_fact(fact) != expected_local
                {
                    continue;
                }
                if local_only
                    && matches!(
                        fact.proposition(),
                        Proposition::LessOrEqual(..)
                            | Proposition::LessThan(..)
                            | Proposition::Equal(..)
                            | Proposition::IntegerMathLessOrEqual(..)
                            | Proposition::IntegerMathLessThan(..)
                            | Proposition::IntegerMathEqual(..)
                    )
                {
                    *local_has_order = true;
                }
                if order_with_closed_endpoint(fact.proposition()).is_none()
                    && math_order_with_closed_endpoint(fact.proposition()).is_none()
                {
                    continue;
                }
                let proposition = fact.proposition().clone();
                if let Some(refuted) = prover.refute(
                    &proposition,
                    |facts, activity| Some(fact_proof_for_refutation(facts, index, activity)),
                    goal,
                ) {
                    return Some(refuted);
                }
            }
            // An equality with a literal supplies both directions. Either can
            // contradict another bound, so try each before the next equality.
            for fact_slot in 0..non_axiom_count {
                if prover.steps_exhausted {
                    return None;
                }
                let index = prover.bound_facts().non_axiom_facts()[fact_slot];
                let fact = &prover.facts[index];
                if let Some(expected_local) = want_local
                    && prover.is_local_fact(fact) != expected_local
                {
                    continue;
                }
                if !matches!(fact.proposition(), Proposition::Equal(left, right)
                    if left.integer_value().is_some() != right.integer_value().is_some())
                {
                    continue;
                }
                let Proposition::Equal(left, right) = fact.proposition() else {
                    unreachable!("only a literal equality reaches this candidate");
                };
                let left = left.clone();
                let right = right.clone();
                let forward = Proposition::LessOrEqual(left.clone(), right.clone());
                if let Some(refuted) = prover.refute(
                    &forward,
                    |facts, activity| {
                        weaken(fact_proof_for_refutation(facts, index, activity)).ok()
                    },
                    goal,
                ) {
                    return Some(refuted);
                }
                let reverse = Proposition::LessOrEqual(right, left);
                if let Some(refuted) = prover.refute(
                    &reverse,
                    |facts, activity| {
                        flip(fact_proof_for_refutation(facts, index, activity))
                            .and_then(weaken)
                            .ok()
                    },
                    goal,
                ) {
                    return Some(refuted);
                }
            }
            for fact_slot in 0..non_axiom_count {
                if prover.steps_exhausted {
                    return None;
                }
                let index = prover.bound_facts().non_axiom_facts()[fact_slot];
                let fact = &prover.facts[index];
                if let Some(expected_local) = want_local
                    && prover.is_local_fact(fact) != expected_local
                {
                    continue;
                }
                if !is_branch_fact(fact.proposition()) {
                    continue;
                }
                let taken = fact.proposition().clone();
                if let Some(refuted) = prover.refute_guard(
                    &taken,
                    |facts, activity| Some(fact_proof_for_refutation(facts, index, activity)),
                    goal,
                ) {
                    return Some(refuted);
                }
            }
            None
        };
        if local_only {
            if let Some(refuted) = check_pass(self, Some(true), &mut local_has_order) {
                return Some(refuted);
            }
            if !local_has_order {
                return None;
            }
        } else if self.branch {
            if let Some(refuted) = check_pass(self, Some(true), &mut local_has_order) {
                return Some(refuted);
            }
            if let Some(refuted) = check_pass(self, Some(false), &mut local_has_order) {
                return Some(refuted);
            }
        } else if let Some(refuted) = check_pass(self, None, &mut local_has_order) {
            return Some(refuted);
        }
        self.inconsistent_orders(goal)
    }

    /// A closed false scalar or mathematical assumption makes a path unreachable.
    /// Retain its exact value equations in the proof; the kernel independently
    /// evaluates the negated comparison and checks the transport back.
    pub(in crate::proofs::prove) fn refute_closed_relation(
        &mut self,
        goal: &Proposition,
        local_only: bool,
    ) -> Option<ProofNode> {
        let non_axiom_count = self.bound_facts().non_axiom_facts().len();
        for fact_slot in 0..non_axiom_count {
            let index = self.bound_facts().non_axiom_facts()[fact_slot];
            if local_only && !self.is_local_fact(&self.facts[index]) {
                continue;
            }
            // Substitution can leave an impossible literal comparison as the
            // premise of an implication, such as a zero byte equaling 224.
            // The kernel rechecks the cited premise's denotation in ex_falso.
            if proof_admission::closed_integer_relation(self.facts[index].proposition())
                == Some(Proposition::Falsehood)
            {
                let premise = fact_proof_for_refutation(&self.facts, index, self.activity);
                return Some(ex_falso(premise, goal));
            }
            if !matches!(
                self.facts[index].proposition(),
                Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::ScalarIeeeFloatComparison { .. }
            ) {
                continue;
            }
            let negation = Proposition::Implication {
                premise: Box::new(self.facts[index].proposition().clone()),
                conclusion: Box::new(Proposition::Falsehood),
            };
            let negation = self.comparison_from_meanings(&negation).or_else(|| {
                self.select_transport_inputs(&negation);
                let inputs = &self.transport.selected;
                let closed = check_value_equality_denotation(
                    self.context,
                    &negation,
                    inputs
                        .iter()
                        .map(|&index| self.facts[self.equations[index]].proposition()),
                )
                .ok()?;
                let proof = self.closed(closed)?;
                Some(node(
                    negation.clone(),
                    ProofRule::ValueEqualityTransport {
                        premise: Arc::new(proof),
                        equalities: inputs
                            .iter()
                            .map(|&index| self.facts[self.equations[index]].proof_arc(&self.facts))
                            .collect(),
                    },
                ))
            });
            let Some(negation) = negation else { continue };
            let absurd = node(
                Proposition::Falsehood,
                ProofRule::ImplicationElimination {
                    implication: Arc::new(negation),
                    premise: self.facts[index].proof_arc(&self.facts),
                },
            );
            return Some(ex_falso(absurd, goal));
        }
        None
    }

    /// `goal` where the guard that was taken cannot have held: `taken` is the
    /// branch fact `c == b`, and `c == not b` is provable from the rest.
    ///
    /// This is how two order facts over values with no literal between them
    /// contradict. After `requires low <= high`, the arm of `high < low`
    /// knows `c == true` with `c` defined as `high < low`. Chaining the two
    /// orders only reaches `high < high`, which the kernel has no rule to
    /// call false: its closed relations need literals. But `c == false`
    /// denotes `low <= high` under `c`'s definition, which is known, so
    /// `true == c` and `c == false` give `true == false`, and that the
    /// kernel's denotation already calls `Falsehood`. Every step is an
    /// existing rule (`ValueEqualityTransport`, `EqualitySymmetry`,
    /// `EqualityTransitivity`, `PredicateDenotation`); no order arithmetic is
    /// done, so nothing here depends on signedness, width or overflow.
    ///
    /// The negated guard's denotation is proved without a split or a nested
    /// contradiction search, so this cannot re-enter itself.
    pub(in crate::proofs::prove) fn refute_guard(
        &mut self,
        taken: &Proposition,
        evidence: impl FnOnce(&[Fact], &mut ProofSearchActivity) -> Option<ProofNode>,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let Proposition::Equal(condition, ScalarTerm::Boolean(value)) = taken else {
            return None;
        };
        let untaken = Proposition::Equal(condition.clone(), ScalarTerm::Boolean(!*value));
        let absurd = Proposition::Equal(ScalarTerm::Boolean(*value), ScalarTerm::Boolean(!*value));
        let untaken = if let Some(index) = self.exact_fact(&untaken) {
            self.facts[index].proof(&self.facts)
        } else if let Some(index) = self.exact_fact(&Proposition::Equal(
            ScalarTerm::Boolean(!*value),
            condition.clone(),
        )) {
            flip(self.facts[index].proof(&self.facts)).ok()?
        } else {
            self.select_transport_inputs(&untaken);
            let transported = if self.transport.matched {
                let denotation = check_value_equality_denotation(
                    self.context,
                    &untaken,
                    self.transport
                        .selected
                        .iter()
                        .map(|&index| self.facts[self.equations[index]].proposition()),
                )
                .ok();
                if let Some(denotation) = denotation.filter(|denotation| {
                    *denotation != untaken
                        && (*denotation != Proposition::Falsehood
                            || self.exact_fact(&Proposition::Falsehood).is_some())
                }) {
                    let selected: Vec<usize> = self
                        .transport
                        .selected
                        .iter()
                        .map(|&index| self.equations[index])
                        .collect();
                    let saved_transport = self.in_transport_at;
                    self.in_transport_at = Some((self.active_goals.len() + 1, 1u8));
                    let premise = self.prove_direct_subgoal(&denotation);
                    self.in_transport_at = saved_transport;
                    premise.ok().map(|premise| {
                        node(
                            untaken.clone(),
                            ProofRule::ValueEqualityTransport {
                                premise: Arc::new(premise),
                                equalities: selected
                                    .iter()
                                    .map(|&index| self.facts[index].proof_arc(&self.facts))
                                    .collect(),
                            },
                        )
                    })
                } else {
                    None
                }
            } else {
                None
            };
            match transported {
                Some(untaken) => untaken,
                None => {
                    // When `condition` has no definition (as at a Boolean join) or
                    // its unfolded form does not close alone, check direct
                    // hypotheses on `condition` itself without re-running the
                    // identical normal-equation denotation just attempted above.
                    let saved_transport = self.in_transport_at;
                    self.in_transport_at = Some((self.active_goals.len() + 1, 1u8));
                    let direct = self.prove_direct_subgoal(&untaken).ok();
                    self.in_transport_at = saved_transport;
                    direct?
                }
            }
        };
        let taken = evidence(&self.facts, self.activity)?;
        let absurd = node(
            absurd,
            ProofRule::EqualityTransitivity {
                left_equals_middle: Arc::new(flip(taken).ok()?),
                middle_equals_right: Arc::new(untaken),
            },
        );
        Some(ex_falso(absurd, goal))
    }

    /// `goal` from a disjunctive fact (a disequality guard transports to
    /// `v < k or k < v`): each alternative either proves the goal as a local
    /// assumption or contradicts what is already known.
    ///
    /// Only a disjunction whose atoms share a subject with the goal is split
    /// (`wiki/spec/proofs/contracts.md`, "Case splits"). A value shares its
    /// subjects with the operands of its exact definition, so `w <= 92` with
    /// `w == v + 1` shares `v`. `Falsehood`, owed where nothing may happen,
    /// has no subject: every disjunction may close it. One that shares a
    /// value with the goal directly is tried before one that shares it only
    /// through definitions.
    ///
    /// The first candidate is the only one tried. Each arm's own search
    /// splits every remaining candidate before it gives up, so an arm that
    /// fails fails in some full combination of the candidates, and no other
    /// order proves the goal: what an arm assumes only adds premises. The
    /// exception is running out of combinations, which is reported as such.
    pub(in crate::proofs::prove) fn split(&mut self, goal: &Proposition) -> Option<ProofNode> {
        self.split_with_scope(goal, false)
    }

    pub(in crate::proofs::prove) fn split_with_scope(
        &mut self,
        goal: &Proposition,
        local_only: bool,
    ) -> Option<ProofNode> {
        let selection = self.split_candidate(goal, local_only);
        match selection? {
            SplitSelection::Branch(index, partial_refuted) => {
                let Proposition::Disjunction(parts) = self.facts[index].proposition() else {
                    unreachable!("a split candidate is a disjunctive fact");
                };
                let Some(before) = reserve_cases(
                    &mut self.remaining_case_combinations,
                    &mut self.case_combinations_exhausted,
                    parts.len(),
                ) else {
                    self.subgoal_case_exhausted = true;
                    return None;
                };
                let parts = parts.clone();
                self.active_cuts.push(ActiveCut {
                    proposition: self.facts[index].proposition().clone(),
                    origin: self.facts[index].disjunction_origin(&self.facts),
                });
                let branches =
                    self.prove_alternatives_with_refutations(&parts, goal, before, partial_refuted);
                self.active_cuts.pop();
                let branches = branches?;
                let disjunction = self.facts[index].proof_arc(&self.facts);
                #[cfg(test)]
                {
                    self.activity.disjunction_materializations += 1;
                }
                Some(node(
                    goal.clone(),
                    ProofRule::DisjunctionElimination {
                        disjunction,
                        branches,
                    },
                ))
            }
            SplitSelection::UnitBatch(batch) => self.prove_unit_batch(batch, goal),
        }
    }

    /// Attempts to prove 2+ unproved conjuncts of a conjunction under a single
    /// shared disjunction split (`UnitBatch` or `Branch`), returning the
    /// covered part indices and the single `DisjunctionElimination` proof so
    /// repeated branch preparation and kernel verification are avoided.
    pub(in crate::proofs::prove) fn try_shared_conjunction_split(
        &mut self,
        parts: &[Proposition],
        unproved: &[(usize, Unproven)],
        first_goal: &Proposition,
    ) -> Option<(Vec<usize>, ProofNode)> {
        if unproved.len() < 2 {
            return None;
        }
        let saved_cases = self.remaining_case_combinations;
        let saved_exhausted = self.case_combinations_exhausted;
        let saved_subgoal_exhausted = self.subgoal_case_exhausted;
        let saved_child_ce = self.child_counterexample_for_goal;
        let selection = self.split_candidate(first_goal, false)?;
        match selection {
            SplitSelection::UnitBatch(batch) => {
                let covered: Vec<usize> = unproved.iter().map(|&(idx, _)| idx).collect();
                let group_goal = Proposition::Conjunction(
                    covered.iter().map(|&idx| parts[idx].clone()).collect(),
                );
                if let Some(proof) = self.prove_unit_batch(batch, &group_goal) {
                    return Some((covered, proof));
                }
            }
            SplitSelection::Branch(index, partial_refuted) => {
                let Proposition::Disjunction(disj_parts) = self.facts[index].proposition() else {
                    return None;
                };
                let mut pending_values: Vec<ValueId> = Vec::new();
                let mut disj_closure = self.new_subject_bits();
                collect_proposition_subjects_into_bits(
                    self.facts[index].proposition(),
                    &mut disj_closure,
                    &mut pending_values,
                );
                self.expand_definition_closure_bits(&mut disj_closure, &mut pending_values);
                let mut part_bits = self.new_subject_bits();
                let mut covered: Vec<usize> = Vec::with_capacity(unproved.len());
                covered.push(unproved[0].0);
                for &(part_idx, _) in &unproved[1..] {
                    part_bits.clear();
                    pending_values.clear();
                    collect_proposition_subjects_into_bits(
                        &parts[part_idx],
                        &mut part_bits,
                        &mut pending_values,
                    );
                    if part_bits.intersects(&disj_closure) {
                        covered.push(part_idx);
                        continue;
                    }
                    self.expand_definition_closure_bits(&mut part_bits, &mut pending_values);
                    if part_bits.intersects(&disj_closure) {
                        covered.push(part_idx);
                    }
                }
                if covered.len() < 2 {
                    return None;
                }
                let disj_parts = disj_parts.clone();
                let Some(before) = reserve_cases(
                    &mut self.remaining_case_combinations,
                    &mut self.case_combinations_exhausted,
                    disj_parts.len(),
                ) else {
                    self.remaining_case_combinations = saved_cases;
                    self.case_combinations_exhausted = saved_exhausted;
                    self.subgoal_case_exhausted = saved_subgoal_exhausted;
                    self.child_counterexample_for_goal = saved_child_ce;
                    return None;
                };
                let group_goal = Proposition::Conjunction(
                    covered.iter().map(|&idx| parts[idx].clone()).collect(),
                );
                self.active_cuts.push(ActiveCut {
                    proposition: self.facts[index].proposition().clone(),
                    origin: self.facts[index].disjunction_origin(&self.facts),
                });
                let branches = self.prove_alternatives_with_refutations(
                    &disj_parts,
                    &group_goal,
                    before,
                    partial_refuted,
                );
                self.active_cuts.pop();
                if let Some(branches) = branches {
                    let disjunction = self.facts[index].proof_arc(&self.facts);
                    #[cfg(test)]
                    {
                        self.activity.disjunction_materializations += 1;
                    }
                    let proof = node(
                        group_goal,
                        ProofRule::DisjunctionElimination {
                            disjunction,
                            branches,
                        },
                    );
                    return Some((covered, proof));
                }
            }
        }
        self.remaining_case_combinations = saved_cases;
        self.case_combinations_exhausted = saved_exhausted;
        self.subgoal_case_exhausted = saved_subgoal_exhausted;
        self.child_counterexample_for_goal = saved_child_ce;
        None
    }

    /// Unwrap a batch of simultaneously unit-propagatable disjunctions in a
    /// single child `Prover` frame (avoiding O(k) nested `Known::normalize`
    /// passes), then wrap the resulting proof back through nested
    /// `DisjunctionElimination` nodes in reverse order. Each entry's refuted
    /// arms were already proved at `base_scoped_depth + j`, matching its exact
    /// kernel assumption stack depth.
    fn prove_unit_batch(
        &mut self,
        mut batch: Vec<(usize, Vec<Option<ProofNode>>)>,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let total_extra: usize = batch
            .iter()
            .map(|(_, refutations)| refutations.len().saturating_sub(1))
            .sum();
        let Some(before) = reserve_cases(
            &mut self.remaining_case_combinations,
            &mut self.case_combinations_exhausted,
            total_extra.saturating_add(1),
        ) else {
            self.subgoal_case_exhausted = true;
            return None;
        };
        let last_all_refuted = batch
            .last()
            .is_some_and(|(_, refutations)| refutations.iter().all(Option::is_some));
        let mut body = if last_all_refuted {
            let (last_index, last_refutations) = batch.pop().expect("non-empty unit batch");
            let branches: Vec<Arc<ProofNode>> = last_refutations
                .into_iter()
                .map(|entry| {
                    let absurd = entry.expect("all arms refuted");
                    Arc::new(if *goal == Proposition::Falsehood {
                        absurd
                    } else {
                        ex_falso(absurd, goal)
                    })
                })
                .collect();
            let disjunction = self.facts[last_index].proof_arc(&self.facts);
            #[cfg(test)]
            {
                self.activity.disjunction_materializations += 1;
            }
            node(
                goal.clone(),
                ProofRule::DisjunctionElimination {
                    disjunction,
                    branches,
                },
            )
        } else {
            let mut surviving_arms = Vec::with_capacity(batch.len());
            for &(index, ref refutations) in &batch {
                let Proposition::Disjunction(parts) = self.facts[index].proposition() else {
                    unreachable!("a unit batch entry is a disjunctive fact");
                };
                let surviving_pos = refutations
                    .iter()
                    .position(Option::is_none)
                    .expect("non-empty unit entry has one surviving arm");
                surviving_arms.push(parts[surviving_pos].clone());
            }
            let cut_base = self.active_cuts.len();
            for &(index, _) in &batch {
                self.active_cuts.push(ActiveCut {
                    proposition: self.facts[index].proposition().clone(),
                    origin: self.facts[index].disjunction_origin(&self.facts),
                });
            }
            let surviving_refs: Vec<&Proposition> = surviving_arms.iter().collect();
            let (proof, found_ce) = self.prove_under_many_with_outcome(&surviving_refs, goal);
            self.active_cuts.truncate(cut_base);
            match proof {
                Ok(proof) => proof,
                Err(_) => {
                    if found_ce {
                        self.child_counterexample_for_goal = true;
                    }
                    self.remaining_case_combinations = before;
                    return None;
                }
            }
        };
        for (index, refutations) in batch.into_iter().rev() {
            let mut body_slot = Some(body);
            let branches: Vec<Arc<ProofNode>> = refutations
                .into_iter()
                .map(|entry| match entry {
                    Some(absurd) => Arc::new(if *goal == Proposition::Falsehood {
                        absurd
                    } else {
                        ex_falso(absurd, goal)
                    }),
                    None => Arc::new(
                        body_slot
                            .take()
                            .expect("unit disjunction has exactly one surviving arm"),
                    ),
                })
                .collect();
            let disjunction = self.facts[index].proof_arc(&self.facts);
            #[cfg(test)]
            {
                self.activity.disjunction_materializations += 1;
            }
            body = node(
                goal.clone(),
                ProofRule::DisjunctionElimination {
                    disjunction,
                    branches,
                },
            );
        }
        Some(body)
    }

    pub(in crate::proofs::prove) fn prove_alternatives(
        &mut self,
        parts: &[Proposition],
        goal: &Proposition,
        before: usize,
    ) -> Option<Vec<Arc<ProofNode>>> {
        self.prove_alternatives_with_refutations(parts, goal, before, None)
    }

    fn prove_alternatives_with_refutations(
        &mut self,
        parts: &[Proposition],
        goal: &Proposition,
        before: usize,
        mut pre_refuted: Option<Vec<Option<ProofNode>>>,
    ) -> Option<Vec<Arc<ProofNode>>> {
        let mut branches = Vec::with_capacity(parts.len());
        for (part_index, part) in parts.iter().enumerate() {
            let branch = if let Some(absurd) = pre_refuted
                .as_mut()
                .and_then(|refutations| refutations.get_mut(part_index))
                .and_then(Option::take)
            {
                if *goal == Proposition::Falsehood {
                    absurd
                } else {
                    ex_falso(absurd, goal)
                }
            } else if let Some(branch) = self.branch(part, goal) {
                branch
            } else {
                break;
            };
            branches.push(Arc::new(branch));
        }
        if branches.len() != parts.len() {
            self.remaining_case_combinations = before;
            return None;
        }
        Some(branches)
    }

    /// A bound on a sum may exclude an endpoint of one operand even though
    /// its separate interval still includes it. Split on the strict order
    /// at one known endpoint and check the goal under both Boolean outcomes.
    pub(in crate::proofs::prove) fn split_integer_bound(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if self.floor_only() || self.branch {
            return None;
        }
        let (_, goal_left, goal_right) = order_with_closed_endpoint(goal)?;
        let (upper, limit) = match goal_right.integer_value() {
            Some(value) => (true, value),
            None => (false, goal_left.integer_value()?),
        };
        let mut bounded = self.definitions.like(false);
        let mut any_bounded = false;
        for fact in &self.facts {
            let relation = fact.proposition();
            if math_order_with_closed_endpoint(relation).is_some() {
                relation.visit_value_ids(|id| {
                    if let Some(slot) = bounded.get_mut(id) {
                        *slot = true;
                        any_bounded = true;
                    }
                });
            }
        }
        if !any_bounded {
            return None;
        }
        let mut operands = self.definitions.like(false);
        for subject in self.definition_closure(proposition_subjects(goal)) {
            subject.visit_value_ids(|id| {
                if let Some(slot) = operands.get_mut(id) {
                    *slot = true;
                }
                true
            });
        }
        // A call's published result equality names its operands even when its
        // result has no executable arithmetic definition in the caller.
        let mut related = operands.clone();
        for fact in &self.facts {
            let equation = fact.proposition();
            if matches!(equation, Proposition::IntegerMathEqual(..))
                && equation.any_value_id(|id| operands.get(id).copied().unwrap_or(false))
            {
                equation.visit_value_ids(|id| {
                    if let Some(slot) = related.get_mut(id) {
                        *slot = true;
                    }
                });
            }
        }
        let candidates = self.facts.iter().filter_map(|fact| {
            let Proposition::LessOrEqual(left, right) = fact.proposition() else {
                return None;
            };
            let (subject, endpoint) = if upper { (left, right) } else { (right, left) };
            let ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(integer),
            } = subject
            else {
                return None;
            };
            let endpoint = endpoint.integer_value()?;
            (bounded.get(*id).copied().unwrap_or(false)
                && related.get(*id).copied().unwrap_or(false))
            .then_some((integer, left, right, endpoint))
        });
        // Spend at most one pair of branches. Prefer the requested limit when
        // more than one known endpoint is connected to the goal.
        let (integer, left, right, _) = candidates.max_by_key(|(_, _, _, at)| *at == limit)?;
        let comparison =
            ScalarTerm::integer_less_than(*integer, left.clone(), right.clone()).ok()?;
        self.split_boolean(comparison, goal)
    }

    /// A Boolean guard can describe two cases for the same result. If neither
    /// alternative follows alone, prove both under the result's two possible values.
    pub(in crate::proofs::prove) fn split_boolean_alternatives(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let Proposition::Disjunction(alternatives) = goal else {
            return None;
        };
        if let [left, right] = alternatives.as_slice() {
            // A guarded equality can require both cases even after splitting the
            // premises. For example, advancing a copied prefix either leaves an
            // index beyond the prefix or owes the equality at that index.
            // The normalized disjunction can put the guard on either side.
            let order = match (left, right) {
                (Proposition::LessThan(first, second), Proposition::Equal(..))
                | (Proposition::Equal(..), Proposition::LessThan(first, second))
                | (Proposition::LessOrEqual(second, first), Proposition::Equal(..))
                | (Proposition::Equal(..), Proposition::LessOrEqual(second, first)) => {
                    Some((first, second))
                }
                _ => None,
            };
            if let Some((smaller, larger)) = order {
                if self.floor_only() {
                    return None;
                }
                let integer = smaller.scalar_type().as_integer()?;
                let comparison =
                    ScalarTerm::integer_less_than(integer, smaller.clone(), larger.clone()).ok()?;
                if self.fixed_boolean(&comparison) {
                    return None;
                }
                return self.split_boolean(comparison, goal);
            }
            let mut opposite: Vec<_> = boolean_tests(right).collect();
            if !opposite.is_empty() {
                if opposite.len() > 1 && !opposite.is_sorted() {
                    opposite.sort_unstable();
                }
                if let Some(id) = boolean_tests(left).find_map(|(id, polarity)| {
                    if opposite.binary_search(&(id, !polarity)).is_err() {
                        return None;
                    }
                    let subject = ScalarTerm::value(
                        id,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    );
                    (!self.fixed_boolean(&subject)).then_some(id)
                }) {
                    return self.split_boolean(
                        ScalarTerm::value(
                            id,
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                        ),
                        goal,
                    );
                }
            }
        }
        self.split_integer_equality_alternatives(alternatives, goal)
    }

    /// A bounded integer disjunction such as `x == 0 || x == 1` (under
    /// `0 <= x <= 1`) splits constructively on `x < pivot` using
    /// `StructuralCaseExhaustion` so antisymmetry discharges each arm.
    fn split_integer_equality_alternatives(
        &mut self,
        alternatives: &[Proposition],
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if self.floor_only() || alternatives.len() < 2 {
            return None;
        }
        fn extract_integer_literal_equality(
            proposition: &Proposition,
        ) -> Option<(&ScalarTerm, IntegerType, i128, &ScalarTerm)> {
            match proposition {
                Proposition::Equal(left, right) => {
                    if let Some((integer_type, value)) = right.integer_value()
                        && right.scalar_type() == left.scalar_type()
                        && left.integer_value().is_none()
                    {
                        let numeric = match value {
                            IntegerValue::Signed(signed) => signed,
                            IntegerValue::Unsigned(unsigned) => i128::try_from(unsigned).ok()?,
                        };
                        return Some((left, integer_type, numeric, right));
                    }
                    if let Some((integer_type, value)) = left.integer_value()
                        && left.scalar_type() == right.scalar_type()
                        && right.integer_value().is_none()
                    {
                        let numeric = match value {
                            IntegerValue::Signed(signed) => signed,
                            IntegerValue::Unsigned(unsigned) => i128::try_from(unsigned).ok()?,
                        };
                        return Some((right, integer_type, numeric, left));
                    }
                    None
                }
                Proposition::Conjunction(parts) => {
                    parts.iter().find_map(extract_integer_literal_equality)
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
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
                | Proposition::ModelSpecificWritten { .. } => None,
            }
        }
        let mut extracted: Vec<(&ScalarTerm, IntegerType, i128, &ScalarTerm)> = Vec::new();
        for alternative in alternatives {
            if let Some(entry) = extract_integer_literal_equality(alternative) {
                extracted.push(entry);
            }
        }
        if extracted.len() < 2 {
            return None;
        }
        for candidate_index in 0..extracted.len() {
            let (subject, integer_type, _, _) = extracted[candidate_index];
            if extracted[..candidate_index]
                .iter()
                .any(|(earlier, _, _, _)| *earlier == subject)
            {
                continue;
            }
            let mut distinct_literals: Vec<(i128, &ScalarTerm)> = extracted
                .iter()
                .filter_map(|(term, _, numeric, literal)| {
                    (*term == subject).then_some((*numeric, *literal))
                })
                .collect();
            distinct_literals.sort_unstable_by_key(|&(numeric, _)| numeric);
            distinct_literals.dedup_by_key(|(numeric, _)| *numeric);
            if distinct_literals.len() < 2 {
                continue;
            }
            let pivot_count = distinct_literals.len() - 1;
            let midpoint = pivot_count / 2;
            for offset in 0..pivot_count {
                let candidate_slot = 1 + (midpoint + offset) % pivot_count;
                let (_, pivot_literal) = distinct_literals[candidate_slot];
                let Ok(comparison) = ScalarTerm::integer_less_than(
                    integer_type,
                    subject.clone(),
                    pivot_literal.clone(),
                ) else {
                    continue;
                };
                if self.fixed_boolean(&comparison)
                    || self
                        .exact_fact(&Proposition::LessThan(
                            subject.clone(),
                            pivot_literal.clone(),
                        ))
                        .is_some()
                    || self
                        .exact_fact(&Proposition::LessOrEqual(
                            pivot_literal.clone(),
                            subject.clone(),
                        ))
                        .is_some()
                {
                    continue;
                }
                if let Some(proof) = self.split_boolean(comparison, goal) {
                    return Some(proof);
                }
            }
        }
        None
    }

    fn fixed_boolean(&mut self, subject: &ScalarTerm) -> bool {
        [false, true].into_iter().any(|literal| {
            let value = ScalarTerm::Boolean(literal);
            self.exact_fact(&Proposition::Equal(subject.clone(), value.clone()))
                .is_some()
                || self
                    .exact_fact(&Proposition::Equal(value, subject.clone()))
                    .is_some()
        })
    }

    fn split_boolean(&mut self, value: ScalarTerm, goal: &Proposition) -> Option<ProofNode> {
        let parts = [false, true]
            .map(|literal| Proposition::Equal(value.clone(), ScalarTerm::Boolean(literal)));
        let Some(before) = reserve_cases(
            &mut self.remaining_case_combinations,
            &mut self.case_combinations_exhausted,
            parts.len(),
        ) else {
            self.subgoal_case_exhausted = true;
            return None;
        };
        let branches = self.prove_alternatives(&parts, goal, before)?;
        let cases = node(
            Proposition::Disjunction(parts.into()),
            ProofRule::StructuralCaseExhaustion,
        );
        Some(node(
            goal.clone(),
            ProofRule::DisjunctionElimination {
                disjunction: Arc::new(cases),
                branches,
            },
        ))
    }

    /// The disjunctive fact `split` cuts for `goal`, if any.
    ///
    /// Preferring unit-propagatable disjunctions (where at most one arm survives
    /// in-place refutation) before branching cuts avoids exponential 2^k
    /// case-split blowups when several guarded contract disjunctions are in
    /// scope (such as `Vec::pop` combining `split` and `merge_vacant_extents`),
    /// because every decided disjunction collapses linearly before any real
    /// branch clones `self.facts`.
    fn split_candidate(&mut self, goal: &Proposition, local_only: bool) -> Option<SplitSelection> {
        const MAX_UNIT_BATCH: usize = 16;
        let disjunction_count = self.bound_facts().all_disjunctions().len();
        if disjunction_count == 0 {
            return None;
        }
        let mut connected_values: Option<InlineValueBits> = None;
        let goal_has_cpu_feature = proposition_has_cpu_feature(goal);
        let mut pending_values: Vec<ValueId> = Vec::new();
        // `None` for `Falsehood` unless an advisory branch probe supplies its
        // newly introduced branch seed subjects. Closure is expanded lazily on
        // the first disjunction that misses `direct`.
        let mut goal_closure_pending: Vec<ValueId> = Vec::new();
        let direct_subjects = if !matches!(goal, Proposition::Falsehood) {
            let mut direct = self.new_subject_bits();
            collect_proposition_subjects_into_bits(goal, &mut direct, &mut goal_closure_pending);
            Some(direct)
        } else {
            self.advisory_seed_subjects.as_ref().map(|seed_terms| {
                let mut direct = self.new_subject_bits();
                for term in seed_terms.iter() {
                    collect_term_subjects_into_bits(term, &mut direct, &mut goal_closure_pending);
                }
                direct
            })
        };
        let mut goal_closure: Option<SubjectBits> = None;
        let mut disj_subjects = self.new_subject_bits();
        let mut best_branch: Option<(
            (u8, std::cmp::Reverse<u8>, usize),
            usize,
            Option<Vec<Option<ProofNode>>>,
        )> = None;
        let mut cut_subjects: Option<SubjectBits> = None;
        let mut unrelated_refutable = Vec::new();
        let base_scoped_depth = self.assumptions.scoped_depth;
        let mut unit_batch: Vec<(usize, Vec<Option<ProofNode>>)> = Vec::new();
        let mut reserved_unit_cases = 0usize;
        for disjunction_slot in 0..disjunction_count {
            if self.steps_exhausted {
                break;
            }
            let index = self.bound_facts().all_disjunctions()[disjunction_slot];
            let fact = &self.facts[index];
            let Proposition::Disjunction(parts) = fact.proposition() else {
                continue;
            };
            if local_only && !self.is_local_fact(fact) {
                continue;
            }
            // An exact duplicate of an earlier disjunction already in scope
            // (for example, when normalizing a parent `Conjunction` re-flattens
            // a transported `Disjunction` that was already emitted directly from
            // its conjunct, dropping `disjunction_origin`) supplies no new split
            // and must not bypass `active_cuts` or `unit_batch` deduplication.
            if let Some(earlier) =
                self.exact_facts
                    .find(&self.facts, fact.proposition(), self.activity)
                && earlier < index
                && (!local_only || self.is_local_fact(&self.facts[earlier]))
            {
                continue;
            }
            let origin = fact.disjunction_origin(&self.facts);
            // An active cut supplies no new information.
            if self.active_cuts.iter().any(|active| {
                &active.proposition == fact.proposition()
                    || origin
                        .as_ref()
                        .is_some_and(|origin| active.origin.as_ref() == Some(origin))
            }) {
                continue;
            }
            // If one arm is already known in `self.facts`, splitting adds no
            // information on that arm (it is identical to the parent state).
            if parts.iter().any(|part| {
                self.exact_facts
                    .find(&self.facts, part, self.activity)
                    .is_some()
            }) {
                continue;
            }
            // A satisfiable disjoint boolean-choice disjunction (such as a
            // sum's `v_0 == true || v_1 == true` boundary premise whose case
            // names appear nowhere in `goal` or in any other fact outside its
            // own mutual-exclusion implications) is a conservative extension
            // and cannot help prove `goal` or derive `Falsehood`.
            if let Some(choice_ids) = distinct_positive_boolean_choice(parts) {
                let connected = connected_values
                    .get_or_insert_with(|| self.values_connected_outside_boolean_choices(goal));
                if choice_ids.iter().all(|&id| !connected.contains(id)) {
                    continue;
                }
            }
            let relevance = match &direct_subjects {
                None => Some(0u8),
                Some(direct) => {
                    disj_subjects.clear();
                    pending_values.clear();
                    collect_proposition_subjects_into_bits(
                        fact.proposition(),
                        &mut disj_subjects,
                        &mut pending_values,
                    );
                    if disj_subjects.intersects(direct)
                        || (goal_has_cpu_feature && proposition_has_cpu_feature(fact.proposition()))
                    {
                        Some(0u8)
                    } else {
                        let closure = goal_closure.get_or_insert_with(|| {
                            let mut expanded = direct.clone();
                            self.expand_definition_closure_bits(
                                &mut expanded,
                                &mut goal_closure_pending,
                            );
                            expanded
                        });
                        self.expand_definition_closure_bits(
                            &mut disj_subjects,
                            &mut pending_values,
                        );
                        if disj_subjects.intersects(closure) {
                            Some(1u8)
                        } else if !self.active_cuts.is_empty() {
                            // A selected alternative can be impossible because of
                            // another value in the enclosing disjunction. A split on
                            // that value can refute this branch without naming the goal.
                            let enclosing = cut_subjects.get_or_insert_with(|| {
                                let mut cut_bits = self.new_subject_bits();
                                let mut cut_pending = Vec::new();
                                for cut in &self.active_cuts {
                                    collect_proposition_subjects_into_bits(
                                        &cut.proposition,
                                        &mut cut_bits,
                                        &mut cut_pending,
                                    );
                                }
                                self.expand_definition_closure_bits(
                                    &mut cut_bits,
                                    &mut cut_pending,
                                );
                                cut_bits
                            });
                            if disj_subjects.intersects(enclosing) {
                                Some(2u8)
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                }
            };
            let Some(relevance) = relevance else {
                // A non-local disjunction (such as `stride < 0 || 0 < stride`
                // from `stride != 0` on an unsigned value) may connect to the
                // goal through call-contract equalities rather than `definitions`.
                // Remember it so we can unit-propagate it before branching,
                // outside `--floor-only` mode (which only splits disjunctions
                // sharing a subject with the goal).
                if !self.floor_only()
                    && self.advisory_seed_subjects.is_none()
                    && self.unit_disjunction_state.get(index) != Some(&2)
                    && parts.len() >= 2
                    && parts
                        .iter()
                        .filter(|part| can_refute_assumption(part))
                        .count()
                        + 1
                        >= parts.len()
                    && unit_batch.is_empty()
                {
                    unrelated_refutable.push(index);
                }
                continue;
            };
            let direct_hits = if relevance == 0 {
                direct_subjects
                    .as_ref()
                    .map_or(0, |direct| disj_subjects.intersection_count(direct))
            } else {
                0
            };
            let rank = |arms| (relevance, std::cmp::Reverse(direct_hits), arms);
            let parts_len = parts.len();
            let extra_cases = parts_len.saturating_sub(1);
            let fits_batch = unit_batch.is_empty()
                || (unit_batch.len() < MAX_UNIT_BATCH
                    && self.remaining_case_combinations / 2
                        >= reserved_unit_cases.saturating_add(extra_cases));
            let dup_in_batch = !unit_batch.is_empty()
                && unit_batch.iter().any(|&(prev_idx, _)| {
                    prev_idx == index
                        || self.facts[prev_idx].proposition() == fact.proposition()
                        || origin.as_ref().is_some_and(|origin| {
                            self.facts[prev_idx]
                                .disjunction_origin(&self.facts)
                                .as_ref()
                                == Some(origin)
                        })
                });
            let can_unit = fits_batch
                && !dup_in_batch
                && self.unit_disjunction_state.get(index) != Some(&2)
                && parts_len >= 2
                && parts
                    .iter()
                    .filter(|part| can_refute_assumption(part))
                    .count()
                    + 1
                    >= parts_len;
            let mut partial_refuted: Option<Vec<Option<ProofNode>>> = None;
            let mut surviving_arms = parts_len;
            if can_unit {
                let improves_best = !best_branch
                    .as_ref()
                    .is_some_and(|(best, _, _)| rank(2) >= *best);
                let want_partial = unit_batch.is_empty() && improves_best;
                let (is_unit, probed) = self.probe_disjunction_refutations(index, want_partial);
                if is_unit && let Some(refuted) = probed {
                    let all_refuted = refuted.iter().all(Option::is_some);
                    reserved_unit_cases = reserved_unit_cases.saturating_add(extra_cases);
                    unit_batch.push((index, refuted));
                    if all_refuted {
                        self.assumptions.scoped_depth = base_scoped_depth;
                        return Some(SplitSelection::UnitBatch(unit_batch));
                    }
                    self.assumptions.scoped_depth = base_scoped_depth + unit_batch.len();
                    if unit_batch.len() >= MAX_UNIT_BATCH {
                        break;
                    }
                    continue;
                }
                if let Some(refuted) = &probed {
                    let refuted_count = refuted.iter().filter(|slot| slot.is_some()).count();
                    surviving_arms = parts_len.saturating_sub(refuted_count);
                }
                partial_refuted = probed;
            }
            if unit_batch.is_empty()
                && !best_branch
                    .as_ref()
                    .is_some_and(|(best, _, _)| rank(surviving_arms) >= *best)
            {
                best_branch = Some((rank(surviving_arms), index, partial_refuted));
            }
        }
        if !unit_batch.is_empty() {
            self.assumptions.scoped_depth = base_scoped_depth;
            return Some(SplitSelection::UnitBatch(unit_batch));
        }
        for index in unrelated_refutable {
            if self.steps_exhausted || unit_batch.len() >= MAX_UNIT_BATCH {
                break;
            }
            let Proposition::Disjunction(parts) = self.facts[index].proposition() else {
                continue;
            };
            let extra_cases = parts.len().saturating_sub(1);
            if !unit_batch.is_empty()
                && self.remaining_case_combinations / 2
                    < reserved_unit_cases.saturating_add(extra_cases)
            {
                continue;
            }
            let origin = self.facts[index].disjunction_origin(&self.facts);
            if unit_batch.iter().any(|&(prev_idx, _)| {
                prev_idx == index
                    || self.facts[prev_idx].proposition() == self.facts[index].proposition()
                    || origin.as_ref().is_some_and(|origin| {
                        self.facts[prev_idx]
                            .disjunction_origin(&self.facts)
                            .as_ref()
                            == Some(origin)
                    })
            }) {
                continue;
            }
            if let Some(refuted) = self.unit_disjunction_fact_refutations(index) {
                let all_refuted = refuted.iter().all(Option::is_some);
                reserved_unit_cases = reserved_unit_cases.saturating_add(extra_cases);
                unit_batch.push((index, refuted));
                if all_refuted {
                    break;
                }
                self.assumptions.scoped_depth = base_scoped_depth + unit_batch.len();
            }
        }
        self.assumptions.scoped_depth = base_scoped_depth;
        if !unit_batch.is_empty() {
            return Some(SplitSelection::UnitBatch(unit_batch));
        }
        best_branch.map(|(_, branch_index, partial)| SplitSelection::Branch(branch_index, partial))
    }

    /// Probes disjunction `index` for arm refutations. When `keep_partial` is
    /// true and at least one arm was refuted before seeing 2 surviving arms,
    /// those proved `Falsehood` branches are preserved for `SplitSelection::Branch`
    /// so `prove_alternatives_with_refutations` skips re-entering `self.branch`.
    fn probe_disjunction_refutations(
        &mut self,
        index: usize,
        keep_partial: bool,
    ) -> (bool, Option<Vec<Option<ProofNode>>>) {
        // `unit_disjunction_state` encoding: `0` = untested, `1` = unit-propagatable,
        // `2` = confirmed non-unit (skip re-testing on later goals/splits).
        if self.unit_disjunction_state.get(index) == Some(&2) {
            return (false, None);
        }
        let Proposition::Disjunction(parts) = self.facts[index].proposition() else {
            return (false, None);
        };
        let parts_len = parts.len();
        let (unit, mut refuted) = self.unit_disjunction_refutations_at(index, parts_len);
        if !self.steps_exhausted {
            if self.unit_disjunction_state.len() <= index {
                self.unit_disjunction_state.resize(index + 1, 0);
            }
            self.unit_disjunction_state[index] = if unit { 1 } else { 2 };
        }
        if unit {
            (true, Some(refuted))
        } else if keep_partial && refuted.iter().any(Option::is_some) {
            refuted.resize(parts_len, None);
            (false, Some(refuted))
        } else {
            (false, None)
        }
    }

    fn unit_disjunction_fact_refutations(
        &mut self,
        index: usize,
    ) -> Option<Vec<Option<ProofNode>>> {
        let (is_unit, refuted) = self.probe_disjunction_refutations(index, false);
        if is_unit { refuted } else { None }
    }

    fn inherit_unit_state(&mut self, saved_unit_disjunction_state: &[u8], parent_len: usize) {
        self.unit_disjunction_state.clear();
        if !saved_unit_disjunction_state.is_empty() {
            self.unit_disjunction_state
                .extend_from_slice(saved_unit_disjunction_state);
            let mut changed = self.new_subject_bits();
            let mut pending = Vec::new();
            for fact in &self.facts[parent_len..] {
                collect_proposition_subjects_into_bits(
                    fact.proposition(),
                    &mut changed,
                    &mut pending,
                );
            }
            self.expand_definition_closure_bits(&mut changed, &mut pending);
            let mut subjects = self.new_subject_bits();
            for (index, &state) in saved_unit_disjunction_state.iter().enumerate() {
                if state == 0 {
                    continue;
                }
                subjects.clear();
                collect_proposition_subjects_into_bits(
                    self.facts[index].proposition(),
                    &mut subjects,
                    &mut pending,
                );
                self.expand_definition_closure_bits(&mut subjects, &mut pending);
                if subjects.intersects(&changed) {
                    self.unit_disjunction_state[index] = 0;
                }
            }
        }
    }
    fn direct_arm_refutation(&mut self, arm: &Proposition) -> Option<ProofNode> {
        let parts = if let Proposition::Conjunction(parts) = arm {
            parts.as_slice()
        } else {
            std::slice::from_ref(arm)
        };
        for (index, part) in parts.iter().enumerate() {
            if self.exact_facts.has_negation(&self.facts, part) {
                let opposite = Proposition::Implication {
                    premise: Box::new(part.clone()),
                    conclusion: Box::new(Proposition::Falsehood),
                };
                if let Some(negative) = self.exact_fact(&opposite) {
                    let mut premise = node(
                        arm.clone(),
                        ProofRule::Assumption {
                            index: self.assumptions.len(),
                        },
                    );
                    if matches!(arm, Proposition::Conjunction(_)) {
                        premise = node(
                            part.clone(),
                            ProofRule::ConjunctionElimination {
                                conjunction: Arc::new(premise),
                                conjunct: index,
                            },
                        );
                    }
                    return Some(node(
                        Proposition::Falsehood,
                        ProofRule::ImplicationElimination {
                            implication: self.facts[negative].proof_arc(&self.facts),
                            premise: Arc::new(premise),
                        },
                    ));
                }
            }
            let direct = self.is_trivially_contradicted_arm(part)
                || if let Proposition::LessThan(left, right)
                | Proposition::LessOrEqual(left, right) = part
                {
                    let strict = matches!(part, Proposition::LessThan(..));
                    let opposite = if strict {
                        Proposition::LessOrEqual(right.clone(), left.clone())
                    } else {
                        Proposition::LessThan(right.clone(), left.clone())
                    };
                    let exact = self.exact_fact(&opposite).is_some();
                    let endpoint = |term: &ScalarTerm, direction| {
                        if let ScalarTerm::Value { id, .. } = term {
                            self.recorded_literal(*id, direction)
                        } else {
                            term.integer_value().map(|pair| pair.1)
                        }
                    };
                    exact
                        || left.scalar_type().as_integer().is_some_and(|integer| {
                            let Some((low, high)) = endpoint(left, Direction::Lower)
                                .zip(endpoint(right, Direction::Upper))
                            else {
                                return false;
                            };
                            let order = integer.compare(low, high);
                            order == Some(Ordering::Greater)
                                || (strict && order == Some(Ordering::Equal))
                        })
                } else {
                    false
                };
            if !direct {
                continue;
            }
            let mut path = Vec::new();
            if matches!(arm, Proposition::Conjunction(_)) {
                path.push((index, part));
            }
            let assumption = self.assumptions.len();
            self.assumptions.scoped_depth += 1;
            let proof =
                self.refute_assumption(arm, part, assumption, &mut path, &Proposition::Falsehood);
            self.assumptions.scoped_depth -= 1;
            if proof.is_some() {
                return proof;
            }
        }
        None
    }
    fn unit_disjunction_refutations_at(
        &mut self,
        index: usize,
        parts_len: usize,
    ) -> (bool, Vec<Option<ProofNode>>) {
        let was_refuting = std::mem::replace(&mut self.refuting, true);
        let mut surviving = 0usize;
        let mut refuted = Vec::with_capacity(parts_len);
        let mut unit = true;
        let predicate = self.facts[index].retained_predicate();
        let Proposition::Disjunction(parts) = predicate.as_ref() else {
            self.refuting = was_refuting;
            return (false, refuted);
        };
        for arm in parts {
            if self.steps_exhausted {
                unit = false;
                break;
            }
            // Each returned `Falsehood` proof is reused directly as a
            // `DisjunctionElimination` branch in `prove_alternatives_with_refutations`,
            // so it must bump `scoped_depth` to match the kernel's branch assumption slot.
            if can_refute_assumption(arm)
                && let Some(absurd) = self
                    .direct_arm_refutation(arm)
                    .or_else(|| self.refute_branch_assumption(arm, &Proposition::Falsehood))
            {
                refuted.push(Some(absurd));
                continue;
            }
            refuted.push(None);
            surviving += 1;
            if surviving > 1 {
                unit = false;
                break;
            }
        }
        self.refuting = was_refuting;
        (unit, refuted)
    }

    #[inline]
    fn new_value_bits(&self) -> InlineValueBits {
        let base = self.values.identity(0).map_or(0, ValueId::get);
        InlineValueBits::new(base, self.values.count())
    }

    #[inline]
    fn new_subject_bits(&self) -> SubjectBits {
        let base = self.values.identity(0).map_or(0, ValueId::get);
        SubjectBits::new(base, self.values.count())
    }

    fn expand_definition_closure_bits(&self, bits: &mut SubjectBits, pending: &mut Vec<ValueId>) {
        while let Some(id) = pending.pop() {
            if let Some(&Some(definition)) = self.definitions.get(id)
                && let Proposition::Equal(_, term) =
                    self.facts[self.equations[definition]].proposition()
            {
                collect_term_subjects_into_bits(term, bits, pending);
            }
        }
    }

    /// `subjects` and, transitively, the subjects of each value's exact
    /// definition.
    pub(in crate::proofs::prove) fn definition_closure(
        &self,
        mut pending: Vec<ScalarTerm>,
    ) -> Vec<ScalarTerm> {
        let mut seen_values = self.new_value_bits();
        let mut closure = Vec::with_capacity(pending.len());
        while let Some(subject) = pending.pop() {
            if let ScalarTerm::Value { id, .. } = subject {
                if !seen_values.insert(id) {
                    continue;
                }
                if let Some(&Some(definition)) = self.definitions.get(id)
                    && let Proposition::Equal(_, term) =
                        self.facts[self.equations[definition]].proposition()
                {
                    collect_term_subjects(term, &mut pending);
                }
                closure.push(subject);
                continue;
            }
            if closure.contains(&subject) {
                continue;
            }
            closure.push(subject);
        }
        closure
    }

    /// Collects every `ValueId` referenced by `goal` or by any fact in
    /// `self.facts` outside a single positive boolean-choice disjunction and
    /// its own internal mutual-exclusion implications into a stack-inline
    /// `u64` bitset. Built once per `split` call with O(1) bit insertion and
    /// O(1) membership checks (eliminating sort/dedup/binary_search).
    pub(in crate::proofs::prove) fn values_connected_outside_boolean_choices(
        &self,
        goal: &Proposition,
    ) -> InlineValueBits {
        let mut connected = self.new_value_bits();
        goal.visit_value_ids(|id| {
            connected.insert(id);
        });
        let mut choice_owner: Vec<(ValueId, usize)> = Vec::new();
        for &index in self.bound_facts().all_disjunctions() {
            if let Proposition::Disjunction(parts) = self.facts[index].proposition()
                && let Some(ids) = distinct_positive_boolean_choice(parts)
            {
                for id in ids {
                    choice_owner.push((id, index));
                }
            }
        }
        if choice_owner.len() > 1 && !choice_owner.is_sorted_by_key(|(id, _)| *id) {
            choice_owner.sort_unstable_by_key(|(id, _)| *id);
        }
        let mut unique_owner: Vec<(ValueId, Option<usize>)> =
            Vec::with_capacity(choice_owner.len());
        for (id, owner) in choice_owner {
            if let Some((last_id, last_owner)) = unique_owner.last_mut()
                && *last_id == id
            {
                *last_owner = None;
                connected.insert(id);
            } else {
                unique_owner.push((id, Some(owner)));
            }
        }
        let owner_of = |id: ValueId| -> Option<usize> {
            unique_owner
                .binary_search_by_key(&id, |(entry, _)| *entry)
                .ok()
                .and_then(|owner_index| unique_owner[owner_index].1)
        };
        for fact in &self.facts {
            let proposition = fact.proposition();
            if let Proposition::Disjunction(parts) = proposition
                && distinct_positive_boolean_choice(parts).is_some()
            {
                continue;
            }
            if let Some((chosen, others)) = mutual_exclusion_members(proposition)
                && let Some(group) = owner_of(chosen)
                && others.iter().all(|&other| owner_of(other) == Some(group))
            {
                continue;
            }
            proposition.visit_value_ids(|id| {
                connected.insert(id);
            });
        }
        connected
    }

    /// One alternative: the kernel adds it as the next assumption.
    pub(in crate::proofs::prove) fn branch(
        &mut self,
        part: &Proposition,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if let Some(contradiction) = self.refute_branch_assumption(part, goal) {
            return Some(contradiction);
        }
        let (proof, found_ce) = self.prove_under_with_outcome(part, goal);
        if proof.is_err() && found_ce {
            self.child_counterexample_for_goal = true;
        }
        proof.ok()
    }

    pub(in crate::proofs::prove) fn prove_under(
        &mut self,
        premise: &Proposition,
        goal: &Proposition,
    ) -> Result<ProofNode, Unproven> {
        self.prove_under_with_outcome(premise, goal).0
    }

    fn prove_under_with_outcome(
        &mut self,
        premise: &Proposition,
        goal: &Proposition,
    ) -> (Result<ProofNode, Unproven>, bool) {
        self.prove_under_many_with_outcome(std::slice::from_ref(&premise), goal)
    }

    fn prove_under_many_with_outcome(
        &mut self,
        premises: &[&Proposition],
        goal: &Proposition,
    ) -> (Result<ProofNode, Unproven>, bool) {
        // A branch re-prepares every known fact, so it costs a step for
        // each of them as well as one for its goal.
        let Some(remaining) = self.remaining_steps.checked_sub(self.facts.len()) else {
            self.remaining_steps = 0;
            self.steps_exhausted = true;
            return (Err(STEPS_EXHAUSTED), false);
        };
        self.remaining_steps = remaining;
        static TRUTH: Proposition = Proposition::Truth;
        let base_assumption_index = self.assumptions.original.len()
            + self.assumptions.local.len()
            + self.assumptions.scoped_depth;
        if !self.proof_cells_shared {
            crate::known::Fact::share_proof_cells(&mut self.facts);
            self.proof_cells_shared = true;
        }
        let mut needs_incremental = false;
        let mut fast_branch_eligible = if self.has_application_equations {
            false
        } else {
            let mut eligible = true;
            let mut stack: Vec<&Proposition> = Vec::with_capacity(premises.len());
            for &premise in premises {
                stack.push(premise);
            }
            while let Some(part) = stack.pop() {
                match part {
                    Proposition::Conjunction(parts) => {
                        for conjunct in parts {
                            stack.push(conjunct);
                        }
                    }
                    Proposition::Implication { .. } | Proposition::DeclarationIdentity(_) => {
                        eligible = false;
                        break;
                    }
                    Proposition::Equal(left, right)
                        if matches!(left, ScalarTerm::Application { .. })
                            || matches!(right, ScalarTerm::Application { .. }) =>
                    {
                        eligible = false;
                        break;
                    }
                    Proposition::Equal(
                        ScalarTerm::Value {
                            id,
                            scalar_type: subject_type,
                        },
                        rhs,
                    ) => {
                        let Some(&existing) = self.definitions.get(*id) else {
                            eligible = false;
                            break;
                        };
                        match rhs {
                            semantic_vocabulary::scalar_integer_literal!()
                            | ScalarTerm::Boolean(_)
                            | ScalarTerm::IeeeFloatLiteral(_) => {
                                needs_incremental = true;
                            }
                            ScalarTerm::Value { id: right_id, .. } => {
                                if self.definitions.get(*right_id).is_none() {
                                    eligible = false;
                                    break;
                                }
                                needs_incremental = true;
                            }
                            ScalarTerm::Application { .. } => {
                                eligible = false;
                                break;
                            }
                            ScalarTerm::DeclarationApplication { .. }
                            | ScalarTerm::StructuralRead { .. }
                            | ScalarTerm::BooleanField { .. }
                            | ScalarTerm::IntegerField { .. }
                            | ScalarTerm::IeeeFloatField { .. }
                            | ScalarTerm::ViewExtent { .. }
                            | ScalarTerm::BooleanNot { .. }
                            | ScalarTerm::BooleanEqual { .. }
                            | ScalarTerm::IntegerEqual { .. }
                            | ScalarTerm::IntegerLessThan { .. }
                            | ScalarTerm::IntegerLessOrEqual { .. }
                            | ScalarTerm::IntegerBitwiseAnd { .. }
                            | ScalarTerm::IntegerBitwiseNot { .. }
                            | ScalarTerm::IntegerWiden { .. }
                            | ScalarTerm::IntegerExactCast { .. }
                            | ScalarTerm::IntegerBitwiseOr { .. }
                            | ScalarTerm::IntegerBitwiseXor { .. }
                            | ScalarTerm::WrappingIntegerShiftLeft { .. }
                            | ScalarTerm::WrappingIntegerShiftRight { .. }
                            | ScalarTerm::ExactIntegerShiftLeft { .. }
                            | ScalarTerm::ExactIntegerShiftRight { .. }
                            | ScalarTerm::ExactIntegerAdd { .. }
                            | ScalarTerm::ExactIntegerSubtract { .. }
                            | ScalarTerm::ExactIntegerMultiply { .. }
                            | ScalarTerm::ExactIntegerDivide { .. }
                            | ScalarTerm::ExactIntegerRemainder { .. }
                            | ScalarTerm::WrappingIntegerDivide { .. }
                            | ScalarTerm::WrappingIntegerRemainder { .. }
                            | ScalarTerm::SaturatingIntegerDivide { .. }
                            | ScalarTerm::SaturatingIntegerRemainder { .. }
                            | ScalarTerm::WrappingIntegerAdd { .. }
                            | ScalarTerm::SaturatingIntegerAdd { .. }
                            | ScalarTerm::WrappingIntegerSubtract { .. }
                            | ScalarTerm::SaturatingIntegerSubtract { .. }
                            | ScalarTerm::WrappingIntegerMultiply { .. }
                            | ScalarTerm::SaturatingIntegerMultiply { .. }
                            | ScalarTerm::ByteSequencePredicate { .. }
                            | ScalarTerm::IeeeFloatBits { .. } => {
                                if matches!(*subject_type, ScalarType::BooleanBits(_))
                                    && let Some(eq_idx) = existing
                                    && self.facts[self.equations[eq_idx]].axiom.is_none()
                                    && crate::known::is_branch_fact(
                                        self.facts[self.equations[eq_idx]].proposition(),
                                    )
                                {
                                    eligible = false;
                                    break;
                                }
                                needs_incremental = true;
                            }
                        }
                    }
                    Proposition::Equal(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Disjunction(_)
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => {
                        if !needs_incremental
                            && (crate::known::Known::premise_needs_closed_normalization(part)
                                || part.any_value_id(|id| {
                                    self.definitions.get(id).copied().flatten().is_some()
                                })
                                || crate::known::Known::premise_matches_special_equation(
                                    &self.facts,
                                    &self.equations,
                                    part,
                                    &mut self.transport,
                                )
                                || (self.has_implications
                                    && self.exact_facts.has_implication_premise(&self.facts, part)))
                        {
                            needs_incremental = true;
                        }
                    }
                }
            }
            eligible
        };
        let mut defined_undo: Vec<ValueId> = Vec::new();
        let mut arrival_defined_undo: Vec<ValueId> = Vec::new();
        let mut prepared_fast_branch: Option<(usize, usize, usize, usize, usize)> = None;
        if fast_branch_eligible {
            let parent_len = self.facts.len();
            let parent_eq_len = self.equations.len();
            let parent_arr_eq_len = self.arrival_equations.len();
            let local_watermark = self.assumptions.local.len();
            let saved_scoped_depth = std::mem::replace(&mut self.assumptions.scoped_depth, 0);
            self.assumptions.local.resize(
                local_watermark + saved_scoped_depth,
                std::borrow::Cow::Borrowed(&TRUTH),
            );
            for &premise in premises {
                self.assumptions
                    .local
                    .push(std::borrow::Cow::Owned(premise.clone()));
            }
            crate::known::Known::append_branch_premises(
                premises,
                base_assumption_index,
                &mut self.facts,
                &mut self.activity.scratch.worker().known,
                !needs_incremental,
            );
            if needs_incremental {
                let imp_indices: Vec<usize> = if self.has_implications {
                    let mut indices: Vec<usize> = self
                        .implications()
                        .positions
                        .iter()
                        .map(|&(_, imp_idx)| imp_idx)
                        .collect();
                    if indices.len() > 1 {
                        if !indices.is_sorted() {
                            indices.sort_unstable();
                        }
                        indices.dedup();
                    }
                    indices
                } else {
                    Vec::new()
                };
                let exact = &self.exact_facts;
                let has_implications = self.has_implications;
                let ok = crate::known::Known::normalize_incremental_branch(
                    self.context,
                    crate::known::IncrementalBranchState {
                        facts: &mut self.facts,
                        equations: &mut self.equations,
                        definitions: &mut self.definitions,
                        defined_undo: &mut defined_undo,
                        arrival_equations: &mut self.arrival_equations,
                        arrival_definitions: &mut self.arrival_definitions,
                        arrival_defined_undo: &mut arrival_defined_undo,
                    },
                    self.values,
                    &mut self.transport,
                    &mut self.fact_users,
                    parent_len,
                    &imp_indices,
                    |facts, target| {
                        has_implications && exact.has_implication_premise(facts, target)
                    },
                );
                if !ok {
                    self.facts.truncate(parent_len);
                    self.equations.truncate(parent_eq_len);
                    if parent_arr_eq_len == 0 && !self.arrival_equations.is_empty() {
                        self.arrival_equations.clear();
                        self.arrival_definitions = Default::default();
                        arrival_defined_undo.clear();
                    } else {
                        self.arrival_equations.truncate(parent_arr_eq_len);
                        for id in arrival_defined_undo.drain(..) {
                            if let Some(slot) = self.arrival_definitions.get_mut(id) {
                                *slot = None;
                            }
                        }
                    }
                    for id in defined_undo.drain(..) {
                        if let Some(slot) = self.definitions.get_mut(id) {
                            *slot = None;
                        }
                    }
                    self.assumptions.local.truncate(local_watermark);
                    self.assumptions.scoped_depth = saved_scoped_depth;
                    fast_branch_eligible = false;
                }
            }
            if fast_branch_eligible {
                prepared_fast_branch = Some((
                    parent_len,
                    parent_eq_len,
                    parent_arr_eq_len,
                    local_watermark,
                    saved_scoped_depth,
                ));
            }
        }
        if let Some((
            parent_len,
            parent_eq_len,
            parent_arr_eq_len,
            local_watermark,
            saved_scoped_depth,
        )) = prepared_fast_branch
        {
            // Classify newly appended tail facts so unaffected parent lazy
            // tables stay hot across case-split arms without O(facts) rebuilds.
            let mut tail_has_equality = false;
            let mut tail_has_order_le = false;
            let mut tail_has_integer_rel = false;
            let mut tail_has_float = false;
            let mut tail_has_disjunction = false;
            let mut tail_has_falsehood = false;
            let mut tail_has_implication = false;
            for fact in &self.facts[parent_len..] {
                match fact.proposition() {
                    Proposition::IntegerMathEqual(..) => {
                        tail_has_equality = true;
                        tail_has_integer_rel = true;
                    }
                    Proposition::IntegerMathLessOrEqual(..) => {
                        tail_has_order_le = true;
                        tail_has_integer_rel = true;
                    }
                    Proposition::IntegerMathLessThan(..) => {
                        tail_has_integer_rel = true;
                    }
                    Proposition::Equal(left, _) => {
                        tail_has_equality = true;
                        match left.scalar_type() {
                            ScalarType::Integer(_) => tail_has_integer_rel = true,
                            ScalarType::IeeeFloat(_) => tail_has_float = true,
                            ScalarType::BooleanBits(_) | ScalarType::Callable(_) => {}
                        }
                    }
                    Proposition::LessOrEqual(left, _) => {
                        tail_has_order_le = true;
                        if left.scalar_type().as_integer().is_some() {
                            tail_has_integer_rel = true;
                        }
                    }
                    Proposition::LessThan(left, _) => {
                        if left.scalar_type().as_integer().is_some() {
                            tail_has_integer_rel = true;
                        }
                    }
                    Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_) => {
                        tail_has_float = true;
                    }
                    Proposition::Disjunction(_) => {
                        tail_has_disjunction = true;
                    }
                    Proposition::Implication { .. } => {
                        tail_has_implication = true;
                    }
                    Proposition::Falsehood => {
                        tail_has_falsehood = true;
                    }
                    Proposition::Truth
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Conjunction(_)
                    | Proposition::ContentConservation(_)
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => {}
                }
            }
            let tail_affects_bounds = tail_has_integer_rel
                || tail_has_disjunction
                || tail_has_equality
                || tail_has_falsehood;
            let had_new_defs = !defined_undo.is_empty() || !arrival_defined_undo.is_empty();
            // In-place watermark push/prove/rewind: zero `Vec<Fact>` clones,
            // zero `Arc` refcount churn, and unaffected lazy indexes stay hot.
            self.activity.started = self.activity.started.saturating_add(1);
            let (tail_watermark, saved_first_falsehood) =
                self.exact_facts.push_range(&self.facts, parent_len);

            let child_scratch = self.activity.scratch.acquire_prover();
            let saved_normalized_premises = std::mem::take(&mut self.normalized_premises);
            let saved_implications = if tail_has_implication || had_new_defs {
                Some(std::mem::take(&mut self.implications))
            } else {
                None
            };
            let saved_float_integer_equalities = if tail_has_float || had_new_defs {
                Some(std::mem::take(&mut self.float_integer_equalities))
            } else {
                None
            };
            let saved_literal_landings = if had_new_defs {
                Some(std::mem::take(&mut self.literal_landings))
            } else {
                None
            };
            let saved_float_meaning_index = if tail_has_float || had_new_defs {
                Some(std::mem::take(&mut self.float_meaning_index))
            } else {
                None
            };
            let saved_transport = std::mem::take(&mut self.transport);
            let saved_bounds = if tail_affects_bounds {
                Some(self.bounds.take())
            } else {
                None
            };
            let saved_scoped_bounds =
                std::mem::replace(&mut self.scoped_bounds, child_scratch.scoped_bounds);
            let (saved_bound_facts, bound_facts_checkpoint) =
                if !tail_has_float && let Some(bound_facts) = self.bound_facts.get_mut() {
                    let checkpoint = bound_facts.push_tail(&self.facts, parent_len);
                    (None, Some(checkpoint))
                } else {
                    (Some(std::mem::take(&mut self.bound_facts)), None)
                };
            let saved_bound_search_depth = std::mem::replace(&mut self.bound_search_depth, 0);
            let saved_bound_hit_in_progress =
                std::mem::replace(&mut self.bound_hit_in_progress, false);
            let saved_prewarming_bounds = std::mem::replace(&mut self.prewarming_bounds, false);
            let saved_order_contradiction = if tail_has_integer_rel {
                Some(std::mem::take(&mut self.order_contradiction))
            } else {
                None
            };
            let saved_fact_relations = if tail_has_integer_rel {
                Some(std::mem::take(&mut self.fact_relations))
            } else {
                None
            };
            let saved_integer_relation_facts = if tail_has_integer_rel {
                Some(std::mem::take(&mut self.integer_relation_facts))
            } else {
                None
            };
            let saved_math_equality_diffs = std::mem::take(&mut self.math_equality_diffs);
            let saved_math_composed_orders = std::mem::take(&mut self.math_composed_orders);
            let saved_active_equal_term_limits = std::mem::take(&mut self.active_equal_term_limits);
            let saved_active_equal_term_limit_len =
                std::mem::replace(&mut self.active_equal_term_limit_len, 0);
            let (saved_facts_bounding, child_facts_bounding_unused) = if tail_affects_bounds {
                (
                    Some(std::mem::replace(
                        &mut self.facts_bounding,
                        child_scratch.facts_bounding,
                    )),
                    None,
                )
            } else {
                (None, Some(child_scratch.facts_bounding))
            };
            let (saved_arithmetic_image_table, child_arith_image_unused) = if tail_affects_bounds {
                (
                    Some(std::mem::replace(
                        &mut self.arithmetic_image_table,
                        child_scratch.arithmetic_image_table,
                    )),
                    None,
                )
            } else {
                (None, Some(child_scratch.arithmetic_image_table))
            };
            let saved_order_graph = if tail_has_integer_rel {
                Some(std::mem::take(&mut self.order_graph))
            } else {
                None
            };
            let saved_contradiction_result = self.contradiction_result.take();
            let saved_speculative_no_contradiction =
                std::mem::replace(&mut self.speculative_no_contradiction, false);
            let saved_linear_system = if tail_has_equality {
                Some(std::mem::take(&mut self.linear_system))
            } else {
                None
            };
            let saved_translated_order_facts = if tail_has_integer_rel {
                Some(self.translated_order_facts.take())
            } else {
                None
            };
            let saved_linear_only_system = if tail_has_equality {
                Some(std::mem::take(&mut self.linear_only_system))
            } else {
                None
            };
            let saved_linear_only_equalities = if tail_has_equality {
                Some(std::mem::take(&mut self.linear_only_equalities))
            } else {
                None
            };
            let saved_linear_order_premises = if tail_has_equality || tail_has_order_le {
                Some(std::mem::take(&mut self.linear_order_premises))
            } else {
                None
            };
            let saved_in_transport_at = self.in_transport_at.take();
            let saved_in_landed_denotation =
                std::mem::replace(&mut self.in_landed_denotation, false);
            let saved_conjunction_spent =
                std::mem::replace(&mut self.conjunction_spent_combinations, false);
            let saved_found_ce = std::mem::replace(&mut self.found_scalar_counterexample, false);
            let saved_child_ce = std::mem::replace(&mut self.child_counterexample_for_goal, false);
            let saved_subgoal_case_exhausted =
                std::mem::replace(&mut self.subgoal_case_exhausted, false);
            let saved_initial_active_cuts =
                std::mem::replace(&mut self.initial_active_cuts, self.active_cuts.len());
            let saved_active_goals =
                std::mem::replace(&mut self.active_goals, child_scratch.active_goals);
            let saved_active_goal_hit_mask = std::mem::replace(&mut self.active_goal_hit_mask, 0);
            let saved_active_goal_hit_overflow =
                std::mem::replace(&mut self.active_goal_hit_overflow, false);
            let saved_failed_goals =
                std::mem::replace(&mut self.failed_goals, child_scratch.failed_goals);
            let saved_unit_disjunction_state = std::mem::replace(
                &mut self.unit_disjunction_state,
                child_scratch.unit_disjunction_state,
            );
            self.inherit_unit_state(&saved_unit_disjunction_state, parent_len);
            let saved_scoped_failed_head = std::mem::replace(
                &mut self.scoped_failed_head,
                child_scratch.scoped_failed_head,
            );
            let saved_scoped_failed_nodes = std::mem::replace(
                &mut self.scoped_failed_nodes,
                child_scratch.scoped_failed_nodes,
            );
            let child_active_cuts = child_scratch.active_cuts;
            let saved_scoped_failed_live = std::mem::replace(&mut self.scoped_failed_live, 0);
            let saved_slack_search = std::mem::replace(&mut self.slack_search, false);
            let saved_subgoal_landing_truncated =
                std::mem::replace(&mut self.subgoal_landing_truncated, false);
            let saved_branch = std::mem::replace(&mut self.branch, true);
            let saved_step_limit = std::mem::replace(&mut self.step_limit, PROOF_STEP_BUDGET);
            let saved_has_implications = self.has_implications;
            if tail_has_implication {
                self.has_implications = true;
            }

            let proof = self.prove(goal);

            let found_ce = self.found_scalar_counterexample;
            let child_contradiction_result = self.contradiction_result.take();
            let child_steps_exhausted = self.steps_exhausted;
            let child_landing_truncated = self.subgoal_landing_truncated;
            let child_subgoal_case_exhausted = self.subgoal_case_exhausted;

            self.facts.truncate(parent_len);
            self.equations.truncate(parent_eq_len);
            if self
                .fact_users
                .as_ref()
                .is_some_and(|users| users.base_len > parent_len)
            {
                self.fact_users = None;
            }
            let had_new_defs = !defined_undo.is_empty() || !arrival_defined_undo.is_empty();
            for id in defined_undo {
                if let Some(slot) = self.definitions.get_mut(id) {
                    *slot = None;
                }
            }
            if parent_arr_eq_len == 0 && !self.arrival_equations.is_empty() {
                self.arrival_equations.clear();
                self.arrival_definitions = Default::default();
            } else {
                self.arrival_equations.truncate(parent_arr_eq_len);
                for id in arrival_defined_undo {
                    if let Some(slot) = self.arrival_definitions.get_mut(id) {
                        *slot = None;
                    }
                }
            }
            self.exact_facts
                .truncate_tail(tail_watermark, saved_first_falsehood);
            self.assumptions.local.truncate(local_watermark);
            self.assumptions.scoped_depth = saved_scoped_depth;
            self.normalized_premises = saved_normalized_premises;
            if let Some(saved) = saved_implications {
                self.implications = saved;
            }
            if let Some(saved) = saved_float_integer_equalities {
                self.float_integer_equalities = saved;
            }
            if let Some(saved) = saved_literal_landings {
                self.literal_landings = saved;
            }
            if let Some(saved) = saved_float_meaning_index {
                self.float_meaning_index = saved;
            }
            self.transport = saved_transport;
            let recycled_facts_bounding = match saved_facts_bounding {
                Some(saved) => std::mem::replace(&mut self.facts_bounding, saved),
                None => child_facts_bounding_unused.unwrap_or_default(),
            };
            let recycled_arithmetic_image_table = match saved_arithmetic_image_table {
                Some(saved) => std::mem::replace(&mut self.arithmetic_image_table, saved),
                None => child_arith_image_unused.unwrap_or_default(),
            };
            let recycled = ProverScratchPool {
                exact_facts: child_scratch.exact_facts,
                scoped_bounds: std::mem::replace(&mut self.scoped_bounds, saved_scoped_bounds),
                facts_bounding: recycled_facts_bounding,
                arithmetic_image_table: recycled_arithmetic_image_table,
                failed_goals: std::mem::replace(&mut self.failed_goals, saved_failed_goals),
                active_cuts: child_active_cuts,
                active_goals: std::mem::replace(&mut self.active_goals, saved_active_goals),
                unit_disjunction_state: std::mem::replace(
                    &mut self.unit_disjunction_state,
                    saved_unit_disjunction_state,
                ),
                scoped_failed_head: std::mem::replace(
                    &mut self.scoped_failed_head,
                    saved_scoped_failed_head,
                ),
                scoped_failed_nodes: std::mem::replace(
                    &mut self.scoped_failed_nodes,
                    saved_scoped_failed_nodes,
                ),
            };
            self.activity.scratch.release_prover(recycled);
            if let Some(saved) = saved_bounds {
                self.bounds = saved;
            }
            if let Some(checkpoint) = bound_facts_checkpoint {
                if let Some(bound_facts) = self.bound_facts.get_mut() {
                    bound_facts.pop_tail(checkpoint);
                }
            } else if let Some(saved) = saved_bound_facts {
                self.bound_facts = saved;
            }
            self.bound_search_depth = saved_bound_search_depth;
            self.bound_hit_in_progress = saved_bound_hit_in_progress;
            self.prewarming_bounds = saved_prewarming_bounds;
            if let Some(saved) = saved_order_contradiction {
                self.order_contradiction = saved;
            }
            if let Some(saved) = saved_fact_relations {
                self.fact_relations = saved;
            }
            if let Some(saved) = saved_integer_relation_facts {
                self.integer_relation_facts = saved;
            }
            self.math_equality_diffs = saved_math_equality_diffs;
            self.math_composed_orders = saved_math_composed_orders;
            self.active_equal_term_limits = saved_active_equal_term_limits;
            self.active_equal_term_limit_len = saved_active_equal_term_limit_len;
            if let Some(saved) = saved_order_graph {
                self.order_graph = saved;
            }
            self.contradiction_result = saved_contradiction_result;
            self.speculative_no_contradiction = saved_speculative_no_contradiction;
            if let Some(saved) = saved_linear_system {
                self.linear_system = saved;
            }
            if let Some(saved) = saved_translated_order_facts {
                self.translated_order_facts = saved;
            }
            if let Some(saved) = saved_linear_only_system {
                self.linear_only_system = saved;
            }
            if let Some(saved) = saved_linear_only_equalities {
                self.linear_only_equalities = saved;
            }
            if let Some(saved) = saved_linear_order_premises {
                self.linear_order_premises = saved;
            }
            self.in_transport_at = saved_in_transport_at;
            self.in_landed_denotation = saved_in_landed_denotation;
            self.conjunction_spent_combinations = saved_conjunction_spent;
            self.found_scalar_counterexample = saved_found_ce;
            self.child_counterexample_for_goal = saved_child_ce;
            self.subgoal_case_exhausted =
                saved_subgoal_case_exhausted | child_subgoal_case_exhausted;
            self.initial_active_cuts = saved_initial_active_cuts;
            self.active_goal_hit_mask = saved_active_goal_hit_mask;
            self.active_goal_hit_overflow = saved_active_goal_hit_overflow;
            self.scoped_failed_live = saved_scoped_failed_live;
            self.slack_search = saved_slack_search;
            self.subgoal_landing_truncated =
                saved_subgoal_landing_truncated | child_landing_truncated;
            self.branch = saved_branch;
            self.step_limit = saved_step_limit;
            self.has_implications = saved_has_implications;

            if proof.is_err()
                && self.contradiction_result.is_none()
                && matches!(child_contradiction_result, Some(None))
                && !child_steps_exhausted
                && !child_landing_truncated
                && !had_new_defs
            {
                self.contradiction_result = Some(None);
            }
            return (proof, found_ce);
        }
        let mut child_assumptions = self.assumptions.borrowed_for_child();
        child_assumptions.local.resize(
            child_assumptions.local.len() + child_assumptions.scoped_depth,
            std::borrow::Cow::Borrowed(&TRUTH),
        );
        child_assumptions.scoped_depth = 0;
        for &premise in premises {
            child_assumptions
                .local
                .push(std::borrow::Cow::Borrowed(premise));
        }
        let (
            proof,
            found_ce,
            child_equations_len,
            child_contradiction_result,
            child_steps_exhausted,
            child_landing_truncated,
            child_case_exhausted,
            child_subgoal_case_exhausted,
            child_remaining_cases,
            child_remaining_steps,
            returned_active_cuts,
            returned_width_binders,
        ) = {
            let mut branch = Prover::prepare(
                self.context,
                child_assumptions,
                self.axioms,
                self.values,
                self.activity,
                Some((
                    &self.facts,
                    &self.normalized_premises,
                    self.definitions.family(),
                )),
            );
            branch.speculative_step_limit = self.speculative_step_limit;
            branch.mode = self.mode;
            branch.case_split = self.case_split;
            branch.refuting = self.refuting;
            branch.data_subjects = self.data_subjects;
            branch.remaining_case_combinations = self.remaining_case_combinations;
            branch.case_combinations_exhausted = self.case_combinations_exhausted;
            branch.remaining_steps = self.remaining_steps;
            branch.steps_exhausted = self.steps_exhausted;
            branch.advisory_seed_subjects = self.advisory_seed_subjects.clone();
            branch.interior_sum_search = self.interior_sum_search;
            branch.landing_depth = self.landing_depth;
            branch.in_landed_transport = self.in_landed_transport;
            branch.width_binders = std::mem::take(&mut self.width_binders);
            branch.active_cuts = std::mem::take(&mut self.active_cuts);
            branch.initial_active_cuts = branch.active_cuts.len();
            let proof = branch.prove(goal);
            let returned_active_cuts = std::mem::take(&mut branch.active_cuts);
            let returned_width_binders = std::mem::take(&mut branch.width_binders);
            let returned_contradiction = branch.contradiction_result.take();
            let outcome = (
                proof,
                branch.found_scalar_counterexample,
                branch.equations.len(),
                returned_contradiction,
                branch.steps_exhausted,
                branch.subgoal_landing_truncated,
                branch.case_combinations_exhausted,
                branch.subgoal_case_exhausted,
                branch.remaining_case_combinations,
                branch.remaining_steps,
                returned_active_cuts,
                returned_width_binders,
            );
            branch.recycle_scratch();
            outcome
        };
        self.active_cuts = returned_active_cuts;
        self.width_binders = returned_width_binders;
        self.remaining_case_combinations = child_remaining_cases;
        self.case_combinations_exhausted = child_case_exhausted;
        self.subgoal_case_exhausted |= child_subgoal_case_exhausted;
        self.subgoal_landing_truncated |= child_landing_truncated;
        self.remaining_steps = child_remaining_steps;
        self.steps_exhausted = child_steps_exhausted;
        if proof.is_err()
            && self.contradiction_result.is_none()
            && matches!(child_contradiction_result, Some(None))
            && !child_steps_exhausted
            && !child_landing_truncated
            && child_equations_len == self.equations.len()
        {
            self.contradiction_result = Some(None);
        }
        (proof, found_ce)
    }

    /// `goal` from an alternative that contradicts what is known: chained
    /// with the opposite order it gives a closed false relation, which
    /// `ex_falso` turns into `goal`.
    pub(in crate::proofs::prove) fn refute(
        &mut self,
        relation: &Proposition,
        evidence: impl FnOnce(&[Fact], &mut ProofSearchActivity) -> Option<ProofNode>,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if let Some((strict, left, right)) = order_with_closed_endpoint(relation) {
            let (left, right) = (left.clone(), right.clone());
            let opposite = if strict {
                Proposition::LessOrEqual(right.clone(), left.clone())
            } else {
                Proposition::LessThan(right.clone(), left.clone())
            };
            let opposite = self.prove_direct_subgoal(&opposite).ok()?;
            // A failed opposite search cannot use the local proof tree. Build
            // it only here, from the same facts and with the same conclusion.
            let local = evidence(&self.facts, self.activity)?;
            let false_relation = if left.integer_value().is_some() {
                chain(local, opposite).ok()?
            } else {
                chain(opposite, local).ok()?
            };
            return Some(ex_falso(self.at_literals(false_relation)?, goal));
        }
        let (strict, left, right) = math_order_with_closed_endpoint(relation)?;
        let (left, right) = (left.clone(), right.clone());
        let opposite = if strict {
            Proposition::IntegerMathLessOrEqual(right.clone(), left.clone())
        } else {
            Proposition::IntegerMathLessThan(right.clone(), left.clone())
        };
        let opposite = self.prove_direct_subgoal(&opposite).ok()?;
        let local = evidence(&self.facts, self.activity)?;
        let false_relation = if matches!(left, IntegerMathTerm::IntegerLiteral(_)) {
            chain_math(local, opposite)?
        } else {
            chain_math(opposite, local)?
        };
        let negation = self.closed(Proposition::Implication {
            premise: Box::new(false_relation.conclusion.clone()),
            conclusion: Box::new(Proposition::Falsehood),
        })?;
        let absurd = node(
            Proposition::Falsehood,
            ProofRule::ImplicationElimination {
                implication: Arc::new(negation),
                premise: Arc::new(false_relation),
            },
        );
        Some(ex_falso(absurd, goal))
    }

    /// `relation` restated so that both its endpoints are plain literals.
    ///
    /// `refute` chains through any endpoint that has a value, and a closed
    /// term such as `(21 <<% 1) >>% 1` has one, but the kernel's denotation
    /// calls a relation `Falsehood` only between plain literals
    /// (`closed_integer_relation`). Chained as it stood, `T < T` reached
    /// `ex_falso` undecided and the kernel refused the proof evidence
    /// (`RuleConclusionMismatch("predicate denotation")`), which blocked
    /// programs whose untaken arm calls a crashing state. Each closed endpoint
    /// gains one closed step to its value, as `literal_endpoint` does, so the
    /// relation becomes `21 < 21`, which the kernel does decide.
    pub(in crate::proofs::prove) fn at_literals(&self, relation: ProofNode) -> Option<ProofNode> {
        let (_, left, right) = order(&relation.conclusion)?;
        let (left, right) = (left.clone(), right.clone());
        let plain = |term: &ScalarTerm| {
            let (integer, value) = term.integer_value()?;
            ScalarTerm::integer(integer, value).ok()
        };
        let mut relation = relation;
        if !matches!(left, semantic_vocabulary::scalar_integer_literal!()) {
            let value = plain(&left)?;
            relation = chain(
                self.closed(Proposition::LessOrEqual(value, left))?,
                relation,
            )
            .ok()?;
        }
        if !matches!(right, semantic_vocabulary::scalar_integer_literal!()) {
            let value = plain(&right)?;
            relation = chain(
                relation,
                self.closed(Proposition::LessOrEqual(right, value))?,
            )
            .ok()?;
        }
        Some(relation)
    }

    /// `premise => conclusion`: the kernel adds the premise as the next
    /// assumption and checks the conclusion under it, as it does a split
    /// alternative. When the premise already contradicts known bounds (for
    /// example, the non-ASCII lead-byte guards of a fixed-array UTF-8 clause
    /// under `AsciiOnly`), refute it in place instead of cloning every fact in
    /// `prove_under`.
    pub(in crate::proofs::prove) fn implication(
        &mut self,
        premise: &Proposition,
        conclusion: &Proposition,
        goal: &Proposition,
    ) -> Result<ProofNode, Unproven> {
        let body = match self
            .equality_from_zero_xor(premise, conclusion)
            .or_else(|| self.refute_branch_assumption(premise, conclusion))
        {
            Some(contradiction) => contradiction,
            None if self.refuting => return Err("nested refutation"),
            None => self.prove_under(premise, conclusion)?,
        };
        Ok(node(
            goal.clone(),
            ProofRule::ImplicationIntroduction {
                body: Arc::new(body),
            },
        ))
    }

    fn refute_branch_assumption(
        &mut self,
        premise: &Proposition,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if !can_refute_assumption(premise) {
            return None;
        }
        let assumption_index = self.assumptions.len();
        // The kernel pushes `premise` onto the assumption stack for this
        // disjunction branch or implication introduction, so any nested
        // `ImplicationIntroduction` built while proving `opposite` (such as
        // `restate_integer_relation`) binds its premise one slot deeper than
        // `self.assumptions`. `self.facts` and `self.assumptions.{original,local}`
        // are fixed for this `Prover`, so settled `scoped_bounds` entries remain
        // valid across repeated refutation checks at the same depth.
        let case_split = std::mem::replace(&mut self.case_split, false);
        let refuting = std::mem::replace(&mut self.refuting, true);
        self.assumptions.scoped_depth += 1;
        let mut path = Vec::new();
        let contradiction =
            self.refute_assumption(premise, premise, assumption_index, &mut path, goal);
        self.assumptions.scoped_depth -= 1;
        self.refuting = refuting;
        self.case_split = case_split;
        contradiction
    }

    fn refute_assumption<'p>(
        &mut self,
        root_premise: &'p Proposition,
        premise: &'p Proposition,
        assumption_index: usize,
        path: &mut Vec<(usize, &'p Proposition)>,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let build_assumption = || {
            let mut current = node(
                root_premise.clone(),
                ProofRule::Assumption {
                    index: assumption_index,
                },
            );
            for &(conjunct, part) in path.iter() {
                current = node(
                    part.clone(),
                    ProofRule::ConjunctionElimination {
                        conjunction: Arc::new(current),
                        conjunct,
                    },
                );
            }
            current
        };
        if order_with_closed_endpoint(premise).is_some()
            || math_order_with_closed_endpoint(premise).is_some()
        {
            return self.refute(premise, |_, _| Some(build_assumption()), goal);
        }
        if matches!(
            premise,
            Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
        ) {
            return self.refute_open_order(premise, &build_assumption, goal);
        }
        if is_branch_fact(premise) {
            return self.refute_guard(premise, |_, _| Some(build_assumption()), goal);
        }
        if let Proposition::Implication {
            premise: negated,
            conclusion,
        } = premise
            && matches!(conclusion.as_ref(), Proposition::Falsehood)
        {
            if matches!(negated.as_ref(), Proposition::Falsehood) {
                return None;
            }
            let held = if matches!(negated.as_ref(), Proposition::Truth) {
                Some(primitive(Proposition::Truth, PrimitiveJudgment::Truth))
            } else if let Some(index) = self.exact_fact(negated) {
                Some(self.facts[index].proof(&self.facts))
            } else {
                self.prove_direct_subgoal(negated).ok()
            };
            if let Some(held) = held {
                let absurd = node(
                    Proposition::Falsehood,
                    ProofRule::ImplicationElimination {
                        implication: Arc::new(build_assumption()),
                        premise: Arc::new(held),
                    },
                );
                return Some(ex_falso(absurd, goal));
            }
            return None;
        }
        if let Proposition::Equal(left, right) = premise {
            if left.integer_value().is_some() && right.integer_value().is_some() {
                let negation = self.closed(Proposition::Implication {
                    premise: Box::new(premise.clone()),
                    conclusion: Box::new(Proposition::Falsehood),
                })?;
                let absurd = node(
                    Proposition::Falsehood,
                    ProofRule::ImplicationElimination {
                        implication: Arc::new(negation),
                        premise: Arc::new(build_assumption()),
                    },
                );
                return Some(ex_falso(absurd, goal));
            }
            let (term, literal, flipped) = if right.integer_value().is_some() {
                (left, right, false)
            } else if left.integer_value().is_some() {
                (right, left, true)
            } else {
                return None;
            };
            let (mut try_less, mut try_greater) = (true, true);
            if let Some((integer, literal_value)) = literal.integer_value() {
                if self.refuting {
                    if integer.minimum_value() == Some(literal_value) {
                        try_less = false;
                    }
                    if integer.maximum_value() == Some(literal_value) {
                        try_greater = false;
                    }
                }
                if let ScalarTerm::Value { id, .. } = term {
                    // Check O(1) recorded literal bounds before firing two
                    // `prove_direct_subgoal` searches per disjunction arm.
                    if try_less
                        && let Some(upper_value) = self.recorded_literal(*id, Direction::Upper)
                        && integer.compare(upper_value, literal_value) == Some(Ordering::Less)
                        && let Some(upper_bound) = self.copy_recorded_bound(*id, Direction::Upper)
                        && let Ok(upper_term) = ScalarTerm::integer(integer, upper_value)
                        && let Some(step) =
                            self.closed(Proposition::LessThan(upper_term, literal.clone()))
                        && let Ok(strict) = chain(upper_bound.proof, step)
                    {
                        let eq_proof = if flipped {
                            flip(build_assumption()).ok()?
                        } else {
                            build_assumption()
                        };
                        let false_relation = node(
                            Proposition::LessThan(literal.clone(), literal.clone()),
                            ProofRule::IntegerOrderSubstitution {
                                relation: Arc::new(strict),
                                equality: Arc::new(eq_proof),
                                endpoint: 0,
                            },
                        );
                        return Some(ex_falso(self.at_literals(false_relation)?, goal));
                    }
                    if try_greater
                        && let Some(lower_value) = self.recorded_literal(*id, Direction::Lower)
                        && integer.compare(literal_value, lower_value) == Some(Ordering::Less)
                        && let Some(lower_bound) = self.copy_recorded_bound(*id, Direction::Lower)
                        && let Ok(lower_term) = ScalarTerm::integer(integer, lower_value)
                        && let Some(step) =
                            self.closed(Proposition::LessThan(literal.clone(), lower_term))
                        && let Ok(strict) = chain(step, lower_bound.proof)
                    {
                        let eq_proof = if flipped {
                            flip(build_assumption()).ok()?
                        } else {
                            build_assumption()
                        };
                        let false_relation = node(
                            Proposition::LessThan(literal.clone(), literal.clone()),
                            ProofRule::IntegerOrderSubstitution {
                                relation: Arc::new(strict),
                                equality: Arc::new(eq_proof),
                                endpoint: 1,
                            },
                        );
                        return Some(ex_falso(self.at_literals(false_relation)?, goal));
                    }
                    if let Some(&Some(definition)) = self.definitions.get(*id)
                        && let Proposition::Equal(_, rhs) =
                            self.facts[self.equations[definition]].proposition()
                        && let Some((rhs_integer, rhs_value)) = rhs.integer_value()
                        && rhs_integer == integer
                    {
                        match integer.compare(rhs_value, literal_value) {
                            Some(std::cmp::Ordering::Equal) => {
                                if self.refuting {
                                    return None;
                                }
                            }
                            Some(std::cmp::Ordering::Less) => try_greater = false,
                            Some(std::cmp::Ordering::Greater) => try_less = false,
                            None => {}
                        }
                    }
                }
            }
            // Also check O(1) exact_fact lookup for `term < literal` or `literal < term`
            // before invoking full `prove_direct_subgoal`.
            let (strict, endpoint) = if try_less
                && let Some(fact_index) =
                    self.exact_fact(&Proposition::LessThan(term.clone(), literal.clone()))
            {
                (self.facts[fact_index].proof(&self.facts), 0)
            } else if try_greater
                && let Some(fact_index) =
                    self.exact_fact(&Proposition::LessThan(literal.clone(), term.clone()))
            {
                (self.facts[fact_index].proof(&self.facts), 1)
            } else if try_less
                && let Ok(proof) =
                    self.prove_direct_subgoal(&Proposition::LessThan(term.clone(), literal.clone()))
            {
                (proof, 0)
            } else if try_greater
                && let Ok(proof) =
                    self.prove_direct_subgoal(&Proposition::LessThan(literal.clone(), term.clone()))
            {
                (proof, 1)
            } else {
                return None;
            };
            let eq_proof = if flipped {
                flip(build_assumption()).ok()?
            } else {
                build_assumption()
            };
            let false_relation = node(
                Proposition::LessThan(literal.clone(), literal.clone()),
                ProofRule::IntegerOrderSubstitution {
                    relation: Arc::new(strict),
                    equality: Arc::new(eq_proof),
                    endpoint,
                },
            );
            return Some(ex_falso(self.at_literals(false_relation)?, goal));
        }
        if let Proposition::Conjunction(parts) = premise {
            for (conjunct, part) in parts.iter().enumerate() {
                if !can_refute_assumption(part) {
                    continue;
                }
                path.push((conjunct, part));
                let contradiction =
                    self.refute_assumption(root_premise, part, assumption_index, path, goal);
                path.pop();
                if let Some(contradiction) = contradiction {
                    return Some(contradiction);
                }
            }
        }
        None
    }
    /// Refutes an open integer order assumption (`a < b` when `b <= a` is
    /// already known, or `a <= b` when `b < a` is already known) in place using
    /// only exact-fact lookup and the cached premise order graph.
    fn refute_open_order<F: Fn() -> ProofNode>(
        &mut self,
        premise: &Proposition,
        build_assumption: &F,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        match premise {
            Proposition::LessThan(left, right) => {
                let opposite_le = Proposition::LessOrEqual(right.clone(), left.clone());
                let opposite = if let Some(fact_index) = self.exact_fact(&opposite_le) {
                    self.facts[fact_index].proof(&self.facts)
                } else if let Some(fact_index) =
                    self.exact_fact(&Proposition::LessThan(right.clone(), left.clone()))
                {
                    self.facts[fact_index].proof(&self.facts)
                } else if let Some(fact_index) =
                    self.exact_fact(&Proposition::Equal(left.clone(), right.clone()))
                {
                    weaken(flip(self.facts[fact_index].proof(&self.facts)).ok()?).ok()?
                } else if let Some(fact_index) =
                    self.exact_fact(&Proposition::Equal(right.clone(), left.clone()))
                {
                    weaken(self.facts[fact_index].proof(&self.facts)).ok()?
                } else if !self.floor_only() {
                    self.linear_order(&opposite_le)?
                } else {
                    return None;
                };
                let false_scalar = chain(build_assumption(), opposite).ok()?;
                let lifted =
                    proof_admission::lift_fixed_integer_relation(&false_scalar.conclusion)?;
                let false_math = proof_admission::restate_integer_relation(
                    lifted,
                    false_scalar,
                    self.assumptions.len(),
                );
                let negation = self.closed(Proposition::Implication {
                    premise: Box::new(false_math.conclusion.clone()),
                    conclusion: Box::new(Proposition::Falsehood),
                })?;
                let absurd = node(
                    Proposition::Falsehood,
                    ProofRule::ImplicationElimination {
                        implication: Arc::new(negation),
                        premise: Arc::new(false_math),
                    },
                );
                Some(ex_falso(absurd, goal))
            }
            Proposition::LessOrEqual(left, right) => {
                let opposite_lt = Proposition::LessThan(right.clone(), left.clone());
                let opposite = if let Some(fact_index) = self.exact_fact(&opposite_lt) {
                    self.facts[fact_index].proof(&self.facts)
                } else if !self.floor_only() {
                    self.linear_order(&opposite_lt)?
                } else {
                    return None;
                };
                let false_scalar = chain(opposite, build_assumption()).ok()?;
                let lifted =
                    proof_admission::lift_fixed_integer_relation(&false_scalar.conclusion)?;
                let false_math = proof_admission::restate_integer_relation(
                    lifted,
                    false_scalar,
                    self.assumptions.len(),
                );
                let negation = self.closed(Proposition::Implication {
                    premise: Box::new(false_math.conclusion.clone()),
                    conclusion: Box::new(Proposition::Falsehood),
                })?;
                let absurd = node(
                    Proposition::Falsehood,
                    ProofRule::ImplicationElimination {
                        implication: Arc::new(negation),
                        premise: Arc::new(false_math),
                    },
                );
                Some(ex_falso(absurd, goal))
            }
            Proposition::IntegerMathLessThan(left, right) => {
                let opposite_le = Proposition::IntegerMathLessOrEqual(right.clone(), left.clone());
                let opposite = if let Some(fact_index) = self.exact_fact(&opposite_le) {
                    self.facts[fact_index].proof(&self.facts)
                } else if let Some(fact_index) = self.exact_fact(&Proposition::IntegerMathLessThan(
                    right.clone(),
                    left.clone(),
                )) {
                    self.facts[fact_index].proof(&self.facts)
                } else if !self.floor_only() {
                    self.linear_order(&opposite_le)?
                } else {
                    return None;
                };
                let false_math = chain_math(build_assumption(), opposite)?;
                let negation = self.closed(Proposition::Implication {
                    premise: Box::new(false_math.conclusion.clone()),
                    conclusion: Box::new(Proposition::Falsehood),
                })?;
                let absurd = node(
                    Proposition::Falsehood,
                    ProofRule::ImplicationElimination {
                        implication: Arc::new(negation),
                        premise: Arc::new(false_math),
                    },
                );
                Some(ex_falso(absurd, goal))
            }
            Proposition::IntegerMathLessOrEqual(left, right) => {
                let opposite_lt = Proposition::IntegerMathLessThan(right.clone(), left.clone());
                let opposite = if let Some(fact_index) = self.exact_fact(&opposite_lt) {
                    self.facts[fact_index].proof(&self.facts)
                } else if !self.floor_only() {
                    self.linear_order(&opposite_lt)?
                } else {
                    return None;
                };
                let false_math = chain_math(opposite, build_assumption())?;
                let negation = self.closed(Proposition::Implication {
                    premise: Box::new(false_math.conclusion.clone()),
                    conclusion: Box::new(Proposition::Falsehood),
                })?;
                let absurd = node(
                    Proposition::Falsehood,
                    ProofRule::ImplicationElimination {
                        implication: Arc::new(negation),
                        premise: Arc::new(false_math),
                    },
                );
                Some(ex_falso(absurd, goal))
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::IntegerMathEqual(..)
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
            | Proposition::ModelSpecificWritten { .. } => None,
        }
    }
}

fn can_refute_assumption(premise: &Proposition) -> bool {
    match premise {
        Proposition::Equal(left, right) => {
            left.integer_value().is_some()
                || right.integer_value().is_some()
                || is_branch_fact(premise)
        }
        Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..) => true,
        Proposition::Conjunction(parts) => parts.iter().any(can_refute_assumption),
        Proposition::Implication {
            premise: negated,
            conclusion,
        } if matches!(conclusion.as_ref(), Proposition::Falsehood)
            && !matches!(negated.as_ref(), Proposition::Falsehood) =>
        {
            true
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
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
        | Proposition::ModelSpecificWritten { .. } => {
            order_with_closed_endpoint(premise).is_some()
                || math_order_with_closed_endpoint(premise).is_some()
        }
    }
}

fn proposition_has_cpu_feature(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::CpuSupports(_) => true,
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            parts.iter().any(proposition_has_cpu_feature)
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => proposition_has_cpu_feature(premise) || proposition_has_cpu_feature(conclusion),
        Proposition::IsMere(inner)
        | Proposition::Squash(inner)
        | Proposition::Boxed(inner)
        | Proposition::Universal { body: inner, .. } => proposition_has_cpu_feature(inner),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => false,
    }
}

#[cfg(test)]
mod bit_parallel_splitting_tests {
    use super::*;

    #[test]
    fn inline_value_bits_word_parallel_intersection_and_heap_spill() {
        let vid = |raw: u64| ValueId::new(raw).expect("non-zero ValueId");
        // Inline path (<= 1024 values): zero heap spill.
        let mut left = InlineValueBits::new(100, 256);
        let mut right = InlineValueBits::new(100, 256);
        assert!(matches!(left.storage, ValueBitsStorage::Inline(_)));
        assert!(left.insert(vid(100)));
        assert!(!left.insert(vid(100)));
        assert!(left.insert(vid(355)));
        assert!(right.insert(vid(200)));
        assert!(!left.intersects(&right));
        assert!(right.insert(vid(355)));
        assert!(left.intersects(&right));
        assert!(left.contains(vid(100)));
        assert!(!left.contains(vid(200)));
        // Out-of-range fallback stays sound.
        assert!(left.insert(vid(9999)));
        assert!(left.contains(vid(9999)));
        left.clear();
        assert!(!left.contains(vid(100)));
        assert!(!left.contains(vid(9999)));
        assert!(!left.intersects(&right));

        // Heap-spill path (> 1024 values, no fixed cap).
        let mut wide_a = InlineValueBits::new(10, 1400);
        let mut wide_b = InlineValueBits::new(10, 1400);
        assert!(matches!(wide_a.storage, ValueBitsStorage::Heap(_)));
        assert!(wide_a.insert(vid(1190)));
        assert!(wide_b.insert(vid(1189)));
        assert!(!wide_a.intersects(&wide_b));
        assert!(wide_b.insert(vid(1190)));
        assert!(wide_a.intersects(&wide_b));
    }
}

#[test]
fn subject_coverage_and_unit_invalidation_follow_the_changed_values() {
    let integer = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8).unwrap();
    let scalar = ScalarType::Integer(integer);
    let (values, context) = crate::proofs::prove::tests::parameter_fixture(scalar, 3);
    let term = |index| ScalarTerm::value(ValueId::new(index).unwrap(), scalar);
    let literal = |number| ScalarTerm::integer(integer, IntegerValue::Unsigned(number)).unwrap();
    let choice = |index| {
        Proposition::Disjunction(
            (1..=2)
                .map(|number| Proposition::Equal(term(index), literal(number)))
                .collect(),
        )
    };
    let wide = Proposition::Disjunction(
        (1..=3)
            .map(|number| {
                Proposition::Conjunction(vec![
                    Proposition::Equal(term(1), literal(number)),
                    Proposition::Equal(term(2), literal(number + 1)),
                ])
            })
            .collect(),
    );
    let assumptions = [
        choice(1),
        wide,
        choice(3),
        Proposition::LessThan(term(2), literal(4)),
    ];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    for (goal, expected) in [
        (Proposition::LessThan(term(1), term(2)), 1),
        (Proposition::LessThan(term(1), literal(3)), 0),
    ] {
        let Some(SplitSelection::Branch(index, _)) = prover.split_candidate(&goal, false) else {
            panic!("expected a live split")
        };
        assert_eq!(prover.facts[index].proposition(), &assumptions[expected]);
    }
    prover.inherit_unit_state(&[2, 2, 2], 3);
    assert_eq!(prover.unit_disjunction_state, [2, 0, 2]);
}
