use super::super::*;

/// Hash only terms whose existing derived hash cannot recurse. Proposition's
/// logical traversal is iterative, but scalar and mathematical terms still
/// derive recursive Hash. Other forms keep exact equality in one fallback
/// bucket. Equal propositions always make the same eligibility choice.
pub(in crate::proofs::prove) fn exact_fact_hash_eligible(proposition: &Proposition) -> bool {
    let leaf = |term: &ScalarTerm| {
        matches!(
            term,
            ScalarTerm::Value { .. }
                | semantic_vocabulary::scalar_integer_literal!()
                | ScalarTerm::Boolean(_)
                | ScalarTerm::IeeeFloatLiteral(_)
        )
    };
    match proposition {
        Proposition::Truth | Proposition::Falsehood => true,
        Proposition::Equal(left, right)
        | Proposition::LessThan(left, right)
        | Proposition::LessOrEqual(left, right) => leaf(left) && leaf(right),
        _ => false,
    }
}

/// Match an implication by its conclusion before attempting to prove its
/// premise. Simple comparisons get their own keys. Other conclusions share
/// a bucket with predicates of the same kind. Exact matching still decides
/// which rows to try, in the order the premises supplied them.
pub(in crate::proofs::prove) struct ImplicationConclusions {
    pub(in crate::proofs::prove) hash_builder: CandidateHash,
    pub(in crate::proofs::prove) positions: Vec<(u64, usize)>,
}

impl ImplicationConclusions {
    pub(in crate::proofs::prove) fn new(facts: &[Fact]) -> Self {
        let mut index = Self {
            hash_builder: CandidateHash::default(),
            positions: Vec::new(),
        };
        for (ordinal, fact) in facts.iter().enumerate() {
            if let Proposition::Implication { conclusion, .. } = fact.proposition() {
                index.positions.push((index.key(conclusion), ordinal));
            }
        }
        if index.positions.len() > 1 {
            index.positions.sort_unstable();
        }
        index
    }

    pub(in crate::proofs::prove) fn key(&self, proposition: &Proposition) -> u64 {
        let endpoints = if exact_fact_hash_eligible(proposition) {
            match proposition {
                Proposition::Equal(left, right) => {
                    // Equality matches in either order. Only the matching
                    // rule below can decide whether the terms are equal.
                    let mut keys = [
                        self.hash_builder.hash_one(left),
                        self.hash_builder.hash_one(right),
                    ];
                    keys.sort_unstable();
                    Some(keys)
                }
                _ => Some([self.hash_builder.hash_one(proposition), 0]),
            }
        } else {
            None
        };
        self.hash_builder
            .hash_one((std::mem::discriminant(proposition), endpoints))
    }

    pub(in crate::proofs::prove) fn candidates(
        &self,
        goal: &Proposition,
    ) -> std::ops::Range<usize> {
        if self.positions.is_empty() {
            return 0..0;
        }
        let key = self.key(goal);
        let start = self.positions.partition_point(|&(stored, _)| stored < key);
        let len = self.positions[start..]
            .iter()
            .take_while(|&&(stored, _)| stored == key)
            .count();
        start..start + len
    }
}

/// Find an equal fact without scanning unrelated predicates for every goal.
/// Facts are immutable after Known finishes; each prover owns its own index.
/// Hashes only choose candidates: existing equality decides them, in original
/// ordinal order even when hashes collide. Store no cloned propositions or
/// answers that could cross a branch's premise context.
pub(in crate::proofs::prove) struct ExactFacts<S = CandidateHash> {
    pub(in crate::proofs::prove) hash_builder: S,
    pub(in crate::proofs::prove) positions: Vec<(Option<u64>, usize)>,
}

impl ExactFacts {
    pub(in crate::proofs::prove) fn new(facts: &[Fact]) -> Self {
        Self::with_hasher(facts, CandidateHash::default())
    }
}

impl<S: BuildHasher> ExactFacts<S> {
    pub(in crate::proofs::prove) fn with_hasher(facts: &[Fact], hash_builder: S) -> Self {
        let mut result = Self {
            hash_builder,
            positions: Vec::with_capacity(facts.len()),
        };
        for (ordinal, fact) in facts.iter().enumerate() {
            let key = result.key(fact.proposition());
            result.positions.push((key, ordinal));
        }
        // Both keys are primitive integers; never order a recursive proposition.
        if result.positions.len() > 1 {
            result.positions.sort_unstable();
        }
        result
    }

    pub(in crate::proofs::prove) fn key(&self, proposition: &Proposition) -> Option<u64> {
        if exact_fact_hash_eligible(proposition) {
            Some(self.hash_builder.hash_one(proposition))
        } else {
            None
        }
    }

    pub(in crate::proofs::prove) fn find(
        &self,
        facts: &[Fact],
        goal: &Proposition,
        activity: &mut ProofSearchActivity,
    ) -> Option<usize> {
        let key = self.key(goal);
        let start = match key {
            None => 0,
            Some(_) => self.positions.partition_point(|(stored, _)| *stored < key),
        };
        #[cfg(test)]
        let mut comparisons = 0usize;
        let found = self.positions[start..]
            .iter()
            .take_while(|(stored, _)| *stored == key)
            .find_map(|&(_, ordinal)| {
                #[cfg(test)]
                {
                    comparisons = comparisons.saturating_add(1);
                }
                (facts[ordinal].proposition() == goal).then_some(ordinal)
            });
        #[cfg(test)]
        {
            let work = &mut activity.exact_fact_work;
            work.lookups = work.lookups.saturating_add(1);
            work.comparisons = work.comparisons.saturating_add(comparisons);
            if found.is_none() {
                work.misses = work.misses.saturating_add(1);
                work.miss_comparisons = work.miss_comparisons.saturating_add(comparisons);
            }
            if key.is_none() {
                work.fallback_lookups = work.fallback_lookups.saturating_add(1);
                work.fallback_comparisons = work.fallback_comparisons.saturating_add(comparisons);
                if found.is_none() {
                    work.fallback_misses = work.fallback_misses.saturating_add(1);
                    work.fallback_miss_comparisons =
                        work.fallback_miss_comparisons.saturating_add(comparisons);
                }
            }
        }
        #[cfg(not(test))]
        let _ = activity;
        found
    }
}

#[cfg(test)]
#[derive(Debug, Default)]
pub(in crate::proofs::prove) struct ExactFactWork {
    pub(in crate::proofs::prove) prepared_facts: usize,
    pub(in crate::proofs::prove) prepared_fallback_facts: usize,
    pub(in crate::proofs::prove) lookups: usize,
    pub(in crate::proofs::prove) comparisons: usize,
    pub(in crate::proofs::prove) misses: usize,
    pub(in crate::proofs::prove) miss_comparisons: usize,
    pub(in crate::proofs::prove) fallback_lookups: usize,
    pub(in crate::proofs::prove) fallback_comparisons: usize,
    pub(in crate::proofs::prove) fallback_misses: usize,
    pub(in crate::proofs::prove) fallback_miss_comparisons: usize,
}

#[cfg(test)]
impl ExactFactWork {
    pub(in crate::proofs::prove) fn merge(&mut self, other: Self) {
        self.prepared_facts = self.prepared_facts.saturating_add(other.prepared_facts);
        self.prepared_fallback_facts = self
            .prepared_fallback_facts
            .saturating_add(other.prepared_fallback_facts);
        self.lookups = self.lookups.saturating_add(other.lookups);
        self.comparisons = self.comparisons.saturating_add(other.comparisons);
        self.misses = self.misses.saturating_add(other.misses);
        self.miss_comparisons = self.miss_comparisons.saturating_add(other.miss_comparisons);
        self.fallback_lookups = self.fallback_lookups.saturating_add(other.fallback_lookups);
        self.fallback_comparisons = self
            .fallback_comparisons
            .saturating_add(other.fallback_comparisons);
        self.fallback_misses = self.fallback_misses.saturating_add(other.fallback_misses);
        self.fallback_miss_comparisons = self
            .fallback_miss_comparisons
            .saturating_add(other.fallback_miss_comparisons);
    }
}

/// Bound construction needs a fact naming the queried value. Keep its original
/// ordinal so both passes retain their first proof when endpoints tie. Other
/// searches, including contradiction, still read the complete fact context.
pub(in crate::proofs::prove) struct BoundFacts {
    pub(in crate::proofs::prove) has_mixed_or_shifted_order: bool,
    pub(in crate::proofs::prove) by_value: ValueRows<Vec<usize>>,
    pub(in crate::proofs::prove) disjunctions_by_value: ValueRows<Vec<usize>>,
    pub(in crate::proofs::prove) fallback: Vec<usize>,
}

#[derive(Default)]
pub(in crate::proofs::prove) struct BoundFactCursor {
    pub(in crate::proofs::prove) value_position: usize,
    pub(in crate::proofs::prove) fallback_position: usize,
}

impl BoundFacts {
    pub(in crate::proofs::prove) fn new(
        facts: &[Fact],
        declarations: &ValueRows<Option<usize>>,
    ) -> Self {
        let mut result = Self {
            has_mixed_or_shifted_order: false,
            by_value: declarations.like(Vec::new()),
            disjunctions_by_value: declarations.like(Vec::new()),
            fallback: Vec::new(),
        };
        for (index, fact) in facts.iter().enumerate() {
            if let Proposition::Disjunction(arms) = fact.proposition()
                && !arms.is_empty()
                && arms.len() <= 64
            {
                for value in unanimous_disjunction_bound_values(arms) {
                    if let Some(indices) = result.disjunctions_by_value.get_mut(value)
                        && indices.last() != Some(&index)
                    {
                        indices.push(index);
                    }
                }
                continue;
            }
            // Bound construction and order chains use these comparisons.
            // Contradictions and other disjunctions keep their own searches.
            if !matches!(
                fact.proposition(),
                Proposition::LessOrEqual(..)
                    | Proposition::LessThan(..)
                    | Proposition::Equal(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IntegerMathLessThan(..)
            ) {
                continue;
            }
            result.has_mixed_or_shifted_order |= match fact.proposition() {
                Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..) => true,
                Proposition::Equal(l, r)
                | Proposition::LessThan(l, r)
                | Proposition::LessOrEqual(l, r) => {
                    [l, r]
                        .into_iter()
                        .all(|t| t.scalar_type().as_integer().is_some())
                        && [l, r]
                            .into_iter()
                            .any(|t| !matches!(t, ScalarTerm::Value { .. }))
                }
                _ => false,
            };
            let complete = fact.proposition().visit_value_ids(|value| {
                if let Some(indices) = result.by_value.get_mut(value)
                    && indices.last() != Some(&index)
                {
                    indices.push(index);
                }
            });
            if !complete {
                // Opaque terms need the ordinary matcher even when the
                // visitor exposed no subject. Partial visits may also have
                // indexed this fact; the ordinal merge removes that duplicate.
                result.fallback.push(index);
            }
        }
        result
    }

    pub(in crate::proofs::prove) fn disjunctions(&self, value: ValueId) -> &[usize] {
        self.disjunctions_by_value
            .get(value)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub(in crate::proofs::prove) fn next(
        &self,
        value: ValueId,
        cursor: &mut BoundFactCursor,
    ) -> Option<usize> {
        let local = self
            .by_value
            .get(value)
            .and_then(|indices| indices.get(cursor.value_position))
            .copied();
        let fallback = self.fallback.get(cursor.fallback_position).copied();
        match (local, fallback) {
            (Some(local), Some(fallback)) => {
                if local <= fallback {
                    cursor.value_position += 1;
                }
                if fallback <= local {
                    cursor.fallback_position += 1;
                }
                Some(local.min(fallback))
            }
            (Some(index), None) => {
                cursor.value_position += 1;
                Some(index)
            }
            (None, Some(index)) => {
                cursor.fallback_position += 1;
                Some(index)
            }
            (None, None) => None,
        }
    }
}

fn direct_scalar_bound_value(proposition: &Proposition) -> Option<(ValueId, bool, bool)> {
    let is_literal = |term: &ScalarTerm| BoundLiteral::from_scalar(term).is_some();
    match proposition {
        Proposition::Equal(ScalarTerm::Value { id, scalar_type }, other)
        | Proposition::Equal(other, ScalarTerm::Value { id, scalar_type })
            if scalar_type.as_integer().is_some() && is_literal(other) =>
        {
            Some((*id, true, true))
        }
        Proposition::LessOrEqual(ScalarTerm::Value { id, scalar_type }, other)
        | Proposition::LessThan(ScalarTerm::Value { id, scalar_type }, other)
            if scalar_type.as_integer().is_some() && is_literal(other) =>
        {
            Some((*id, false, true))
        }
        Proposition::LessOrEqual(other, ScalarTerm::Value { id, scalar_type })
        | Proposition::LessThan(other, ScalarTerm::Value { id, scalar_type })
            if scalar_type.as_integer().is_some() && is_literal(other) =>
        {
            Some((*id, true, false))
        }
        _ => None,
    }
}

fn arm_direct_bound_directions<'a>(
    arm: &'a Proposition,
    target: ValueId,
    stack: &mut Vec<&'a Proposition>,
) -> (bool, bool) {
    if !matches!(arm, Proposition::Conjunction(_)) {
        return match direct_scalar_bound_value(arm) {
            Some((id, lower, upper)) if id == target => (lower, upper),
            _ => (false, false),
        };
    }
    let (mut has_lower, mut has_upper) = (false, false);
    stack.clear();
    stack.push(arm);
    while let Some(current) = stack.pop() {
        match current {
            Proposition::Conjunction(parts) => stack.extend(parts.iter()),
            _ => {
                if let Some((id, lower, upper)) = direct_scalar_bound_value(current)
                    && id == target
                {
                    has_lower |= lower;
                    has_upper |= upper;
                    if has_lower && has_upper {
                        return (true, true);
                    }
                }
            }
        }
    }
    (has_lower, has_upper)
}

fn unanimous_disjunction_bound_values(arms: &[Proposition]) -> Vec<ValueId> {
    let mut candidates = Vec::new();
    let mut stack = Vec::new();
    match &arms[0] {
        Proposition::Conjunction(parts) => {
            stack.extend(parts.iter());
            while let Some(current) = stack.pop() {
                match current {
                    Proposition::Conjunction(nested) => stack.extend(nested.iter()),
                    _ => {
                        if let Some((id, _, _)) = direct_scalar_bound_value(current)
                            && !candidates.contains(&id)
                        {
                            candidates.push(id);
                        }
                    }
                }
            }
        }
        arm => {
            if let Some((id, _, _)) = direct_scalar_bound_value(arm) {
                candidates.push(id);
            }
        }
    }
    if candidates.is_empty() {
        return candidates;
    }
    candidates.retain(|&id| {
        let (mut all_lower, mut all_upper) = (true, true);
        for arm in arms {
            let (lower, upper) = arm_direct_bound_directions(arm, id, &mut stack);
            all_lower &= lower;
            all_upper &= upper;
            if !all_lower && !all_upper {
                return false;
            }
        }
        true
    });
    candidates
}

/// Searches started during one explicit proof invocation. Callers retain the
/// activity across proof evidence reuse to detect any additional search.
#[derive(Debug, Default)]
pub struct ProofSearchActivity {
    pub(in crate::proofs::prove) mode: crate::AutomaticDischargeMode,
    pub(crate) index_expansion_terms: Option<usize>,
    #[cfg(test)]
    pub(in crate::proofs::prove) normalization_checks: usize,
    pub(in crate::proofs::prove) started: usize,
    /// Steps spent by goals whose search ran out of budget
    /// (`EXHAUSTED_SCOPE_ALLOWANCE`).
    pub(in crate::proofs::prove) exhausted_steps: usize,
    /// Active recursive proof-search frames on the current OS stack segment.
    pub(in crate::proofs::prove) stack_depth: u16,
    /// Whether the current OS stack segment is a freshly spawned 8 MiB
    /// continuation stack.
    pub(in crate::proofs::prove) on_fresh_stack: bool,
    #[cfg(test)]
    pub(in crate::proofs::prove) sign_queries: usize,
    #[cfg(test)]
    pub(in crate::proofs::prove) contradiction_searches: usize,
    #[cfg(test)]
    pub(in crate::proofs::prove) in_progress_bound_reuses: usize,
    #[cfg(test)]
    pub(in crate::proofs::prove) disjunction_materializations: usize,
    /// Owned proof evidence copies returned by `bound`, excluding scalar-only queries.
    #[cfg(test)]
    pub(in crate::proofs::prove) bound_proof_evidence_copies: usize,
    /// Nodes emitted for the candidate fact, excluding the opposite search.
    #[cfg(test)]
    pub(in crate::proofs::prove) refutation_fact_nodes: usize,
    /// Fact nodes materialized for compound order candidates.
    #[cfg(test)]
    pub(in crate::proofs::prove) compound_order_fact_nodes: usize,
    /// Fact nodes expanded for direct literal-bound candidates.
    #[cfg(test)]
    pub(in crate::proofs::prove) literal_bound_fact_nodes: usize,
    #[cfg(test)]
    pub(in crate::proofs::prove) bound_value_searches: usize,
    #[cfg(test)]
    pub(in crate::proofs::prove) bound_fact_visits: usize,
    #[cfg(test)]
    pub(in crate::proofs::prove) exact_fact_work: ExactFactWork,
    /// Value rows each prepared context allocated (`ValueRows`).
    #[cfg(test)]
    pub(in crate::proofs::prove) value_rows: usize,
}

impl ProofSearchActivity {
    pub fn with_mode(mode: crate::AutomaticDischargeMode) -> Self {
        Self {
            mode,
            ..Self::default()
        }
    }

    pub const fn mode(&self) -> crate::AutomaticDischargeMode {
        self.mode
    }

    pub(crate) fn set_mode(&mut self, mode: crate::AutomaticDischargeMode) {
        self.mode = mode;
    }

    pub const fn index_expansion_terms(&self) -> usize {
        match self.index_expansion_terms {
            Some(limit) => limit,
            None => crate::DEFAULT_PROOF_INDEX_EXPANSION_TERMS,
        }
    }

    pub(crate) fn set_index_expansion_terms(&mut self, limit: usize) {
        self.index_expansion_terms = Some(limit);
    }

    /// True whenever every independent search in a parallel batch sees the same
    /// per-goal step budget: either no goal has exhausted yet (full budget) or
    /// the scope allowance is already spent (reduced budget for all further
    /// goals).
    pub(crate) fn has_constant_search_budget(&self) -> bool {
        self.exhausted_steps == 0 || self.exhausted_steps >= EXHAUSTED_SCOPE_ALLOWANCE
    }

    /// An independent machine or concrete witness inherits the Product's proof
    /// policy and starts its own allowance for goals that exhaust the budget.
    pub(crate) fn independent_scope(&self) -> Self {
        Self {
            mode: self.mode,
            index_expansion_terms: self.index_expansion_terms,
            ..Self::default()
        }
    }

    /// Each result search in an immutable inference batch starts with the
    /// same spent allowance as the serial search it may replace.
    pub(crate) fn continuation(&self) -> Self {
        Self {
            exhausted_steps: self.exhausted_steps,
            ..self.independent_scope()
        }
    }

    /// Count every search that ran. Only a continuation used in serial
    /// order may charge an exhausted goal to the next machine's budget.
    pub(crate) fn record_continuation_work(&mut self, searched: &mut Self) {
        let mut work = std::mem::take(searched);
        searched.exhausted_steps = std::mem::take(&mut work.exhausted_steps);
        searched.mode = work.mode;
        self.merge(work);
    }

    pub(crate) fn finish_continuation(&mut self, searched: Self) -> bool {
        let was_full = self.exhausted_steps < EXHAUSTED_SCOPE_ALLOWANCE;
        self.exhausted_steps = self.exhausted_steps.max(searched.exhausted_steps);
        let is_full = self.exhausted_steps < EXHAUSTED_SCOPE_ALLOWANCE;
        was_full != is_full
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn started(&self) -> usize {
        self.started
    }

    pub(crate) fn merge(&mut self, other: Self) {
        self.started = self.started.saturating_add(other.started);
        self.exhausted_steps = self.exhausted_steps.saturating_add(other.exhausted_steps);
        #[cfg(test)]
        {
            self.sign_queries = self.sign_queries.saturating_add(other.sign_queries);
            self.contradiction_searches = self
                .contradiction_searches
                .saturating_add(other.contradiction_searches);
            self.in_progress_bound_reuses = self
                .in_progress_bound_reuses
                .saturating_add(other.in_progress_bound_reuses);
            self.disjunction_materializations = self
                .disjunction_materializations
                .saturating_add(other.disjunction_materializations);
            self.bound_proof_evidence_copies = self
                .bound_proof_evidence_copies
                .saturating_add(other.bound_proof_evidence_copies);
            self.refutation_fact_nodes = self
                .refutation_fact_nodes
                .saturating_add(other.refutation_fact_nodes);
            self.compound_order_fact_nodes = self
                .compound_order_fact_nodes
                .saturating_add(other.compound_order_fact_nodes);
            self.literal_bound_fact_nodes = self
                .literal_bound_fact_nodes
                .saturating_add(other.literal_bound_fact_nodes);
            self.bound_value_searches = self
                .bound_value_searches
                .saturating_add(other.bound_value_searches);
            self.bound_fact_visits = self
                .bound_fact_visits
                .saturating_add(other.bound_fact_visits);
            self.exact_fact_work.merge(other.exact_fact_work);
            self.value_rows = self.value_rows.saturating_add(other.value_rows);
            self.normalization_checks = self
                .normalization_checks
                .saturating_add(other.normalization_checks);
        }
    }
}

#[derive(Debug)]
pub(in crate::proofs::prove) struct ActiveCut {
    pub(in crate::proofs::prove) proposition: Proposition,
    pub(in crate::proofs::prove) origin: Option<crate::known::DisjunctionOrigin>,
}

#[derive(Clone)]
pub(in crate::proofs::prove) struct Assumptions<'a> {
    pub(in crate::proofs::prove) original: &'a [Proposition],
    pub(in crate::proofs::prove) local: Vec<&'a Proposition>,
    /// Extra kernel assumption slots opened around the current proof node
    /// without preparing a nested `Prover` (such as the active disjunction
    /// branch premise while `branch` attempts direct refutation).
    pub(in crate::proofs::prove) scoped_depth: usize,
}

impl<'source> Assumptions<'source> {
    pub(in crate::proofs::prove) fn len(&self) -> usize {
        self.original.len() + self.local.len() + self.scoped_depth
    }

    pub(in crate::proofs::prove) fn iter(&self) -> impl Iterator<Item = &'source Proposition> + '_ {
        self.original.iter().chain(self.local.iter().copied())
    }
}
