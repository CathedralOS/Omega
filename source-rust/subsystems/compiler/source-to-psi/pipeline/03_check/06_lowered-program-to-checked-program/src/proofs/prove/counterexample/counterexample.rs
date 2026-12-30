// Concrete counterexample search that prunes hopeless proof searches and
// disproves impossible bound candidates. We build a sparse value-to-rule CSR
// (`EquationRuleGraph`) over `counterexample_equations()` so both Horn
// reachability (`propagate_determined`) and concrete value evaluation
// (`propagate_values`) visit only equations watching a newly-resolved value
// instead of rescanning every equation per fixpoint round. Search escalates in
// layers: all-lower/all-upper extremal probes, tightened interval seeds
// (`ranges`) and mixed-corner flips, goal-violating endpoint probes, and
// finally the disjunction-/bitfield-/structural-read-guided solver (`guided`).
// `known_bits` provides separate forward/backward bit-level conflict detection
// for bitwise equalities.

// Scope boundary: a concrete counterexample only stops an unsuccessful proof
// search or filters optional bound candidates; it never supplies proof evidence
// for a contract or an unreachable-arm warning. Every proposed assignment is
// validated strictly against all original assumptions and axioms before being
// accepted, and any uninterpretable top-level premise makes the search decline
// rather than guess.

mod guided;
mod known_bits;
mod ranges;

use std::collections::VecDeque;

use super::*;
use ranges::{Interval, Seed};
use terminal_semantics::inhabitation::{known_predicate_with_literals, known_scalar_literal_with};

/// One concrete scalar execution of a private helper machine: when every
/// formal in `lowered.parameters` receives `arguments[i]`, the helper reaches
/// a normal exit and returns `result`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ResultWitness {
    pub(crate) arguments: Vec<ScalarTerm>,
    pub(crate) result: ScalarTerm,
}

/// One direct call site inside a caller machine whose callee has proved
/// concrete return witnesses.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CallResultWitness {
    pub(crate) result: ValueId,
    pub(crate) actuals: Vec<ValueId>,
    pub(crate) witnesses: Vec<ResultWitness>,
}

fn goal_violating_endpoint(goal: &Proposition) -> Option<(ValueId, ScalarTerm)> {
    let (subject, literal, direction) = match goal {
        Proposition::LessOrEqual(subject @ ScalarTerm::Value { .. }, literal) => {
            (subject, literal, Some(Direction::Lower))
        }
        Proposition::LessOrEqual(literal, subject @ ScalarTerm::Value { .. }) => {
            (subject, literal, Some(Direction::Upper))
        }
        Proposition::LessThan(subject @ ScalarTerm::Value { .. }, literal)
        | Proposition::LessThan(literal, subject @ ScalarTerm::Value { .. }) => {
            (subject, literal, None)
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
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
        | Proposition::ModelSpecificWritten { .. } => return None,
    };
    let ScalarTerm::Value {
        id,
        scalar_type: ScalarType::Integer(integer),
    } = subject
    else {
        return None;
    };
    if subject.scalar_type() != literal.scalar_type() {
        return None;
    }
    let bound = BoundLiteral::from_scalar(literal)?;
    let endpoint = match direction {
        Some(direction) => bound.stepped(*integer, direction)?,
        None => bound,
    };
    Some((*id, endpoint.scalar(*integer)?))
}

fn distinct_scalar_endpoints(scalar_type: ScalarType) -> Option<(ScalarTerm, ScalarTerm)> {
    match scalar_type {
        ScalarType::BooleanBits(_) => Some((ScalarTerm::Boolean(false), ScalarTerm::Boolean(true))),
        ScalarType::Integer(integer) if integer.bits().is_some() => {
            let low = Interval::carrier_endpoint(integer, false)?.scalar(integer)?;
            let high = Interval::carrier_endpoint(integer, true)?.scalar(integer)?;
            (low != high).then_some((low, high))
        }
        ScalarType::Integer(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => None,
    }
}

fn goal_violating_equality_pair(
    goal: &Proposition,
    upper: bool,
) -> Option<[(ValueId, ScalarTerm); 2]> {
    let Proposition::Equal(
        ScalarTerm::Value {
            id: left_id,
            scalar_type: left_type,
        },
        ScalarTerm::Value {
            id: right_id,
            scalar_type: right_type,
        },
    ) = goal
    else {
        return None;
    };
    if left_id == right_id || left_type != right_type {
        return None;
    }
    let (low, high) = distinct_scalar_endpoints(*left_type)?;
    Some(if upper {
        [(*left_id, high), (*right_id, low)]
    } else {
        [(*left_id, low), (*right_id, high)]
    })
}

fn goal_violating_equality_literal(goal: &Proposition) -> Option<(ValueId, ScalarTerm)> {
    let Proposition::Equal(left, right) = goal else {
        return None;
    };
    let (id, scalar_type, literal) = match (left, right) {
        (ScalarTerm::Value { id, scalar_type }, other)
        | (other, ScalarTerm::Value { id, scalar_type })
            if matches!(
                other,
                ScalarTerm::Boolean(_) | semantic_vocabulary::scalar_integer_literal!()
            ) =>
        {
            (*id, *scalar_type, other)
        }
        _ => return None,
    };
    let (low, high) = distinct_scalar_endpoints(scalar_type)?;
    let chosen = if &low != literal { low } else { high };
    Some((id, chosen))
}

fn contains_declaration_identity(proposition: &Proposition) -> bool {
    contains_opaque_atom(proposition, true)
}

fn proposition_contains_opaque_atom(proposition: &Proposition) -> bool {
    contains_opaque_atom(proposition, false)
}

fn contains_opaque_atom(proposition: &Proposition, identities_only: bool) -> bool {
    match proposition {
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::Universal { .. } => false,
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => parts
            .iter()
            .any(|part| contains_opaque_atom(part, identities_only)),
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            contains_opaque_atom(premise, identities_only)
                || contains_opaque_atom(conclusion, identities_only)
        }
        Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::ContentConservation(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => !identities_only,
        Proposition::DeclarationIdentity(_) => true,
    }
}

fn is_uninterpretable_top_level_premise(
    proposition: &Proposition,
    allow_structural_cases: bool,
    allow_inert_opaque: bool,
) -> bool {
    match proposition {
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..) => false,
        Proposition::Disjunction(parts) => {
            allow_inert_opaque && parts.iter().any(proposition_contains_opaque_atom)
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            allow_inert_opaque
                && (proposition_contains_opaque_atom(premise)
                    || proposition_contains_opaque_atom(conclusion))
        }
        Proposition::StructuralCaseMembership { .. } => !allow_structural_cases,
        Proposition::Conjunction(parts) => parts.iter().any(|part| {
            is_uninterpretable_top_level_premise(part, allow_structural_cases, allow_inert_opaque)
        }),
        Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::ContentConservation(_)
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => !allow_inert_opaque,
        Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::Universal { .. } => true,
    }
}

struct DirectedEquationRule {
    subject: ValueId,
    subject_slot: usize,
    fact_index: usize,
    rhs_is_left: bool,
}

/// Prebuilt value-to-rule CSR over `counterexample_equations()` so both
/// `determined` Horn propagation and concrete value evaluation visit only
/// equations watching a newly-resolved value instead of rescanning every
/// equation on every fixpoint round.
pub(super) struct EquationRuleGraph {
    slot_of: ValueRows<usize>, // Dense slot per referenced value; `usize::MAX` means unreferenced.
    slot_count: usize,         // Number of assigned slots (only equation subjects and inputs).
    rules: Vec<DirectedEquationRule>,
    watcher_offsets: Vec<usize>, // CSR prefix sums indexed by `input_slot`, length `slot_count + 1`.
    watcher_rules: Vec<usize>,   // Rule indices watching each `input_slot`.
}

impl EquationRuleGraph {
    fn build(prover: &Prover<'_>) -> Self {
        let mut slot_of = prover.definitions.like(usize::MAX);
        // Only equation subjects and inputs participate in propagation.
        // Slot numbers index the queue and watcher lists, never rule order.
        let mut last_seen_rule = Vec::new();
        let mut slot_for = |id, seen: &mut Vec<usize>| {
            let slot = slot_of.get_mut(id)?;
            if *slot == usize::MAX {
                *slot = seen.len();
                seen.push(usize::MAX);
            }
            Some(*slot)
        };
        let eq_indices = prover.counterexample_equations();
        let mut rules: Vec<DirectedEquationRule> = Vec::with_capacity(eq_indices.len() * 2);
        let mut watch_edges: Vec<(usize, usize)> = Vec::new();

        for &fact_index in eq_indices {
            let Some((left, right)) = prover.facts[fact_index].proposition().as_equal() else {
                continue;
            };
            for (subject, term, rhs_is_left) in [(left, right, false), (right, left, true)] {
                let ScalarTerm::Value { id, .. } = subject else {
                    continue;
                };
                let Some(subject_slot) = slot_for(*id, &mut last_seen_rule) else {
                    continue;
                };
                let rule_index = rules.len();
                rules.push(DirectedEquationRule {
                    subject: *id,
                    subject_slot,
                    fact_index,
                    rhs_is_left,
                });
                if !matches!(
                    term,
                    ScalarTerm::Boolean(_)
                        | semantic_vocabulary::scalar_integer_literal!()
                        | ScalarTerm::IeeeFloatLiteral(_)
                ) {
                    term.visit_value_ids(|input| {
                        if let Some(input_slot) = slot_for(input, &mut last_seen_rule)
                            && last_seen_rule[input_slot] != rule_index
                        {
                            last_seen_rule[input_slot] = rule_index;
                            watch_edges.push((input_slot, rule_index));
                        }
                        true
                    });
                }
            }
        }

        let slot_count = last_seen_rule.len();
        let mut watcher_offsets = vec![0usize; slot_count + 1];
        for &(input_slot, _) in &watch_edges {
            watcher_offsets[input_slot + 1] += 1;
        }
        for slot in 0..slot_count {
            watcher_offsets[slot + 1] += watcher_offsets[slot];
        }
        let mut watcher_rules = vec![0usize; watch_edges.len()];
        for &(input_slot, rule_index) in &watch_edges {
            let write_pos = watcher_offsets[input_slot];
            watcher_rules[write_pos] = rule_index;
            watcher_offsets[input_slot] = write_pos + 1;
        }
        watcher_offsets.copy_within(0..slot_count, 1);
        watcher_offsets[0] = 0;

        Self {
            slot_of,
            slot_count,
            rules,
            watcher_offsets,
            watcher_rules,
        }
    }

    #[inline]
    fn rhs_term<'a>(
        &self,
        prover: &'a Prover<'_>,
        rule: &DirectedEquationRule,
    ) -> Option<&'a ScalarTerm> {
        let (left, right) = prover.facts[rule.fact_index].proposition().as_equal()?;
        Some(if rule.rhs_is_left { left } else { right })
    }

    fn propagate_determined<F: Fn(ValueId) -> bool>(
        &self,
        prover: &Prover<'_>,
        determined: &mut ValueRows<bool>,
        is_unreached: &F,
        allowed_override: Option<ValueId>,
    ) {
        if self.rules.is_empty() {
            return;
        }
        let is_currently_determined = |rows: &ValueRows<bool>, id: ValueId| -> bool {
            (allowed_override == Some(id) || !is_unreached(id))
                && (rows.get(id) == Some(&true)
                    || prover.values.is_scalar_input(id)
                    || prover.values.is_entry_storage_content(id))
        };

        let mut remaining = vec![0usize; self.rules.len()];
        let mut queued = vec![false; self.slot_count];
        let mut queue: VecDeque<usize> = VecDeque::new();
        let mut seen_input_rule = vec![usize::MAX; self.slot_count];

        for (rule_index, rule) in self.rules.iter().enumerate() {
            let subject = rule.subject;
            if (allowed_override != Some(subject) && is_unreached(subject))
                || determined.get(subject) == Some(&true)
            {
                remaining[rule_index] = usize::MAX;
                continue;
            }
            let Some(term) = self.rhs_term(prover, rule) else {
                remaining[rule_index] = usize::MAX;
                continue;
            };
            let mut missing = 0usize;
            let mut blocked = false;
            term.visit_value_ids(|input| {
                if !is_currently_determined(determined, input) {
                    if let Some(&input_slot) = self.slot_of.get(input)
                        && input_slot != usize::MAX
                    {
                        if seen_input_rule[input_slot] != rule_index {
                            seen_input_rule[input_slot] = rule_index;
                            missing += 1;
                        }
                    } else {
                        blocked = true;
                    }
                }
                true
            });
            if blocked {
                remaining[rule_index] = usize::MAX;
            } else if missing == 0 {
                remaining[rule_index] = 0;
                if let Some(slot) = determined.get_mut(subject)
                    && !*slot
                {
                    *slot = true;
                    if !queued[rule.subject_slot] {
                        queued[rule.subject_slot] = true;
                        queue.push_back(rule.subject_slot);
                    }
                }
            } else {
                remaining[rule_index] = missing;
            }
        }

        while let Some(input_slot) = queue.pop_front() {
            for &rule_index in &self.watcher_rules
                [self.watcher_offsets[input_slot]..self.watcher_offsets[input_slot + 1]]
            {
                let unmet = remaining[rule_index];
                if unmet == 0 || unmet == usize::MAX {
                    continue;
                }
                let next_rem = unmet - 1;
                remaining[rule_index] = next_rem;
                if next_rem == 0 {
                    let rule = &self.rules[rule_index];
                    let subject = rule.subject;
                    if (allowed_override != Some(subject) && is_unreached(subject))
                        || determined.get(subject) == Some(&true)
                    {
                        continue;
                    }
                    if let Some(slot) = determined.get_mut(subject) {
                        *slot = true;
                        if !queued[rule.subject_slot] {
                            queued[rule.subject_slot] = true;
                            queue.push_back(rule.subject_slot);
                        }
                    }
                }
            }
        }
    }

    pub(super) fn propagate_values<F: Fn(ValueId) -> Option<ScalarTerm>>(
        &self,
        prover: &Prover<'_>,
        values: &mut ValueRows<Option<ScalarTerm>>,
        extremal: &F,
    ) {
        if self.rules.is_empty() {
            return;
        }
        let mut queue: VecDeque<usize> = VecDeque::new();
        for rule in &self.rules {
            if values.get(rule.subject).and_then(Option::as_ref).is_some() {
                continue;
            }
            let Some(term) = self.rhs_term(prover, rule) else {
                continue;
            };
            let lookup = guided::RowsFallbackLookup {
                rows: values,
                fallback: extremal,
                known_cases: None,
                allow_inert_opaque: false,
            };
            if let Some(calculated) = guided::eval_scalar_fast(term, &lookup)
                && let Some(slot) = values.get_mut(rule.subject)
            {
                *slot = Some(calculated);
                queue.push_back(rule.subject_slot);
            }
        }
        while let Some(input_slot) = queue.pop_front() {
            for &rule_index in &self.watcher_rules
                [self.watcher_offsets[input_slot]..self.watcher_offsets[input_slot + 1]]
            {
                let rule = &self.rules[rule_index];
                if values.get(rule.subject).and_then(Option::as_ref).is_some() {
                    continue;
                }
                let Some(term) = self.rhs_term(prover, rule) else {
                    continue;
                };
                let lookup = guided::RowsFallbackLookup {
                    rows: values,
                    fallback: extremal,
                    known_cases: None,
                    allow_inert_opaque: false,
                };
                if let Some(calculated) = guided::eval_scalar_fast(term, &lookup)
                    && let Some(slot) = values.get_mut(rule.subject)
                {
                    *slot = Some(calculated);
                    queue.push_back(rule.subject_slot);
                }
            }
        }
    }

    fn propagate_values_dense<F: Fn(ValueId) -> Option<ScalarTerm>>(
        &self,
        prover: &Prover<'_>,
        scratch: &mut DenseAssignmentScratch,
        extremal: &F,
    ) {
        if self.rules.is_empty() {
            return;
        }
        scratch.queue.clear();
        for rule in &self.rules {
            if scratch.get_assigned(rule.subject).is_some() {
                continue;
            }
            let Some(term) = self.rhs_term(prover, rule) else {
                continue;
            };
            let lookup = DenseFallbackLookup {
                prover,
                scratch,
                fallback: extremal,
            };
            if let Some(calculated) = guided::eval_scalar_fast(term, &lookup) {
                scratch.set_assigned(prover, rule.subject, calculated);
                scratch.queue.push_back(rule.subject_slot);
            }
        }
        while let Some(input_slot) = scratch.queue.pop_front() {
            for &rule_index in &self.watcher_rules
                [self.watcher_offsets[input_slot]..self.watcher_offsets[input_slot + 1]]
            {
                let rule = &self.rules[rule_index];
                if scratch.get_assigned(rule.subject).is_some() {
                    continue;
                }
                let Some(term) = self.rhs_term(prover, rule) else {
                    continue;
                };
                let lookup = DenseFallbackLookup {
                    prover,
                    scratch,
                    fallback: extremal,
                };
                if let Some(calculated) = guided::eval_scalar_fast(term, &lookup) {
                    scratch.set_assigned(prover, rule.subject, calculated);
                    scratch.queue.push_back(rule.subject_slot);
                }
            }
        }
    }
}

/// O(touched) epoch-stamped sparse assignment scratch reused across all
/// counterexample probes inside a single check. Eliminates per-probe
/// `ValueRows` clones and `VecDeque` allocations without ever allocating
/// O(machine_values) tables: `<= 16` assigned entries live in a flat L1 slice,
/// and `> 16` entries seamlessly promote to a recycled epoch-stamped
/// open-addressed probe table (zero fixed cap).
struct DenseAssignmentScratch {
    entries: Vec<(ValueId, ScalarTerm)>,
    index_epoch: u32,
    index_epochs: Vec<u32>,
    index_slots: Vec<u32>,
    index_built: bool,
    queue: VecDeque<usize>,
}

impl DenseAssignmentScratch {
    #[inline]
    fn new(_prover: &Prover<'_>) -> Self {
        Self {
            entries: Vec::new(),
            index_epoch: 0,
            index_epochs: Vec::new(),
            index_slots: Vec::new(),
            index_built: false,
            queue: VecDeque::new(),
        }
    }

    #[inline]
    fn hash_id(id: ValueId) -> usize {
        (id.get().wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32) as usize
    }

    #[inline]
    fn reset_from_prep(&mut self, prover: &Prover<'_>, prep: &AssignmentPrep) {
        self.entries.clear();
        self.queue.clear();
        self.index_built = false;
        if !self.index_epochs.is_empty() {
            self.index_epoch = self.index_epoch.wrapping_add(1);
            if self.index_epoch == 0 {
                self.index_epochs.fill(0);
                self.index_epoch = 1;
            }
        }
        for (id, literal) in &prep.base_literals {
            self.set_assigned(prover, *id, literal.clone());
        }
    }

    fn build_or_grow_index(&mut self, min_entries: usize) {
        let cap = (min_entries * 2).next_power_of_two().max(64);
        if self.index_slots.len() < cap {
            self.index_slots.resize(cap, 0);
            self.index_epochs.resize(cap, 0);
        }
        self.index_epoch = self.index_epoch.wrapping_add(1);
        if self.index_epoch == 0 {
            self.index_epochs.fill(0);
            self.index_epoch = 1;
        }
        let mask = self.index_slots.len() - 1;
        let epoch = self.index_epoch;
        for (entry_idx, &(id, _)) in self.entries.iter().enumerate() {
            let mut probe = Self::hash_id(id) & mask;
            while self.index_epochs[probe] == epoch {
                probe = (probe + 1) & mask;
            }
            self.index_epochs[probe] = epoch;
            self.index_slots[probe] = entry_idx as u32;
        }
        self.index_built = true;
    }

    #[inline]
    fn find_entry_index(&self, id: ValueId) -> Option<usize> {
        if !self.index_built {
            return self
                .entries
                .iter()
                .position(|(existing, _)| *existing == id);
        }
        let mask = self.index_slots.len() - 1;
        let epoch = self.index_epoch;
        let mut probe = Self::hash_id(id) & mask;
        loop {
            if self.index_epochs[probe] != epoch {
                return None;
            }
            let idx = self.index_slots[probe] as usize;
            if self.entries[idx].0 == id {
                return Some(idx);
            }
            probe = (probe + 1) & mask;
        }
    }

    #[inline]
    fn get_assigned(&self, id: ValueId) -> Option<&ScalarTerm> {
        let idx = self.find_entry_index(id)?;
        Some(&self.entries[idx].1)
    }

    #[inline]
    fn is_in_namespace(&self, prover: &Prover<'_>, id: ValueId) -> bool {
        prover.definitions.get(id).is_some()
    }

    #[inline]
    fn set_assigned(&mut self, prover: &Prover<'_>, id: ValueId, value: ScalarTerm) {
        if let Some(idx) = self.find_entry_index(id) {
            self.entries[idx].1 = value;
            return;
        }
        if prover.definitions.get(id).is_none() {
            return;
        }
        let entry_idx = self.entries.len();
        self.entries.push((id, value));
        if self.index_built {
            if self.entries.len() * 2 > self.index_slots.len() {
                self.build_or_grow_index(self.entries.len());
            } else {
                let mask = self.index_slots.len() - 1;
                let epoch = self.index_epoch;
                let mut probe = Self::hash_id(id) & mask;
                while self.index_epochs[probe] == epoch {
                    probe = (probe + 1) & mask;
                }
                self.index_epochs[probe] = epoch;
                self.index_slots[probe] = entry_idx as u32;
            }
        } else if self.entries.len() > 16 {
            self.build_or_grow_index(self.entries.len());
        }
    }

    #[inline]
    fn set_if_absent(&mut self, prover: &Prover<'_>, id: ValueId, value: ScalarTerm) {
        if self.get_assigned(id).is_none() {
            self.set_assigned(prover, id, value);
        }
    }
}

struct DenseFallbackLookup<'p, 'a, F> {
    prover: &'p Prover<'a>,
    scratch: &'p DenseAssignmentScratch,
    fallback: &'p F,
}

impl<F: Fn(ValueId) -> Option<ScalarTerm>> guided::ScalarLookup for DenseFallbackLookup<'_, '_, F> {
    #[inline]
    fn get_owned(&self, id: ValueId) -> Option<ScalarTerm> {
        if let Some(term) = self.scratch.get_assigned(id) {
            return Some(term.clone());
        }
        if !self.scratch.is_in_namespace(self.prover, id) {
            return None;
        }
        (self.fallback)(id)
    }

    #[inline]
    fn is_assigned(&self, id: ValueId) -> bool {
        if self.scratch.get_assigned(id).is_some() {
            return true;
        }
        if !self.scratch.is_in_namespace(self.prover, id) {
            return false;
        }
        (self.fallback)(id).is_some()
    }

    #[inline]
    fn structural_case_holds(
        &self,
        _subject: &semantic_vocabulary::StructuralCaseSubject,
        _case: semantic_vocabulary::StructuralCaseId,
    ) -> Option<bool> {
        None
    }

    #[inline]
    fn inert_opaque_holds(&self) -> bool {
        false
    }
}

pub(super) struct AssignmentPrep {
    pub(super) is_defined: ValueRows<bool>, // Values computed by SSA/storage equations (must not fall back to extremal).
    pub(super) base_literals: Vec<(ValueId, ScalarTerm)>, // Exact literal equalities established by facts.
    pub(super) equation_graph: EquationRuleGraph,
    pub(super) boolean_choice_offsets: Vec<u32>, // CSR offsets into `boolean_choice_values` for sum-case disjunctions.
    pub(super) boolean_choice_values: Vec<ValueId>,
    pub(super) known_cases: Box<
        [(
            semantic_vocabulary::StructuralCaseSubject,
            semantic_vocabulary::StructuralCaseId,
        )],
    >,
    pub(super) cases_consistent: bool,
    pub(super) allow_inert_opaque: bool,
}

impl AssignmentPrep {
    #[inline]
    pub(super) fn known_cases_if_consistent(
        &self,
    ) -> Option<
        &[(
            semantic_vocabulary::StructuralCaseSubject,
            semantic_vocabulary::StructuralCaseId,
        )],
    > {
        self.cases_consistent.then_some(&self.known_cases)
    }
}

impl Prover<'_> {
    fn prepare_assignment(&self) -> AssignmentPrep {
        self.prepare_assignment_with_cases(false, false)
    }

    fn prepare_assignment_with_cases(
        &self,
        allow_structural_cases: bool,
        allow_inert_opaque: bool,
    ) -> AssignmentPrep {
        // Extremal free scalars often survive a chain of exclusions. A
        // checked SSA definition, including a known literal or a join/storage
        // alias defined by a prepared equation, takes priority and must not
        // fall back to an arbitrary extremal value before its equation runs.
        let mut is_defined = self.definitions.like(false);
        for id in self.definitions.matching_ids(Option::is_some) {
            if let Some(slot) = is_defined.get_mut(id) {
                *slot = true;
            }
        }
        for &index in self.counterexample_equations() {
            if let Some((left, right)) = self.facts[index].proposition().as_equal() {
                for (subject, other) in [(left, right), (right, left)] {
                    // What a borrowed record holds at invocation entry is
                    // an input: the load that reads it is defined from it,
                    // not the other way round. Likewise, an SSA load whose
                    // own definition reads `subject`, or a newer storage
                    // observation copied from an earlier `subject`, does not
                    // define `subject` — marking both as defined would
                    // deadlock propagation and leave both unassigned.
                    if let ScalarTerm::Value { id, .. } = subject
                        && (self.values.is_storage_content(*id)
                            || self.values.is_block_parameter(*id))
                        && !self.values.is_entry_storage_content(*id)
                    {
                        if let ScalarTerm::Value { id: other_id, .. } = other {
                            if self.definition_rhs(*other_id).is_some_and(|rhs| {
                                let mut mentions = false;
                                rhs.visit_value_ids(|value_id| {
                                    if value_id == *id {
                                        mentions = true;
                                        return false;
                                    }
                                    true
                                });
                                mentions
                            }) {
                                continue;
                            }
                            if !self.definitions.get(*other_id).is_some_and(Option::is_some)
                                && (self.values.is_storage_content(*other_id)
                                    || self.values.is_block_parameter(*other_id))
                                && !self.values.is_entry_storage_content(*other_id)
                                && *id < *other_id
                            {
                                continue;
                            }
                        }
                        if let Some(slot) = is_defined.get_mut(*id) {
                            *slot = true;
                        }
                    }
                }
            }
        }
        // A taken comparison can establish an input's exact value even
        // when that input has no defining SSA operation. Use the prepared
        // equality to propose that value, then replay the original path.
        let mut base_literals: Vec<(ValueId, ScalarTerm)> = Vec::new();
        let mut known_cases: Vec<(
            semantic_vocabulary::StructuralCaseSubject,
            semantic_vocabulary::StructuralCaseId,
        )> = Vec::new();
        let mut cases_consistent = allow_structural_cases;
        for fact in &self.facts {
            if allow_structural_cases
                && let Proposition::StructuralCaseMembership { subject, case } = fact.proposition()
            {
                if let Some((_, existing)) = known_cases
                    .iter()
                    .find(|(known_subject, _)| known_subject == subject)
                {
                    if *existing != *case {
                        cases_consistent = false;
                    }
                } else {
                    known_cases.push((subject.clone(), *case));
                }
                continue;
            }
            let Some((left, right)) = fact.proposition().as_equal() else {
                continue;
            };
            for (subject, literal) in [(left, right), (right, left)] {
                let ScalarTerm::Value { id, .. } = subject else {
                    continue;
                };
                if matches!(
                    literal,
                    semantic_vocabulary::scalar_integer_literal!() | ScalarTerm::Boolean(_)
                ) && guided::scalar_types_compatible(
                    subject.scalar_type(),
                    literal.scalar_type(),
                ) && self.definitions.get(*id).is_some()
                {
                    base_literals.push((*id, literal.clone()));
                }
            }
        }
        if cases_consistent && known_cases.len() > 1 {
            'outer: for (outer_subject, outer_case) in &known_cases {
                let outer_path = outer_subject.path();
                for (inner_subject, _) in &known_cases {
                    if inner_subject.root() != outer_subject.root() {
                        continue;
                    }
                    let inner_path = inner_subject.path();
                    if inner_path.len() > outer_path.len()
                        && inner_path[..outer_path.len()] == *outer_path
                        && let semantic_vocabulary::CanonicalStructuralPathSegment::Case(
                            selected_case,
                        ) = inner_path[outer_path.len()]
                        && selected_case != *outer_case
                    {
                        cases_consistent = false;
                        break 'outer;
                    }
                }
            }
        }
        let mut boolean_choice_offsets = vec![0u32];
        let mut boolean_choice_values = Vec::new();
        for &fact_index in self.bound_facts().all_disjunctions() {
            let Proposition::Disjunction(parts) = self.facts[fact_index].proposition() else {
                continue;
            };
            let start = boolean_choice_values.len();
            if !append_distinct_positive_boolean_choice(parts, &mut boolean_choice_values) {
                continue;
            }
            // Skip a boolean choice only when a member has a computed
            // definition; a branch literal such as `case_a == false` merely
            // narrows the open variants that remain selectable below.
            if boolean_choice_values[start..].iter().any(|id| {
                self.definition_rhs(*id)
                    .is_some_and(|rhs| !matches!(rhs, ScalarTerm::Boolean(_)))
            }) {
                boolean_choice_values.truncate(start);
                continue;
            }
            let end = u32::try_from(boolean_choice_values.len())
                .expect("boolean choice disjunction value count fits in u32");
            boolean_choice_offsets.push(end);
        }
        let equation_graph = EquationRuleGraph::build(self);
        AssignmentPrep {
            is_defined,
            base_literals,
            equation_graph,
            boolean_choice_offsets,
            boolean_choice_values,
            known_cases: known_cases.into_boxed_slice(),
            cases_consistent,
            allow_inert_opaque,
        }
    }

    /// A counterexample replays every checked equality a value has, including
    /// the compound ones an arrival supplies (`arrival_equations`), so a
    /// nested machine's guard over `b * 20 + a` computes the same index as
    /// its caller. The search still validates each assignment against the
    /// original premises before reporting it.
    fn counterexample_equations(&self) -> &[usize] {
        if self.arrival_equations.is_empty() {
            &self.equations
        } else {
            &self.arrival_equations
        }
    }

    pub(super) fn has_scalar_counterexample(&self, goal: &Proposition) -> bool {
        self.has_scalar_counterexample_with_guided(goal, true)
    }

    pub(super) fn has_fast_scalar_counterexample(&self, goal: &Proposition) -> bool {
        self.has_scalar_counterexample_with_guided(goal, false)
    }

    fn has_scalar_counterexample_with_guided(
        &self,
        goal: &Proposition,
        allow_guided: bool,
    ) -> bool {
        // Never treat an identity as a free truth. The shared model checks
        // all clause applications (including equal-valued, distinct inputs).
        if allow_guided
            && !self.skip_call_counterexample
            && matches!(goal, Proposition::Falsehood)
            && self.assumptions.scoped_depth == 0
            && self
                .assumptions
                .iter()
                .chain(self.axioms)
                .any(contains_declaration_identity)
        {
            #[cfg(test)]
            self.call_model_attempted.set(true);
            let assumptions: Vec<_> = self.assumptions.iter().collect();
            let axioms: Vec<_> = self.axioms.iter().collect();
            return crate::reports::branch_warnings::has_call_counterexample(
                self.values,
                &assumptions,
                &axioms,
                goal,
            );
        }
        let allow_structural_cases = true;
        let allow_inert_opaque = false;
        if self.assumptions.iter().chain(self.axioms).any(|premise| {
            is_uninterpretable_top_level_premise(
                premise,
                allow_structural_cases,
                allow_inert_opaque,
            )
        }) {
            return false;
        }
        let prep = self.prepare_assignment_with_cases(allow_structural_cases, allow_inert_opaque);
        let mut scratch = DenseAssignmentScratch::new(self);
        let falsifies = |assigned: &AssignedScalarLookup<'_, '_>| {
            (guided::eval_scalar_prop_fast(goal, assigned) == Some(false)).then_some(())
        };
        if [false, true].into_iter().any(|upper| {
            self.observe_scalar_assignment_with_prep(
                &prep,
                &mut scratch,
                upper,
                &[],
                |_| usize::from(upper),
                &[],
                falsifies,
            )
            .is_some()
        }) {
            return true;
        }
        let seeds = self.integer_seeds();
        if !seeds.is_empty() {
            if [false, true].into_iter().any(|upper| {
                self.observe_scalar_assignment_with_prep(
                    &prep,
                    &mut scratch,
                    upper,
                    &seeds,
                    |_| usize::from(upper),
                    &[],
                    falsifies,
                )
                .is_some()
            }) {
                return true;
            }
            let has_interior = seeds.iter().any(|seed| seed.endpoints[2].is_some());
            if has_interior
                && self
                    .observe_scalar_assignment_with_prep(
                        &prep,
                        &mut scratch,
                        false,
                        &seeds,
                        |_| 2,
                        &[],
                        falsifies,
                    )
                    .is_some()
            {
                return true;
            }
            // For `Falsehood` probes (such as branch-warning reachability),
            // multi-variable guards often fail both all-lower and all-upper.
            // Flipping one seed at a time to its interior or upper endpoint
            // catches mixed corners in O(1) without burning case splits.
            let allow_single_seed_flips = self.active_cuts.is_empty()
                && seeds.len() >= 2
                && matches!(goal, Proposition::Falsehood);
            if allow_single_seed_flips {
                let limit = seeds.len().min(8);
                for flip in 0..limit {
                    let flip_choice = if seeds[flip].endpoints[2].is_some() {
                        2
                    } else {
                        1
                    };
                    if self
                        .observe_scalar_assignment_with_prep(
                            &prep,
                            &mut scratch,
                            false,
                            &seeds,
                            |choice_index| if choice_index == flip { flip_choice } else { 0 },
                            &[],
                            falsifies,
                        )
                        .is_some()
                    {
                        return true;
                    }
                }
            }
        }
        if let Some(endpoint) =
            goal_violating_endpoint(goal).or_else(|| goal_violating_equality_literal(goal))
            && [false, true].into_iter().any(|upper| {
                self.observe_scalar_assignment_with_prep(
                    &prep,
                    &mut scratch,
                    upper,
                    &seeds,
                    |_| usize::from(upper),
                    std::slice::from_ref(&endpoint),
                    falsifies,
                )
                .is_some()
            })
        {
            return true;
        }
        if [false, true].into_iter().any(|upper| {
            goal_violating_equality_pair(goal, upper).is_some_and(|pair| {
                self.observe_scalar_assignment_with_prep(
                    &prep,
                    &mut scratch,
                    upper,
                    &seeds,
                    |_| usize::from(upper),
                    &pair,
                    falsifies,
                )
                .is_some()
            })
        }) {
            return true;
        }
        if !allow_guided || !self.active_cuts.is_empty() {
            return false;
        }
        if let Proposition::Conjunction(parts) = goal {
            return parts
                .iter()
                .take(12)
                .any(|part| self.find_guided_scalar_counterexample(&prep, &seeds, part));
        }
        self.find_guided_scalar_counterexample(&prep, &seeds, goal)
    }

    pub(super) fn has_any_scalar_counterexample(&self, goals: &[&Proposition]) -> bool {
        let allow_inert_opaque = false;
        if self
            .assumptions
            .iter()
            .chain(self.axioms)
            .any(|premise| is_uninterpretable_top_level_premise(premise, true, allow_inert_opaque))
        {
            return false;
        }
        let prep = self.prepare_assignment_with_cases(true, allow_inert_opaque);
        let mut scratch = DenseAssignmentScratch::new(self);
        let falsifies = |assigned: &AssignedScalarLookup<'_, '_>| {
            goals
                .iter()
                .any(|goal| guided::eval_scalar_prop_fast(goal, assigned) == Some(false))
                .then_some(())
        };
        if [false, true].into_iter().any(|upper| {
            self.observe_scalar_assignment_with_prep(
                &prep,
                &mut scratch,
                upper,
                &[],
                |_| usize::from(upper),
                &[],
                falsifies,
            )
            .is_some()
        }) {
            return true;
        }
        let seeds = self.integer_seeds();
        if !seeds.is_empty() {
            if [false, true].into_iter().any(|upper| {
                self.observe_scalar_assignment_with_prep(
                    &prep,
                    &mut scratch,
                    upper,
                    &seeds,
                    |_| usize::from(upper),
                    &[],
                    falsifies,
                )
                .is_some()
            }) {
                return true;
            }
            if seeds.iter().any(|seed| seed.endpoints[2].is_some())
                && self
                    .observe_scalar_assignment_with_prep(
                        &prep,
                        &mut scratch,
                        false,
                        &seeds,
                        |_| 2,
                        &[],
                        falsifies,
                    )
                    .is_some()
            {
                return true;
            }
        }
        if !self.active_cuts.is_empty() {
            return false;
        }
        let mut endpoint_tries = 0usize;
        for &goal in goals {
            if let Some(endpoint) =
                goal_violating_endpoint(goal).or_else(|| goal_violating_equality_literal(goal))
            {
                endpoint_tries += 1;
                if [false, true].into_iter().any(|upper| {
                    self.observe_scalar_assignment_with_prep(
                        &prep,
                        &mut scratch,
                        upper,
                        &seeds,
                        |_| usize::from(upper),
                        std::slice::from_ref(&endpoint),
                        falsifies,
                    )
                    .is_some()
                }) {
                    return true;
                }
            } else if goal_violating_equality_pair(goal, false).is_some() {
                endpoint_tries += 1;
                if [false, true].into_iter().any(|upper| {
                    goal_violating_equality_pair(goal, upper).is_some_and(|pair| {
                        self.observe_scalar_assignment_with_prep(
                            &prep,
                            &mut scratch,
                            upper,
                            &seeds,
                            |_| usize::from(upper),
                            &pair,
                            falsifies,
                        )
                        .is_some()
                    })
                }) {
                    return true;
                }
            } else {
                continue;
            }
            if endpoint_tries >= 6 {
                break;
            }
        }
        let mut guided_tries = 0usize;
        for &goal in goals {
            if !matches!(
                goal,
                Proposition::LessOrEqual(..)
                    | Proposition::LessThan(..)
                    | Proposition::Equal(..)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
            ) {
                continue;
            }
            guided_tries += 1;
            if self.find_guided_scalar_counterexample(&prep, &seeds, goal) {
                return true;
            }
            if guided_tries >= 12 {
                break;
            }
        }
        false
    }

    /// An input assignment can refute an obligation when every value it observes
    /// follows from machine parameters, the storage they lend at invocation
    /// entry, and exact operation equations. A caller chooses what a borrowed
    /// record holds on entry as freely as a scalar argument, so a guard over
    /// `main.b * 20 + main.a` is refuted the same way as one over `b * 20 + a`.
    /// A call result, a later storage read or an arrival counts only when a
    /// checked equality fixes it from those inputs; none is guessed.
    pub(crate) fn has_input_counterexample(
        &self,
        goal: &Proposition,
        unreached: &[ValueId],
    ) -> bool {
        let mut determined = self.definitions.like(false);
        let unreached_mask = (!unreached.is_empty()).then(|| {
            let mut mask = self.definitions.like(false);
            for &id in unreached {
                if let Some(slot) = mask.get_mut(id) {
                    *slot = true;
                }
            }
            mask
        });
        let is_unreached = |id: ValueId| {
            unreached_mask
                .as_ref()
                .is_some_and(|mask| mask.get(id).copied().unwrap_or(false))
        };
        let is_determined = |rows: &ValueRows<bool>, id| {
            !is_unreached(id)
                && (rows.get(id) == Some(&true)
                    || self.values.is_scalar_input(id)
                    || self.values.is_entry_storage_content(id))
        };
        // Copies into local storage and predicate-free join/policy aliases can
        // occur on either side of the operation that uses them. Propagate over
        // the prepared equation CSR so alias chains resolve in O(|rules| + |inputs|).
        let prep = self.prepare_assignment();
        prep.equation_graph
            .propagate_determined(self, &mut determined, &is_unreached, None);
        let mut scratch = DenseAssignmentScratch::new(self);
        if !self
            .assumptions
            .iter()
            .chain(self.axioms)
            .chain([goal])
            .all(|proposition| {
                let mut grounded = true;
                proposition.visit_value_ids(|id| grounded &= is_determined(&determined, id))
                    && grounded
            })
        {
            return false;
        }
        let mut bounds = self.integer_seeds();
        let mut referenced = self.definitions.like(false);
        for proposition in self.assumptions.iter().chain(self.axioms).chain([goal]) {
            proposition.visit_value_ids(|id| {
                if let Some(slot) = referenced.get_mut(id) {
                    *slot = true;
                }
            });
        }
        for position in 0..self.values.count() {
            if bounds.len() >= 8 {
                break;
            }
            let Some(id) = self.values.identity(position) else {
                continue;
            };
            if !referenced.get(id).copied().unwrap_or(false)
                || !(self.values.is_scalar_input(id) || self.values.is_entry_storage_content(id))
                || bounds.iter().any(|seed| seed.value == id)
            {
                continue;
            }
            if let Some(seed) = self.unconstrained_seed(id) {
                bounds.push(seed);
            }
        }
        let falsifies = |assigned: &AssignedScalarLookup<'_, '_>| {
            (guided::eval_scalar_prop_fast(goal, assigned) == Some(false)).then_some(())
        };
        if [false, true].into_iter().any(|upper| {
            self.observe_scalar_assignment_with_prep(
                &prep,
                &mut scratch,
                upper,
                &bounds,
                |_| usize::from(upper),
                &[],
                falsifies,
            )
            .is_some()
        }) {
            return true;
        }
        // Subtraction, division, and signed products can violate a bound at a
        // mixed corner (e.g. `lhs_max - rhs_min`) even when all-min and all-max
        // satisfy it.
        if bounds.len() >= 2 && bounds.len() <= 5 {
            let total = 1usize << bounds.len();
            for mask in 1..(total - 1) {
                if self
                    .observe_scalar_assignment_with_prep(
                        &prep,
                        &mut scratch,
                        false,
                        &bounds,
                        |index| usize::from(mask & (1usize << index) != 0),
                        &[],
                        falsifies,
                    )
                    .is_some()
                {
                    return true;
                }
            }
        } else if bounds.len() > 5 {
            for flip in 0..bounds.len() {
                for base_upper in [false, true] {
                    if self
                        .observe_scalar_assignment_with_prep(
                            &prep,
                            &mut scratch,
                            base_upper,
                            &bounds,
                            |index| usize::from(base_upper ^ (index == flip)),
                            &[],
                            falsifies,
                        )
                        .is_some()
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Extend `has_input_counterexample` to direct calls of scalar-parameter
    /// private helpers whose concrete `(arguments -> result)` executions were
    /// witnessed during local result summarization. Pinning a call's actuals
    /// and return value to a witnessed execution and replaying every premise
    /// and axiom of the caller is sound: any surviving assignment executes
    /// the caller to this obligation and violates `goal`.
    pub(crate) fn has_input_counterexample_with_calls(
        &self,
        goal: &Proposition,
        unreached: &[ValueId],
        call_witnesses: &[CallResultWitness],
    ) -> bool {
        if self.has_input_counterexample(goal, unreached) {
            return true;
        }
        if call_witnesses.is_empty() {
            return false;
        }
        let mut mentioned = self.definitions.like(false);
        for proposition in self.assumptions.iter().chain(self.axioms).chain([goal]) {
            proposition.visit_value_ids(|id| {
                if let Some(slot) = mentioned.get_mut(id) {
                    *slot = true;
                }
            });
        }
        let unreached_mask = (!unreached.is_empty()).then(|| {
            let mut mask = self.definitions.like(false);
            for &id in unreached {
                if let Some(slot) = mask.get_mut(id) {
                    *slot = true;
                }
            }
            mask
        });
        let is_unreached = |id: ValueId| {
            unreached_mask
                .as_ref()
                .is_some_and(|mask| mask.get(id).copied().unwrap_or(false))
        };
        let mut seed_bounds: Option<Vec<Seed>> = None;
        let mut shared_prep: Option<AssignmentPrep> = None;
        let mut scratch = DenseAssignmentScratch::new(self);
        let falsifies = |assigned: &AssignedScalarLookup<'_, '_>| {
            (guided::eval_scalar_prop_fast(goal, assigned) == Some(false)).then_some(())
        };
        for call in call_witnesses {
            if !mentioned.get(call.result).copied().unwrap_or(false) {
                continue;
            }
            let prep = shared_prep.get_or_insert_with(|| self.prepare_assignment());
            let mut determined = self.definitions.like(false);
            if let Some(slot) = determined.get_mut(call.result) {
                *slot = true;
            }
            let is_determined = |rows: &ValueRows<bool>, id| {
                (id == call.result || !is_unreached(id))
                    && (rows.get(id) == Some(&true)
                        || self.values.is_scalar_input(id)
                        || self.values.is_entry_storage_content(id))
            };
            prep.equation_graph.propagate_determined(
                self,
                &mut determined,
                &is_unreached,
                Some(call.result),
            );
            if !self
                .assumptions
                .iter()
                .chain(self.axioms)
                .chain([goal])
                .all(|proposition| {
                    let mut grounded = true;
                    proposition.visit_value_ids(|id| grounded &= is_determined(&determined, id))
                        && grounded
                })
            {
                continue;
            }
            let bounds: &[Seed] = seed_bounds.get_or_insert_with(|| self.integer_seeds());
            for witness in &call.witnesses {
                if call.actuals.len() != witness.arguments.len() {
                    continue;
                }
                let mut forced = Vec::with_capacity(call.actuals.len() + 1);
                forced.push((call.result, witness.result.clone()));
                let mut consistent = true;
                for (&actual, value) in call.actuals.iter().zip(&witness.arguments) {
                    if let Some((_, existing)) = forced.iter().find(|(id, _)| *id == actual) {
                        if existing != value {
                            consistent = false;
                            break;
                        }
                    } else {
                        forced.push((actual, value.clone()));
                    }
                }
                if !consistent {
                    continue;
                }
                if [false, true].into_iter().any(|upper| {
                    self.observe_scalar_assignment_with_prep(
                        prep,
                        &mut scratch,
                        upper,
                        bounds,
                        |_| usize::from(upper),
                        &forced,
                        falsifies,
                    )
                    .is_some()
                }) {
                    return true;
                }
            }
        }
        false
    }

    /// A feasible value disproves every proposed bound that excludes it.
    /// Replay the original premises for each assignment before exposing the value.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(super) fn validated_endpoint_values(
        &self,
        id: ValueId,
        subject: &ScalarTerm,
        integer: IntegerType,
        minimum: IntegerValue,
        maximum: IntegerValue,
        candidates: &[IntegerValue],
    ) -> [Option<IntegerValue>; 2] {
        self.validated_endpoint_values_for_targets(
            id,
            subject,
            integer,
            (minimum, maximum),
            candidates,
            [candidates.first().copied(), candidates.last().copied()],
        )
    }

    pub(super) fn validated_endpoint_values_for_targets(
        &self,
        id: ValueId,
        subject: &ScalarTerm,
        integer: IntegerType,
        bounds: (IntegerValue, IntegerValue),
        candidates: &[IntegerValue],
        weakest_bounds: [Option<IntegerValue>; 2],
    ) -> [Option<IntegerValue>; 2] {
        let (minimum, maximum) = bounds;
        let [weakest_lower, weakest_upper] = weakest_bounds;
        let range = self.projected_endpoints(
            subject,
            Interval::new(integer, minimum.into(), maximum.into()),
        );
        let seeds = self.integer_seeds();
        let allow_inert_opaque = false;
        let prep = self.prepare_assignment_with_cases(true, allow_inert_opaque);
        let mut scratch = DenseAssignmentScratch::new(self);
        let observe = |assigned: &AssignedScalarLookup<'_, '_>| {
            guided::ScalarLookup::get_owned(assigned, id)?
                .integer_value()
                .map(|(_, number)| number)
        };
        // A low value for the subject can require high values for its peers.
        let mut models = [false, true].map(|upper| {
            let endpoint = range.endpoint(upper).compact()?;
            let ordinary = self.observe_scalar_assignment_with_prep(
                &prep,
                &mut scratch,
                upper,
                &seeds,
                |_| usize::from(upper),
                &[],
                observe,
            );
            if ordinary == Some(endpoint) {
                return ordinary;
            }
            let forced = [(id, ScalarTerm::integer(integer, endpoint).ok()?)];
            let crossed = self.observe_scalar_assignment_with_prep(
                &prep,
                &mut scratch,
                !upper,
                &seeds,
                |_| usize::from(!upper),
                &forced,
                observe,
            );
            let farther = if upper {
                Ordering::Greater
            } else {
                Ordering::Less
            };
            match (ordinary, crossed) {
                (Some(first), Some(second)) if integer.compare(second, first) == Some(farther) => {
                    Some(second)
                }
                _ => ordinary.or(crossed),
            }
        });

        if let Some(&first) = candidates.first()
            && !models[0].is_some_and(|bound| integer.compare(first, bound) != Some(Ordering::Less))
        {
            for &candidate in candidates.iter().take(1) {
                if models[0]
                    .is_some_and(|bound| integer.compare(candidate, bound) != Some(Ordering::Less))
                {
                    break;
                }
                let Ok(literal) = ScalarTerm::integer(integer, candidate) else {
                    continue;
                };
                let forced = [(id, literal)];
                let hit = self
                    .observe_scalar_assignment_with_prep(
                        &prep,
                        &mut scratch,
                        false,
                        &seeds,
                        |_| 0,
                        &forced,
                        observe,
                    )
                    .or_else(|| {
                        self.observe_scalar_assignment_with_prep(
                            &prep,
                            &mut scratch,
                            true,
                            &seeds,
                            |_| 1,
                            &forced,
                            observe,
                        )
                    });
                if let Some(found) = hit {
                    if !models[0]
                        .is_some_and(|bound| integer.compare(found, bound) != Some(Ordering::Less))
                    {
                        models[0] = Some(found);
                    }
                    if !models[1].is_some_and(|bound| {
                        integer.compare(found, bound) != Some(Ordering::Greater)
                    }) {
                        models[1] = Some(found);
                    }
                    break;
                }
            }
        }
        if let Some(&last) = candidates.last()
            && !models[1]
                .is_some_and(|bound| integer.compare(last, bound) != Some(Ordering::Greater))
        {
            for &candidate in candidates.iter().rev().take(1) {
                if models[1].is_some_and(|bound| {
                    integer.compare(candidate, bound) != Some(Ordering::Greater)
                }) {
                    break;
                }
                let Ok(literal) = ScalarTerm::integer(integer, candidate) else {
                    continue;
                };
                let forced = [(id, literal)];
                let hit = self
                    .observe_scalar_assignment_with_prep(
                        &prep,
                        &mut scratch,
                        true,
                        &seeds,
                        |_| 1,
                        &forced,
                        observe,
                    )
                    .or_else(|| {
                        self.observe_scalar_assignment_with_prep(
                            &prep,
                            &mut scratch,
                            false,
                            &seeds,
                            |_| 0,
                            &forced,
                            observe,
                        )
                    });
                if let Some(found) = hit {
                    if !models[1].is_some_and(|bound| {
                        integer.compare(found, bound) != Some(Ordering::Greater)
                    }) {
                        models[1] = Some(found);
                    }
                    if !models[0]
                        .is_some_and(|bound| integer.compare(found, bound) != Some(Ordering::Less))
                    {
                        models[0] = Some(found);
                    }
                    break;
                }
            }
        }
        self.fill_guided_endpoint_models(
            id,
            integer,
            &prep,
            &seeds,
            [weakest_lower, weakest_upper],
            &mut models,
        );
        models
    }

    fn observe_scalar_assignment<T>(
        &self,
        upper: bool,
        seeds: &[Seed],
        forced: &[(ValueId, ScalarTerm)],
        observe: impl FnOnce(&AssignedScalarLookup<'_, '_>) -> Option<T>,
    ) -> Option<T> {
        let prep = self.prepare_assignment();
        let mut scratch = DenseAssignmentScratch::new(self);
        self.observe_scalar_assignment_with_prep(
            &prep,
            &mut scratch,
            upper,
            seeds,
            |_| usize::from(upper),
            forced,
            observe,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn observe_scalar_assignment_with_prep<T>(
        &self,
        prep: &AssignmentPrep,
        scratch: &mut DenseAssignmentScratch,
        upper: bool,
        seeds: &[Seed],
        seed_choice: impl Fn(usize) -> usize,
        forced: &[(ValueId, ScalarTerm)],
        observe: impl FnOnce(&AssignedScalarLookup<'_, '_>) -> Option<T>,
    ) -> Option<T> {
        let extremal = |id: ValueId| self.extremal_assignment_value(prep, upper, id);
        scratch.reset_from_prep(self, prep);
        for (index, seed) in seeds.iter().enumerate() {
            let choice = seed_choice(index);
            let chosen = seed.endpoints[choice]
                .as_ref()
                .or_else(|| seed.endpoints[usize::from(upper)].as_ref());
            if let Some(endpoint) = chosen {
                scratch.set_if_absent(self, seed.value, endpoint.clone());
            }
        }
        for (subject, endpoint) in forced {
            scratch.set_assigned(self, *subject, endpoint.clone());
        }
        // Exactly one of a sum's case names holds at each boundary
        // (`case_name_premises`). No extremal assignment satisfies that, so
        // without a choice every machine with a sum in scope paid the whole
        // bounded case split. Choose one case: the one a taken fact already
        // names, else the first case on the lower pass and the last on the
        // upper. The other names are false, unless a fact already set them.
        for span in prep.boolean_choice_offsets.windows(2) {
            let names = &prep.boolean_choice_values[span[0] as usize..span[1] as usize];
            let chosen = names
                .iter()
                .position(|id| scratch.get_assigned(*id) == Some(&ScalarTerm::Boolean(true)))
                .or_else(|| {
                    let open = |id: &ValueId| {
                        scratch.get_assigned(*id) != Some(&ScalarTerm::Boolean(false))
                    };
                    if upper {
                        names.iter().rposition(open)
                    } else {
                        names.iter().position(open)
                    }
                });
            let Some(chosen) = chosen else {
                continue;
            };
            for (position, id) in names.iter().enumerate() {
                scratch.set_if_absent(self, *id, ScalarTerm::Boolean(position == chosen));
            }
        }
        prep.equation_graph
            .propagate_values_dense(self, scratch, &extremal);
        // Expose the observation only if this one assignment satisfies every
        // original premise and axiom. An unknown result leaves the proof search open.
        let fast_lookup = AssignedScalarLookup {
            prover: self,
            prep,
            scratch,
            upper,
        };
        let observation = observe(&fast_lookup)?;
        self.assumptions
            .iter()
            .chain(self.axioms)
            .all(|proposition| {
                guided::eval_scalar_prop_fast(proposition, &fast_lookup) == Some(true)
            })
            .then_some(observation)
    }

    fn extremal_assignment_value(
        &self,
        prep: &AssignmentPrep,
        upper: bool,
        id: ValueId,
    ) -> Option<ScalarTerm> {
        if prep.is_defined.get(id) == Some(&true) {
            return None;
        }
        let value_type = self.values.scalar_type(id)?;
        match value_type {
            ScalarType::BooleanBits(_) => Some(ScalarTerm::Boolean(upper)),
            ScalarType::Integer(integer) if integer.bits().is_some() => {
                // The failed proof may already have tightened an input through
                // another input, such as x <= limit. Try that endpoint and
                // validate the whole assignment against the original premises.
                let direction = if upper {
                    Direction::Upper
                } else {
                    Direction::Lower
                };
                if let Some(Slot::Done(Some(bound))) = self
                    .bounds
                    .as_ref()
                    .and_then(|bounds| bounds.get(id))
                    .map(|slots| &slots[direction.index()])
                {
                    return bound.literal.scalar(integer);
                }
                Interval::carrier_endpoint(integer, upper)?.scalar(integer)
            }
            ScalarType::Integer(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => None,
        }
    }
}

struct AssignedScalarLookup<'p, 'a> {
    prover: &'p Prover<'a>,
    prep: &'p AssignmentPrep,
    scratch: &'p DenseAssignmentScratch,
    upper: bool,
}

impl guided::ScalarLookup for AssignedScalarLookup<'_, '_> {
    #[inline]
    fn get_owned(&self, id: ValueId) -> Option<ScalarTerm> {
        if let Some(term) = self.scratch.get_assigned(id) {
            return Some(term.clone());
        }
        if !self.scratch.is_in_namespace(self.prover, id) {
            return None;
        }
        self.prover
            .extremal_assignment_value(self.prep, self.upper, id)
    }

    #[inline]
    fn is_assigned(&self, id: ValueId) -> bool {
        if self.scratch.get_assigned(id).is_some() {
            return true;
        }
        if !self.scratch.is_in_namespace(self.prover, id) {
            return false;
        }
        self.prover
            .extremal_assignment_value(self.prep, self.upper, id)
            .is_some()
    }

    #[inline]
    fn structural_case_holds(
        &self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
        case: semantic_vocabulary::StructuralCaseId,
    ) -> Option<bool> {
        self.prep
            .known_cases_if_consistent()?
            .iter()
            .find(|(known_subject, _)| known_subject == subject)
            .map(|(_, known_case)| *known_case == case)
    }

    #[inline]
    fn inert_opaque_holds(&self) -> bool {
        self.prep.allow_inert_opaque
    }
}

#[test]
fn opaque_premises_do_not_start_call_search() {
    use semantic_vocabulary::{
        ContentAlgebra, ContentAlgebraKind, ContentConservation, ContentTerm, PropositionId,
    };
    let context = PropositionContext::default();
    let tables = terminal_check_tables::MachineTables::default();
    let content = ContentTerm::Separate(Vec::new());
    for premise in [
        Proposition::Atom(PropositionId::new(1).unwrap()),
        Proposition::ContentConservation(ContentConservation::new(
            ContentAlgebra {
                kind: ContentAlgebraKind::IntervalSet,
                parameter: "Address".into(),
            },
            content.clone(),
            content,
        )),
    ] {
        let assumptions = [premise];
        let mut activity = crate::ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &assumptions, &[], &tables.values, &mut activity);
        assert!(!prover.has_fast_scalar_counterexample(&Proposition::Falsehood));
        assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
        assert!(!prover.call_model_attempted.get());
        prover.recycle_scratch();
    }
}
