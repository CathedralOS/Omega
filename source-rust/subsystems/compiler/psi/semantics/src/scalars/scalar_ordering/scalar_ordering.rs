// Acyclic forward dataflow analysis (`ScalarOrdering`) over `u64` index
// ordering relations, boolean comparison witnesses, literals, and simple
// storage-slot constants.
//
// `ScalarOrdering::with_contracts` runs a topological worklist (Kahn's algorithm
// over reachable steps) starting from `entry` with parameter types and entry
// `requires` relations. Each step updates its `State` (killing redefined values,
// recording comparisons/negations/literals and single-place storage constants,
// and assuming normal-return guarantees), then propagates across outgoing edges
// (applying branch conditions and block-parameter aliases) and intersects
// predecessor states at joins.
//
// To recover a unique `u64` value in `State::known_unsigned`, we run one forward
// BFS from the value to find the least reachable constant `min_upper` and one
// reverse BFS to find the greatest constant `max_lower` reaching the value. A
// value is uniquely determined iff exactly one candidate constant lies in
// `[min_upper, max_lower]`; contradictory bounds (`max_lower > min_upper` with
// multiple candidates, or `max_lower < min_upper`) fail closed to `None`.
//
// Scope boundary: this analysis only tracks `u64` ordering and constant
// equality over acyclic control flow (steps in cycles never reach `remaining ==
// 0` and remain `None`). General arithmetic and loop invariants belong to the
// lowered-form checker.

use semantic_vocabulary::{
    BlockId, IntegerSign, IntegerType, PlaceId, Proposition, ScalarType, ValueId,
};

pub(crate) mod contracts;
use std::collections::VecDeque;

pub type Position = (BlockId, u32);

#[derive(Clone, Copy, Debug, Default)]
pub enum Effect {
    #[default]
    None,
    Compare {
        result: ValueId,
        left: ValueId,
        right: ValueId,
        strict: bool,
    },
    Not {
        result: ValueId,
        operand: ValueId,
    },
    UnsignedLiteral {
        result: ValueId,
        value: u128,
    },
    EstablishStorage {
        place: PlaceId,
        value: ValueId,
    },
    StoreStorage {
        place: PlaceId,
        value: ValueId,
    },
    ReadStorage {
        place: PlaceId,
        result: ValueId,
    },
    ForgetStorage,
}

#[derive(Clone, Copy, Debug)]
pub struct Binding {
    pub parameter: ValueId,
    pub argument: ValueId,
    pub scalar_type: ScalarType,
}

#[derive(Clone, Debug)]
pub struct Edge {
    pub target: usize,
    pub enters_block: bool,
    pub parameters: Vec<(ValueId, ScalarType)>,
    pub bindings: Vec<Binding>,
    pub condition: Option<(ValueId, bool)>,
}

#[derive(Clone, Debug)]
pub struct Step {
    pub position: Position,
    pub definitions: Vec<(ValueId, ScalarType)>,
    pub effect: Effect,
    pub successors: Vec<Edge>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Term {
    Value(ValueId),
    Unsigned(u64),
}

impl Term {
    fn mentions(self, values: &[ValueId]) -> bool {
        matches!(self, Self::Value(value) if values.contains(&value))
    }
}

const VISITED_TERM_INLINE_LIMIT: usize = 16;
const EMPTY_VISITED_TERM_SLOT: u32 = u32::MAX;

#[derive(Default)]
struct VisitedTermSet {
    entries: Vec<Term>,
    slots: Option<Box<[u32]>>, // Inline linear scan up to `VISITED_TERM_INLINE_LIMIT`; open-addressed table above it.
}

impl VisitedTermSet {
    fn encode_slot(entry_index: usize) -> u32 {
        u32::try_from(entry_index)
            .ok()
            .filter(|&slot| slot != EMPTY_VISITED_TERM_SLOT)
            .expect("VisitedTermSet entry index fits in u32 slot")
    }

    fn clear(&mut self) {
        self.entries.clear();
        if let Some(slots) = &mut self.slots {
            slots.fill(EMPTY_VISITED_TERM_SLOT);
        }
    }

    fn insert(&mut self, term: Term) -> bool {
        if self.slots.is_none() {
            if self.entries.contains(&term) {
                return false;
            }
            if self.entries.len() < VISITED_TERM_INLINE_LIMIT {
                self.entries.push(term);
                return true;
            }
            self.rebuild_slots(64);
        } else if (self.entries.len() + 1) * 4
            >= self.slots.as_ref().map_or(0, |slots| slots.len()) * 3
        {
            let next_capacity = self.slots.as_ref().map_or(64, |slots| slots.len() * 2);
            self.rebuild_slots(next_capacity);
        }
        let slots = self
            .slots
            .as_mut()
            .expect("open-addressed visited term table initialized");
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_term(term) as usize) & slot_mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_VISITED_TERM_SLOT {
                let entry_index = self.entries.len();
                self.entries.push(term);
                slots[slot_position] = Self::encode_slot(entry_index);
                return true;
            }
            if self.entries[slot_value as usize] == term {
                return false;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut slots = vec![EMPTY_VISITED_TERM_SLOT; slot_capacity].into_boxed_slice();
        let slot_mask = slot_capacity - 1;
        for (entry_index, &entry_term) in self.entries.iter().enumerate() {
            let mut slot_position = (mix_term(entry_term) as usize) & slot_mask;
            while slots[slot_position] != EMPTY_VISITED_TERM_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Self::encode_slot(entry_index);
        }
        self.slots = Some(slots);
    }
}

#[inline]
fn mix_term(term: Term) -> u64 {
    let (tag, raw) = match term {
        Term::Value(id) => (1u64, id.get()),
        Term::Unsigned(value) => (2u64, value),
    };
    let mut state = raw.wrapping_mul(0x9e3779b97f4a7c15) ^ tag;
    state ^= state >> 30;
    state = state.wrapping_mul(0xbf58476d1ce4e5b9);
    state ^= state >> 27;
    state = state.wrapping_mul(0x94d049bb133111eb);
    state ^ (state >> 31)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Relation {
    left: Term,
    right: Term,
    strict: bool,
}

impl Relation {
    fn negated(self) -> Self {
        Self {
            left: self.right,
            right: self.left,
            strict: !self.strict,
        }
    }
}

#[derive(Clone, Default, PartialEq, Eq)]
struct State {
    relations: Vec<Relation>, // Sorted, deduplicated `left <= right` (or `<` when `strict`) edges.
    comparisons: Vec<(ValueId, Relation)>, // Sorted map from boolean SSA result to the relation it witnesses.
    types: Vec<(ValueId, ScalarType)>,     // Sorted `(ValueId, ScalarType)` table of live values.
    literals: Vec<(ValueId, u128)>, // Sorted `(ValueId, u128)` table of known `u64`-ranged unsigned literals.
    storage: Vec<(PlaceId, Option<u64>)>, // Sorted by `PlaceId`; `None` marks a tracked place whose value is unknown.
}

impl State {
    fn known_unsigned(&self, value: ValueId) -> Option<u64> {
        if !self.is_index(value) {
            return None;
        }
        let mut candidates = self
            .literals
            .iter()
            .filter_map(|(_, literal)| u64::try_from(*literal).ok())
            .chain(
                self.relations
                    .iter()
                    .flat_map(|relation| [relation.left, relation.right])
                    .filter_map(|term| match term {
                        Term::Unsigned(value) => Some(value),
                        _ => None,
                    }),
            )
            .collect::<Vec<_>>();
        sort_dedup_if_needed(&mut candidates);
        if candidates.is_empty() {
            return None;
        }
        let mut literals_by_const: Vec<(u64, ValueId)> = self
            .literals
            .iter()
            .filter_map(|&(val, lit)| u64::try_from(lit).ok().map(|c| (c, val)))
            .collect();
        if literals_by_const.len() > 1 && !literals_by_const.is_sorted() {
            literals_by_const.sort_unstable();
        }

        // Single forward BFS from `Term::Value(value)` finds the smallest
        // reachable constant `min_upper` (`value <= c` iff `c >= min_upper`).
        let mut min_upper: Option<u64> = None;
        let mut forward_pending = vec![Term::Value(value)];
        let mut visited_terms = VisitedTermSet::default();
        while let Some(term) = forward_pending.pop() {
            if !visited_terms.insert(term) {
                continue;
            }
            match term {
                Term::Unsigned(literal) => {
                    min_upper = Some(min_upper.map_or(literal, |cur| cur.min(literal)));
                    let next_idx = candidates.partition_point(|&other| other <= literal);
                    if let Some(&next_const) = candidates.get(next_idx) {
                        forward_pending.push(Term::Unsigned(next_const));
                    }
                    let lit_start = literals_by_const.partition_point(|&(c, _)| c < literal);
                    for &(c, val) in &literals_by_const[lit_start..] {
                        if c != literal {
                            break;
                        }
                        forward_pending.push(Term::Value(val));
                    }
                }
                Term::Value(val) => {
                    let lit_start = self.literals.partition_point(|&(v, _)| v < val);
                    for &(v, lit) in &self.literals[lit_start..] {
                        if v != val {
                            break;
                        }
                        if let Ok(literal) = u64::try_from(lit) {
                            forward_pending.push(Term::Unsigned(literal));
                        }
                    }
                }
            }
            let rel_start = self.relations.partition_point(|rel| rel.left < term);
            for relation in &self.relations[rel_start..] {
                if relation.left != term {
                    break;
                }
                forward_pending.push(relation.right);
            }
        }
        let min_upper = min_upper?;

        // Single reverse BFS to `Term::Value(value)` finds the largest constant
        // `max_lower` that can reach `value` (`c <= value` iff `c <= max_lower`).
        let mut relations_by_right: Vec<(Term, Term)> = self
            .relations
            .iter()
            .map(|relation| (relation.right, relation.left))
            .collect();
        if relations_by_right.len() > 1 && !relations_by_right.is_sorted() {
            relations_by_right.sort_unstable();
        }
        let mut max_lower: Option<u64> = None;
        let mut reverse_pending = vec![Term::Value(value)];
        visited_terms.clear();
        while let Some(term) = reverse_pending.pop() {
            if !visited_terms.insert(term) {
                continue;
            }
            match term {
                Term::Unsigned(literal) => {
                    max_lower = Some(max_lower.map_or(literal, |cur| cur.max(literal)));
                    let prev_pos = candidates.partition_point(|&other| other < literal);
                    if let Some(prev_idx) = prev_pos.checked_sub(1) {
                        reverse_pending.push(Term::Unsigned(candidates[prev_idx]));
                    }
                    let lit_start = literals_by_const.partition_point(|&(c, _)| c < literal);
                    for &(c, val) in &literals_by_const[lit_start..] {
                        if c != literal {
                            break;
                        }
                        reverse_pending.push(Term::Value(val));
                    }
                }
                Term::Value(val) => {
                    let lit_start = self.literals.partition_point(|&(v, _)| v < val);
                    for &(v, lit) in &self.literals[lit_start..] {
                        if v != val {
                            break;
                        }
                        if let Ok(literal) = u64::try_from(lit) {
                            reverse_pending.push(Term::Unsigned(literal));
                        }
                    }
                }
            }
            let rel_start = relations_by_right.partition_point(|&(right, _)| right < term);
            for &(right, left) in &relations_by_right[rel_start..] {
                if right != term {
                    break;
                }
                reverse_pending.push(left);
            }
        }
        let max_lower = max_lower?;
        if max_lower < min_upper {
            return None;
        }
        let lo = candidates.partition_point(|&c| c < min_upper);
        let hi = candidates.partition_point(|&c| c <= max_lower);
        (hi == lo + 1).then(|| candidates[lo])
    }

    fn kill(&mut self, values: &[ValueId]) {
        self.relations
            .retain(|relation| !relation.left.mentions(values) && !relation.right.mentions(values));
        self.comparisons.retain(|(value, relation)| {
            !values.contains(value)
                && !relation.left.mentions(values)
                && !relation.right.mentions(values)
        });
        self.types.retain(|(value, _)| !values.contains(value));
        self.literals.retain(|(value, _)| !values.contains(value));
    }

    fn intersect(&mut self, other: &Self) {
        retain_sorted_intersection(&mut self.relations, &other.relations);
        retain_sorted_intersection(&mut self.comparisons, &other.comparisons);
        retain_sorted_intersection(&mut self.types, &other.types);
        retain_sorted_intersection(&mut self.literals, &other.literals);
        retain_sorted_storage_intersection(&mut self.storage, &other.storage);
    }

    fn is_index(&self, value: ValueId) -> bool {
        self.types
            .binary_search(&(
                value,
                ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64)
                        .expect("u64 is a valid integer type"),
                ),
            ))
            .is_ok()
    }

    fn assume(&mut self, propositions: &[Proposition]) {
        for relation in contracts::relations(propositions) {
            let valid = |term| match term {
                Term::Value(value) => self.is_index(value),
                Term::Unsigned(_) => true,
            };
            if valid(relation.left) && valid(relation.right) {
                self.relations.push(relation);
            }
        }
        sort_dedup_if_needed(&mut self.relations);
    }

    fn after(&self, step: &Step) -> Self {
        let result_is = |result, scalar_type| {
            step.definitions
                .iter()
                .filter(|(value, _)| *value == result)
                .count()
                == 1
                && step.definitions.contains(&(result, scalar_type))
        };
        let comparisons = match step.effect {
            Effect::Compare {
                result,
                left,
                right,
                strict,
            } if self.is_index(left)
                && self.is_index(right)
                && result_is(result, ScalarType::Boolean) =>
            {
                vec![(
                    result,
                    Relation {
                        left: Term::Value(left),
                        right: Term::Value(right),
                        strict,
                    },
                )]
            }
            Effect::Not { result, operand }
                if self
                    .types
                    .binary_search(&(operand, ScalarType::Boolean))
                    .is_ok()
                    && result_is(result, ScalarType::Boolean) =>
            {
                let start = self.comparisons.partition_point(|&(v, _)| v < operand);
                self.comparisons[start..]
                    .iter()
                    .take_while(|&&(value, _)| value == operand)
                    .map(|&(_, relation)| (result, relation.negated()))
                    .collect()
            }
            _ => Vec::new(),
        };
        let mut result = self.clone();
        let defined = step
            .definitions
            .iter()
            .map(|(value, _)| *value)
            .collect::<Vec<_>>();
        result.kill(&defined);
        result.types.extend_from_slice(&step.definitions);
        sort_dedup_if_needed(&mut result.types);
        for (value, relation) in comparisons {
            if !relation.left.mentions(&defined) && !relation.right.mentions(&defined) {
                result.comparisons.push((value, relation));
            }
        }
        sort_dedup_if_needed(&mut result.comparisons);
        if let Effect::UnsignedLiteral {
            result: value,
            value: literal,
        } = step.effect
            && literal <= u128::from(u64::MAX)
            && result.is_index(value)
            && step
                .definitions
                .iter()
                .filter(|(defined, _)| *defined == value)
                .count()
                == 1
        {
            result.literals.push((value, literal));
            sort_dedup_if_needed(&mut result.literals);
        }
        match step.effect {
            Effect::EstablishStorage { place, value } => {
                let known = self.known_unsigned(value);
                match result
                    .storage
                    .binary_search_by_key(&place, |&(prior, _)| prior)
                {
                    Ok(slot) => result.storage[slot].1 = known,
                    Err(insert_pos) => result.storage.insert(insert_pos, (place, known)),
                }
            }
            Effect::StoreStorage { place, value } => {
                if let Ok(slot) = result
                    .storage
                    .binary_search_by_key(&place, |&(prior, _)| prior)
                {
                    result.storage[slot].1 = self.known_unsigned(value);
                } else {
                    for (_, stored) in &mut result.storage {
                        *stored = None;
                    }
                }
            }
            Effect::ReadStorage {
                place,
                result: value,
            } if result_is(
                value,
                ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid"),
                ),
            ) =>
            {
                if let Ok(slot) = self
                    .storage
                    .binary_search_by_key(&place, |&(prior, _)| prior)
                    && let Some(literal) = self.storage[slot].1
                {
                    result.literals.push((value, u128::from(literal)));
                    sort_dedup_if_needed(&mut result.literals);
                }
            }
            Effect::ForgetStorage => {
                for (_, stored) in &mut result.storage {
                    *stored = None;
                }
            }
            _ => {}
        }
        result
    }

    fn across(&self, edge: &Edge) -> Self {
        let mut source = self.clone();
        if let Some((condition, selected)) = edge.condition {
            let start = source.comparisons.partition_point(|&(v, _)| v < condition);
            let mut added_relations = false;
            for &(_, relation) in source.comparisons[start..]
                .iter()
                .take_while(|&&(value, _)| value == condition)
            {
                let relation = if selected {
                    relation
                } else {
                    relation.negated()
                };
                if source.relations.binary_search(&relation).is_err() {
                    source.relations.push(relation);
                    added_relations = true;
                }
            }
            if added_relations {
                sort_dedup_if_needed(&mut source.relations);
            }
        }
        if !edge.enters_block {
            return source;
        }
        if edge.bindings.len() != edge.parameters.len()
            || edge.parameters.iter().any(|(parameter, scalar_type)| {
                let mut matched = None;
                for binding in &edge.bindings {
                    if binding.parameter == *parameter {
                        if matched.is_some() {
                            return true;
                        }
                        matched = Some(binding);
                    }
                }
                let Some(binding) = matched else {
                    return true;
                };
                binding.scalar_type != *scalar_type
                    || source
                        .types
                        .binary_search(&(binding.argument, *scalar_type))
                        .is_err()
            })
        {
            return Self::default();
        }
        if edge.parameters.is_empty() {
            source.storage.clear();
            sort_dedup_if_needed(&mut source.relations);
            sort_dedup_if_needed(&mut source.comparisons);
            sort_dedup_if_needed(&mut source.types);
            sort_dedup_if_needed(&mut source.literals);
            return source;
        }
        fn for_each_alias(edge: &Edge, value: ValueId, mut visit: impl FnMut(ValueId)) {
            if !edge
                .parameters
                .iter()
                .any(|(parameter, _)| *parameter == value)
            {
                visit(value);
            }
            for binding in &edge.bindings {
                if binding.argument == value {
                    visit(binding.parameter);
                }
            }
        }
        fn for_each_term_alias(edge: &Edge, term: Term, mut visit: impl FnMut(Term)) {
            match term {
                Term::Value(value) => {
                    for_each_alias(edge, value, |alias| visit(Term::Value(alias)))
                }
                Term::Unsigned(_) => visit(term),
            }
        }
        let mut result = Self::default();
        for &(value, scalar_type) in &source.types {
            for_each_alias(edge, value, |alias| result.types.push((alias, scalar_type)));
        }
        for &(value, literal) in &source.literals {
            for_each_alias(edge, value, |alias| result.literals.push((alias, literal)));
        }
        for relation in &source.relations {
            for_each_term_alias(edge, relation.left, |left| {
                for_each_term_alias(edge, relation.right, |right| {
                    result.relations.push(Relation {
                        left,
                        right,
                        strict: relation.strict,
                    });
                });
            });
        }
        for &(value, relation) in &source.comparisons {
            for_each_alias(edge, value, |alias| {
                for_each_term_alias(edge, relation.left, |left| {
                    for_each_term_alias(edge, relation.right, |right| {
                        result.comparisons.push((
                            alias,
                            Relation {
                                left,
                                right,
                                strict: relation.strict,
                            },
                        ));
                    });
                });
            });
        }
        sort_dedup_if_needed(&mut result.relations);
        sort_dedup_if_needed(&mut result.comparisons);
        sort_dedup_if_needed(&mut result.types);
        sort_dedup_if_needed(&mut result.literals);
        result
    }
}

fn retain_sorted_intersection<T: Ord>(left: &mut Vec<T>, right: &[T]) {
    let mut right_index = 0usize;
    left.retain(|item| {
        while right_index < right.len() && &right[right_index] < item {
            right_index += 1;
        }
        right_index < right.len() && &right[right_index] == item
    });
}

fn retain_sorted_storage_intersection(
    left: &mut Vec<(PlaceId, Option<u64>)>,
    right: &[(PlaceId, Option<u64>)],
) {
    let mut right_index = 0usize;
    left.retain_mut(|(place, value)| {
        while right_index < right.len() && right[right_index].0 < *place {
            right_index += 1;
        }
        if right_index < right.len() && right[right_index].0 == *place {
            if *value != right[right_index].1 {
                *value = None;
            }
            right_index += 1;
            true
        } else {
            false
        }
    });
}

fn sort_dedup_if_needed<T: Ord>(items: &mut Vec<T>) {
    if items.len() <= 1 || items.windows(2).all(|pair| pair[0] < pair[1]) {
        return;
    }
    if !items.is_sorted() {
        items.sort_unstable();
    }
    items.dedup();
}

pub struct ScalarOrdering {
    steps: Vec<Step>,
    states: Vec<Option<State>>, // Entry state for each step; `None` for unreachable, cyclic, or malformed graphs.
}

impl ScalarOrdering {
    pub fn new(steps: Vec<Step>, entry: Position, parameters: Vec<(ValueId, ScalarType)>) -> Self {
        Self::with_contracts(steps, entry, parameters, &[], Vec::new())
    }

    pub fn with_contracts(
        steps: Vec<Step>,
        entry: Position,
        parameters: Vec<(ValueId, ScalarType)>,
        entry_requirements: &[Proposition],
        mut normal_returns: Vec<(Position, Vec<Proposition>)>,
    ) -> Self {
        let positions = steps.iter().map(|step| step.position).collect::<Vec<_>>();
        let mut result = Self {
            states: vec![None; steps.len()],
            steps,
        };
        let has_duplicate_positions = if positions.windows(2).all(|pair| pair[0] < pair[1]) {
            false
        } else {
            let mut sorted_positions = positions.clone();
            if !sorted_positions.is_sorted() {
                sorted_positions.sort_unstable();
            }
            sorted_positions.windows(2).any(|pair| pair[0] == pair[1])
        };
        if result.steps.iter().any(|step| {
            step.successors
                .iter()
                .any(|edge| edge.target >= result.steps.len())
        }) || has_duplicate_positions
        {
            return result;
        }
        let Some(entry) = positions.iter().position(|position| *position == entry) else {
            return result;
        };
        let mut reachable = vec![false; positions.len()];
        let mut pending = vec![entry];
        while let Some(index) = pending.pop() {
            if std::mem::replace(&mut reachable[index], true) {
                continue;
            }
            pending.extend(
                result.steps[index]
                    .successors
                    .iter()
                    .map(|edge| edge.target),
            );
        }
        let mut remaining = vec![0usize; positions.len()];
        for (_, step) in result
            .steps
            .iter()
            .enumerate()
            .filter(|(index, _)| reachable[*index])
        {
            for edge in &step.successors {
                remaining[edge.target] += 1;
            }
        }
        if normal_returns.len() > 1 && !normal_returns.is_sorted_by_key(|(position, _)| *position) {
            normal_returns.sort_by_key(|(position, _)| *position);
        }
        let mut queue = VecDeque::new();
        let mut arrivals = vec![None::<State>; positions.len()];
        let mut initial = State {
            types: parameters,
            ..State::default()
        };
        sort_dedup_if_needed(&mut initial.types);
        initial.assume(entry_requirements);
        arrivals[entry] = Some(initial);
        if remaining[entry] == 0 {
            queue.push_back(entry);
        }
        while let Some(index) = queue.pop_front() {
            let state = arrivals[index].take().unwrap_or_default();
            let mut output = state.after(&result.steps[index]);
            let step_position = result.steps[index].position;
            if !normal_returns.is_empty() {
                let start = normal_returns.partition_point(|(pos, _)| *pos < step_position);
                for (pos, guarantees) in &normal_returns[start..] {
                    if *pos != step_position {
                        break;
                    }
                    output.assume(guarantees);
                }
            }
            result.states[index] = Some(state);
            for edge in &result.steps[index].successors {
                let arrival = output.across(edge);
                if let Some(current) = &mut arrivals[edge.target] {
                    current.intersect(&arrival);
                } else {
                    arrivals[edge.target] = Some(arrival);
                }
                remaining[edge.target] -= 1;
                if remaining[edge.target] == 0 {
                    queue.push_back(edge.target);
                }
            }
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn u64_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn val(id: u64) -> ValueId {
        ValueId::new(id).unwrap()
    }

    fn place(id: u64) -> PlaceId {
        PlaceId::new(id).unwrap()
    }

    fn block(id: u64) -> BlockId {
        BlockId::new(id).unwrap()
    }

    #[test]
    fn known_unsigned_uses_two_bfs_bounds_and_rejects_contradictory_or_open() {
        let mut state = State {
            types: vec![
                (val(1), u64_type()),
                (val(2), u64_type()),
                (val(3), u64_type()),
            ],
            relations: vec![
                Relation {
                    left: Term::Unsigned(7),
                    right: Term::Value(val(1)),
                    strict: false,
                },
                Relation {
                    left: Term::Value(val(1)),
                    right: Term::Value(val(2)),
                    strict: false,
                },
                Relation {
                    left: Term::Value(val(2)),
                    right: Term::Unsigned(7),
                    strict: false,
                },
                Relation {
                    left: Term::Unsigned(3),
                    right: Term::Value(val(3)),
                    strict: false,
                },
                Relation {
                    left: Term::Value(val(3)),
                    right: Term::Unsigned(9),
                    strict: false,
                },
            ],
            ..State::default()
        };
        sort_dedup_if_needed(&mut state.types);
        sort_dedup_if_needed(&mut state.relations);

        assert_eq!(state.known_unsigned(val(1)), Some(7));
        assert_eq!(state.known_unsigned(val(2)), Some(7));
        assert_eq!(state.known_unsigned(val(3)), None);

        // Adding contradictory `9 <= v1` makes both 7 and 9 match -> None.
        state.relations.push(Relation {
            left: Term::Unsigned(9),
            right: Term::Value(val(1)),
            strict: false,
        });
        sort_dedup_if_needed(&mut state.relations);
        assert_eq!(state.known_unsigned(val(1)), None);
    }

    #[test]
    fn sorted_state_intersect_merges_storage_and_relations() {
        let mut left = State {
            types: vec![(val(1), u64_type()), (val(2), u64_type())],
            relations: vec![
                Relation {
                    left: Term::Value(val(1)),
                    right: Term::Unsigned(10),
                    strict: false,
                },
                Relation {
                    left: Term::Value(val(2)),
                    right: Term::Unsigned(20),
                    strict: true,
                },
            ],
            storage: vec![
                (place(1), Some(42)),
                (place(2), Some(7)),
                (place(5), Some(9)),
            ],
            ..State::default()
        };
        let right = State {
            types: vec![(val(1), u64_type())],
            relations: vec![Relation {
                left: Term::Value(val(1)),
                right: Term::Unsigned(10),
                strict: false,
            }],
            storage: vec![(place(1), Some(42)), (place(2), Some(8))],
            ..State::default()
        };
        left.intersect(&right);
        assert_eq!(left.types, vec![(val(1), u64_type())]);
        assert_eq!(left.relations.len(), 1);
        assert_eq!(left.storage, vec![(place(1), Some(42)), (place(2), None)]);
    }

    #[test]
    fn with_contracts_sorts_normal_returns_and_propagates_storage_constants() {
        let steps = vec![
            Step {
                position: (block(1), 0),
                definitions: vec![(val(1), u64_type())],
                effect: Effect::UnsignedLiteral {
                    result: val(1),
                    value: 11,
                },
                successors: vec![Edge {
                    target: 1,
                    enters_block: false,
                    parameters: Vec::new(),
                    bindings: Vec::new(),
                    condition: None,
                }],
            },
            Step {
                position: (block(1), 1),
                definitions: Vec::new(),
                effect: Effect::EstablishStorage {
                    place: place(1),
                    value: val(1),
                },
                successors: vec![Edge {
                    target: 2,
                    enters_block: false,
                    parameters: Vec::new(),
                    bindings: Vec::new(),
                    condition: None,
                }],
            },
            Step {
                position: (block(1), 2),
                definitions: vec![(val(2), u64_type())],
                effect: Effect::ReadStorage {
                    place: place(1),
                    result: val(2),
                },
                successors: Vec::new(),
            },
        ];
        let ordering = ScalarOrdering::with_contracts(
            steps,
            (block(1), 0),
            Vec::new(),
            &[],
            vec![((block(1), 2), Vec::new()), ((block(1), 0), Vec::new())],
        );
        let read_state = ordering.states[2].as_ref().expect("reachable read step");
        assert_eq!(read_state.storage, vec![(place(1), Some(11))]);
        let after_read = read_state.after(&ordering.steps[2]);
        assert_eq!(after_read.known_unsigned(val(2)), Some(11));
    }

    #[test]
    fn visited_term_set_promotes_clears_and_deduplicates() {
        let mut set = VisitedTermSet::default();
        for step in (1..=48u64).rev() {
            let term = if step % 2 == 0 {
                Term::Value(val(step))
            } else {
                Term::Unsigned(step * 7)
            };
            assert!(set.insert(term));
        }
        assert!(set.slots.is_some());
        assert!(!set.insert(Term::Value(val(16))));
        assert!(!set.insert(Term::Unsigned(35)));
        set.clear();
        assert!(set.entries.is_empty());
        assert!(set.insert(Term::Value(val(16))));
        assert!(set.insert(Term::Unsigned(35)));
    }
}
