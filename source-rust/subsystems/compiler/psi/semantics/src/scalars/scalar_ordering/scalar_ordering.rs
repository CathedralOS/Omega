use semantic_vocabulary::{
    BlockId, IntegerSign, IntegerType, PlaceId, Proposition, ScalarType, ValueId,
};

pub(crate) mod contracts;
pub use contracts::instantiate_contract_ordering;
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
    relations: Vec<Relation>,
    comparisons: Vec<(ValueId, Relation)>,
    types: Vec<(ValueId, ScalarType)>,
    literals: Vec<(ValueId, u128)>,
    storage: Vec<(PlaceId, Option<u64>)>,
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
        let mut matching = candidates.into_iter().filter(|literal| {
            self.proves(Term::Value(value), Term::Unsigned(*literal), false)
                && self.proves(Term::Unsigned(*literal), Term::Value(value), false)
        });
        let result = matching.next()?;
        matching.next().is_none().then_some(result)
    }

    fn proves(&self, left: Term, right: Term, strict: bool) -> bool {
        let valid = |term| match term {
            Term::Value(value) => self.is_index(value),
            Term::Unsigned(_) => true,
        };
        if !valid(left) || !valid(right) {
            return false;
        }
        if left == right && !strict {
            return true;
        }
        if let (Term::Unsigned(left_value), Term::Unsigned(right_value)) = (left, right)
            && ((!strict && left_value <= right_value) || (strict && left_value < right_value))
        {
            return true;
        }
        let mut constants = Vec::new();
        for relation in &self.relations {
            if let Term::Unsigned(value) = relation.left {
                constants.push(value);
            }
            if let Term::Unsigned(value) = relation.right {
                constants.push(value);
            }
        }
        for (_, literal) in &self.literals {
            if let Ok(value) = u64::try_from(*literal) {
                constants.push(value);
            }
        }
        if let Term::Unsigned(value) = left {
            constants.push(value);
        }
        if let Term::Unsigned(value) = right {
            constants.push(value);
        }
        sort_dedup_if_needed(&mut constants);
        let mut pending = vec![(left, false)];
        let mut visited = Vec::new();
        while let Some((term, already_strict)) = pending.pop() {
            if term == right && (!strict || already_strict) {
                return true;
            }
            if visited.contains(&(term, already_strict)) {
                continue;
            }
            visited.push((term, already_strict));
            match term {
                Term::Unsigned(literal) => {
                    // Advancing only to the immediate next sorted constant
                    // preserves exact transitive reachability across all larger
                    // constants with O(C) edges instead of O(C^2).
                    let next_constant_index = constants.partition_point(|other| *other <= literal);
                    if let Some(&next_constant) = constants.get(next_constant_index) {
                        pending.push((Term::Unsigned(next_constant), true));
                    }
                    for &(value, lit) in &self.literals {
                        if u64::try_from(lit).ok() == Some(literal) {
                            pending.push((Term::Value(value), already_strict));
                        }
                    }
                }
                Term::Value(val) => {
                    for &(value, lit) in &self.literals {
                        if value == val
                            && let Ok(literal) = u64::try_from(lit)
                        {
                            pending.push((Term::Unsigned(literal), already_strict));
                        }
                    }
                }
            }
            for relation in &self.relations {
                if relation.left == term {
                    pending.push((relation.right, already_strict || relation.strict));
                }
            }
        }
        false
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
        self.relations
            .retain(|relation| other.relations.contains(relation));
        self.comparisons
            .retain(|comparison| other.comparisons.contains(comparison));
        self.types.retain(|value| other.types.contains(value));
        self.literals.retain(|value| other.literals.contains(value));
        self.storage.retain_mut(|(place, value)| {
            let Some((_, incoming)) = other.storage.iter().find(|(other, _)| other == place) else {
                return false;
            };
            if value != incoming {
                *value = None;
            }
            true
        });
    }

    fn is_index(&self, value: ValueId) -> bool {
        self.types.contains(&(
            value,
            ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is a valid integer type"),
            ),
        ))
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
                if self.types.contains(&(operand, ScalarType::Boolean))
                    && result_is(result, ScalarType::Boolean) =>
            {
                self.comparisons
                    .iter()
                    .filter(|(value, _)| *value == operand)
                    .map(|(_, relation)| (result, relation.negated()))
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
        for (value, relation) in comparisons {
            if !relation.left.mentions(&defined) && !relation.right.mentions(&defined) {
                result.comparisons.push((value, relation));
            }
        }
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
        }
        match step.effect {
            Effect::EstablishStorage { place, value } => {
                result.storage.retain(|(prior, _)| *prior != place);
                result.storage.push((place, self.known_unsigned(value)));
            }
            Effect::StoreStorage { place, value } => {
                if let Some((_, stored)) =
                    result.storage.iter_mut().find(|(prior, _)| *prior == place)
                {
                    *stored = self.known_unsigned(value);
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
                if let Some((_, Some(literal))) =
                    self.storage.iter().find(|(prior, _)| *prior == place)
                {
                    result.literals.push((value, u128::from(*literal)));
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
            for (_, relation) in source
                .comparisons
                .iter()
                .filter(|(value, _)| *value == condition)
            {
                let relation = if selected {
                    *relation
                } else {
                    relation.negated()
                };
                if !source.relations.contains(&relation) {
                    source.relations.push(relation);
                }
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
                    || !source.types.contains(&(binding.argument, *scalar_type))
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
    states: Vec<Option<State>>,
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
        normal_returns: Vec<(Position, Vec<Proposition>)>,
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
        let mut queue = VecDeque::new();
        let mut arrivals = vec![None::<State>; positions.len()];
        let mut initial = State {
            types: parameters,
            ..State::default()
        };
        initial.assume(entry_requirements);
        arrivals[entry] = Some(initial);
        if remaining[entry] == 0 {
            queue.push_back(entry);
        }
        while let Some(index) = queue.pop_front() {
            let state = arrivals[index].take().unwrap_or_default();
            let mut output = state.after(&result.steps[index]);
            for (_, guarantees) in normal_returns
                .iter()
                .filter(|(position, _)| *position == result.steps[index].position)
            {
                output.assume(guarantees);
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
