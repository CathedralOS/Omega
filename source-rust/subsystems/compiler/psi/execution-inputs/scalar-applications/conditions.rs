// Selects the applicable range, predicate, and completion conditions for a scalar evaluation scope (`ScalarConditionSelection`) and provides dense/sorted lookup helpers.

use numerics::integer_bounds::IntegerBoundStep;
use numerics::scalar_predicates::PredicateNode;
use semantic_vocabulary::{BoundaryMachineId, MachineId, ScalarApplicationId};
use terminal_psi::{
    ProofApplicationScope, ProofDeclarationId, ScalarCompletionCondition, ScalarConditionSubject,
    ScalarConditions, ScalarRangeCondition, ScalarRangeObservation, ScalarRangeRequirement,
    TargetMachineCallable,
};

use terminal_semantics::scalar_conditions::{
    ConditionPosition, invocation_declarations, proof_provider_edges, visit_condition_applications,
    visit_condition_rows,
};
pub(super) fn invocation_membership(
    scope: &ProofApplicationScope,
    providers: &[(ProofDeclarationId, ProofDeclarationId)],
    roots: &[ProofDeclarationId],
) -> (Vec<ProofDeclarationId>, Vec<ProofDeclarationId>) {
    let machines = scope
        .applications()
        .invocation_reachability(providers, roots)
        .machines;
    let declarations = invocation_declarations(scope, roots, &machines);
    (machines, declarations)
}

pub struct ScalarConditionSelection<'artifact> {
    proof_scope: &'artifact ProofApplicationScope,
    conditions: &'artifact ScalarConditions,
    target: Option<std::sync::Arc<str>>,
    primary: bool,
    providers: Vec<(BoundaryMachineId, MachineId)>,
    ranges: Vec<usize>,      // Selected row indices into `conditions.ranges()`.
    predicates: Vec<usize>,  // Selected row indices into `conditions.predicates()`.
    completions: Vec<usize>, // Selected row indices into `conditions.completions()`.
    application_machines: Option<Vec<terminal_psi::ProofDeclarationId>>, // `None` for `Source` scope (all machines admitted); `Some` for restricted scopes.
    condition_scope: super::ScalarConditionScope,
}

impl<'artifact> ScalarConditionSelection<'artifact> {
    pub(crate) fn select<'scope>(
        scope: &'artifact ProofApplicationScope,
        conditions: &'artifact ScalarConditions,
        target: impl Into<Option<&'scope str>>,
        primary: bool,
        providers: impl IntoIterator<Item = (BoundaryMachineId, MachineId)>,
        demanded: &[ScalarApplicationId],
        condition_scope: &super::ScalarConditionScope,
    ) -> Result<Self, String> {
        let target = target.into();
        let providers: Vec<_> = providers.into_iter().collect();
        let selected = proof_provider_edges(scope, providers.iter().copied())?;
        let applications = scope.applications();
        let (machines, declarations) = match condition_scope {
            super::ScalarConditionScope::Source => {
                applications.membership(primary, &selected, None)
            }
            super::ScalarConditionScope::SourceRoots(roots) => {
                applications.membership(primary, &selected, Some(roots))
            }
            super::ScalarConditionScope::Invocation(roots) => {
                invocation_membership(scope, &selected, roots)
            }
            super::ScalarConditionScope::AbiStorage(_) => (Vec::new(), Vec::new()),
        };
        let source_formation = !matches!(
            condition_scope,
            super::ScalarConditionScope::Invocation(_) | super::ScalarConditionScope::AbiStorage(_)
        );
        let all_declarations = applications.declarations();
        let machines_lookup = LookupSlice::new(&machines);
        let declarations_lookup = LookupSlice::new(&declarations);
        let all_declarations_lookup = LookupSlice::new(all_declarations);
        let demanded_lookup = LookupSlice::new(demanded);
        let applies = |subject, address_model| match subject {
            ScalarConditionSubject::Module => true,
            ScalarConditionSubject::Declaration(owner) => {
                machines_lookup.contains(&owner)
                    || (address_model
                        && (declarations_lookup.contains(&owner)
                            || (source_formation
                                && primary
                                && all_declarations_lookup.contains(&owner))))
            }
            ScalarConditionSubject::Application(application) => {
                demanded_lookup.contains(&application)
            }
        };
        let mut ranges = Vec::new();
        let mut predicates = Vec::new();
        let mut completions = Vec::new();
        visit_condition_rows(conditions, |subject, address_model, position| {
            if applies(subject, address_model) {
                match position {
                    ConditionPosition::Range(position) => ranges.push(position),
                    ConditionPosition::Predicate(position) => predicates.push(position),
                    ConditionPosition::Completion(position) => completions.push(position),
                }
            }
        })?;
        Ok(Self {
            proof_scope: scope,
            conditions,
            target: target.map(std::sync::Arc::from),
            primary,
            providers,
            ranges,
            predicates,
            completions,
            application_machines: (!matches!(condition_scope, super::ScalarConditionScope::Source))
                .then_some(machines),
            condition_scope: condition_scope.clone(),
        })
    }

    pub(crate) fn application_machines(&self) -> Option<&[terminal_psi::ProofDeclarationId]> {
        self.application_machines.as_deref()
    }

    pub(crate) fn scope(&self) -> &super::ScalarConditionScope {
        &self.condition_scope
    }

    pub(super) fn include_completed(&mut self, previous: &super::CompletedScalarConditions) {
        merge_completed_positions(&mut self.ranges, &previous.ranges);
        merge_completed_positions(&mut self.predicates, &previous.predicates);
        merge_completed_positions(&mut self.completions, &previous.completions);
    }

    pub fn include_evaluation_entry(&mut self, entry: MachineId) -> Result<(), String> {
        if !matches!(
            self.condition_scope,
            super::ScalarConditionScope::Invocation(_) | super::ScalarConditionScope::AbiStorage(_)
        ) {
            return Ok(());
        }
        let declaration = self
            .proof_scope
            .callable_declaration(TargetMachineCallable::Machine(entry))
            .ok_or("scalar evaluation entry has no checked proof declaration")?;
        if self.application_machines.as_ref().is_some_and(|machines| {
            if machines.len() > LINEAR_LOOKUP_LIMIT && machines.is_sorted() {
                sorted_slice_contains(machines, &declaration)
            } else {
                machines.contains(&declaration)
            }
        }) {
            return Ok(());
        }
        let extra = Self::select(
            self.proof_scope,
            self.conditions,
            self.target.as_deref(),
            self.primary,
            self.providers.iter().copied(),
            &[],
            &super::ScalarConditionScope::Invocation(vec![declaration]),
        )?;
        extend_unique(&mut self.ranges, extra.ranges);
        extend_unique(&mut self.predicates, extra.predicates);
        extend_unique(&mut self.completions, extra.completions);
        if let (Some(machines), Some(extra)) =
            (&mut self.application_machines, extra.application_machines)
        {
            extend_unique(machines, extra);
        }
        Ok(())
    }

    pub fn ranges(&self) -> &[usize] {
        &self.ranges
    }
    pub fn predicates(&self) -> &[usize] {
        &self.predicates
    }

    pub fn completions(&self) -> &[usize] {
        &self.completions
    }

    pub(crate) fn matches(
        &self,
        observations: &super::ScalarApplicationObservations<'_>,
        primary: Option<&str>,
    ) -> bool {
        std::ptr::eq(
            self.conditions,
            &observations
                .artifact()
                .module()
                .scalars
                .scalar_applications
                .conditions,
        ) && self.target.as_deref() == observations.target()
            && self.primary == (self.target.as_deref() == primary)
            && self.condition_scope == observations.condition_scope
            && self
                .providers
                .iter()
                .copied()
                .eq(observations.providers().providers())
    }

    pub fn include_applications(&mut self, demanded: &[ScalarApplicationId]) {
        if demanded.is_empty() {
            return;
        }
        let demanded_lookup = LookupSlice::new(demanded);
        let initial_ranges = self.ranges.len();
        for (position, condition) in self.conditions.ranges().iter().enumerate() {
            if matches!(condition, ScalarRangeCondition::Range { subject: ScalarConditionSubject::Application(application), .. } if demanded_lookup.contains(application))
            {
                self.ranges.push(position);
            }
        }
        if self.ranges.len() > initial_ranges {
            if !self.ranges.is_sorted() {
                self.ranges.sort_unstable();
            }
            self.ranges.dedup();
        }
        let initial_predicates = self.predicates.len();
        for (position, condition) in self.conditions.predicates().iter().enumerate() {
            if matches!(condition.subject, ScalarConditionSubject::Application(application) if demanded_lookup.contains(&application))
            {
                self.predicates.push(position);
            }
        }
        if self.predicates.len() > initial_predicates {
            if !self.predicates.is_sorted() {
                self.predicates.sort_unstable();
            }
            self.predicates.dedup();
        }
        let initial_completions = self.completions.len();
        for (position, condition) in self.conditions.completions().iter().enumerate() {
            if matches!(condition, ScalarCompletionCondition::Complete { subject: ScalarConditionSubject::Application(application), .. } if demanded_lookup.contains(application))
            {
                self.completions.push(position);
            }
        }
        if self.completions.len() > initial_completions {
            if !self.completions.is_sorted() {
                self.completions.sort_unstable();
            }
            self.completions.dedup();
        }
    }

    pub fn discharge_ready(
        &self,
        observations: &super::ScalarApplicationObservations<'_>,
    ) -> Result<(), String> {
        if !std::ptr::eq(
            self.conditions,
            &observations
                .artifact()
                .module()
                .scalars
                .scalar_applications
                .conditions,
        ) {
            return Err("scalar condition selection names another artifact".into());
        }
        for &position in &self.predicates {
            let mut ready = true;
            for (_, node) in self.conditions.predicates()[position].nodes().iter() {
                if let PredicateNode::Leaf(observation) = &node.0 {
                    ready &= observations.observation_ready(observation)?;
                }
            }
            if ready {
                observations.discharge_predicate(position)?;
            }
        }
        for &position in &self.ranges {
            let condition = &self.conditions.ranges()[position];
            let ScalarRangeCondition::Range { requirement, .. } = condition else {
                return Err("scalar range condition is absent".into());
            };
            if matches!(requirement, ScalarRangeRequirement::AddressModel) {
                continue;
            }
            let mut ready = true;
            for step in self.conditions.steps(condition)? {
                if let IntegerBoundStep::Observation(observation) = step {
                    ready &= observations.observation_ready(observation)?;
                }
            }
            if ready {
                observations.discharge_range(position, None)?;
            }
        }
        Ok(())
    }

    pub fn observations(&self) -> Result<Vec<&'artifact ScalarRangeObservation>, String> {
        let mut observations = Vec::new();
        for &position in &self.ranges {
            for step in self.conditions.steps(&self.conditions.ranges()[position])? {
                if let IntegerBoundStep::Observation(observation) = step {
                    observations.push(observation);
                }
            }
        }
        for &position in &self.predicates {
            for (_, node) in self.conditions.predicates()[position].nodes().iter() {
                if let PredicateNode::Leaf(observation) = &node.0 {
                    observations.push(observation);
                }
            }
        }
        Ok(observations)
    }

    fn rows(&self) -> impl Iterator<Item = ConditionPosition> + '_ {
        self.completions
            .iter()
            .copied()
            .map(ConditionPosition::Completion)
            .chain(self.ranges.iter().copied().map(ConditionPosition::Range))
            .chain(
                self.predicates
                    .iter()
                    .copied()
                    .map(ConditionPosition::Predicate),
            )
    }

    pub fn applications(&self) -> Result<Vec<ScalarApplicationId>, String> {
        let mut unique = UniqueScalarApplications::default();
        for row in self.rows() {
            visit_condition_applications(self.conditions, row, |application| {
                unique.push(application);
            })?;
        }
        Ok(unique.into_vec())
    }
}

const LINEAR_LOOKUP_LIMIT: usize = 16;

pub(crate) fn sorted_slice_contains<T: Ord>(items: &[T], needle: &T) -> bool {
    let Some(first) = items.first() else {
        return false;
    };
    if needle <= first {
        return needle == first;
    }
    let last_index = items.len() - 1;
    let last = &items[last_index];
    if needle >= last {
        return needle == last;
    }
    if last_index <= 1 {
        return false;
    }
    items[1..last_index].binary_search(needle).is_ok()
}

pub(crate) fn sorted_position_contains(positions: &[usize], position: usize) -> bool {
    let Some(&first) = positions.first() else {
        return false;
    };
    if positions.get(position) == Some(&position) {
        return true;
    }
    if position <= first {
        return position == first;
    }
    let last_index = positions.len() - 1;
    let last = positions[last_index];
    if position >= last {
        return position == last;
    }
    if last_index <= 1 {
        return false;
    }
    positions[1..last_index].binary_search(&position).is_ok()
}

#[derive(Default)]
struct DenseOrOpenU64Set {
    dense_words: Vec<u64>, // Bitset for values `< DENSE_LIMIT` (65,536).
    overflow_slots: Option<std::sync::Arc<[u64]>>, // Open-addressed table for values `>= DENSE_LIMIT`; `0` is empty sentinel (valid because overflow values are `>= 65,536`).
    overflow_count: usize,
}

impl DenseOrOpenU64Set {
    const DENSE_LIMIT: usize = 65_536;

    #[inline]
    fn is_empty(&self) -> bool {
        self.dense_words.is_empty() && self.overflow_slots.is_none()
    }

    #[inline]
    fn insert(&mut self, value: u64) -> bool {
        if let Ok(slot_index) = usize::try_from(value)
            && slot_index < Self::DENSE_LIMIT
        {
            let word_index = slot_index >> 6;
            let bit_mask = 1u64 << (slot_index & 63);
            if word_index >= self.dense_words.len() {
                self.dense_words.resize(word_index + 1, 0);
            }
            if (self.dense_words[word_index] & bit_mask) != 0 {
                return false;
            }
            self.dense_words[word_index] |= bit_mask;
            return true;
        }
        self.insert_overflow(value)
    }

    fn insert_overflow(&mut self, value: u64) -> bool {
        debug_assert!(value >= Self::DENSE_LIMIT as u64);
        let capacity = self.overflow_slots.as_ref().map_or(0, |slots| slots.len());
        if capacity == 0 {
            self.grow_overflow(32);
        } else if (self.overflow_count + 1) * 4 >= capacity * 3 {
            self.grow_overflow(capacity * 2);
        }
        let slots = self
            .overflow_slots
            .as_mut()
            .and_then(std::sync::Arc::get_mut)
            .expect("overflow u64 table initialized");
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_u64_id(value) as usize) & slot_mask;
        loop {
            let existing = slots[slot_position];
            if existing == 0 {
                slots[slot_position] = value;
                self.overflow_count += 1;
                return true;
            }
            if existing == value {
                return false;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn grow_overflow(&mut self, next_capacity: usize) {
        let mut next_slots = vec![0u64; next_capacity];
        let slot_mask = next_capacity - 1;
        if let Some(previous_slots) = self.overflow_slots.take() {
            for existing in previous_slots.iter().copied().filter(|&raw| raw != 0) {
                let mut slot_position = (mix_u64_id(existing) as usize) & slot_mask;
                while next_slots[slot_position] != 0 {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                next_slots[slot_position] = existing;
            }
        }
        self.overflow_slots = Some(std::sync::Arc::from(next_slots));
    }
}

#[inline]
fn mix_u64_id(mut value: u64) -> u64 {
    value ^= value >> 30;
    value = value.wrapping_mul(0xbf58476d1ce4e5b9);
    value ^= value >> 27;
    value = value.wrapping_mul(0x94d049bb133111eb);
    value ^ (value >> 31)
}

#[derive(Default)]
pub(crate) struct UniqueScalarApplications {
    applications: Vec<ScalarApplicationId>,
    seen: DenseOrOpenU64Set,
}

impl UniqueScalarApplications {
    pub(crate) fn push(&mut self, application: ScalarApplicationId) {
        let inserted = if self.applications.len() < LINEAR_LOOKUP_LIMIT && self.seen.is_empty() {
            !self.applications.contains(&application)
        } else {
            if self.seen.is_empty() {
                for &existing in &self.applications {
                    self.seen.insert(existing.get() - 1);
                }
            }
            self.seen.insert(application.get() - 1)
        };
        if inserted {
            self.applications.push(application);
        }
    }

    pub(crate) fn into_vec(self) -> Vec<ScalarApplicationId> {
        self.applications
    }
}

pub(crate) enum LookupSlice<'slice, T> {
    Linear(&'slice [T]),
    Sorted(&'slice [T]),
    OwnedSorted(Vec<T>),
}

impl<'slice, T: Copy + Ord> LookupSlice<'slice, T> {
    pub(crate) fn new(slice: &'slice [T]) -> Self {
        if slice.len() <= LINEAR_LOOKUP_LIMIT {
            Self::Linear(slice)
        } else if slice.is_sorted() {
            Self::Sorted(slice)
        } else {
            let mut sorted = slice.to_vec();
            sorted.sort_unstable();
            sorted.dedup();
            Self::OwnedSorted(sorted)
        }
    }

    pub(crate) fn contains(&self, target: &T) -> bool {
        match self {
            Self::Linear(slice) => slice.contains(target),
            Self::Sorted(slice) => sorted_slice_contains(slice, target),
            Self::OwnedSorted(sorted) => sorted_slice_contains(sorted, target),
        }
    }
}

pub(crate) struct UniqueProofDeclarations {
    declarations: Vec<ProofDeclarationId>,
    seen: DenseOrOpenU64Set,
}

impl UniqueProofDeclarations {
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        Self {
            declarations: Vec::with_capacity(capacity),
            seen: DenseOrOpenU64Set::default(),
        }
    }

    pub(crate) fn push(&mut self, declaration: ProofDeclarationId) {
        let inserted = if self.declarations.len() < LINEAR_LOOKUP_LIMIT && self.seen.is_empty() {
            !self.declarations.contains(&declaration)
        } else {
            if self.seen.is_empty() {
                for &existing in &self.declarations {
                    self.seen.insert(u64::from(existing.0));
                }
            }
            self.seen.insert(u64::from(declaration.0))
        };
        if inserted {
            self.declarations.push(declaration);
        }
    }

    pub(crate) fn into_vec(self) -> Vec<ProofDeclarationId> {
        self.declarations
    }
}

fn merge_completed_positions(selected: &mut Vec<usize>, previous: &[usize]) {
    if previous.is_empty() {
        return;
    }
    selected.extend_from_slice(previous);
    if selected.len() > 1 {
        if !selected.is_sorted() {
            selected.sort_unstable();
        }
        selected.dedup();
    }
}

fn extend_unique<T: Copy + Ord>(selected: &mut Vec<T>, extra: impl IntoIterator<Item = T>) {
    let mut extra = extra.into_iter().peekable();
    if extra.peek().is_none() {
        return;
    }
    if selected.len() <= LINEAR_LOOKUP_LIMIT {
        for value in extra {
            if !selected.contains(&value) {
                selected.push(value);
            }
        }
        return;
    }
    let existing_lookup = LookupSlice::new(selected);
    let mut added: Vec<T> = Vec::new();
    for value in extra {
        if !existing_lookup.contains(&value) {
            added.push(value);
        }
    }
    drop(existing_lookup);
    if added.is_empty() {
        return;
    }
    if added.len() <= LINEAR_LOOKUP_LIMIT {
        let added_start = selected.len();
        for value in added {
            if !selected[added_start..].contains(&value) {
                selected.push(value);
            }
        }
    } else {
        let mut indexed: Vec<(T, usize)> = added
            .into_iter()
            .enumerate()
            .map(|(order, value)| (value, order))
            .collect();
        if indexed.len() > 1 && !indexed.is_sorted() {
            indexed.sort_unstable();
        }
        indexed.dedup_by(|right, left| left.0 == right.0);
        if indexed.len() > 1 && !indexed.is_sorted_by_key(|&(_, order)| order) {
            indexed.sort_unstable_by_key(|&(_, order)| order);
        }
        selected.extend(indexed.into_iter().map(|(value, _)| value));
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::super::ScalarConditionScope;
    use super::*;
    use arena::Arena;
    use bignum::BigInt;
    use numerics::scalar_predicates::ScalarValue;
    use proof_applications::{
        ProofApplicationCall, ProofApplicationMachine, ProofCallMachine,
        ProofDeclarationDependencies,
    };
    use terminal_psi::{
        ProofCallableAssociation, ProofDeclarationId, ProofScopeDeclaration, ScalarPredicateNode,
        TerminalIdentityIndex,
    };

    fn fixture() -> (ProofApplicationScope, ScalarConditions) {
        let mut scope = ProofApplicationScope::default();
        for _ in 1..=7 {
            scope
                .declarations
                .insert(ProofScopeDeclaration::Nominal(TerminalIdentityIndex(1)));
        }
        for ordinal in 1..=3 {
            scope.plan.machines.insert(ProofApplicationMachine {
                machine: ProofDeclarationId(ordinal),
                product_selected: true,
                ..Default::default()
            });
        }
        let call = scope.calls.calls.insert_many([ProofApplicationCall {
            callee: ProofDeclarationId(6),
            ..Default::default()
        }]);
        scope.calls.insert_machine(ProofCallMachine {
            machine: ProofDeclarationId(1),
            calls: call,
            ..Default::default()
        });
        scope.plan.declarations = scope
            .plan
            .symbols
            .insert_many([ProofDeclarationId(4), ProofDeclarationId(5)]);
        let dependency = scope.plan.symbols.insert_many([ProofDeclarationId(4)]);
        scope
            .plan
            .declaration_dependencies
            .insert(ProofDeclarationDependencies {
                declaration: ProofDeclarationId(2),
                dependencies: dependency,
                ..Default::default()
            });
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: ProofDeclarationId(6),
            callable: TargetMachineCallable::Boundary(BoundaryMachineId::new(1).unwrap()),
        });
        for ordinal in 2..=3 {
            scope.callables.insert(ProofCallableAssociation::Callable {
                declaration: ProofDeclarationId(ordinal),
                callable: TargetMachineCallable::Machine(
                    MachineId::new(u64::from(ordinal)).unwrap(),
                ),
            });
            scope
                .plan
                .provider_candidates
                .insert((ProofDeclarationId(6), ProofDeclarationId(ordinal)));
        }
        let mut conditions = ScalarConditions::default();
        let pending = ScalarApplicationId::new(7).unwrap();
        for subject in (1..=5)
            .map(|id| ScalarConditionSubject::Declaration(ProofDeclarationId(id)))
            .chain([
                ScalarConditionSubject::Module,
                ScalarConditionSubject::Application(pending),
            ])
        {
            conditions
                .retain_range(
                    subject,
                    semantic_vocabulary::ScalarConditionRole::Prerequisite,
                    ScalarRangeRequirement::AddressModel,
                    vec![IntegerBoundStep::Observation(
                        ScalarRangeObservation::Application(pending),
                    )],
                )
                .unwrap();
            let mut nodes = Arena::new();
            let root = nodes.insert(ScalarPredicateNode(PredicateNode::Value(
                ScalarValue::Boolean(true),
            )));
            conditions
                .retain_predicate(
                    subject,
                    semantic_vocabulary::ScalarConditionRole::Prerequisite,
                    "scope test".into(),
                    nodes,
                    root,
                )
                .unwrap();
        }
        conditions
            .retain_range(
                ScalarConditionSubject::Declaration(ProofDeclarationId(4)),
                semantic_vocabulary::ScalarConditionRole::Prerequisite,
                ScalarRangeRequirement::Fixed {
                    minimum: BigInt::from_u64(0),
                    maximum: BigInt::from_u64(255),
                },
                vec![IntegerBoundStep::Bounds {
                    low: BigInt::from_u64(0),
                    high: BigInt::from_u64(0),
                }],
            )
            .unwrap();
        (scope, conditions)
    }

    #[test]
    fn scalar_condition_scope_uses_selected_edges_not_available_candidates() {
        let (scope, conditions) = fixture();
        let boundary = BoundaryMachineId::new(1).unwrap();
        let roots = ScalarConditionScope::SourceRoots(vec![ProofDeclarationId(1)]);
        for (body, ranges, predicates) in [
            (2, vec![0, 1, 3, 5], vec![0, 1, 5]),
            (3, vec![0, 2, 5], vec![0, 2, 5]),
        ] {
            let selected = ScalarConditionSelection::select(
                &scope,
                &conditions,
                "macos_arm64",
                false,
                [(boundary, MachineId::new(body).unwrap())],
                &[],
                &roots,
            )
            .unwrap();
            assert_eq!(selected.ranges(), ranges);
            assert_eq!(selected.predicates(), predicates);
            assert_eq!(
                selected.applications().unwrap(),
                [ScalarApplicationId::new(7).unwrap()]
            );
        }
        let none = ScalarConditionSelection::select(
            &scope,
            &conditions,
            "macos_arm64",
            false,
            [],
            &[],
            &roots,
        )
        .unwrap();
        assert_eq!(none.ranges(), [0, 5]);
        assert!(
            ScalarConditionSelection::select(
                &scope,
                &conditions,
                "macos_arm64",
                false,
                [(boundary, MachineId::new(99).unwrap())],
                &[],
                &roots
            )
            .is_err()
        );
    }

    #[test]
    fn scalar_condition_scope_keeps_primary_formation_and_explicit_entry_demands_separate() {
        let (scope, conditions) = fixture();
        let pending = ScalarApplicationId::new(7).unwrap();
        let secondary = ScalarConditionSelection::select(
            &scope,
            &conditions,
            "windows_x86_64",
            false,
            [],
            &[],
            &ScalarConditionScope::Source,
        )
        .unwrap();
        assert_eq!(secondary.ranges(), [5]);
        assert_eq!(secondary.predicates(), [5]);
        let primary = ScalarConditionSelection::select(
            &scope,
            &conditions,
            "windows_x86_64",
            true,
            [],
            &[pending],
            &ScalarConditionScope::Source,
        )
        .unwrap();
        assert_eq!(primary.ranges(), [0, 1, 2, 3, 4, 5, 6]);
        assert_eq!(primary.predicates(), [0, 1, 2, 5, 6]);
    }

    #[test]
    fn entry_admission_retains_module_and_reached_debts_without_certifying_product_formation() {
        let (scope, mut conditions) = fixture();
        for owner in [2, 4, 5] {
            conditions.retain_completion(
                ScalarConditionSubject::Declaration(ProofDeclarationId(owner)),
                ScalarApplicationId::new(u64::from(owner)).unwrap(),
            );
        }
        let roots = [ProofDeclarationId(2)];
        let select = |scope_kind| {
            ScalarConditionSelection::select(
                &scope,
                &conditions,
                "windows_x86_64",
                true,
                [],
                &[],
                &scope_kind,
            )
            .unwrap()
        };
        let mut entry = select(ScalarConditionScope::Invocation(roots.to_vec()));
        assert_eq!(entry.ranges(), [1, 3, 5]);
        assert_eq!(entry.predicates(), [1, 5]);
        assert_eq!(entry.completions(), [0, 1]);
        let product = select(ScalarConditionScope::SourceRoots(roots.to_vec()));
        assert!(product.ranges().contains(&4));
        assert_eq!(product.completions(), [0, 1, 2]);

        entry
            .include_evaluation_entry(MachineId::new(3).unwrap())
            .unwrap();
        let mut predicates = entry.predicates().to_vec();
        predicates.sort_unstable();
        assert_eq!(predicates, [1, 2, 5]);
        assert!(!entry.ranges().contains(&4));
        assert_eq!(
            entry.scope(),
            &ScalarConditionScope::Invocation(roots.to_vec())
        );
    }

    #[test]
    fn abi_storage_demands_keep_actual_helper_debt_without_product_declarations() {
        let (scope, mut conditions) = fixture();
        let pending = ScalarApplicationId::new(7).unwrap();
        conditions.retain_completion(
            ScalarConditionSubject::Declaration(ProofDeclarationId(5)),
            ScalarApplicationId::new(5).unwrap(),
        );
        let mut nodes = Arena::new();
        let root = nodes.insert(ScalarPredicateNode(PredicateNode::Value(
            ScalarValue::Boolean(false),
        )));
        let helper_refusal = conditions.predicates().len();
        conditions
            .retain_predicate(
                ScalarConditionSubject::Declaration(ProofDeclarationId(3)),
                semantic_vocabulary::ScalarConditionRole::Prerequisite,
                "actual scalar helper must satisfy this condition".into(),
                nodes,
                root,
            )
            .unwrap();
        let abi_scope = ScalarConditionScope::AbiStorage(super::super::AbiStorageScope {
            declaration: semantic_vocabulary::CallingAbiIdentity {
                requirement_identity: "exact boundary".into(),
                declaring_application: "exact declaring application".into(),
                operands: Vec::new(),
            },
            applications: vec![pending],
        });
        let mut selected = ScalarConditionSelection::select(
            &scope,
            &conditions,
            "macos_arm64",
            true,
            [],
            &[pending],
            &abi_scope,
        )
        .unwrap();
        assert_eq!(selected.ranges(), [5, 6]);
        assert_eq!(selected.predicates(), [5, 6]);
        assert!(selected.completions().is_empty());
        assert_eq!(selected.application_machines(), Some([].as_slice()));

        selected
            .include_evaluation_entry(MachineId::new(3).unwrap())
            .unwrap();
        assert!(selected.predicates().contains(&helper_refusal));
        assert!(selected.predicates().contains(&2));
        assert!(!selected.predicates().contains(&4));
        assert!(selected.completions().is_empty());
        assert_eq!(selected.scope(), &abi_scope);
    }

    #[test]
    fn lookup_slice_and_extend_unique_preserve_order_across_sorted_and_unsorted_inputs() {
        let sorted: Vec<u64> = (1..=20).map(|step| step * 2).collect();
        let sorted_lookup = LookupSlice::new(&sorted);
        assert!(matches!(sorted_lookup, LookupSlice::Sorted(_)));
        assert!(sorted_lookup.contains(&2));
        assert!(sorted_lookup.contains(&20));
        assert!(sorted_lookup.contains(&40));
        assert!(!sorted_lookup.contains(&1));
        assert!(!sorted_lookup.contains(&3));
        assert!(!sorted_lookup.contains(&41));

        assert!(!sorted_position_contains(&[], 0));
        assert!(sorted_position_contains(&[0, 1, 2], 0));
        assert!(sorted_position_contains(&[0, 1, 2], 2));
        assert!(!sorted_position_contains(&[0, 1, 2], 3));
        assert!(sorted_position_contains(&[3, 7, 11, 19], 3));
        assert!(sorted_position_contains(&[3, 7, 11, 19], 11));
        assert!(sorted_position_contains(&[3, 7, 11, 19], 19));
        assert!(!sorted_position_contains(&[3, 7, 11, 19], 2));
        assert!(!sorted_position_contains(&[3, 7, 11, 19], 9));
        assert!(!sorted_position_contains(&[3, 7, 11, 19], 20));

        let mut unsorted = sorted.clone();
        unsorted.swap(0, 19);
        let unsorted_lookup = LookupSlice::new(&unsorted);
        assert!(matches!(unsorted_lookup, LookupSlice::OwnedSorted(_)));
        assert!(unsorted_lookup.contains(&2));
        assert!(unsorted_lookup.contains(&40));
        assert!(!unsorted_lookup.contains(&3));

        let mut selected = sorted.clone();
        extend_unique(&mut selected, [4, 41, 41, 1, 2, 1, 43]);
        let mut expected = sorted;
        expected.extend([41, 1, 43]);
        assert_eq!(selected, expected);

        let mut unique = UniqueProofDeclarations::with_capacity(24);
        for raw_id in (1..=20).chain([5, 21, 70_000, 21, 70_000, 69_999]) {
            unique.push(ProofDeclarationId(raw_id));
        }
        let expected_declarations: Vec<ProofDeclarationId> = (1..=21)
            .chain([70_000, 69_999])
            .map(ProofDeclarationId)
            .collect();
        assert_eq!(unique.into_vec(), expected_declarations);
    }
}
