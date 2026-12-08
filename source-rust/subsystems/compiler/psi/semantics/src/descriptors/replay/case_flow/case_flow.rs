use super::engine::{DescriptorReadDepth, Replay, State};
use super::*;
use crate::descriptor_lifetimes::DescriptorFlowSource;
use semantic_vocabulary::StructuralCaseId;
use std::sync::Arc;

pub(crate) mod values;
pub(crate) use values::{Storage, Transfer, contains_case};
pub(crate) mod result;
pub(crate) use result::ResultCases;

/// Compact set of active sum cases for one subject. Most case facts name a
/// single variant, so storing singletons inline and sharing multi-variant sets
/// as a sorted, deduplicated `Arc<[StructuralCaseId]>` avoids heap-cloning a
/// `BTreeSet` for every neighbor on a page whenever `LocationMap` copies a page
/// on write.
#[derive(Clone, Debug, Eq)]
pub(super) enum CaseSet {
    Single(StructuralCaseId),
    Many(Arc<[StructuralCaseId]>),
}

impl PartialEq for CaseSet {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Single(left), Self::Single(right)) => left == right,
            (Self::Many(left), Self::Many(right)) => Arc::ptr_eq(left, right) || *left == *right,
            (Self::Single(id), Self::Many(slice)) | (Self::Many(slice), Self::Single(id)) => {
                slice.as_ref() == [*id]
            }
        }
    }
}

impl CaseSet {
    pub(super) fn singleton(case: StructuralCaseId) -> Self {
        Self::Single(case)
    }

    pub(super) fn from_sorted_unique(cases: Vec<StructuralCaseId>) -> Self {
        if cases.len() == 1 {
            Self::Single(cases[0])
        } else {
            Self::Many(Arc::from(cases))
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        match self {
            Self::Single(_) => false,
            Self::Many(slice) => slice.is_empty(),
        }
    }

    pub(super) fn len(&self) -> usize {
        match self {
            Self::Single(_) => 1,
            Self::Many(slice) => slice.len(),
        }
    }

    pub(super) fn contains(&self, case: &StructuralCaseId) -> bool {
        match self {
            Self::Single(id) => id == case,
            Self::Many(slice) => slice.binary_search(case).is_ok(),
        }
    }

    pub(super) fn unique(&self) -> Option<StructuralCaseId> {
        match self {
            Self::Single(id) => Some(*id),
            Self::Many(slice) => (slice.len() == 1).then(|| slice[0]),
        }
    }

    fn as_slice(&self) -> &[StructuralCaseId] {
        match self {
            Self::Single(id) => std::slice::from_ref(id),
            Self::Many(slice) => slice,
        }
    }

    pub(super) fn union(&self, other: &Self) -> Self {
        if self == other {
            return self.clone();
        }
        let left = self.as_slice();
        let right = other.as_slice();
        let mut merged = Vec::with_capacity(left.len() + right.len());
        let (mut i, mut j) = (0, 0);
        while i < left.len() && j < right.len() {
            match left[i].cmp(&right[j]) {
                std::cmp::Ordering::Less => {
                    merged.push(left[i]);
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    merged.push(right[j]);
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    merged.push(left[i]);
                    i += 1;
                    j += 1;
                }
            }
        }
        merged.extend_from_slice(&left[i..]);
        merged.extend_from_slice(&right[j..]);
        if merged.len() == left.len() {
            return self.clone();
        }
        if merged.len() == right.len() {
            return other.clone();
        }
        Self::from_sorted_unique(merged)
    }

    pub(super) fn for_each_try<E>(
        &self,
        mut f: impl FnMut(StructuralCaseId) -> Option<E>,
    ) -> Option<()> {
        for &id in self.as_slice() {
            f(id)?;
        }
        Some(())
    }
}

#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct CurrentCases {
    facts: LocationMap<CaseSet>,
    copies: values::Copies,
}

impl CurrentCases {
    pub(crate) fn is_empty(&self) -> bool {
        self.facts.is_empty() && self.copies.is_empty()
    }

    pub(super) fn excludes_payload(&self, location: &DescriptorLocation) -> bool {
        if self.facts.is_empty()
            || !location
                .path
                .iter()
                .any(|segment| matches!(segment, DescriptorPathSegment::Case(_)))
        {
            return false;
        }
        let mut prefix = DescriptorLocation::whole(location.root);
        for segment in &location.path {
            if let DescriptorPathSegment::Case(case) = segment
                && self
                    .facts
                    .get(&prefix)
                    .is_some_and(|active| !active.is_empty() && !active.contains(case))
            {
                return true;
            }
            prefix.path.push(*segment);
        }
        false
    }
}

pub(crate) fn validate_graph(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
) -> Option<Vec<DescriptorPosition>> {
    machine.validate_invocation_owners()?;
    let entry_node = machine.flow.get(&machine.entry)?;
    let mut entered = std::collections::HashSet::with_capacity_and_hasher(
        machine.flow.len(),
        arena::BuildIndexHasher,
    );
    entered.insert(machine.entry);
    let mut order = Vec::with_capacity(machine.flow.len());
    let mut pending = vec![(machine.entry, entry_node.successors.as_slice(), 0usize)];
    while let Some((position, successors, index)) = pending.last_mut() {
        let Some(edge) = successors.get(*index) else {
            order.push(*position);
            pending.pop();
            continue;
        };
        *index += 1;
        let target = edge.target;
        if entered.insert(target) {
            let node = machine.flow.get(&target)?;
            pending.push((target, node.successors.as_slice(), 0));
        }
    }
    if order.len() != machine.flow.len() {
        return None;
    }
    for (position, predicates) in &machine.case_constructors {
        machine.flow.get(position)?;
        for predicate in predicates {
            valid_subject(replay, machine, predicate)?;
            predicate.subject.exact_location()?;
        }
    }
    for (position, predicates) in &machine.case_successors {
        if predicates.len() != machine.flow.get(position)?.successors.len() {
            return None;
        }
        for (predicate, _) in predicates {
            valid_subject(replay, machine, predicate)?;
        }
    }
    Some(order)
}

fn valid_subject(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    predicate: &DescriptorCasePredicate,
) -> Option<StructuralTypeId> {
    let ty = match &predicate.subject {
        DescriptorFlowSource::Location(location) => {
            machine.location_type_indexed(&replay.type_index, location, None)?
        }
        DescriptorFlowSource::Contents(query) => {
            let root = *machine.place_types.get(&query.root)?;
            query.selected_type_using(replay.types, root, |carrier, path, original| {
                if original {
                    Some(machine.location_type_indexed(
                        &replay.type_index,
                        &DescriptorLocation {
                            root: query.root,
                            path: path.to_vec(),
                        },
                        None,
                    ))
                } else {
                    replay
                        .type_index
                        .resolved_tip(carrier, path, |_, _, _| None)
                }
            })??
        }
        DescriptorFlowSource::Unavailable(_) => return None,
    };
    let (terminal_psi::sum_or_mixed_shape_pattern!(cases)) = &replay.type_index.find(ty)?.shape
    else {
        return None;
    };
    terminal_psi::find_structural_case(cases, predicate.case).map(|_| ty)
}

#[cfg(test)]
pub(crate) fn establish(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    state: &mut State,
    predicate: &DescriptorCasePredicate,
) -> Option<()> {
    valid_subject(replay, machine, predicate)?;
    establish_validated(replay, machine, state, predicate)
}

/// Establish a case fact whose predicate was already checked by `validate_graph`.
pub(crate) fn establish_validated(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    state: &mut State,
    predicate: &DescriptorCasePredicate,
) -> Option<()> {
    let storage =
        replay.canonical_storage(machine, state, predicate.subject.exact_location()?, None)?;
    if state.cases.copies.is_empty() {
        if state
            .cases
            .facts
            .get(&storage)
            .is_some_and(|known| known.unique() == Some(predicate.case))
        {
            return Some(());
        }
        Arc::make_mut(&mut state.cases)
            .facts
            .insert(storage, CaseSet::singleton(predicate.case));
        return Some(());
    }
    let subjects = state
        .cases
        .copies
        .equivalents(&storage, machine.flow.len().saturating_mul(4096).max(4096))?;
    if subjects.iter().all(|subject| {
        state
            .cases
            .facts
            .get(subject)
            .is_some_and(|known| known.unique() == Some(predicate.case))
    }) {
        return Some(());
    }
    let cases = Arc::make_mut(&mut state.cases);
    for subject in subjects {
        cases
            .facts
            .insert(subject, CaseSet::singleton(predicate.case));
    }
    Some(())
}

/// Apply all pre-validated case-constructor predicates at one operation in a
/// single sorted `LocationMap` merge, avoiding O(K^2) `Vec::insert` shifts for
/// large fixed arrays of sum-typed elements (such as `AccessPlan` initialization).
pub(crate) fn establish_batch_validated(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    state: &mut State,
    predicates: &[DescriptorCasePredicate],
) -> Option<()> {
    if predicates.len() <= 1 {
        for predicate in predicates {
            establish_validated(replay, machine, state, predicate)?;
        }
        return Some(());
    }
    let copies_empty = state.cases.copies.is_empty();
    let limit = machine.flow.len().saturating_mul(4096).max(4096);
    let mut entries = Vec::with_capacity(predicates.len());
    for predicate in predicates {
        let storage =
            replay.canonical_storage(machine, state, predicate.subject.exact_location()?, None)?;
        let fact = CaseSet::singleton(predicate.case);
        if copies_empty {
            entries.push((storage, fact));
        } else {
            let subjects = state.cases.copies.equivalents(&storage, limit)?;
            for subject in subjects {
                entries.push((subject, fact.clone()));
            }
        }
    }
    // Stable sort + last-write-wins matches sequential `establish_validated`.
    entries.sort_by(|(a, _), (b, _)| a.cmp(b));
    let mut deduped: Vec<(DescriptorLocation, CaseSet)> = Vec::with_capacity(entries.len());
    for entry in entries {
        if let Some(last) = deduped.last_mut()
            && last.0 == entry.0
        {
            *last = entry;
        } else {
            deduped.push(entry);
        }
    }
    if deduped
        .iter()
        .any(|(target, set)| state.cases.facts.get(target) != Some(set))
    {
        Arc::make_mut(&mut state.cases).facts.extend_sorted(deduped);
    }
    Some(())
}

enum Selection {
    Unknown,
    ExactSingle {
        subject: DescriptorLocation,
        possible: Vec<StructuralCaseId>,
    },
    Exact {
        subjects: BTreeSet<DescriptorLocation>,
        possible: Vec<StructuralCaseId>,
    },
}

fn selection(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    state: &State,
    predicate: &DescriptorCasePredicate,
    truth: bool,
) -> Option<Selection> {
    let ty = valid_subject(replay, machine, predicate)?;
    // A nonsingular query validates the selected carrier but cannot name
    // one cell whose case can be narrowed. Keep every branch feasible.
    let Some(subject) = predicate.subject.exact_location() else {
        return Some(Selection::Unknown);
    };
    let Some(storage) = replay.canonical_storage(machine, state, subject, None) else {
        return Some(Selection::Unknown);
    };
    if truth {
        if state.cases.copies.is_empty() {
            let feasible = state
                .cases
                .facts
                .get(&storage)
                .is_none_or(|known| known.contains(&predicate.case));
            return Some(Selection::ExactSingle {
                subject: storage,
                possible: if feasible {
                    vec![predicate.case]
                } else {
                    Vec::new()
                },
            });
        }
        let subjects = state
            .cases
            .copies
            .equivalents(&storage, machine.flow.len().saturating_mul(4096).max(4096))?;
        let feasible = subjects.iter().all(|subject| {
            state
                .cases
                .facts
                .get(subject)
                .is_none_or(|known| known.contains(&predicate.case))
        });
        return Some(Selection::Exact {
            subjects,
            possible: if feasible {
                vec![predicate.case]
            } else {
                Vec::new()
            },
        });
    }
    let (terminal_psi::sum_or_mixed_shape_pattern!(cases)) = &replay.type_index.find(ty)?.shape
    else {
        return None;
    };
    let mut possible = cases
        .iter()
        .map(|case| case.id)
        .filter(|case| *case != predicate.case)
        .collect::<Vec<_>>();
    possible.sort_unstable();
    possible.dedup();
    if state.cases.copies.is_empty() {
        if let Some(known) = state.cases.facts.get(&storage) {
            possible.retain(|case| known.contains(case));
        }
        return Some(Selection::ExactSingle {
            subject: storage,
            possible,
        });
    }
    let subjects = state
        .cases
        .copies
        .equivalents(&storage, machine.flow.len().saturating_mul(4096).max(4096))?;
    for subject in &subjects {
        if let Some(known) = state.cases.facts.get(subject) {
            possible.retain(|case| known.contains(case));
        }
    }
    Some(Selection::Exact { subjects, possible })
}

pub(crate) fn select(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    state: &mut State,
    predicate: &DescriptorCasePredicate,
    truth: bool,
) -> Option<bool> {
    match selection(replay, machine, state, predicate, truth)? {
        Selection::Unknown => Some(true),
        Selection::ExactSingle { subject, possible } => {
            if possible.is_empty() {
                return Some(false);
            }
            let possible = CaseSet::from_sorted_unique(possible);
            if state.cases.facts.get(&subject) != Some(&possible) {
                Arc::make_mut(&mut state.cases)
                    .facts
                    .insert(subject, possible);
            }
            Some(true)
        }
        Selection::Exact { subjects, possible } => {
            if possible.is_empty() {
                return Some(false);
            }
            let possible = CaseSet::from_sorted_unique(possible);
            if !subjects
                .iter()
                .all(|subject| state.cases.facts.get(subject) == Some(&possible))
            {
                let cases = Arc::make_mut(&mut state.cases);
                for subject in subjects {
                    cases.facts.insert(subject, possible.clone());
                }
            }
            Some(true)
        }
    }
}

/// Apply the arm's syntactic case guard without intersecting against prior
/// `cases.facts`, used only after the reachable fixpoint to populate snapshots
/// for case-pruned exhaustive arms so borrow checks still see live outer loans.
pub(crate) fn assume(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    state: &mut State,
    predicate: &DescriptorCasePredicate,
    truth: bool,
) -> Option<()> {
    let ty = valid_subject(replay, machine, predicate)?;
    let Some(subject) = predicate.subject.exact_location() else {
        return Some(());
    };
    let Some(storage) = replay.canonical_storage(machine, state, subject, None) else {
        return Some(());
    };
    let possible = if truth {
        Some(CaseSet::singleton(predicate.case))
    } else {
        let (terminal_psi::sum_or_mixed_shape_pattern!(cases)) = &replay.type_index.find(ty)?.shape
        else {
            return None;
        };
        let mut possible = cases
            .iter()
            .map(|case| case.id)
            .filter(|case| *case != predicate.case)
            .collect::<Vec<_>>();
        possible.sort_unstable();
        possible.dedup();
        (!possible.is_empty()).then(|| CaseSet::from_sorted_unique(possible))
    };
    if state.cases.copies.is_empty() {
        if state.cases.facts.get(&storage) == possible.as_ref() {
            return Some(());
        }
        let facts = &mut Arc::make_mut(&mut state.cases).facts;
        if let Some(possible) = possible {
            facts.insert(storage, possible);
        } else {
            facts.remove(&storage);
        }
        return Some(());
    }
    let subjects = state
        .cases
        .copies
        .equivalents(&storage, machine.flow.len().saturating_mul(4096).max(4096))?;
    if subjects
        .iter()
        .all(|subject| state.cases.facts.get(subject) == possible.as_ref())
    {
        return Some(());
    }
    let facts = &mut Arc::make_mut(&mut state.cases).facts;
    if let Some(possible) = possible {
        for subject in subjects {
            facts.insert(subject, possible.clone());
        }
    } else {
        for subject in subjects {
            facts.remove(&subject);
        }
    }
    Some(())
}

pub(crate) fn established_case(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    state: &State,
    position: DescriptorPosition,
    successor: Option<(usize, semantic_vocabulary::EdgeId)>,
    subject: &DescriptorLocation,
) -> Option<StructuralCaseId> {
    let storage = replay.canonical_storage_cow(machine, state, subject, None)?;
    fn unique(mut cases: impl Iterator<Item = StructuralCaseId>) -> Option<StructuralCaseId> {
        let first = cases.next()?;
        cases.next().is_none().then_some(first)
    }
    if let Some((ordinal, edge)) = successor {
        if machine.flow.get(&position)?.successors.get(ordinal)?.edge != Some(edge) {
            return None;
        }
        if let Some((predicate, truth)) = machine
            .case_successors
            .get(&position)
            .and_then(|rows| rows.get(ordinal))
        {
            match selection(replay, machine, state, predicate, *truth)? {
                Selection::ExactSingle {
                    subject: selected,
                    possible,
                } => {
                    if selected == *storage.as_ref() {
                        return unique(possible.into_iter());
                    }
                }
                Selection::Exact { subjects, possible } => {
                    if subjects.contains(storage.as_ref()) {
                        return unique(possible.into_iter());
                    }
                }
                Selection::Unknown => return None,
            }
        }
    }
    state.cases.facts.get(storage.as_ref())?.unique()
}

pub(crate) fn membership(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    state: &State,
    predicate: &DescriptorCasePredicate,
) -> FlowFeasibility {
    if valid_subject(replay, machine, predicate).is_none() {
        return FlowFeasibility::Unknown;
    }
    let Some(subject) = predicate.subject.exact_location() else {
        return FlowFeasibility::Unknown;
    };
    let Some(storage) = replay.canonical_storage_cow(machine, state, subject, None) else {
        return FlowFeasibility::Unknown;
    };
    match state.cases.facts.get(storage.as_ref()) {
        Some(cases) if !cases.contains(&predicate.case) => FlowFeasibility::ProvedImpossible,
        Some(_) => FlowFeasibility::Possible,
        None => FlowFeasibility::Unknown,
    }
}

pub(crate) fn established(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    state: &State,
    predicate: &DescriptorCasePredicate,
) -> bool {
    if valid_subject(replay, machine, predicate).is_none() {
        return false;
    }
    let Some(subject) = predicate.subject.exact_location() else {
        return false;
    };
    let Some(storage) = replay.canonical_storage_cow(machine, state, subject, None) else {
        return false;
    };
    state
        .cases
        .facts
        .get(storage.as_ref())
        .is_some_and(|cases| cases.len() == 1 && cases.contains(&predicate.case))
}

pub(crate) fn written_queries(
    machine: &DescriptorMachine,
    position: DescriptorPosition,
) -> Option<Vec<&DescriptorContentsQuery>> {
    let mut queries = Vec::new();
    for query in machine
        .payload_invalidations
        .get(&position)
        .into_iter()
        .flatten()
    {
        queries.push(query.as_ref()?);
    }
    for transfer in machine
        .contents_transfers
        .get(&position)
        .into_iter()
        .flatten()
    {
        queries.push(&transfer.destination);
        if transfer.removes_source {
            queries.push(&transfer.source);
        }
    }
    Some(queries)
}

fn written_locations<'a>(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    before: &State,
    definitions: &'a [DescriptorLocation],
    position: Option<DescriptorPosition>,
    reads: &DescriptorReadDepth<'_>,
) -> Option<std::borrow::Cow<'a, [DescriptorLocation]>> {
    let Some(position) = position else {
        return Some(std::borrow::Cow::Borrowed(definitions));
    };
    if !machine.payload_invalidations.contains_key(&position)
        && !machine.contents_transfers.contains_key(&position)
    {
        return Some(std::borrow::Cow::Borrowed(definitions));
    }
    let mut writes = definitions.to_vec();
    for query in written_queries(machine, position)? {
        let targets = replay.contents_targets_with_depth(machine, before, query, reads)?;
        if targets.is_empty() {
            return None;
        }
        for target in targets {
            let DescriptorPayloadTarget::Storage {
                location,
                completed: None,
            } = target
            else {
                return None;
            };
            writes.push(location);
        }
    }
    Some(std::borrow::Cow::Owned(writes))
}

/// Which remembered case facts outlive one step's writes. Whether every write
/// stays inside owned storage does not depend on the subject, so the step
/// decides it once instead of once per remembered subject.
enum Survival<'writes> {
    /// The step writes nothing, so every fact survives.
    All,
    /// The writes are unknown or reach outside owned storage.
    Nothing,
    /// An owned subject survives unless a write overlaps it.
    Disjoint(&'writes [DescriptorLocation]),
}

impl<'writes> Survival<'writes> {
    fn new(storage: &Storage, writes: Option<&'writes [DescriptorLocation]>) -> Self {
        match writes {
            None => Self::Nothing,
            Some([]) => Self::All,
            Some(writes) if writes.iter().all(|write| storage.owns_location(write)) => {
                Self::Disjoint(writes)
            }
            Some(_) => Self::Nothing,
        }
    }

    fn keeps(
        &self,
        storage: &Storage,
        subject: &DescriptorLocation,
        invalidates: impl Fn(&DescriptorLocation, &DescriptorLocation) -> bool,
    ) -> bool {
        match self {
            Self::All => true,
            Self::Nothing => false,
            Self::Disjoint(writes) => {
                storage.owns_location(subject)
                    && writes.iter().all(|write| !invalidates(write, subject))
            }
        }
    }
}

pub(crate) fn transport<'locations>(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    states: (&State, &State),
    definitions: Option<&[DescriptorLocation]>,
    derivations: impl Iterator<
        Item = (
            &'locations DescriptorLocation,
            &'locations DescriptorLocation,
        ),
    >,
    transfer: Transfer<'_>,
    storage: &Storage,
) -> Option<Arc<CurrentCases>> {
    let (before, base) = states;
    let has_case_types = storage.has_case_types();
    if before.cases.facts.is_empty() && base.cases.is_empty() && !has_case_types {
        return Some(base.cases.clone());
    }
    let reads = transfer.reads();
    let position = transfer.position();
    let writes = definitions
        .and_then(|known| written_locations(replay, machine, before, known, position, reads));
    let mut derivations = derivations.peekable();
    if derivations.peek().is_none() && writes.as_ref().is_some_and(|writes| writes.is_empty()) {
        return Some(base.cases.clone());
    }
    let survival = Survival::new(storage, writes.as_deref());
    let keep_copy =
        |subject: &DescriptorLocation| survival.keeps(storage, subject, values::overlaps);
    let mut cases = if base.cases.is_empty() {
        None
    } else {
        // Calls carry a conservative mutation ceiling for their arguments. It can
        // leave a privately held tag intact even when their referents are unknown.
        // The result and every consumed or replaced place still retire their facts,
        // and the callee's checked effects are applied after this transfer.
        let private_writes = (!base.cases.facts.is_empty())
            .then(|| {
                position
                    .and_then(|at| machine.direct_call(at))
                    .filter(|call| storage.keeps_private_tags_through(call))
                    .filter(|_| writes.is_none() && !machine.private_storage.case_tags.is_empty())
                    .and(definitions)
            })
            .flatten();
        if writes.is_none() && private_writes.is_none() {
            Some(CurrentCases::default())
        } else {
            let keep_fact = |subject: &DescriptorLocation| {
                survival.keeps(storage, subject, values::overwrites_tag)
                    || private_writes.is_some_and(|writes| {
                        storage.owns_location(subject)
                            && machine
                                .private_storage
                                .case_tags
                                .binary_search(subject)
                                .is_ok()
                            && writes
                                .iter()
                                .all(|write| !values::overwrites_tag(write, subject))
                    })
            };
            let facts_drop = !base.cases.facts.is_empty()
                && base
                    .cases
                    .facts
                    .iter()
                    .any(|(subject, _)| !keep_fact(subject));
            let copies_drop =
                !base.cases.copies.is_empty() && !base.cases.copies.all_match(keep_copy);
            if facts_drop || copies_drop {
                let mut next = (*base.cases).clone();
                if facts_drop {
                    next.facts.retain(|subject, _| keep_fact(subject));
                }
                if copies_drop {
                    next.copies.retain(keep_copy);
                }
                Some(next)
            } else {
                None
            }
        }
    };
    if derivations.peek().is_some() && (!before.cases.facts.is_empty() || has_case_types) {
        let derivations = derivations.collect::<Vec<_>>();
        let mut assigned: Vec<(DescriptorLocation, CaseSet)> = Vec::new();
        let mut copies = Vec::new();
        for (source, destination) in &derivations {
            if !transfer.transports_value(machine, storage, source, destination) {
                continue;
            }
            let Some(actual_source) = replay.canonical_storage_cow(machine, before, source, None)
            else {
                continue;
            };
            let actual_destination = match position {
                Some(_) => replay.canonical_storage_cow(machine, before, destination, None),
                None => Some(std::borrow::Cow::Borrowed(*destination)),
            };
            let Some(actual_destination) = actual_destination else {
                continue;
            };
            if !before.cases.facts.is_empty() {
                for (subject, active) in before.cases.facts.descendants(actual_source.as_ref()) {
                    if let Some(target) = values::transported_subject(
                        replay,
                        machine,
                        subject,
                        actual_source.as_ref(),
                        actual_destination.as_ref(),
                    ) {
                        assigned.push((target, active.clone()));
                    }
                }
            }
            if has_case_types
                && transfer.copies_transported_value(source, destination)
                && (derivations.len() == 1
                    || derivations.iter().all(|(other_source, other_destination)| {
                        (*other_source == *source && *other_destination == *destination)
                            || !values::overlaps(other_destination, destination)
                    }))
                && before
                    .slots
                    .get_whole(actual_source.root)
                    .is_some_and(|value| {
                        value.as_ref().is_some_and(|origins| {
                            !origins.is_empty() && origins.iter().all(|origin| {
                                matches!(
                                    origin,
                                    super::engine::Origin::Storage(home)
                                        if home.root == actual_source.root && home.path.is_empty()
                                )
                            })
                        })
                    })
                && storage.copy_type(
                    replay,
                    machine,
                    actual_source.as_ref(),
                    actual_destination.as_ref(),
                )
            {
                copies.push((
                    before
                        .cases
                        .copies
                        .equivalents(actual_source.as_ref(), storage.limit)?,
                    actual_destination.into_owned(),
                ));
            }
        }
        if !assigned.is_empty() {
            if derivations.len() > 1 {
                assigned.sort_by(|(a, _), (b, _)| a.cmp(b));
                let mut merged: Vec<(DescriptorLocation, CaseSet)> =
                    Vec::with_capacity(assigned.len());
                for (target, set) in assigned {
                    if let Some(last) = merged.last_mut()
                        && last.0 == target
                    {
                        last.1 = last.1.union(&set);
                    } else {
                        merged.push((target, set));
                    }
                }
                assigned = merged;
            }
            if cases.is_some()
                || assigned
                    .iter()
                    .any(|(target, set)| base.cases.facts.get(target) != Some(set))
            {
                cases
                    .get_or_insert_with(|| (*base.cases).clone())
                    .facts
                    .extend_sorted(assigned);
            }
        }
        if !copies.is_empty() {
            let mut captured = BTreeMap::<
                DescriptorLocation,
                (BTreeSet<DescriptorLocation>, BTreeSet<DescriptorLocation>),
            >::new();
            for (sources, destination) in copies {
                let representative = sources.first()?.clone();
                let (old_members, receivers) = captured.entry(representative).or_default();
                old_members.extend(sources);
                receivers.insert(destination);
            }
            for (_, (old_members, receivers)) in captured {
                let members: BTreeSet<_> = old_members
                    .into_iter()
                    .filter(|source| Arc::ptr_eq(&before.cases, &base.cases) && keep_copy(source))
                    .chain(receivers)
                    .collect();
                if members.len() >= 2 {
                    cases
                        .get_or_insert_with(|| (*base.cases).clone())
                        .copies
                        .insert_class(members, storage.limit)?;
                }
            }
        }
    }
    Some(match cases {
        None => base.cases.clone(),
        Some(cases) if cases == *base.cases => base.cases.clone(),
        Some(cases) => Arc::new(cases),
    })
}

pub(crate) fn retire_location(state: &mut State, written: &DescriptorLocation) {
    if state.cases.is_empty() {
        return;
    }
    let facts_drop =
        !state.cases.facts.is_empty() && state.cases.facts.descendants(written).next().is_some();
    let copies_drop = !state.cases.copies.is_empty()
        && !state
            .cases
            .copies
            .all_match(|subject| !written.contains(subject));
    if !facts_drop && !copies_drop {
        return;
    }
    let cases = Arc::make_mut(&mut state.cases);
    if facts_drop {
        cases.facts.retain(|subject, _| !written.contains(subject));
    }
    if copies_drop {
        cases.copies.retain(|subject| !written.contains(subject));
    }
}

pub(crate) fn retire_query(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    before: &State,
    after: &mut State,
    query: &DescriptorContentsQuery,
    storage: &Storage,
    reads: &DescriptorReadDepth<'_>,
) {
    if after.cases.is_empty() {
        return;
    }
    let writes = replay
        .contents_targets_with_depth(machine, before, query, reads)
        .and_then(|targets| {
            if targets.is_empty() {
                return None;
            }
            targets
                .into_iter()
                .map(|target| match target {
                    DescriptorPayloadTarget::Storage {
                        location,
                        completed: None,
                    } => Some(location),
                    DescriptorPayloadTarget::Storage {
                        completed: Some(_), ..
                    } => None,
                    DescriptorPayloadTarget::Incoming(_) => None,
                })
                .collect::<Option<Vec<_>>>()
        });
    let survival = Survival::new(storage, writes.as_deref());
    let facts_drop = !after.cases.facts.is_empty()
        && after
            .cases
            .facts
            .iter()
            .any(|(subject, _)| !survival.keeps(storage, subject, values::overwrites_tag));
    let copies_drop = !after.cases.copies.is_empty()
        && !after
            .cases
            .copies
            .all_match(|subject| survival.keeps(storage, subject, values::overlaps));
    if !facts_drop && !copies_drop {
        return;
    }
    let cases = Arc::make_mut(&mut after.cases);
    if facts_drop {
        cases
            .facts
            .retain(|subject, _| survival.keeps(storage, subject, values::overwrites_tag));
    }
    if copies_drop {
        cases
            .copies
            .retain(|subject| survival.keeps(storage, subject, values::overlaps));
    }
}

pub(crate) fn join(left: &CurrentCases, right: &CurrentCases) -> CurrentCases {
    if left.is_empty() || right.is_empty() {
        return CurrentCases::default();
    }
    CurrentCases {
        facts: left
            .facts
            .intersect_with(&right.facts, |left_cases, right_cases| {
                left_cases.union(right_cases)
            }),
        copies: left.copies.meet(&right.copies),
    }
}
