use super::engine::{DescriptorReadDepth, Replay, State};
use super::*;
use crate::descriptor_lifetimes::DescriptorFlowSource;
use semantic_vocabulary::StructuralCaseId;
use std::sync::Arc;

pub(crate) mod values;
pub(crate) use values::{Storage, Transfer, contains_case};
pub(crate) mod result;
pub(crate) use result::ResultCases;
pub(crate) mod zeroed;
pub(crate) use zeroed::ZeroedSubtree;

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
    zeroed: LocationMap<ZeroedSubtree>,
    copies: values::Copies,
}

impl CurrentCases {
    pub(crate) fn is_empty(&self) -> bool {
        self.facts.is_empty() && self.zeroed.is_empty() && self.copies.is_empty()
    }

    pub(crate) fn has_case_info(&self) -> bool {
        !self.facts.is_empty() || !self.zeroed.is_empty()
    }

    pub(super) fn lookup_case<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        location: &DescriptorLocation,
    ) -> Option<CaseSet> {
        if let Some(active) = self.facts.get(location) {
            return Some(active.clone());
        }
        zeroed::lookup_in_map(&self.zeroed, types, location).map(CaseSet::singleton)
    }

    pub(super) fn excludes_payload<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        location: &DescriptorLocation,
    ) -> bool {
        if !self.has_case_info()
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
                    .lookup_case(types.clone(), &prefix)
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
    for (position, (place, structural_type)) in &machine.zeroed_case_roots {
        machine.flow.get(position)?;
        if machine.place_types.get(place) != Some(structural_type) {
            return None;
        }
        replay.type_index.unique_position(*structural_type)?;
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

/// Record a fresh `EstablishZeroedStructural` root symbolically in O(1)
/// instead of inserting one `CaseSet` per nested fixed-array element.
pub(crate) fn establish_zeroed(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    state: &mut State,
    root: PlaceId,
    structural_type: StructuralTypeId,
) -> Option<()> {
    let whole = DescriptorLocation::whole(root);
    let storage = replay.canonical_storage(machine, state, &whole, None)?;
    let subtree = ZeroedSubtree::fresh(structural_type);
    if state.cases.copies.is_empty() {
        let facts_clear = state.cases.facts.descendants(&storage).next().is_none();
        let zeroed_exact = state.cases.zeroed.get(&storage) == Some(&subtree)
            && state
                .cases
                .zeroed
                .descendants(&storage)
                .all(|(loc, _)| *loc == storage);
        if facts_clear && zeroed_exact {
            return Some(());
        }
        let cases = Arc::make_mut(&mut state.cases);
        if !facts_clear {
            cases
                .facts
                .retain(|existing, _| !storage.contains(existing));
        }
        retire_zeroed_location(&mut cases.zeroed, &storage);
        cases.zeroed.insert(storage, subtree);
        return Some(());
    }
    let subjects = state
        .cases
        .copies
        .equivalents(&storage, machine.flow.len().saturating_mul(4096).max(4096))?;
    let all_ready = subjects.iter().all(|subject| {
        state.cases.facts.descendants(subject).next().is_none()
            && state.cases.zeroed.get(subject) == Some(&subtree)
            && state
                .cases
                .zeroed
                .descendants(subject)
                .all(|(loc, _)| loc == subject)
    });
    if all_ready {
        return Some(());
    }
    let cases = Arc::make_mut(&mut state.cases);
    for subject in subjects {
        if cases.facts.descendants(&subject).next().is_some() {
            cases
                .facts
                .retain(|existing, _| !subject.contains(existing));
        }
        retire_zeroed_location(&mut cases.zeroed, &subject);
        cases.zeroed.insert(subject, subtree.clone());
    }
    Some(())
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
            .lookup_case(&*replay.type_index, &storage)
            .is_some_and(|known| known.unique() == Some(predicate.case))
        {
            return Some(());
        }
        let cases = Arc::make_mut(&mut state.cases);
        exclude_location_in_zeroed(&mut cases.zeroed, &storage);
        cases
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
            .lookup_case(&*replay.type_index, subject)
            .is_some_and(|known| known.unique() == Some(predicate.case))
    }) {
        return Some(());
    }
    let cases = Arc::make_mut(&mut state.cases);
    for subject in subjects {
        exclude_location_in_zeroed(&mut cases.zeroed, &subject);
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
                .lookup_case(&*replay.type_index, &storage)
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
                .lookup_case(&*replay.type_index, subject)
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
        if let Some(known) = state.cases.lookup_case(&*replay.type_index, &storage) {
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
        if let Some(known) = state.cases.lookup_case(&*replay.type_index, subject) {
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
            if state.cases.lookup_case(&*replay.type_index, &subject) != Some(possible.clone()) {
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
            if !subjects.iter().all(|subject| {
                state.cases.lookup_case(&*replay.type_index, subject) == Some(possible.clone())
            }) {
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
        if state.cases.lookup_case(&*replay.type_index, &storage) == possible {
            return Some(());
        }
        let cases = Arc::make_mut(&mut state.cases);
        exclude_location_in_zeroed(&mut cases.zeroed, &storage);
        if let Some(possible) = possible {
            cases.facts.insert(storage, possible);
        } else {
            cases.facts.remove(&storage);
        }
        return Some(());
    }
    let subjects = state
        .cases
        .copies
        .equivalents(&storage, machine.flow.len().saturating_mul(4096).max(4096))?;
    if subjects
        .iter()
        .all(|subject| state.cases.lookup_case(&*replay.type_index, subject) == possible)
    {
        return Some(());
    }
    let cases = Arc::make_mut(&mut state.cases);
    if let Some(possible) = possible {
        for subject in subjects {
            exclude_location_in_zeroed(&mut cases.zeroed, &subject);
            cases.facts.insert(subject, possible.clone());
        }
    } else {
        for subject in subjects {
            exclude_location_in_zeroed(&mut cases.zeroed, &subject);
            cases.facts.remove(&subject);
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
    state
        .cases
        .lookup_case(&*replay.type_index, storage.as_ref())?
        .unique()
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
    match state
        .cases
        .lookup_case(&*replay.type_index, storage.as_ref())
    {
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
        .lookup_case(&*replay.type_index, storage.as_ref())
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

pub(super) fn slice_ancestor_zeroed<'a>(
    map: &LocationMap<ZeroedSubtree>,
    types: impl crate::StructuralDeclarations<'a>,
    target: &DescriptorLocation,
    expected_type: Option<StructuralTypeId>,
) -> Option<ZeroedSubtree> {
    if map.is_empty() || target.path.is_empty() {
        return None;
    }
    if let Some(whole) = map.get_whole(target.root)
        && let Some(sliced) = whole.slice_descendant(types.clone(), &target.path)
        && expected_type.is_none_or(|ty| ty == sliced.structural_type)
    {
        return Some(sliced);
    }
    for (root_loc, subtree) in map.projected_rows(target.root) {
        if root_loc.path.len() < target.path.len() && root_loc.contains(target) {
            let rel = &target.path[root_loc.path.len()..];
            if let Some(sliced) = subtree.slice_descendant(types.clone(), rel)
                && expected_type.is_none_or(|ty| ty == sliced.structural_type)
            {
                return Some(sliced);
            }
        }
    }
    None
}

fn exclude_location_in_zeroed(
    zeroed: &mut LocationMap<ZeroedSubtree>,
    written: &DescriptorLocation,
) {
    if zeroed.is_empty() {
        return;
    }
    let mut updates: Vec<(DescriptorLocation, Option<ZeroedSubtree>)> = Vec::new();
    if let Some(whole) = zeroed.get_whole(written.root) {
        let root_loc = DescriptorLocation::whole(written.root);
        if written.path.is_empty() {
            updates.push((root_loc, None));
        } else if !whole.write_is_noop(&written.path) {
            updates.push((root_loc, whole.exclude_write(&written.path)));
        }
    }
    for (z_loc, z_sub) in zeroed.projected_rows(written.root) {
        if z_loc.contains(written) && z_loc != written {
            let rel = &written.path[z_loc.path.len()..];
            if !z_sub.write_is_noop(rel) {
                updates.push((z_loc.clone(), z_sub.exclude_write(rel)));
            }
        } else if values::overlaps(written, z_loc) {
            updates.push((z_loc.clone(), None));
        }
    }
    for (loc, next) in updates {
        match next {
            Some(subtree) => {
                zeroed.insert(loc, subtree);
            }
            None => {
                zeroed.remove(&loc);
            }
        }
    }
}

fn zeroed_needs_location_retire(
    zeroed: &LocationMap<ZeroedSubtree>,
    written: &DescriptorLocation,
) -> bool {
    if zeroed.is_empty() {
        return false;
    }
    if let Some(whole) = zeroed.get_whole(written.root) {
        if written.path.is_empty() {
            return true;
        }
        if !whole.write_is_noop(&written.path) {
            return true;
        }
    }
    for (z_loc, z_sub) in zeroed.projected_rows(written.root) {
        if written.contains(z_loc) || values::overlaps(written, z_loc) {
            if z_loc.contains(written) && z_loc != written {
                let rel = &written.path[z_loc.path.len()..];
                if !z_sub.write_is_noop(rel) {
                    return true;
                }
            } else {
                return true;
            }
        }
    }
    false
}

fn retire_zeroed_location(zeroed: &mut LocationMap<ZeroedSubtree>, written: &DescriptorLocation) {
    if zeroed.is_empty() {
        return;
    }
    let mut updates: Vec<(DescriptorLocation, Option<ZeroedSubtree>)> = Vec::new();
    if let Some(whole) = zeroed.get_whole(written.root) {
        let root_loc = DescriptorLocation::whole(written.root);
        if written.path.is_empty() {
            updates.push((root_loc, None));
        } else if !whole.write_is_noop(&written.path) {
            updates.push((root_loc, whole.exclude_write(&written.path)));
        }
    }
    for (z_loc, z_sub) in zeroed.projected_rows(written.root) {
        if written.contains(z_loc) {
            updates.push((z_loc.clone(), None));
        } else if z_loc.contains(written) {
            let rel = &written.path[z_loc.path.len()..];
            if !z_sub.write_is_noop(rel) {
                updates.push((z_loc.clone(), z_sub.exclude_write(rel)));
            }
        } else if values::overlaps(written, z_loc) {
            updates.push((z_loc.clone(), None));
        }
    }
    for (loc, next) in updates {
        match next {
            Some(subtree) => {
                zeroed.insert(loc, subtree);
            }
            None => {
                zeroed.remove(&loc);
            }
        }
    }
}

fn survive_zeroed_entry(
    storage: &Storage,
    survival: &Survival<'_>,
    z_loc: &DescriptorLocation,
    z_sub: &ZeroedSubtree,
) -> Option<Option<ZeroedSubtree>> {
    // Returns `None` if unchanged, `Some(None)` if dropped, `Some(Some(next))` if updated.
    match survival {
        Survival::All => None,
        Survival::Nothing => Some(None),
        Survival::Disjoint(writes) => {
            if !storage.owns_location(z_loc) {
                return Some(None);
            }
            let mut current: Option<ZeroedSubtree> = None;
            for write in *writes {
                if write.root != z_loc.root {
                    continue;
                }
                if z_loc.contains(write) && z_loc != write {
                    let rel = &write.path[z_loc.path.len()..];
                    let active = current.as_ref().unwrap_or(z_sub);
                    if !active.write_is_noop(rel) {
                        match active.exclude_write(rel) {
                            Some(next) => current = Some(next),
                            None => return Some(None),
                        }
                    }
                } else if values::overlaps(write, z_loc) {
                    return Some(None);
                }
            }
            current.map(Some)
        }
    }
}

fn zeroed_needs_survival_update(
    zeroed: &LocationMap<ZeroedSubtree>,
    storage: &Storage,
    survival: &Survival<'_>,
) -> bool {
    if zeroed.is_empty() || matches!(survival, Survival::All) {
        return false;
    }
    if matches!(survival, Survival::Nothing) {
        return true;
    }
    zeroed
        .iter()
        .any(|(z_loc, z_sub)| survive_zeroed_entry(storage, survival, z_loc, z_sub).is_some())
}

fn apply_survival_to_zeroed(
    zeroed: &mut LocationMap<ZeroedSubtree>,
    storage: &Storage,
    survival: &Survival<'_>,
) {
    if zeroed.is_empty() || matches!(survival, Survival::All) {
        return;
    }
    if matches!(survival, Survival::Nothing) {
        *zeroed = LocationMap::default();
        return;
    }
    let updates: Vec<_> = zeroed
        .iter()
        .filter_map(|(z_loc, z_sub)| {
            survive_zeroed_entry(storage, survival, z_loc, z_sub)
                .map(|change| (z_loc.clone(), change))
        })
        .collect();
    for (loc, change) in updates {
        match change {
            Some(next) => {
                zeroed.insert(loc, next);
            }
            None => {
                zeroed.remove(&loc);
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
    if !before.cases.has_case_info() && base.cases.is_empty() && !has_case_types {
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
        let private_writes = base
            .cases
            .has_case_info()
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
            let zeroed_changes =
                zeroed_needs_survival_update(&base.cases.zeroed, storage, &survival);
            let copies_drop =
                !base.cases.copies.is_empty() && !base.cases.copies.all_match(keep_copy);
            if facts_drop || zeroed_changes || copies_drop {
                let mut next = (*base.cases).clone();
                if facts_drop {
                    next.facts.retain(|subject, _| keep_fact(subject));
                }
                if zeroed_changes {
                    if let Some(private_defs) = private_writes {
                        for tag in &machine.private_storage.case_tags {
                            if next.facts.get(tag).is_none()
                                && storage.owns_location(tag)
                                && private_defs
                                    .iter()
                                    .all(|write| !values::overwrites_tag(write, tag))
                                && let Some(case) =
                                    zeroed::lookup_in_map(&next.zeroed, &*replay.type_index, tag)
                            {
                                next.facts.insert(tag.clone(), CaseSet::singleton(case));
                            }
                        }
                        next.zeroed = LocationMap::default();
                    } else {
                        apply_survival_to_zeroed(&mut next.zeroed, storage, &survival);
                    }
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
    if derivations.peek().is_some() && (before.cases.has_case_info() || has_case_types) {
        let derivations = derivations.collect::<Vec<_>>();
        let mut assigned: Vec<(DescriptorLocation, CaseSet)> = Vec::new();
        let mut assigned_zeroed = BTreeMap::<DescriptorLocation, Option<ZeroedSubtree>>::new();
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
            if !before.cases.zeroed.is_empty() {
                let unique_destination = derivations.len() == 1
                    || derivations.iter().all(|(other_source, other_destination)| {
                        (*other_source == *source && *other_destination == *destination)
                            || !values::overlaps(other_destination, destination)
                    });
                if unique_destination {
                    let mut matched_whole = false;
                    for (z_loc, z_sub) in before.cases.zeroed.descendants(actual_source.as_ref()) {
                        if let Some(target) = values::transported_subject(
                            replay,
                            machine,
                            z_loc,
                            actual_source.as_ref(),
                            actual_destination.as_ref(),
                        ) {
                            if z_loc == actual_source.as_ref() {
                                matched_whole = true;
                            }
                            assigned_zeroed
                                .entry(target)
                                .and_modify(|slot| {
                                    *slot = slot
                                        .as_ref()
                                        .and_then(|existing| existing.intersect(z_sub));
                                })
                                .or_insert_with(|| Some(z_sub.clone()));
                        }
                    }
                    if !matched_whole {
                        let dest_type = machine.location_type_indexed(
                            &replay.type_index,
                            actual_destination.as_ref(),
                            None,
                        );
                        if let Some(sliced) = slice_ancestor_zeroed(
                            &before.cases.zeroed,
                            &*replay.type_index,
                            actual_source.as_ref(),
                            dest_type,
                        ) {
                            let target = actual_destination.as_ref().clone();
                            assigned_zeroed
                                .entry(target)
                                .and_modify(|slot| {
                                    *slot = slot
                                        .as_ref()
                                        .and_then(|existing| existing.intersect(&sliced));
                                })
                                .or_insert_with(|| Some(sliced));
                        }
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
        if !assigned_zeroed.is_empty() {
            let assigned_zeroed: Vec<_> = assigned_zeroed
                .into_iter()
                .filter_map(|(target, sub)| sub.map(|sub| (target, sub)))
                .collect();
            if !assigned_zeroed.is_empty()
                && (cases.is_some()
                    || assigned_zeroed
                        .iter()
                        .any(|(target, sub)| base.cases.zeroed.get(target) != Some(sub)))
            {
                let next = cases.get_or_insert_with(|| (*base.cases).clone());
                for (target, sub) in assigned_zeroed {
                    next.zeroed.insert(target, sub);
                }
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
    let zeroed_changes = zeroed_needs_location_retire(&state.cases.zeroed, written);
    let copies_drop = !state.cases.copies.is_empty()
        && !state
            .cases
            .copies
            .all_match(|subject| !written.contains(subject));
    if !facts_drop && !zeroed_changes && !copies_drop {
        return;
    }
    let cases = Arc::make_mut(&mut state.cases);
    if facts_drop {
        cases.facts.retain(|subject, _| !written.contains(subject));
    }
    if zeroed_changes {
        retire_zeroed_location(&mut cases.zeroed, written);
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
    let zeroed_changes = zeroed_needs_survival_update(&after.cases.zeroed, storage, &survival);
    let copies_drop = !after.cases.copies.is_empty()
        && !after
            .cases
            .copies
            .all_match(|subject| survival.keeps(storage, subject, values::overlaps));
    if !facts_drop && !zeroed_changes && !copies_drop {
        return;
    }
    let cases = Arc::make_mut(&mut after.cases);
    if facts_drop {
        cases
            .facts
            .retain(|subject, _| survival.keeps(storage, subject, values::overwrites_tag));
    }
    if zeroed_changes {
        apply_survival_to_zeroed(&mut cases.zeroed, storage, &survival);
    }
    if copies_drop {
        cases
            .copies
            .retain(|subject| survival.keeps(storage, subject, values::overlaps));
    }
}

pub(crate) fn join<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    left: &CurrentCases,
    right: &CurrentCases,
) -> CurrentCases {
    if left.is_empty() || right.is_empty() {
        return CurrentCases::default();
    }
    let mut facts = left
        .facts
        .intersect_with(&right.facts, |left_cases, right_cases| {
            left_cases.union(right_cases)
        });
    if !right.zeroed.is_empty() && !left.facts.is_empty() {
        for (location, left_cases) in left.facts.iter() {
            if right.facts.get(location).is_none()
                && let Some(right_case) =
                    zeroed::lookup_in_map(&right.zeroed, types.clone(), location)
            {
                facts.insert(
                    location.clone(),
                    left_cases.union(&CaseSet::singleton(right_case)),
                );
            }
        }
    }
    if !left.zeroed.is_empty() && !right.facts.is_empty() {
        for (location, right_cases) in right.facts.iter() {
            if left.facts.get(location).is_none()
                && let Some(left_case) =
                    zeroed::lookup_in_map(&left.zeroed, types.clone(), location)
            {
                facts.insert(
                    location.clone(),
                    CaseSet::singleton(left_case).union(right_cases),
                );
            }
        }
    }
    let mut zeroed = LocationMap::default();
    if !left.zeroed.is_empty() && !right.zeroed.is_empty() {
        for (loc, left_sub) in left.zeroed.iter() {
            if let Some(right_sub) = right.zeroed.get(loc) {
                if let Some(merged) = left_sub.intersect(right_sub) {
                    zeroed.insert(loc.clone(), merged);
                }
            } else if let Some(sliced) = slice_ancestor_zeroed(
                &right.zeroed,
                types.clone(),
                loc,
                Some(left_sub.structural_type),
            ) && let Some(merged) = left_sub.intersect(&sliced)
            {
                zeroed.insert(loc.clone(), merged);
            }
        }
        for (loc, right_sub) in right.zeroed.iter() {
            if left.zeroed.get(loc).is_none()
                && zeroed.get(loc).is_none()
                && let Some(sliced) = slice_ancestor_zeroed(
                    &left.zeroed,
                    types.clone(),
                    loc,
                    Some(right_sub.structural_type),
                )
                && let Some(merged) = sliced.intersect(right_sub)
            {
                zeroed.insert(loc.clone(), merged);
            }
        }
    }
    CurrentCases {
        facts,
        zeroed,
        copies: left.copies.meet(&right.copies),
    }
}
