// Anchor for sum-case tag dataflow over a `DescriptorMachine` graph.
// We track three pieces of per-cut state inside `CurrentCases`:
// - `facts`: explicit active `CaseSet`s per canonical storage location
//   (singletons stored inline, multi-case sets shared via sorted `Arc`).
// - `zeroed`: symbolic `ZeroedSubtree` roots from `EstablishZeroedStructural`
//   so large zero-initialized arrays stay O(1) until individual paths are
//   overwritten and excluded.
// - `copies`: copy-equivalence classes (`values::Copies`) so narrowing or
//   establishing a case on one copy propagates to its live equivalents.
//
// `validate_graph` checks reachability, predicates, and invocation owners once
// and builds a postorder `ValidatedGraph` with dense `block_offsets` for O(1)
// row lookup. At each step, `transport` classifies writes once into `Survival`
// (plus private-tag preservation through typed call chains), retires overlapping
// facts/zeroed/copies, and propagates copied/moved facts while using
// `DestinationOverlapIndex` to detect conflicting destinations in linear time
// for simple `Field`/`FixedIndex` paths. At joins, `join` intersects explicit
// facts, synthesizes zeroed defaults when one side is unwritten, and meets copy
// classes; `result` captures and joins return-value case summaries across exits.
//
// Nonsingular indexed subjects (`DescriptorFlowSource::Contents`) validate
// their carrier and case ID but never narrow individual cells
// (`Selection::Unknown`). `assume` bypasses prior fact intersection and is only
// for post-fixpoint snapshots of case-pruned exhaustive arms so borrow checks
// still observe live outer loans.

use super::engine::{DescriptorDataflow, DescriptorReadDepth, State};
use super::location_map::sort_and_dedup_last_wins;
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
/// as a sorted, deduplicated `Arc<[StructuralCaseId]>` keeps copies cheap during case transport.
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
        match (self, other) {
            (Self::Single(left_case), Self::Single(right_case)) => {
                return match left_case.cmp(right_case) {
                    std::cmp::Ordering::Equal => Self::Single(*left_case),
                    std::cmp::Ordering::Less => Self::Many(Arc::from([*left_case, *right_case])),
                    std::cmp::Ordering::Greater => Self::Many(Arc::from([*right_case, *left_case])),
                };
            }
            (Self::Single(case_id), Self::Many(slice)) => {
                return match slice.binary_search(case_id) {
                    Ok(_) => other.clone(),
                    Err(insert_position) => {
                        let mut merged = Vec::with_capacity(slice.len() + 1);
                        merged.extend_from_slice(&slice[..insert_position]);
                        merged.push(*case_id);
                        merged.extend_from_slice(&slice[insert_position..]);
                        Self::from_sorted_unique(merged)
                    }
                };
            }
            (Self::Many(slice), Self::Single(case_id)) => {
                return match slice.binary_search(case_id) {
                    Ok(_) => self.clone(),
                    Err(insert_position) => {
                        let mut merged = Vec::with_capacity(slice.len() + 1);
                        merged.extend_from_slice(&slice[..insert_position]);
                        merged.push(*case_id);
                        merged.extend_from_slice(&slice[insert_position..]);
                        Self::from_sorted_unique(merged)
                    }
                };
            }
            (Self::Many(left), Self::Many(right))
                if Arc::ptr_eq(left, right) || *left == *right =>
            {
                return self.clone();
            }
            (Self::Many(..), Self::Many(..)) => {}
        }
        let left = self.as_slice();
        let right = other.as_slice();
        let mut merged = Vec::with_capacity(left.len() + right.len());
        let (mut left_index, mut right_index) = (0, 0);
        while left_index < left.len() && right_index < right.len() {
            match left[left_index].cmp(&right[right_index]) {
                std::cmp::Ordering::Less => {
                    merged.push(left[left_index]);
                    left_index += 1;
                }
                std::cmp::Ordering::Greater => {
                    merged.push(right[right_index]);
                    right_index += 1;
                }
                std::cmp::Ordering::Equal => {
                    merged.push(left[left_index]);
                    left_index += 1;
                    right_index += 1;
                }
            }
        }
        merged.extend_from_slice(&left[left_index..]);
        merged.extend_from_slice(&right[right_index..]);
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
        mut visitor: impl FnMut(StructuralCaseId) -> Option<E>,
    ) -> Option<()> {
        for &id in self.as_slice() {
            visitor(id)?;
        }
        Some(())
    }
}

#[derive(Clone, Default)]
pub(crate) struct CurrentCases {
    facts: LocationMap<CaseSet>, // Explicit active case sets per canonical storage location.
    zeroed: LocationMap<ZeroedSubtree>, // Symbolic zero-initialized roots; overridden by `facts` when a descendant is written.
    copies: values::Copies,             // Equivalence classes of live copied sum values.
    /// `false` guarantees every key currently in `facts` satisfies
    /// `storage.owns_location(key)` for the owning machine's `Storage`.
    /// Excluded from equality so fixpoint convergence is invariant to the hint.
    may_have_unowned_facts: bool,
}

impl PartialEq for CurrentCases {
    fn eq(&self, other: &Self) -> bool {
        self.facts == other.facts && self.zeroed == other.zeroed && self.copies == other.copies
    }
}

impl Eq for CurrentCases {}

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
        if self.zeroed.is_empty() {
            for (segment_index, segment) in location.path.iter().enumerate() {
                if let DescriptorPathSegment::Case(case) = segment
                    && self
                        .facts
                        .get_by_parts(location.root, &location.path[..segment_index])
                        .is_some_and(|active| !active.is_empty() && !active.contains(case))
                {
                    return true;
                }
            }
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

/// Validated flow-graph postorder row indices and per-block row ranges.
/// Sharing this table avoids rebuilding `block_offsets` or binary-searching
/// `machine.flow` again when `RankTable` constructs its permutation.
pub(crate) struct ValidatedGraph {
    pub(crate) order_rows: std::sync::Arc<[u32]>, // Postorder indices into `machine.flow.as_slice()`; length equals `machine.flow.len()`.
    pub(crate) block_offsets: std::sync::Arc<[u32]>, // Prefix-sum row ranges per dense `BlockId` (1-based), or empty when block IDs are too sparse.
}

impl ValidatedGraph {
    #[cfg(test)]
    pub(crate) fn positions(
        &self,
        rows: &[(DescriptorPosition, DescriptorFlowStep)],
    ) -> Vec<DescriptorPosition> {
        self.order_rows
            .iter()
            .map(|&row| rows[row as usize].0)
            .collect()
    }
}

pub(crate) fn build_block_offsets(
    rows: &[(DescriptorPosition, DescriptorFlowStep)],
) -> std::sync::Arc<[u32]> {
    let Some(&((last_block, _), _)) = rows.last() else {
        return std::sync::Arc::from([]);
    };
    let Ok(max_slot) = usize::try_from(last_block.get() - 1) else {
        return std::sync::Arc::from([]);
    };
    if max_slot >= rows.len().saturating_mul(4).max(64) || rows.len() > u32::MAX as usize {
        return std::sync::Arc::from([]);
    }
    let mut offsets = vec![0u32; max_slot + 2];
    for &((block, _), _) in rows {
        let slot = (block.get() - 1) as usize;
        offsets[slot + 1] += 1;
    }
    for slot in 0..=max_slot {
        offsets[slot + 1] += offsets[slot];
    }
    std::sync::Arc::from(offsets)
}

#[inline]
pub(crate) fn lookup_row(
    rows: &[(DescriptorPosition, DescriptorFlowStep)],
    block_offsets: &[u32],
    position: &DescriptorPosition,
) -> Option<usize> {
    if !block_offsets.is_empty() {
        let slot = usize::try_from(position.0.get() - 1).ok()?;
        if slot + 1 >= block_offsets.len() {
            return None;
        }
        let start = block_offsets[slot] as usize;
        let end = block_offsets[slot + 1] as usize;
        let direct = start.saturating_add(position.1 as usize);
        if direct < end && rows[direct].0 == *position {
            return Some(direct);
        }
        return rows[start..end]
            .binary_search_by_key(&position.1, |&((_, ord), _)| ord)
            .ok()
            .map(|offset| start + offset);
    }
    rows.binary_search_by_key(position, |&(key, _)| key).ok()
}

pub(crate) fn validate_graph(
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
) -> Option<ValidatedGraph> {
    machine.validate_invocation_owners()?;
    // The flow table already owns the sorted positions. A row index identifies
    // both the successor list and its bit in the traversal's visited set.
    let rows = machine.flow.as_slice();
    if rows.len() > u32::MAX as usize {
        return None;
    }
    let block_offsets = build_block_offsets(rows);
    let entry = lookup_row(rows, &block_offsets, &machine.entry)?;
    let mut inline = 0u64;
    let mut words;
    let visited = if rows.len() <= 64 {
        std::slice::from_mut(&mut inline)
    } else {
        words = vec![0u64; rows.len().div_ceil(64)];
        words.as_mut_slice()
    };
    let mut enter = |index: usize| {
        let word = &mut visited[index / 64];
        let mask = 1u64 << (index % 64);
        let first_visit = *word & mask == 0;
        *word |= mask;
        first_visit
    };

    let mut order_rows = Vec::with_capacity(rows.len());
    let mut pending = Vec::with_capacity(rows.len());
    enter(entry);
    pending.push((entry, 0usize));
    while let Some((index, next_successor)) = pending.last_mut() {
        let row = *index;
        let (_, step) = &rows[row];
        let Some(target_pos) = step.successor_target(*next_successor) else {
            order_rows.push(row as u32);
            pending.pop();
            continue;
        };
        *next_successor += 1;
        let target = lookup_row(rows, &block_offsets, &target_pos)?;
        if enter(target) {
            pending.push((target, 0));
        }
    }
    if order_rows.len() != rows.len() {
        return None;
    }
    for (position, predicates) in &machine.case_constructors {
        lookup_row(rows, &block_offsets, position)?;
        for predicate in predicates {
            valid_subject(dataflow, machine, predicate)?;
            predicate.subject.exact_location()?;
        }
    }
    for (position, (place, structural_type)) in &machine.zeroed_case_roots {
        lookup_row(rows, &block_offsets, position)?;
        if machine.place_types.get(place) != Some(structural_type) {
            return None;
        }
        dataflow.type_index.unique_position(*structural_type)?;
    }
    for (position, predicates) in &machine.case_successors {
        let row = lookup_row(rows, &block_offsets, position)?;
        if predicates.len() != rows[row].1.successor_count() {
            return None;
        }
        for (predicate, _) in predicates {
            valid_subject(dataflow, machine, predicate)?;
        }
    }
    Some(ValidatedGraph {
        order_rows: std::sync::Arc::from(order_rows),
        block_offsets,
    })
}

fn valid_subject(
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    predicate: &DescriptorCasePredicate,
) -> Option<StructuralTypeId> {
    let value_type = match &predicate.subject {
        DescriptorFlowSource::Location(location) => {
            machine.location_type_indexed(&dataflow.type_index, location, None)?
        }
        DescriptorFlowSource::Contents(query) => {
            let root = *machine.place_types.get(&query.root)?;
            query.selected_type_using_indexed(
                &dataflow.type_index,
                root,
                |carrier, path, original| {
                    if original {
                        Some(machine.location_type_indexed(
                            &dataflow.type_index,
                            &DescriptorLocation {
                                root: query.root,
                                path: path.to_vec(),
                            },
                            None,
                        ))
                    } else {
                        dataflow
                            .type_index
                            .resolved_tip(carrier, path, |_, _, _| None)
                    }
                },
            )??
        }
        DescriptorFlowSource::Unavailable(_) => return None,
    };
    let (terminal_psi::sum_or_mixed_shape_pattern!(cases)) =
        &dataflow.type_index.find(value_type)?.shape
    else {
        return None;
    };
    terminal_psi::find_structural_case(cases, predicate.case).map(|_| value_type)
}

/// Record a fresh `EstablishZeroedStructural` root symbolically in O(1)
/// instead of inserting one `CaseSet` per nested fixed-array element.
pub(crate) fn establish_zeroed(
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    state: &mut State,
    root: PlaceId,
    structural_type: StructuralTypeId,
) -> Option<()> {
    let whole = DescriptorLocation::whole(root);
    let storage = dataflow.canonical_storage(machine, state, &whole, None)?;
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
                .retain_for_roots(&[storage.root], |existing, _| !storage.contains(existing));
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
                .retain_for_roots(&[subject.root], |existing, _| !subject.contains(existing));
        }
        retire_zeroed_location(&mut cases.zeroed, &subject);
        cases.zeroed.insert(subject, subtree.clone());
    }
    Some(())
}

#[cfg(test)]
pub(crate) fn establish(
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    state: &mut State,
    predicate: &DescriptorCasePredicate,
) -> Option<()> {
    valid_subject(dataflow, machine, predicate)?;
    let case_storage = Storage::new(dataflow, machine);
    establish_validated(dataflow, machine, state, predicate, &case_storage)
}

/// Establish a case fact whose predicate was already checked by `validate_graph`.
pub(crate) fn establish_validated(
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    state: &mut State,
    predicate: &DescriptorCasePredicate,
    case_storage: &Storage,
) -> Option<()> {
    let storage =
        dataflow.canonical_storage(machine, state, predicate.subject.exact_location()?, None)?;
    if state.cases.copies.is_empty() {
        if state
            .cases
            .lookup_case(&*dataflow.type_index, &storage)
            .is_some_and(|known| known.unique() == Some(predicate.case))
        {
            return Some(());
        }
        let cases = Arc::make_mut(&mut state.cases);
        exclude_location_in_zeroed(&mut cases.zeroed, &storage);
        if !cases.may_have_unowned_facts && !case_storage.owns_location(&storage) {
            cases.may_have_unowned_facts = true;
        }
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
            .lookup_case(&*dataflow.type_index, subject)
            .is_some_and(|known| known.unique() == Some(predicate.case))
    }) {
        return Some(());
    }
    let cases = Arc::make_mut(&mut state.cases);
    for subject in subjects {
        exclude_location_in_zeroed(&mut cases.zeroed, &subject);
        if !cases.may_have_unowned_facts && !case_storage.owns_location(&subject) {
            cases.may_have_unowned_facts = true;
        }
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
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    state: &mut State,
    predicates: &[DescriptorCasePredicate],
    case_storage: &Storage,
) -> Option<()> {
    if predicates.len() <= 1 {
        for predicate in predicates {
            establish_validated(dataflow, machine, state, predicate, case_storage)?;
        }
        return Some(());
    }
    let copies_empty = state.cases.copies.is_empty();
    let limit = machine.flow.len().saturating_mul(4096).max(4096);
    let mut entries = Vec::with_capacity(predicates.len());
    for predicate in predicates {
        let storage = dataflow.canonical_storage(
            machine,
            state,
            predicate.subject.exact_location()?,
            None,
        )?;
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
    sort_and_dedup_last_wins(&mut entries);
    if entries
        .iter()
        .any(|(target, set)| state.cases.facts.get(target) != Some(set))
    {
        let cases = Arc::make_mut(&mut state.cases);
        if !cases.may_have_unowned_facts
            && entries
                .iter()
                .any(|(target, _)| !case_storage.owns_location(target))
        {
            cases.may_have_unowned_facts = true;
        }
        cases.facts.extend_sorted(entries);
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
        subjects: Vec<DescriptorLocation>,
        possible: Vec<StructuralCaseId>,
    },
}

fn selection(
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    state: &State,
    predicate: &DescriptorCasePredicate,
    truth: bool,
) -> Option<Selection> {
    let value_type = valid_subject(dataflow, machine, predicate)?;
    // A nonsingular query validates the selected carrier but cannot name
    // one cell whose case can be narrowed. Keep every branch feasible.
    let Some(subject) = predicate.subject.exact_location() else {
        return Some(Selection::Unknown);
    };
    let Some(storage) = dataflow.canonical_storage(machine, state, subject, None) else {
        return Some(Selection::Unknown);
    };
    if truth {
        if state.cases.copies.is_empty() {
            let feasible = !state
                .cases
                .lookup_case(&*dataflow.type_index, &storage)
                .is_some_and(|known| !known.contains(&predicate.case));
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
            !state
                .cases
                .lookup_case(&*dataflow.type_index, subject)
                .is_some_and(|known| !known.contains(&predicate.case))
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
    let (terminal_psi::sum_or_mixed_shape_pattern!(cases)) =
        &dataflow.type_index.find(value_type)?.shape
    else {
        return None;
    };
    let mut possible = cases
        .iter()
        .map(|case| case.id)
        .filter(|case| *case != predicate.case)
        .collect::<Vec<_>>();
    if possible.len() > 1 {
        possible.sort_unstable();
        possible.dedup();
    }
    if state.cases.copies.is_empty() {
        if let Some(known) = state.cases.lookup_case(&*dataflow.type_index, &storage) {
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
        if let Some(known) = state.cases.lookup_case(&*dataflow.type_index, subject) {
            possible.retain(|case| known.contains(case));
        }
    }
    Some(Selection::Exact { subjects, possible })
}

pub(crate) fn select(
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    state: &mut State,
    predicate: &DescriptorCasePredicate,
    truth: bool,
    case_storage: &Storage,
) -> Option<bool> {
    match selection(dataflow, machine, state, predicate, truth)? {
        Selection::Unknown => Some(true),
        Selection::ExactSingle { subject, possible } => {
            if possible.is_empty() {
                return Some(false);
            }
            let possible = CaseSet::from_sorted_unique(possible);
            if state
                .cases
                .lookup_case(&*dataflow.type_index, &subject)
                .as_ref()
                != Some(&possible)
            {
                let cases = Arc::make_mut(&mut state.cases);
                if !cases.may_have_unowned_facts && !case_storage.owns_location(&subject) {
                    cases.may_have_unowned_facts = true;
                }
                cases.facts.insert(subject, possible);
            }
            Some(true)
        }
        Selection::Exact { subjects, possible } => {
            if possible.is_empty() {
                return Some(false);
            }
            let possible = CaseSet::from_sorted_unique(possible);
            if !subjects.iter().all(|subject| {
                state
                    .cases
                    .lookup_case(&*dataflow.type_index, subject)
                    .as_ref()
                    == Some(&possible)
            }) {
                let cases = Arc::make_mut(&mut state.cases);
                for subject in subjects {
                    if !cases.may_have_unowned_facts && !case_storage.owns_location(&subject) {
                        cases.may_have_unowned_facts = true;
                    }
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
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    state: &mut State,
    predicate: &DescriptorCasePredicate,
    truth: bool,
    case_storage: &Storage,
) -> Option<()> {
    let value_type = valid_subject(dataflow, machine, predicate)?;
    let Some(subject) = predicate.subject.exact_location() else {
        return Some(());
    };
    let Some(storage) = dataflow.canonical_storage(machine, state, subject, None) else {
        return Some(());
    };
    let possible = if truth {
        Some(CaseSet::singleton(predicate.case))
    } else {
        let (terminal_psi::sum_or_mixed_shape_pattern!(cases)) =
            &dataflow.type_index.find(value_type)?.shape
        else {
            return None;
        };
        let mut possible = cases
            .iter()
            .map(|case| case.id)
            .filter(|case| *case != predicate.case)
            .collect::<Vec<_>>();
        if possible.len() > 1 {
            possible.sort_unstable();
            possible.dedup();
        }
        (!possible.is_empty()).then(|| CaseSet::from_sorted_unique(possible))
    };
    if state.cases.copies.is_empty() {
        if state.cases.lookup_case(&*dataflow.type_index, &storage) == possible {
            return Some(());
        }
        let cases = Arc::make_mut(&mut state.cases);
        exclude_location_in_zeroed(&mut cases.zeroed, &storage);
        if let Some(possible) = possible {
            if !cases.may_have_unowned_facts && !case_storage.owns_location(&storage) {
                cases.may_have_unowned_facts = true;
            }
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
        .all(|subject| state.cases.lookup_case(&*dataflow.type_index, subject) == possible)
    {
        return Some(());
    }
    let cases = Arc::make_mut(&mut state.cases);
    if let Some(possible) = possible {
        for subject in subjects {
            exclude_location_in_zeroed(&mut cases.zeroed, &subject);
            if !cases.may_have_unowned_facts && !case_storage.owns_location(&subject) {
                cases.may_have_unowned_facts = true;
            }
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
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    state: &State,
    position: DescriptorPosition,
    successor: Option<(usize, semantic_vocabulary::EdgeId)>,
    subject: &DescriptorLocation,
) -> Option<StructuralCaseId> {
    let storage = dataflow.canonical_storage_cow(machine, state, subject, None)?;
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
            match selection(dataflow, machine, state, predicate, *truth)? {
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
        .lookup_case(&*dataflow.type_index, storage.as_ref())?
        .unique()
}

pub(crate) fn membership(
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    state: &State,
    predicate: &DescriptorCasePredicate,
) -> FlowFeasibility {
    if valid_subject(dataflow, machine, predicate).is_none() {
        return FlowFeasibility::Unknown;
    }
    let Some(subject) = predicate.subject.exact_location() else {
        return FlowFeasibility::Unknown;
    };
    let Some(storage) = dataflow.canonical_storage_cow(machine, state, subject, None) else {
        return FlowFeasibility::Unknown;
    };
    match state
        .cases
        .lookup_case(&*dataflow.type_index, storage.as_ref())
    {
        Some(cases) if !cases.contains(&predicate.case) => FlowFeasibility::ProvedImpossible,
        Some(_) => FlowFeasibility::Possible,
        None => FlowFeasibility::Unknown,
    }
}

pub(crate) fn established(
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    state: &State,
    predicate: &DescriptorCasePredicate,
) -> bool {
    if valid_subject(dataflow, machine, predicate).is_none() {
        return false;
    }
    let Some(subject) = predicate.subject.exact_location() else {
        return false;
    };
    let Some(storage) = dataflow.canonical_storage_cow(machine, state, subject, None) else {
        return false;
    };
    state
        .cases
        .lookup_case(&*dataflow.type_index, storage.as_ref())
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
    dataflow: &DescriptorDataflow<'_>,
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
        let targets = dataflow.contents_targets_with_depth(machine, before, query, reads)?;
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
        && !expected_type.is_some_and(|ty| ty != sliced.structural_type)
    {
        return Some(sliced);
    }
    for (root_loc, subtree) in map.projected_rows(target.root) {
        if root_loc.path.len() < target.path.len() && root_loc.contains(target) {
            let rel = &target.path[root_loc.path.len()..];
            if let Some(sliced) = subtree.slice_descendant(types.clone(), rel)
                && !expected_type.is_some_and(|ty| ty != sliced.structural_type)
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
        } else if written.overlaps(z_loc) {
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
        if written.contains(z_loc) || written.overlaps(z_loc) {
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
        } else if written.overlaps(z_loc) {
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
            if let [write] = *writes {
                if write.root != z_loc.root {
                    return None;
                }
                if z_loc.contains(write) && z_loc != write {
                    let rel = &write.path[z_loc.path.len()..];
                    return if z_sub.write_is_noop(rel) {
                        None
                    } else {
                        Some(z_sub.exclude_write(rel))
                    };
                }
                return write.overlaps(z_loc).then_some(None);
            }
            let mut rel_writes: Vec<&[DescriptorPathSegment]> = Vec::new();
            for write in *writes {
                if write.root != z_loc.root {
                    continue;
                }
                if z_loc.contains(write) && z_loc != write {
                    rel_writes.push(&write.path[z_loc.path.len()..]);
                } else if write.overlaps(z_loc) {
                    return Some(None);
                }
            }
            if rel_writes.is_empty() {
                return None;
            }
            z_sub.exclude_writes_batch(rel_writes)
        }
    }
}

enum ZeroedSurvivalPlan {
    Unchanged,
    ClearAll,
    Updates(Vec<(DescriptorLocation, Option<ZeroedSubtree>)>),
}

impl ZeroedSurvivalPlan {
    fn compute(
        zeroed: &LocationMap<ZeroedSubtree>,
        storage: &Storage,
        survival: &Survival<'_>,
    ) -> Self {
        if zeroed.is_empty() || matches!(survival, Survival::All) {
            return Self::Unchanged;
        }
        if matches!(survival, Survival::Nothing) {
            return Self::ClearAll;
        }
        let updates: Vec<_> = zeroed
            .iter()
            .filter_map(|(z_loc, z_sub)| {
                survive_zeroed_entry(storage, survival, z_loc, z_sub)
                    .map(|change| (z_loc.clone(), change))
            })
            .collect();
        if updates.is_empty() {
            Self::Unchanged
        } else {
            Self::Updates(updates)
        }
    }

    fn changes(&self) -> bool {
        !matches!(self, Self::Unchanged)
    }

    fn apply(self, zeroed: &mut LocationMap<ZeroedSubtree>) {
        match self {
            Self::Unchanged => {}
            Self::ClearAll => {
                *zeroed = LocationMap::default();
            }
            Self::Updates(updates) => {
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
        }
    }
}

enum WriteRoots {
    One([PlaceId; 1]),
    Many(Vec<PlaceId>),
}

impl WriteRoots {
    fn from_writes(writes: &[DescriptorLocation]) -> Self {
        if let [only] = writes {
            return Self::One([only.root]);
        }
        let mut roots: Vec<PlaceId> = writes.iter().map(|write| write.root).collect();
        if roots.len() > 1 {
            roots.sort_unstable();
            roots.dedup();
        }
        Self::Many(roots)
    }

    fn as_slice(&self) -> &[PlaceId] {
        match self {
            Self::One(one) => one.as_slice(),
            Self::Many(many) => many.as_slice(),
        }
    }
}

fn disjoint_facts_drop(
    facts: &LocationMap<CaseSet>,
    may_have_unowned_facts: bool,
    storage: &Storage,
    survival: &Survival<'_>,
    disjoint_writes: &[DescriptorLocation],
    write_roots: &[PlaceId],
) -> bool {
    if facts.is_empty() {
        return false;
    }
    if !may_have_unowned_facts {
        write_roots.iter().any(|&root| {
            facts.rows_for_root(root).any(|(subject, _)| {
                disjoint_writes
                    .iter()
                    .any(|write| write.root == root && values::overwrites_tag(write, subject))
            })
        })
    } else {
        facts
            .iter()
            .any(|(subject, _)| !survival.keeps(storage, subject, values::overwrites_tag))
    }
}

fn disjoint_copies_drop(
    copies: &values::Copies,
    disjoint_writes: &[DescriptorLocation],
    write_roots: &[PlaceId],
) -> bool {
    if copies.is_empty() {
        return false;
    }
    write_roots.iter().any(|&root| {
        copies.members_for_root(root).iter().any(|(subject, _)| {
            disjoint_writes
                .iter()
                .any(|write| write.root == root && write.overlaps(subject))
        })
    })
}

/// Precomputed conflict flags for `derivations` answering, for each index `i`,
/// whether any other derivation `(os, od) != (s_i, d_i)` has a destination `od`
/// overlapping `d_i`.
///
/// Sorting by `destination` partitions by `root` (locations with distinct roots
/// never overlap). When a root's paths contain only `Field` and `FixedIndex`
/// segments and never mix both segment kinds at the same parent prefix, two
/// paths overlap if and only if one is a prefix of the other, which resolves in
/// a single linear sweep without calling `values::overlaps`. Roots containing
/// any other segment kind (or mixed `Field`/`FixedIndex` siblings) fall back to
/// pairwise `values::overlaps` restricted to that root's slice.
struct DestinationOverlapIndex {
    has_overlap: Vec<bool>,
}

impl DestinationOverlapIndex {
    fn new(derivations: &[(&DescriptorLocation, &DescriptorLocation)]) -> Self {
        let derivation_count = derivations.len();
        let mut has_overlap = vec![false; derivation_count];
        if derivation_count <= 1 {
            return Self { has_overlap };
        }
        let mut order: Vec<usize> = (0..derivation_count).collect();
        order.sort_unstable_by(|&a, &b| derivations[a].1.cmp(derivations[b].1));

        let mut group_start = 0usize;
        while group_start < derivation_count {
            let root = derivations[order[group_start]].1.root;
            let mut group_end = group_start + 1;
            while group_end < derivation_count && derivations[order[group_end]].1.root == root {
                group_end += 1;
            }
            let group = &order[group_start..group_end];
            if group.len() > 1 {
                Self::mark_root_group(derivations, group, &mut has_overlap);
            }
            group_start = group_end;
        }
        Self { has_overlap }
    }

    fn mark_root_group(
        derivations: &[(&DescriptorLocation, &DescriptorLocation)],
        group: &[usize],
        has_overlap: &mut [bool],
    ) {
        let all_simple = group.iter().all(|&idx| {
            derivations[idx].1.path.iter().all(|seg| {
                matches!(
                    seg,
                    DescriptorPathSegment::Field(_) | DescriptorPathSegment::FixedIndex(_)
                )
            })
        });
        let has_mixed_siblings = all_simple
            && group.windows(2).any(|pair| {
                let left = &derivations[pair[0]].1.path;
                let right = &derivations[pair[1]].1.path;
                left.iter()
                    .zip(right.iter())
                    .find(|(a, b)| a != b)
                    .is_some_and(|(a, b)| {
                        matches!(
                            (a, b),
                            (
                                DescriptorPathSegment::Field(_),
                                DescriptorPathSegment::FixedIndex(_)
                            ) | (
                                DescriptorPathSegment::FixedIndex(_),
                                DescriptorPathSegment::Field(_)
                            )
                        )
                    })
            });

        if all_simple && !has_mixed_siblings {
            // Active ancestor runs: `(run_start, run_end, already_marked)`.
            let mut ancestors: Vec<(usize, usize, bool)> = Vec::new();
            let mut run_start = 0usize;
            while run_start < group.len() {
                let destination = derivations[group[run_start]].1;
                let mut run_end = run_start + 1;
                while run_end < group.len() && derivations[group[run_end]].1 == destination {
                    run_end += 1;
                }
                if run_end - run_start > 1 {
                    let first_source = derivations[group[run_start]].0;
                    if group[run_start + 1..run_end]
                        .iter()
                        .any(|&idx| derivations[idx].0 != first_source)
                    {
                        for &idx in &group[run_start..run_end] {
                            has_overlap[idx] = true;
                        }
                    }
                }
                while let Some(&(anc_start, _, _)) = ancestors.last() {
                    if derivations[group[anc_start]].1.contains(destination) {
                        break;
                    }
                    ancestors.pop();
                }
                if !ancestors.is_empty() {
                    for &idx in &group[run_start..run_end] {
                        has_overlap[idx] = true;
                    }
                    for (anc_start, anc_end, marked) in ancestors.iter_mut().rev() {
                        if *marked {
                            break;
                        }
                        *marked = true;
                        for &idx in &group[*anc_start..*anc_end] {
                            has_overlap[idx] = true;
                        }
                    }
                }
                ancestors.push((run_start, run_end, false));
                run_start = run_end;
            }
            return;
        }

        for a_pos in 0..group.len() {
            let a_idx = group[a_pos];
            let (a_source, a_dest) = derivations[a_idx];
            for &b_idx in &group[a_pos + 1..] {
                let (b_source, b_dest) = derivations[b_idx];
                if (a_source != b_source || a_dest != b_dest) && a_dest.overlaps(b_dest) {
                    has_overlap[a_idx] = true;
                    has_overlap[b_idx] = true;
                }
            }
        }
    }

    #[inline]
    fn is_disjoint(&self, index: usize) -> bool {
        !self.has_overlap[index]
    }
}

pub(crate) fn transport<'locations>(
    dataflow: &DescriptorDataflow<'_>,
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
    let has_copyable_case_types = storage.has_copyable_case_types();
    if !before.cases.has_case_info() && base.cases.is_empty() && !has_copyable_case_types {
        return Some(base.cases.clone());
    }
    let mut derivations = derivations.peekable();
    let position = transfer.position();
    if base.cases.is_empty() && derivations.peek().is_none() {
        return Some(base.cases.clone());
    }
    let mut computed_writes: Option<Option<std::borrow::Cow<'_, [DescriptorLocation]>>> = None;
    let mut cases = if base.cases.is_empty() {
        None
    } else {
        let reads = transfer.reads();
        let writes = computed_writes.get_or_insert_with(|| {
            definitions.and_then(|known| {
                written_locations(dataflow, machine, before, known, position, reads)
            })
        });
        if derivations.peek().is_none() && writes.as_ref().is_some_and(|writes| writes.is_empty()) {
            return Some(base.cases.clone());
        }
        let survival = Survival::new(storage, writes.as_deref());
        let keep_copy = |subject: &DescriptorLocation| {
            survival.keeps(storage, subject, DescriptorLocation::overlaps)
        };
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
            match survival {
                Survival::All if private_writes.is_none() => None,
                Survival::Nothing if private_writes.is_none() => Some(CurrentCases::default()),
                Survival::Disjoint(disjoint_writes) if private_writes.is_none() => {
                    let write_roots = WriteRoots::from_writes(disjoint_writes);
                    let facts_drop = disjoint_facts_drop(
                        &base.cases.facts,
                        base.cases.may_have_unowned_facts,
                        storage,
                        &survival,
                        disjoint_writes,
                        write_roots.as_slice(),
                    );
                    let zeroed_plan =
                        ZeroedSurvivalPlan::compute(&base.cases.zeroed, storage, &survival);
                    let copies_drop = disjoint_copies_drop(
                        &base.cases.copies,
                        disjoint_writes,
                        write_roots.as_slice(),
                    );
                    if facts_drop || zeroed_plan.changes() || copies_drop {
                        let mut next = (*base.cases).clone();
                        if facts_drop {
                            if !next.may_have_unowned_facts {
                                next.facts.retain_for_roots(
                                    write_roots.as_slice(),
                                    |subject, _| {
                                        disjoint_writes
                                            .iter()
                                            .all(|write| !values::overwrites_tag(write, subject))
                                    },
                                );
                            } else {
                                next.facts.retain(|subject, _| {
                                    survival.keeps(storage, subject, values::overwrites_tag)
                                });
                                next.may_have_unowned_facts = false;
                            }
                        }
                        if zeroed_plan.changes() {
                            zeroed_plan.apply(&mut next.zeroed);
                        }
                        if copies_drop {
                            next.copies.retain(|subject| {
                                disjoint_writes.iter().all(|write| !write.overlaps(subject))
                            });
                        }
                        Some(next)
                    } else {
                        None
                    }
                }
                _ => {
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
                    let zeroed_plan =
                        ZeroedSurvivalPlan::compute(&base.cases.zeroed, storage, &survival);
                    let copies_drop =
                        !base.cases.copies.is_empty() && !base.cases.copies.all_match(keep_copy);
                    if facts_drop || zeroed_plan.changes() || copies_drop {
                        let mut next = (*base.cases).clone();
                        if facts_drop {
                            next.facts.retain(|subject, _| keep_fact(subject));
                            next.may_have_unowned_facts = false;
                        }
                        if zeroed_plan.changes() {
                            if let Some(private_defs) = private_writes {
                                for tag in &machine.private_storage.case_tags {
                                    if next.facts.get(tag).is_none()
                                        && storage.owns_location(tag)
                                        && private_defs
                                            .iter()
                                            .all(|write| !values::overwrites_tag(write, tag))
                                        && let Some(case) = zeroed::lookup_in_map(
                                            &next.zeroed,
                                            &*dataflow.type_index,
                                            tag,
                                        )
                                    {
                                        next.facts.insert(tag.clone(), CaseSet::singleton(case));
                                    }
                                }
                                next.zeroed = LocationMap::default();
                            } else {
                                zeroed_plan.apply(&mut next.zeroed);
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
            }
        }
    };
    let is_call_operation = position.is_some_and(|at| machine.calls.contains_key(&at));
    if !is_call_operation
        && derivations.peek().is_some()
        && (before.cases.has_case_info() || has_copyable_case_types)
    {
        let before_has_case_info = before.cases.has_case_info();
        let derivations = derivations.collect::<Vec<_>>();
        let mut assigned: Vec<(DescriptorLocation, CaseSet)> = Vec::new();
        let mut assigned_zeroed: Vec<(DescriptorLocation, Option<ZeroedSubtree>)> = Vec::new();
        let mut copies = Vec::new();
        let mut overlap_index: Option<DestinationOverlapIndex> = None;
        for (derivation_index, (source, destination)) in derivations.iter().enumerate() {
            if !before_has_case_info && !transfer.copies_transported_value(source, destination) {
                continue;
            }
            if !transfer.transports_value(machine, storage, source, destination) {
                continue;
            }
            let Some(actual_source) = dataflow.canonical_storage_cow(machine, before, source, None)
            else {
                continue;
            };
            let source_whole_owned = has_copyable_case_types
                && transfer.copies_transported_value(source, destination)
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
                    });
            if !before_has_case_info && !source_whole_owned {
                continue;
            }
            let actual_destination = match position {
                Some(_) => dataflow.canonical_storage_cow(machine, before, destination, None),
                None => Some(std::borrow::Cow::Borrowed(*destination)),
            };
            let Some(actual_destination) = actual_destination else {
                continue;
            };
            if !before.cases.facts.is_empty() {
                for (subject, active) in before.cases.facts.descendants(actual_source.as_ref()) {
                    if let Some(target) = values::transported_subject(
                        dataflow,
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
                    || overlap_index
                        .get_or_insert_with(|| DestinationOverlapIndex::new(&derivations))
                        .is_disjoint(derivation_index);
                if unique_destination {
                    let mut matched_whole = false;
                    for (z_loc, z_sub) in before.cases.zeroed.descendants(actual_source.as_ref()) {
                        if let Some(target) = values::transported_subject(
                            dataflow,
                            machine,
                            z_loc,
                            actual_source.as_ref(),
                            actual_destination.as_ref(),
                        ) {
                            if z_loc == actual_source.as_ref() {
                                matched_whole = true;
                            }
                            match assigned_zeroed
                                .binary_search_by(|(existing, _)| existing.cmp(&target))
                            {
                                Ok(index) => {
                                    let slot = &mut assigned_zeroed[index].1;
                                    *slot = slot
                                        .as_ref()
                                        .and_then(|existing| existing.intersect(z_sub));
                                }
                                Err(index) => {
                                    assigned_zeroed.insert(index, (target, Some(z_sub.clone())));
                                }
                            }
                        }
                    }
                    if !matched_whole {
                        let dest_type = machine.location_type_indexed(
                            &dataflow.type_index,
                            actual_destination.as_ref(),
                            None,
                        );
                        if let Some(sliced) = slice_ancestor_zeroed(
                            &before.cases.zeroed,
                            &*dataflow.type_index,
                            actual_source.as_ref(),
                            dest_type,
                        ) {
                            let target = actual_destination.as_ref().clone();
                            match assigned_zeroed
                                .binary_search_by(|(existing, _)| existing.cmp(&target))
                            {
                                Ok(index) => {
                                    let slot = &mut assigned_zeroed[index].1;
                                    *slot = slot
                                        .as_ref()
                                        .and_then(|existing| existing.intersect(&sliced));
                                }
                                Err(index) => {
                                    assigned_zeroed.insert(index, (target, Some(sliced)));
                                }
                            }
                        }
                    }
                }
            }
            if source_whole_owned
                && storage.copy_type(
                    dataflow,
                    machine,
                    actual_source.as_ref(),
                    actual_destination.as_ref(),
                )
                && (derivations.len() == 1
                    || overlap_index
                        .get_or_insert_with(|| DestinationOverlapIndex::new(&derivations))
                        .is_disjoint(derivation_index))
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
            if derivations.len() > 1
                && assigned.len() > 1
                && !assigned.windows(2).all(|w| w[0].0 < w[1].0)
            {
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
                let next = cases.get_or_insert_with(|| (*base.cases).clone());
                if !next.may_have_unowned_facts
                    && assigned
                        .iter()
                        .any(|(target, _)| !storage.owns_location(target))
                {
                    next.may_have_unowned_facts = true;
                }
                next.facts.extend_sorted(assigned);
            }
        }
        if !copies.is_empty() {
            let same_cases = Arc::ptr_eq(&before.cases, &base.cases);
            let survival = same_cases.then(|| {
                let reads = transfer.reads();
                let writes = computed_writes.get_or_insert_with(|| {
                    definitions.and_then(|known| {
                        written_locations(dataflow, machine, before, known, position, reads)
                    })
                });
                Survival::new(storage, writes.as_deref())
            });
            let mut captured: Vec<(
                DescriptorLocation,
                Vec<DescriptorLocation>,
                Vec<DescriptorLocation>,
            )> = Vec::new();
            for (sources, destination) in copies {
                let representative = sources.first()?.clone();
                let (_, old_members, receivers) = match captured
                    .binary_search_by(|(existing, _, _)| existing.cmp(&representative))
                {
                    Ok(index) => &mut captured[index],
                    Err(index) => {
                        captured.insert(index, (representative, Vec::new(), Vec::new()));
                        &mut captured[index]
                    }
                };
                old_members.extend(sources);
                receivers.push(destination);
            }
            for (_, old_members, receivers) in captured {
                let mut members: Vec<DescriptorLocation> = old_members
                    .into_iter()
                    .filter(|source| {
                        survival.as_ref().is_some_and(|survival| {
                            survival.keeps(storage, source, DescriptorLocation::overlaps)
                        })
                    })
                    .chain(receivers)
                    .collect();
                members.sort();
                members.dedup();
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
        cases
            .facts
            .retain_for_roots(&[written.root], |subject, _| !written.contains(subject));
    }
    if zeroed_changes {
        retire_zeroed_location(&mut cases.zeroed, written);
    }
    if copies_drop {
        cases.copies.retain(|subject| !written.contains(subject));
    }
}

pub(crate) fn retire_query(
    dataflow: &DescriptorDataflow<'_>,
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
    let Some(targets) = dataflow.contents_targets_with_depth(machine, before, query, reads) else {
        after.cases = Arc::default();
        return;
    };
    retire_targets(after, &targets, storage);
}

pub(crate) fn retire_targets(
    after: &mut State,
    targets: &[DescriptorPayloadTarget],
    storage: &Storage,
) {
    if after.cases.is_empty() {
        return;
    }
    let writes = if targets.is_empty() {
        None
    } else {
        targets
            .iter()
            .map(|target| match target {
                DescriptorPayloadTarget::Storage {
                    location,
                    completed: None,
                } => Some(location.clone()),
                DescriptorPayloadTarget::Storage {
                    completed: Some(_), ..
                } => None,
                DescriptorPayloadTarget::Incoming(_) => None,
            })
            .collect::<Option<Vec<_>>>()
    };
    let survival = Survival::new(storage, writes.as_deref());
    match survival {
        Survival::All => {}
        Survival::Nothing => {
            after.cases = Arc::default();
        }
        Survival::Disjoint(disjoint_writes) => {
            let write_roots = WriteRoots::from_writes(disjoint_writes);
            let facts_drop = disjoint_facts_drop(
                &after.cases.facts,
                after.cases.may_have_unowned_facts,
                storage,
                &survival,
                disjoint_writes,
                write_roots.as_slice(),
            );
            let zeroed_plan = ZeroedSurvivalPlan::compute(&after.cases.zeroed, storage, &survival);
            let copies_drop =
                disjoint_copies_drop(&after.cases.copies, disjoint_writes, write_roots.as_slice());
            if !facts_drop && !zeroed_plan.changes() && !copies_drop {
                return;
            }
            let cases = Arc::make_mut(&mut after.cases);
            if facts_drop {
                if !cases.may_have_unowned_facts {
                    cases
                        .facts
                        .retain_for_roots(write_roots.as_slice(), |subject, _| {
                            disjoint_writes
                                .iter()
                                .all(|write| !values::overwrites_tag(write, subject))
                        });
                } else {
                    cases.facts.retain(|subject, _| {
                        survival.keeps(storage, subject, values::overwrites_tag)
                    });
                    cases.may_have_unowned_facts = false;
                }
            }
            if zeroed_plan.changes() {
                zeroed_plan.apply(&mut cases.zeroed);
            }
            if copies_drop {
                cases
                    .copies
                    .retain(|subject| disjoint_writes.iter().all(|write| !write.overlaps(subject)));
            }
        }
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
        may_have_unowned_facts: (left.may_have_unowned_facts && right.may_have_unowned_facts)
            || (!right.zeroed.is_empty() && left.may_have_unowned_facts)
            || (!left.zeroed.is_empty() && right.may_have_unowned_facts),
    }
}

#[cfg(test)]
mod overlap_index_tests {
    use super::*;
    use semantic_vocabulary::{StructuralCaseId, StructuralFieldId, ValueId};

    fn loc(root: u64, path: Vec<DescriptorPathSegment>) -> DescriptorLocation {
        DescriptorLocation {
            root: PlaceId::new(root).unwrap(),
            path,
        }
    }

    fn field(id: u64) -> DescriptorPathSegment {
        DescriptorPathSegment::Field(StructuralFieldId::new(id).unwrap())
    }

    fn case_seg(id: u64) -> DescriptorPathSegment {
        DescriptorPathSegment::Case(StructuralCaseId::new(id).unwrap())
    }

    fn brute_force_disjoint(
        derivations: &[(&DescriptorLocation, &DescriptorLocation)],
    ) -> Vec<bool> {
        derivations
            .iter()
            .map(|(source, destination)| {
                derivations.iter().all(|(other_source, other_destination)| {
                    (*other_source == *source && *other_destination == *destination)
                        || !other_destination.overlaps(destination)
                })
            })
            .collect()
    }

    fn assert_matches_reference(pairs: &[(DescriptorLocation, DescriptorLocation)]) {
        let refs: Vec<(&DescriptorLocation, &DescriptorLocation)> =
            pairs.iter().map(|(s, d)| (s, d)).collect();
        let index = DestinationOverlapIndex::new(&refs);
        let actual: Vec<bool> = (0..refs.len()).map(|i| index.is_disjoint(i)).collect();
        let expected = brute_force_disjoint(&refs);
        assert_eq!(actual, expected, "mismatch on pairs: {pairs:?}");
    }

    #[test]
    fn overlap_index_matches_reference_across_simple_and_complex_paths() {
        // Large disjoint array/field batch (AccessPlan-like shape).
        let mut disjoint_batch = Vec::new();
        for i in 0..64u64 {
            disjoint_batch.push((
                loc(10, vec![field(1), DescriptorPathSegment::FixedIndex(i)]),
                loc(20, vec![field(1), DescriptorPathSegment::FixedIndex(i)]),
            ));
            disjoint_batch.push((
                loc(10, vec![field(2), DescriptorPathSegment::FixedIndex(i)]),
                loc(20, vec![field(2), DescriptorPathSegment::FixedIndex(i)]),
            ));
        }
        assert_matches_reference(&disjoint_batch);

        // Exact duplicate `(source, dest)` vs conflicting `(other_source, dest)` vs ancestor/descendant.
        let nested_and_dups = vec![
            (loc(1, vec![]), loc(2, vec![field(1)])),
            (loc(1, vec![]), loc(2, vec![field(1)])),
            (loc(1, vec![field(9)]), loc(2, vec![field(2)])),
            (loc(3, vec![]), loc(2, vec![field(2)])),
            (loc(4, vec![]), loc(2, vec![field(3)])),
            (
                loc(5, vec![]),
                loc(2, vec![field(3), DescriptorPathSegment::FixedIndex(0)]),
            ),
            (
                loc(6, vec![]),
                loc(2, vec![field(3), DescriptorPathSegment::FixedIndex(1)]),
            ),
            (loc(7, vec![]), loc(3, vec![])),
            (loc(8, vec![]), loc(3, vec![field(1)])),
        ];
        assert_matches_reference(&nested_and_dups);

        // Mixed Field + FixedIndex under the same prefix (triggers fallback).
        let mixed_siblings = vec![
            (loc(1, vec![]), loc(5, vec![field(1), field(2)])),
            (
                loc(2, vec![]),
                loc(5, vec![field(1), DescriptorPathSegment::FixedIndex(0)]),
            ),
            (loc(3, vec![]), loc(5, vec![field(2)])),
        ];
        assert_matches_reference(&mixed_siblings);

        // Distinct Case segments overlap, FixedRange overlaps FixedIndex, RuntimeIndex overlaps FixedIndex, Extent is disjoint from FixedIndex.
        let complex_segments = vec![
            (loc(1, vec![]), loc(6, vec![case_seg(1), field(1)])),
            (loc(2, vec![]), loc(6, vec![case_seg(2), field(1)])),
            (
                loc(3, vec![]),
                loc(
                    7,
                    vec![DescriptorPathSegment::FixedRange { start: 1, end: 4 }],
                ),
            ),
            (
                loc(4, vec![]),
                loc(7, vec![DescriptorPathSegment::FixedIndex(2)]),
            ),
            (
                loc(5, vec![]),
                loc(7, vec![DescriptorPathSegment::FixedIndex(5)]),
            ),
            (loc(6, vec![]), loc(8, vec![DescriptorPathSegment::Extent])),
            (
                loc(7, vec![]),
                loc(
                    8,
                    vec![DescriptorPathSegment::RuntimeIndex {
                        selector: ValueId::new(1).unwrap(),
                    }],
                ),
            ),
            (
                loc(8, vec![]),
                loc(9, vec![DescriptorPathSegment::FixedIndex(0)]),
            ),
            (
                loc(9, vec![]),
                loc(
                    9,
                    vec![DescriptorPathSegment::RuntimeIndex {
                        selector: ValueId::new(2).unwrap(),
                    }],
                ),
            ),
        ];
        assert_matches_reference(&complex_segments);
    }
}
