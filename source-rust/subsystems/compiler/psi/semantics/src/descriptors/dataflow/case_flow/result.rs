// Captures, joins, queries, and installs return-value sum-case facts (`ResultCases`) across a machine's normal exits.

use super::*;

#[cfg(test)]
mod tests;
use crate::descriptors::descriptor_lifetimes::DescriptorPathSegment;

#[derive(Clone, Default)]
pub(crate) struct ResultCases {
    root_type: Option<StructuralTypeId>, // `None` when return roots are absent or disagree across exits; grants no case evidence.
    facts: Vec<(Vec<DescriptorPathSegment>, CaseSet)>, // Sorted, unique relative paths from the returned root for binary search and linear merge.
    zeroed: Vec<(Vec<DescriptorPathSegment>, ZeroedSubtree)>, // Sorted, unique relative paths of zero-initialized subtrees surviving to return.
}

impl ResultCases {
    #[inline]
    fn get_fact(&self, path: &[DescriptorPathSegment]) -> Option<&CaseSet> {
        self.facts
            .binary_search_by(|(existing, _)| existing.as_slice().cmp(path))
            .ok()
            .map(|index| &self.facts[index].1)
    }

    #[inline]
    fn get_zeroed(&self, path: &[DescriptorPathSegment]) -> Option<&ZeroedSubtree> {
        self.zeroed
            .binary_search_by(|(existing, _)| existing.as_slice().cmp(path))
            .ok()
            .map(|index| &self.zeroed[index].1)
    }

    pub(crate) fn capture(
        dataflow: &DescriptorDataflow<'_>,
        machine: &DescriptorMachine,
        state: &State,
        returned: &DescriptorLocation,
        root_type: StructuralTypeId,
    ) -> Self {
        let Some(storage) = dataflow.canonical_storage(machine, state, returned, None) else {
            return Self::default();
        };
        let facts: Vec<(Vec<DescriptorPathSegment>, CaseSet)> = state
            .cases
            .facts
            .descendants(&storage)
            .filter(|(subject, _)| {
                !subject.path[storage.path.len()..].contains(&DescriptorPathSegment::Referent)
            })
            .map(|(subject, cases)| (subject.path[storage.path.len()..].to_vec(), cases.clone()))
            .collect();
        let mut zeroed: Vec<(Vec<DescriptorPathSegment>, ZeroedSubtree)> = Vec::new();
        if !state.cases.zeroed.is_empty() {
            let mut descendants = Vec::new();
            for (zeroed_location, subtree) in state.cases.zeroed.descendants(&storage) {
                let relative_path = &zeroed_location.path[storage.path.len()..];
                if !relative_path.contains(&DescriptorPathSegment::Referent) {
                    descendants.push((relative_path.to_vec(), subtree.clone()));
                }
            }
            if !descendants.first().is_some_and(|(path, _)| path.is_empty())
                && let Some(sliced) = slice_ancestor_zeroed(
                    &state.cases.zeroed,
                    &*dataflow.type_index,
                    &storage,
                    Some(root_type),
                )
            {
                zeroed.reserve(descendants.len() + 1);
                zeroed.push((Vec::new(), sliced));
                zeroed.extend(descendants);
            } else {
                zeroed = descendants;
            }
        }
        Self {
            root_type: Some(root_type),
            facts,
            zeroed,
        }
    }

    fn lookup_case<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        path: &[DescriptorPathSegment],
    ) -> Option<CaseSet> {
        self.get_fact(path)
            .cloned()
            .or_else(|| self.zeroed_case(types, path))
    }

    fn zeroed_case<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        path: &[DescriptorPathSegment],
    ) -> Option<CaseSet> {
        for (root, subtree) in &self.zeroed {
            if let Some(relative) = path.strip_prefix(root.as_slice())
                && !relative.contains(&DescriptorPathSegment::Referent)
                && let Some(case) = subtree.case_at(types.clone(), relative)
            {
                return Some(CaseSet::singleton(case));
            }
        }
        None
    }

    // No explicit tag on this exit. If a containing case excludes the
    // payload, only the other exit can supply its tag. Otherwise we need
    // evidence here too, such as an unwritten zeroed subtree.
    fn join_implicit<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        root_type: StructuralTypeId,
        path: &[DescriptorPathSegment],
        known: &CaseSet,
    ) -> Option<CaseSet> {
        if self.excludes_payload(types.clone(), root_type, path) {
            return Some(known.clone());
        }
        self.zeroed_case(types, path)
            .map(|implied| implied.union(known))
    }

    pub(crate) fn join<'a>(&mut self, types: impl crate::StructuralDeclarations<'a>, other: &Self) {
        let Some(root_type) = self.root_type.filter(|_| self.root_type == other.root_type) else {
            self.root_type = None;
            self.facts.clear();
            self.zeroed.clear();
            return;
        };
        if self.facts.is_empty() && self.zeroed.is_empty() {
            return;
        }
        if other.facts.is_empty() && other.zeroed.is_empty() {
            self.facts.clear();
            self.zeroed.clear();
            return;
        }
        // Resolve right-only facts before unioning the left parent tags.
        // After that union a parent can no longer exclude the right path.
        let mut additions = Vec::new();
        let mut left = self.facts.iter().peekable();
        for (path, active) in &other.facts {
            while left.peek().is_some_and(|(candidate, _)| candidate < path) {
                left.next();
            }
            if left.next_if(|(candidate, _)| candidate == path).is_none()
                && let Some(joined) = self.join_implicit(types.clone(), root_type, path, active)
            {
                additions.push((path.clone(), joined));
            }
        }

        // Capture preserves path order. Compact the left side in place.
        let mut right = other.facts.iter().peekable();
        self.facts.retain_mut(|(path, active)| {
            while right.peek().is_some_and(|(candidate, _)| candidate < path) {
                right.next();
            }
            if let Some((_, cases)) = right.next_if(|(candidate, _)| candidate == path) {
                *active = active.union(cases);
                true
            } else if let Some(joined) = other.join_implicit(types.clone(), root_type, path, active)
            {
                *active = joined;
                true
            } else {
                false
            }
        });

        merge_sorted_by_path(&mut self.facts, additions);
        let mut joined_zeroed: Vec<(Vec<DescriptorPathSegment>, ZeroedSubtree)> = Vec::new();
        if !self.zeroed.is_empty() && !other.zeroed.is_empty() {
            for (path, left_sub) in &self.zeroed {
                if let Some(right_sub) = other.get_zeroed(path) {
                    if let Some(merged) = left_sub.intersect(right_sub) {
                        joined_zeroed.push((path.clone(), merged));
                    }
                } else {
                    for (other_path, right_sub) in &other.zeroed {
                        if let Some(rel) = path.strip_prefix(other_path.as_slice())
                            && let Some(sliced) = right_sub.slice_descendant(types.clone(), rel)
                            && let Some(merged) = left_sub.intersect(&sliced)
                        {
                            joined_zeroed.push((path.clone(), merged));
                            break;
                        }
                    }
                }
            }
            let mut right_zeroed: Vec<(Vec<DescriptorPathSegment>, ZeroedSubtree)> = Vec::new();
            for (path, right_sub) in &other.zeroed {
                if self.get_zeroed(path).is_none() {
                    for (left_path, left_sub) in &self.zeroed {
                        if let Some(rel) = path.strip_prefix(left_path.as_slice())
                            && let Some(sliced) = left_sub.slice_descendant(types.clone(), rel)
                            && let Some(merged) = sliced.intersect(right_sub)
                        {
                            right_zeroed.push((path.clone(), merged));
                            break;
                        }
                    }
                }
            }
            merge_sorted_by_path(&mut joined_zeroed, right_zeroed);
        }
        self.zeroed = joined_zeroed;
    }

    pub(crate) fn excludes_payload<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        root_type: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> bool {
        if self.root_type != Some(root_type) || (self.facts.is_empty() && self.zeroed.is_empty()) {
            return false;
        }
        path.iter().enumerate().any(|(position, segment)| {
            let DescriptorPathSegment::Case(case) = segment else {
                return false;
            };
            self.lookup_case(types.clone(), &path[..position])
                .is_some_and(|active| !active.is_empty() && !active.contains(case))
        })
    }

    pub(crate) fn install(
        &self,
        dataflow: &DescriptorDataflow<'_>,
        machine: &DescriptorMachine,
        state: &mut State,
        result: &DescriptorLocation,
        case_storage: &Storage,
    ) -> Option<()> {
        if self.facts.is_empty() && self.zeroed.is_empty() {
            return Some(());
        }
        if *machine.place_types.get(&result.root)? != self.root_type? {
            return None;
        }
        let storage = dataflow.canonical_storage(machine, state, result, None)?;
        let mut subject = result.clone();
        let result_base = result.path.len();
        let mut destination = storage.clone();
        let storage_base = storage.path.len();
        for (path, subtree) in &self.zeroed {
            subject.path.truncate(result_base);
            subject.path.extend_from_slice(path);
            if machine.location_type_indexed(&dataflow.type_index, &subject, None)
                != Some(subtree.structural_type)
            {
                return None;
            }
            destination.path.truncate(storage_base);
            destination.path.extend_from_slice(path);
            if state.cases.zeroed.get(&destination) != Some(subtree) {
                Arc::make_mut(&mut state.cases)
                    .zeroed
                    .insert(destination.clone(), subtree.clone());
            }
        }
        let mut entries = Vec::with_capacity(self.facts.len());
        for (path, active) in &self.facts {
            subject.path.truncate(result_base);
            subject.path.extend_from_slice(path);
            active.for_each_try(|case| {
                valid_subject(
                    dataflow,
                    machine,
                    &DescriptorCasePredicate {
                        subject: subject.clone().into(),
                        case,
                    },
                )
            })?;
            destination.path.truncate(storage_base);
            destination.path.extend_from_slice(path);
            if state.cases.facts.get(&destination) != Some(active) {
                entries.push((destination.clone(), active.clone()));
            }
        }
        if !entries.is_empty() {
            // Capture and join keep paths sorted and unique. Filtering unchanged
            // facts and adding the same storage prefix preserve that order.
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
}

fn merge_sorted_by_path<T>(
    left: &mut Vec<(Vec<DescriptorPathSegment>, T)>,
    right: Vec<(Vec<DescriptorPathSegment>, T)>,
) {
    if right.is_empty() {
        return;
    }
    if left.is_empty() {
        *left = right;
        return;
    }
    if left.last().is_some_and(|(last, _)| last < &right[0].0) {
        left.extend(right);
        return;
    }
    let mut merged = Vec::with_capacity(left.len() + right.len());
    let mut left_iter = std::mem::take(left).into_iter();
    let mut right_iter = right.into_iter();
    let mut next_left = left_iter.next();
    let mut next_right = right_iter.next();
    loop {
        match (next_left, next_right) {
            (Some(left_entry), Some(right_entry)) => {
                if left_entry.0 <= right_entry.0 {
                    merged.push(left_entry);
                    next_left = left_iter.next();
                    next_right = Some(right_entry);
                } else {
                    merged.push(right_entry);
                    next_left = Some(left_entry);
                    next_right = right_iter.next();
                }
            }
            (Some(left_entry), None) => {
                merged.push(left_entry);
                merged.extend(left_iter);
                break;
            }
            (None, Some(right_entry)) => {
                merged.push(right_entry);
                merged.extend(right_iter);
                break;
            }
            (None, None) => break,
        }
    }
    *left = merged;
}
