use super::*;

#[cfg(test)]
mod tests;
use crate::descriptors::descriptor_lifetimes::DescriptorPathSegment;

#[derive(Clone, Default)]
pub(crate) struct ResultCases {
    root_type: Option<StructuralTypeId>,
    facts: Vec<(Vec<DescriptorPathSegment>, CaseSet)>,
    zeroed: Vec<(Vec<DescriptorPathSegment>, ZeroedSubtree)>,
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
            for (zeroed_location, subtree) in state.cases.zeroed.descendants(&storage) {
                let relative_path = &zeroed_location.path[storage.path.len()..];
                if !relative_path.contains(&DescriptorPathSegment::Referent) {
                    zeroed.push((relative_path.to_vec(), subtree.clone()));
                }
            }
            if zeroed.first().is_none_or(|(path, _)| !path.is_empty())
                && let Some(sliced) = slice_ancestor_zeroed(
                    &state.cases.zeroed,
                    &*dataflow.type_index,
                    &storage,
                    Some(root_type),
                )
            {
                zeroed.insert(0, (Vec::new(), sliced));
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

    pub(crate) fn join<'a>(&mut self, types: impl crate::StructuralDeclarations<'a>, other: &Self) {
        if self.root_type.is_none() || self.root_type != other.root_type {
            self.root_type = None;
            self.facts.clear();
            self.zeroed.clear();
            return;
        }
        if self.facts.is_empty() && self.zeroed.is_empty() {
            return;
        }
        if other.facts.is_empty() && other.zeroed.is_empty() {
            self.facts.clear();
            self.zeroed.clear();
            return;
        }
        // Capture preserves path order. Compact the left side in place while
        // advancing the right cursor at most once per explicit fact.
        let mut right = other.facts.iter().peekable();
        self.facts.retain_mut(|(path, active)| {
            while right.peek().is_some_and(|(candidate, _)| candidate < path) {
                right.next();
            }
            if let Some((_, cases)) = right.next_if(|(candidate, _)| candidate == path) {
                *active = active.union(cases);
                true
            } else if let Some(implied) = other.zeroed_case(types.clone(), path) {
                *active = active.union(&implied);
                true
            } else {
                false
            }
        });

        // Every explicit match survived compaction. Only a zeroed subtree
        // can supply a left case for a path present solely on the right.
        if !self.zeroed.is_empty() {
            for (path, right_cases) in &other.facts {
                if let Err(index) = self
                    .facts
                    .binary_search_by(|(existing, _)| existing.cmp(path))
                    && let Some(implied) = self.zeroed_case(types.clone(), path)
                {
                    self.facts
                        .insert(index, (path.clone(), implied.union(right_cases)));
                }
            }
        }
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
            for (path, right_sub) in &other.zeroed {
                if self.get_zeroed(path).is_none()
                    && let Err(index) = joined_zeroed
                        .binary_search_by(|(existing, _)| existing.as_slice().cmp(path.as_slice()))
                {
                    for (left_path, left_sub) in &self.zeroed {
                        if let Some(rel) = path.strip_prefix(left_path.as_slice())
                            && let Some(sliced) = left_sub.slice_descendant(types.clone(), rel)
                            && let Some(merged) = sliced.intersect(right_sub)
                        {
                            joined_zeroed.insert(index, (path.clone(), merged));
                            break;
                        }
                    }
                }
            }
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
            if !entries.windows(2).all(|w| w[0].0 < w[1].0) {
                entries.sort_by(|(a, _), (b, _)| a.cmp(b));
                let mut deduped: Vec<(DescriptorLocation, CaseSet)> =
                    Vec::with_capacity(entries.len());
                for entry in entries {
                    if let Some(last) = deduped.last_mut()
                        && last.0 == entry.0
                    {
                        *last = entry;
                    } else {
                        deduped.push(entry);
                    }
                }
                entries = deduped;
            }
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
