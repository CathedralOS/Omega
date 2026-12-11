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
        replay: &Replay<'_>,
        machine: &DescriptorMachine,
        state: &State,
        returned: &DescriptorLocation,
    ) -> Self {
        let Some(storage) = replay.canonical_storage(machine, state, returned, None) else {
            return Self::default();
        };
        let root_type = machine.place_types.get(&returned.root).copied();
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
            for (z_loc, subtree) in state.cases.zeroed.descendants(&storage) {
                let rel = &z_loc.path[storage.path.len()..];
                if !rel.contains(&DescriptorPathSegment::Referent) {
                    zeroed.push((rel.to_vec(), subtree.clone()));
                }
            }
            if zeroed.first().is_none_or(|(path, _)| !path.is_empty())
                && let Some(sliced) = slice_ancestor_zeroed(
                    &state.cases.zeroed,
                    &*replay.type_index,
                    &storage,
                    root_type,
                )
            {
                zeroed.insert(0, (Vec::new(), sliced));
            }
        }
        Self {
            root_type,
            facts,
            zeroed,
        }
    }

    fn lookup_case<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        path: &[DescriptorPathSegment],
    ) -> Option<CaseSet> {
        if let Some(active) = self.get_fact(path) {
            return Some(active.clone());
        }
        if self.zeroed.is_empty() {
            return None;
        }
        for (z_path, subtree) in &self.zeroed {
            if let Some(rel) = path.strip_prefix(z_path.as_slice())
                && !rel.contains(&DescriptorPathSegment::Referent)
                && let Some(case) = subtree.case_at(types.clone(), rel)
            {
                return Some(CaseSet::singleton(case));
            }
        }
        None
    }

    pub(crate) fn join<'a>(&mut self, types: impl crate::StructuralDeclarations<'a>, other: &Self) {
        if self.root_type != other.root_type {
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
        let mut joined_facts: Vec<(Vec<DescriptorPathSegment>, CaseSet)> = Vec::new();
        for (path, left_cases) in &self.facts {
            if let Some(right_cases) = other.get_fact(path) {
                joined_facts.push((path.clone(), left_cases.union(right_cases)));
            } else if let Some(right_zero) = other.lookup_case(types.clone(), path) {
                joined_facts.push((path.clone(), left_cases.union(&right_zero)));
            }
        }
        if !self.zeroed.is_empty() {
            for (path, right_cases) in &other.facts {
                if self.get_fact(path).is_none()
                    && let Some(left_zero) = self.lookup_case(types.clone(), path)
                    && let Err(index) = joined_facts
                        .binary_search_by(|(existing, _)| existing.as_slice().cmp(path.as_slice()))
                {
                    joined_facts.insert(index, (path.clone(), left_zero.union(right_cases)));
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
        self.facts = joined_facts;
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
        replay: &Replay<'_>,
        machine: &DescriptorMachine,
        state: &mut State,
        result: &DescriptorLocation,
        case_storage: &Storage,
    ) -> Option<()> {
        if self.facts.is_empty() && self.zeroed.is_empty() {
            return Some(());
        }
        if machine.place_types.get(&result.root).copied() != self.root_type {
            return None;
        }
        let storage = replay.canonical_storage(machine, state, result, None)?;
        let mut subject = result.clone();
        let result_base = result.path.len();
        let mut destination = storage.clone();
        let storage_base = storage.path.len();
        for (path, subtree) in &self.zeroed {
            subject.path.truncate(result_base);
            subject.path.extend_from_slice(path);
            if machine.location_type_indexed(&replay.type_index, &subject, None)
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
                    replay,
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
