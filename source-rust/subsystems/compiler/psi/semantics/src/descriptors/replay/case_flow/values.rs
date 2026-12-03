use super::*;
use crate::descriptors::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorPathSegment};
use terminal_psi::StructuralFieldType;

#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct Copies {
    classes: Vec<BTreeSet<DescriptorLocation>>,
    member_classes: BTreeMap<DescriptorLocation, usize>,
}

impl Copies {
    fn normalized(mut classes: Vec<BTreeSet<DescriptorLocation>>) -> Self {
        classes.retain(|members| members.len() > 1);
        classes.sort();
        let mut member_classes = BTreeMap::new();
        for (index, members) in classes.iter().enumerate() {
            for member in members {
                member_classes.insert(member.clone(), index);
            }
        }
        Self {
            classes,
            member_classes,
        }
    }

    pub(crate) fn equivalents(
        &self,
        subject: &DescriptorLocation,
        limit: usize,
    ) -> Option<BTreeSet<DescriptorLocation>> {
        let mut found = BTreeSet::from([subject.clone()]);
        let mut pending = vec![subject.clone()];
        let mut applied = BTreeSet::new();
        while let Some(location) = pending.pop() {
            for length in 0..=location.path.len() {
                let prefix = DescriptorLocation {
                    root: location.root,
                    path: location.path[..length].to_vec(),
                };
                let Some(index) = self.member_classes.get(&prefix) else {
                    continue;
                };
                let suffix = &location.path[length..];
                if suffix.contains(&DescriptorPathSegment::Referent)
                    || !applied.insert((*index, suffix.to_vec()))
                {
                    continue;
                }
                if applied.len() > limit {
                    return None;
                }
                for member in &self.classes[*index] {
                    let mut target = member.clone();
                    target.path.extend_from_slice(suffix);
                    if found.insert(target.clone()) {
                        if found.len() > limit {
                            return None;
                        }
                        pending.push(target);
                    }
                }
            }
        }
        Some(found)
    }

    pub(crate) fn insert_class(
        &mut self,
        mut members: BTreeSet<DescriptorLocation>,
        limit: usize,
    ) -> Option<()> {
        if members.len() < 2 {
            return Some(());
        }
        let affected = members
            .iter()
            .filter_map(|member| self.member_classes.get(member).copied())
            .collect::<BTreeSet<_>>();
        // Disjoint classes sort by their first member. Appending a class or
        // extending one in place leaves every existing member's index valid.
        let index = affected.first().copied().unwrap_or(self.classes.len());
        if affected.len() <= 1
            && self.classes[..index]
                .last()
                .is_none_or(|previous| previous.first() < members.first())
        {
            if index == self.classes.len() {
                self.classes.push(BTreeSet::new());
            }
            for member in members {
                if let std::collections::btree_map::Entry::Vacant(entry) =
                    self.member_classes.entry(member)
                {
                    self.classes[index].insert(entry.key().clone());
                    entry.insert(index);
                }
            }
            return (self.member_classes.len() <= limit).then_some(());
        }
        let mut classes = Vec::with_capacity(self.classes.len() + 1);
        for (index, existing) in std::mem::take(&mut self.classes).into_iter().enumerate() {
            if affected.contains(&index) {
                members.extend(existing);
            } else {
                classes.push(existing);
            }
        }
        classes.push(members);
        *self = Self::normalized(classes);
        (self.member_classes.len() <= limit).then_some(())
    }

    pub(crate) fn retain(&mut self, keep: impl Fn(&DescriptorLocation) -> bool) {
        let mut changed = false;
        for members in &mut self.classes {
            let before = members.len();
            members.retain(&keep);
            changed |= members.len() != before;
        }
        if changed {
            *self = Self::normalized(std::mem::take(&mut self.classes));
        }
    }

    pub(crate) fn meet(&self, other: &Self) -> Self {
        let mut groups = BTreeMap::<(usize, usize), BTreeSet<DescriptorLocation>>::new();
        for (left, members) in self.classes.iter().enumerate() {
            for member in members {
                if let Some(right) = other.member_classes.get(member) {
                    groups
                        .entry((left, *right))
                        .or_default()
                        .insert(member.clone());
                }
            }
        }
        Self::normalized(groups.into_values().collect())
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Transfer<'read> {
    Operation {
        position: DescriptorPosition,
        reads: &'read DescriptorReadDepth<'read>,
    },
    Arrival {
        edge: &'read DescriptorFlowEdge,
        reads: &'read DescriptorReadDepth<'read>,
    },
}

impl<'read> Transfer<'read> {
    pub(crate) fn reads(self) -> &'read DescriptorReadDepth<'read> {
        match self {
            Self::Operation { reads, .. } | Self::Arrival { reads, .. } => reads,
        }
    }

    pub(crate) fn position(self) -> Option<DescriptorPosition> {
        match self {
            Self::Operation { position, .. } => Some(position),
            Self::Arrival { .. } => None,
        }
    }

    pub(crate) fn transports_value(
        self,
        machine: &DescriptorMachine,
        source: &DescriptorLocation,
        destination: &DescriptorLocation,
    ) -> bool {
        match self {
            Self::Operation { position, .. } => {
                let key = (position, source.clone(), destination.clone());
                !machine.calls.contains_key(&position)
                    && !machine.storage_derivations.contains(&key)
                    && !machine.projections.contains_key(&key)
                    && !machine.contents_queries.contains_key(&key)
            }
            Self::Arrival { edge, .. } => edge
                .bindings
                .iter()
                .any(|binding| binding.locations() == Some((source, destination))),
        }
    }

    pub(crate) fn copies_value(
        self,
        machine: &DescriptorMachine,
        source: &DescriptorLocation,
        destination: &DescriptorLocation,
    ) -> bool {
        self.transports_value(machine, source, destination)
            && match self {
                Self::Operation { .. } => true,
                Self::Arrival { edge, .. } => edge.bindings.iter().any(|binding| {
                    binding.access == StructuralAccess::Owned
                        && binding.locations() == Some((source, destination))
                }),
            }
    }
}

pub(crate) struct Storage {
    // Each owned place records whether all of its storage has ordinary value shape.
    // Size this table by the declared places, including for sparse input identities.
    roots: Vec<(PlaceId, bool)>,
    case_types: BTreeSet<StructuralTypeId>,
    typed_callees: Vec<MachineId>,
    pub(crate) limit: usize,
}

impl Storage {
    pub(crate) fn new(replay: &Replay<'_>, machine: &DescriptorMachine) -> Self {
        let mut roots = Vec::with_capacity(machine.places.len());
        let local_roots = std::cell::LazyCell::new(|| owned_local_roots(machine));
        let mut ordinary_types = BTreeMap::new();
        let mut case_types = BTreeMap::new();
        for row in &machine.places {
            let Some(structural_type) = machine.place_types.get(&row.place) else {
                continue;
            };
            let owned = match row.definition {
                DescriptorDefinition::Parameter { access, .. }
                | DescriptorDefinition::Arrival { access } => access == StructuralAccess::Owned,
                DescriptorDefinition::Local => local_roots.binary_search(&row.place).is_ok(),
                DescriptorDefinition::Literal => true,
            };
            let ordinary = *ordinary_types
                .entry(*structural_type)
                .or_insert_with(|| ordinary_type(replay, *structural_type, &mut BTreeSet::new()));
            if owned {
                roots.push((row.place, ordinary));
            }
            if !ordinary {
                continue;
            }
            contains_case(
                replay.types,
                *structural_type,
                &mut case_types,
                &mut BTreeSet::new(),
            );
        }
        roots.sort_unstable_by_key(|(place, _)| *place);
        Self {
            roots,
            typed_callees: Self::typed_callees(replay, machine),
            case_types: case_types
                .into_iter()
                .filter_map(|(identity, tagged)| tagged.then_some(identity))
                .collect(),
            limit: machine.flow.len().saturating_mul(4096).max(4096),
        }
    }

    // Untyped native writes and unknown callees can reach beyond an argument's
    // declared value. Preserve private tags only across fully known Omega calls.
    fn typed_callees(replay: &Replay<'_>, machine: &DescriptorMachine) -> Vec<MachineId> {
        if machine.private_storage.case_tags.is_empty() {
            return Vec::new();
        }
        let mut callees: Vec<_> = machine
            .calls
            .keys()
            .filter_map(|at| {
                let call = machine.direct_call(*at)?;
                match call.target {
                    DescriptorInvocationTarget::Machine(callee) => Some(callee),
                    _ => None,
                }
            })
            .collect();
        callees.sort_unstable();
        callees.dedup();
        callees.retain(|&callee| {
            let mut pending = vec![callee];
            let mut seen = Vec::new();
            while let Some(next) = pending.pop() {
                let Err(index) = seen.binary_search(&next) else {
                    continue;
                };
                seen.insert(index, next);
                let Some(body) = replay.machine(next) else {
                    return false;
                };
                if !body.private_storage.typed_memory || !body.unresolved_contents_writes.is_empty()
                {
                    return false;
                }
                for calls in body.calls.values() {
                    let Some(calls) = calls else { return false };
                    for call in calls {
                        let DescriptorInvocationTarget::Machine(target) = call.target else {
                            return false;
                        };
                        pending.push(target);
                    }
                }
            }
            true
        });
        callees
    }

    pub(crate) fn keeps_private_tags_through(&self, call: &DescriptorInvocation) -> bool {
        matches!(call.target, DescriptorInvocationTarget::Machine(callee)
            if self.typed_callees.binary_search(&callee).is_ok())
    }

    fn ordinary_owned_root(&self, place: PlaceId) -> Option<bool> {
        let index = self
            .roots
            .binary_search_by_key(&place, |(id, _)| *id)
            .ok()?;
        Some(self.roots[index].1)
    }

    /// Owned fields occupy their own home even when they hold references.
    /// An index into a view or a dereference can instead name other storage.
    pub(crate) fn owns_location(&self, location: &DescriptorLocation) -> bool {
        match self.ordinary_owned_root(location.root) {
            Some(true) => !location.path.contains(&DescriptorPathSegment::Referent),
            Some(false) => location.path.iter().all(|segment| {
                matches!(
                    segment,
                    DescriptorPathSegment::Field(_) | DescriptorPathSegment::Case(_)
                )
            }),
            None => false,
        }
    }

    pub(crate) fn contains(&self, location: &DescriptorLocation) -> bool {
        self.ordinary_owned_root(location.root) == Some(true)
            && !location.path.contains(&DescriptorPathSegment::Referent)
    }

    pub(crate) fn copy_type(
        &self,
        replay: &Replay<'_>,
        machine: &DescriptorMachine,
        source: &DescriptorLocation,
        destination: &DescriptorLocation,
    ) -> bool {
        if !self.contains(source) || !self.contains(destination) {
            return false;
        }
        let Some(source_type) = location_type(replay, machine, source) else {
            return false;
        };
        self.case_types.contains(&source_type)
            && location_type(replay, machine, destination) == Some(source_type)
            && replay
                .type_index
                .find(source_type)
                .is_some_and(|row| row.is_copyable())
    }
}

fn location_type(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    location: &DescriptorLocation,
) -> Option<StructuralTypeId> {
    machine.location_type_indexed(&replay.type_index, location, None)
}

pub(crate) fn transported_subject(
    replay: &Replay<'_>,
    machine: &DescriptorMachine,
    subject: &DescriptorLocation,
    source: &DescriptorLocation,
    destination: &DescriptorLocation,
) -> Option<DescriptorLocation> {
    let target = subject.transported(source, destination)?;
    if subject.path[source.path.len()..].contains(&DescriptorPathSegment::Referent) {
        return None;
    }
    let source_type = location_type(replay, machine, subject)?;
    (location_type(replay, machine, &target) == Some(source_type)).then_some(target)
}

/// A local place starts with owned storage if an operation produces it or
/// every incoming edge naming the whole place binds it exactly once by ownership.
fn owned_local_roots(machine: &DescriptorMachine) -> Vec<PlaceId> {
    let mut arrivals = Vec::new();
    let mut bindings = Vec::new();
    for edge in machine.flow.values().flat_map(|step| &step.successors) {
        if edge.parameters.is_empty() {
            continue;
        }
        bindings.clear();
        bindings.extend(
            edge.bindings
                .iter()
                .filter(|binding| binding.parameter.path.is_empty())
                .map(|binding| {
                    (
                        binding.parameter.root,
                        binding.access == StructuralAccess::Owned,
                    )
                }),
        );
        bindings.sort_unstable();
        for parameter in edge
            .parameters
            .iter()
            .filter(|parameter| parameter.path.is_empty())
        {
            let first = bindings.partition_point(|(root, _)| *root < parameter.root);
            let owned = bindings.get(first) == Some(&(parameter.root, true))
                && bindings
                    .get(first + 1)
                    .is_none_or(|(root, _)| *root != parameter.root);
            arrivals.push((parameter.root, owned));
        }
    }
    // False sorts first, so a missing, shared or repeated binding on any
    // contributing edge disqualifies that arrival root.
    arrivals.sort_unstable();
    arrivals.dedup_by_key(|(root, _)| *root);
    let mut roots: Vec<_> = arrivals
        .into_iter()
        .filter_map(|(root, owned)| owned.then_some(root))
        .chain(machine.payload_producers.values().copied())
        .collect();
    roots.sort_unstable();
    roots.dedup();
    roots
}

pub(crate) fn contains_case(
    types: &[StructuralTypeDeclaration],
    structural_type: StructuralTypeId,
    complete: &mut BTreeMap<StructuralTypeId, bool>,
    active: &mut BTreeSet<StructuralTypeId>,
) -> bool {
    if let Some(result) = complete.get(&structural_type) {
        return *result;
    }
    if !active.insert(structural_type) {
        return false;
    }
    let Some(declaration) = find_structural_type(types, structural_type) else {
        return false;
    };
    let mut child = |field: &terminal_psi::StructuralFieldDeclaration| match field.field_type {
        StructuralFieldType::Structural(child) => contains_case(types, child, complete, active),
        _ => false,
    };
    let result = match &declaration.shape {
        StructuralTypeShape::Record { fields, .. } => fields
            .iter()
            .fold(false, |found, field| child(field) | found),
        StructuralTypeShape::Mixed { fields, cases } => fields
            .iter()
            .chain(cases.iter().flat_map(|case| &case.fields))
            .fold(!cases.is_empty(), |found, field| child(field) | found),
        StructuralTypeShape::Sum { cases } => cases
            .iter()
            .flat_map(|case| &case.fields)
            .fold(!cases.is_empty(), |found, field| child(field) | found),
        StructuralTypeShape::FixedArray { element, .. } => {
            contains_case(types, *element, complete, active)
        }
        _ => false,
    };
    active.remove(&structural_type);
    complete.insert(structural_type, result);
    result
}

fn ordinary_type(
    replay: &Replay<'_>,
    structural_type: StructuralTypeId,
    active: &mut BTreeSet<StructuralTypeId>,
) -> bool {
    if !plain_owned_shape_indexed(&replay.type_index, structural_type)
        || !active.insert(structural_type)
    {
        return false;
    }
    let Some(declaration) = replay.type_index.find(structural_type) else {
        return false;
    };
    let mut child = |field: &terminal_psi::StructuralFieldDeclaration| match field.field_type {
        StructuralFieldType::Structural(child) => ordinary_type(replay, child, active),
        _ => true,
    };
    let ordinary = match &declaration.shape {
        StructuralTypeShape::Record {
            storage, fields, ..
        } => {
            !matches!(
                storage,
                terminal_psi::StructuralRecordStorage::AccessView(_)
                    | terminal_psi::StructuralRecordStorage::Accessor(_)
            ) && fields.iter().all(&mut child)
        }
        StructuralTypeShape::Mixed { fields, cases } => fields
            .iter()
            .chain(cases.iter().flat_map(|case| &case.fields))
            .all(&mut child),
        StructuralTypeShape::Sum { cases } => {
            cases.iter().flat_map(|case| &case.fields).all(&mut child)
        }
        StructuralTypeShape::FixedArray { element, .. } => ordinary_type(replay, *element, active),
        _ => true,
    };
    active.remove(&structural_type);
    ordinary
}

pub(crate) fn overlaps(left: &DescriptorLocation, right: &DescriptorLocation) -> bool {
    if left.root != right.root {
        return false;
    }
    crate::storage::place_paths::may_overlap(&Default::default(), &left.path, &right.path)
}

/// A store to a payload field can change its contents while preserving
/// the case that owns it. A store to the entire sum can replace its tag.
pub(crate) fn overwrites_tag(write: &DescriptorLocation, subject: &DescriptorLocation) -> bool {
    if write.root == subject.root
        && let Some(
            [DescriptorPathSegment::Field(_), ..]
            | [
                DescriptorPathSegment::Case(_),
                DescriptorPathSegment::Field(_),
                ..,
            ],
        ) = write.path.strip_prefix(subject.path.as_slice())
    {
        return false;
    }
    overlaps(write, subject)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn locations(places: &[u64]) -> BTreeSet<DescriptorLocation> {
        places
            .iter()
            .map(|place| DescriptorLocation::whole(PlaceId::new(*place).unwrap()))
            .collect()
    }

    fn assert_groups(copies: &Copies, groups: &[&[u64]]) {
        let mut expected = Copies::default();
        for group in groups {
            let members = locations(group);
            expected.insert_class(members.clone(), 8).unwrap();
            for subject in &members {
                assert_eq!(copies.equivalents(subject, 8).unwrap(), members);
            }
        }
        assert!(copies == &expected);
    }

    #[test]
    fn copy_groups_agree_after_extensions_reordering_and_merges() {
        let mut copies = Copies::default();
        for group in [&[3, 6], &[8, 9], &[7, 8], &[1, 9], &[2, 10]] {
            copies.insert_class(locations(group), 8).unwrap();
        }
        assert_groups(&copies, &[&[1, 7, 8, 9], &[2, 10], &[3, 6]]);
        copies.insert_class(locations(&[3, 7]), 8).unwrap();
        assert_groups(&copies, &[&[1, 3, 6, 7, 8, 9], &[2, 10]]);
        assert!(copies.insert_class(locations(&[11, 12]), 8).is_none());
    }
}
