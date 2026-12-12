use super::*;
use crate::descriptors::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorPathSegment};
use terminal_psi::StructuralFieldType;

#[derive(Clone, Default)]
pub(crate) struct Copies {
    // Sorted locations share a label when they are known to hold the same value.
    members: Vec<(DescriptorLocation, usize)>,
    groups: usize,
}

impl PartialEq for Copies {
    fn eq(&self, other: &Self) -> bool {
        if self.groups != other.groups || self.members.len() != other.members.len() {
            return false;
        }
        if self.members == other.members {
            return true;
        }
        // Every label occurs. With equally many groups, a consistent mapping
        // at every member pairs the two partitions one to one.
        let mut inline = [0usize; 8];
        let mut larger;
        let paired = if self.groups <= inline.len() {
            &mut inline[..]
        } else {
            larger = vec![0; self.groups];
            &mut larger[..]
        };
        for ((left, left_group), (right, right_group)) in self.members.iter().zip(&other.members) {
            if left != right {
                return false;
            }
            let label = right_group + 1;
            let existing = &mut paired[*left_group];
            if *existing == 0 {
                *existing = label;
            } else if *existing != label {
                return false;
            }
        }
        true
    }
}

impl Eq for Copies {}

impl Copies {
    pub(crate) fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    fn lookup(&self, location: &DescriptorLocation) -> Result<usize, usize> {
        self.members
            .binary_search_by(|(member, _)| member.cmp(location))
    }

    fn label(&self, location: &DescriptorLocation) -> Option<usize> {
        self.lookup(location)
            .ok()
            .map(|index| self.members[index].1)
    }

    fn normalize(&mut self) {
        let mut sizes = vec![0usize; self.groups];
        for (_, group) in &self.members {
            sizes[*group] += 1;
        }
        self.members.retain(|(_, group)| sizes[*group] > 1);
        let mut new_labels = vec![None; self.groups];
        let mut next = 0;
        for (_, group) in &mut self.members {
            *group = *new_labels[*group].get_or_insert_with(|| {
                let label = next;
                next += 1;
                label
            });
        }
        self.groups = next;
    }

    pub(crate) fn equivalents(
        &self,
        subject: &DescriptorLocation,
        limit: usize,
    ) -> Option<Vec<DescriptorLocation>> {
        if self.members.is_empty() {
            return Some(vec![subject.clone()]);
        }
        let mut found = vec![subject.clone()];
        let mut pending = vec![subject.clone()];
        let mut applied: Vec<(usize, Vec<DescriptorPathSegment>)> = Vec::new();
        while let Some(location) = pending.pop() {
            let root_members = self.members_for_root(location.root);
            if root_members.is_empty() {
                continue;
            }
            for length in 0..=location.path.len() {
                let prefix_path = &location.path[..length];
                let Ok(member_idx) = root_members
                    .binary_search_by(|(member, _)| member.path.as_slice().cmp(prefix_path))
                else {
                    continue;
                };
                let index = root_members[member_idx].1;
                let suffix = &location.path[length..];
                if suffix
                    .iter()
                    .any(|segment| matches!(segment, DescriptorPathSegment::Referent))
                {
                    continue;
                }
                let Err(applied_idx) = applied.binary_search_by(|(group, path)| {
                    group.cmp(&index).then_with(|| path.as_slice().cmp(suffix))
                }) else {
                    continue;
                };
                applied.insert(applied_idx, (index, suffix.to_vec()));
                if applied.len() > limit {
                    return None;
                }
                for (member, _) in self.members.iter().filter(|(_, group)| *group == index) {
                    let mut path = Vec::with_capacity(member.path.len() + suffix.len());
                    path.extend_from_slice(&member.path);
                    path.extend_from_slice(suffix);
                    let target = DescriptorLocation {
                        root: member.root,
                        path,
                    };
                    if let Err(found_idx) = found.binary_search(&target) {
                        if found.len() + 1 > limit {
                            return None;
                        }
                        // A whole place has only this class as a prefix. Its
                        // empty suffix was already visited in this iteration.
                        if !target.path.is_empty() {
                            pending.push(target.clone());
                        }
                        found.insert(found_idx, target);
                    }
                }
            }
        }
        Some(found)
    }

    pub(crate) fn insert_class(
        &mut self,
        mut members: Vec<DescriptorLocation>,
        limit: usize,
    ) -> Option<()> {
        if members.len() > 1 && !members.windows(2).all(|w| w[0] < w[1]) {
            members.sort();
            members.dedup();
        }
        if members.len() < 2 {
            return Some(());
        }
        if self.members.is_empty() {
            self.members.reserve(members.len());
            self.members
                .extend(members.into_iter().map(|member| (member, 0)));
            self.groups = 1;
            return (self.members.len() <= limit).then_some(());
        }
        let mut affected = Vec::new();
        for member in &members {
            if let Some(label) = self.label(member)
                && !affected.contains(&label)
            {
                affected.push(label);
            }
        }
        let group = affected.iter().copied().min().unwrap_or(self.groups);
        if group == self.groups {
            self.groups += 1;
        }
        if affected.len() > 1 {
            for (_, label) in &mut self.members {
                if affected.contains(label) {
                    *label = group;
                }
            }
        }
        for member in members {
            if let Err(at) = self.lookup(&member) {
                self.members.insert(at, (member, group));
            }
        }
        if affected.len() > 1 {
            self.normalize();
        }
        (self.members.len() <= limit).then_some(())
    }

    pub(crate) fn all_match(&self, keep: impl Fn(&DescriptorLocation) -> bool) -> bool {
        self.members.iter().all(|(location, _)| keep(location))
    }

    /// Borrow the contiguous slice of tracked copy members stored under `root`.
    /// `self.members` is sorted by `DescriptorLocation` (and thus by `root`).
    pub(crate) fn members_for_root(&self, root: PlaceId) -> &[(DescriptorLocation, usize)] {
        if self.members.is_empty() {
            return &[];
        }
        let start = self
            .members
            .partition_point(|(location, _)| location.root < root);
        let mut end = start;
        while end < self.members.len() && self.members[end].0.root == root {
            end += 1;
        }
        &self.members[start..end]
    }

    pub(crate) fn retain(&mut self, keep: impl Fn(&DescriptorLocation) -> bool) {
        let before = self.members.len();
        self.members.retain(|(location, _)| keep(location));
        if self.members.len() != before {
            self.normalize();
        }
    }

    pub(crate) fn meet(&self, other: &Self) -> Self {
        if self.is_empty() || other.is_empty() {
            return Self::default();
        }
        if self == other {
            return self.clone();
        }
        // Sort only indices, never projected paths. Allocate scratch only
        // after the ninth shared location, even when both inputs are large.
        let mut inline = [(0usize, 0usize); 8];
        let mut larger = Vec::new();
        let mut count = 0;
        let mut left_index = 0;
        let mut right_index = 0;
        while left_index < self.members.len() && right_index < other.members.len() {
            let left = &self.members[left_index];
            let right = &other.members[right_index];
            match left.0.cmp(&right.0) {
                std::cmp::Ordering::Less => left_index += 1,
                std::cmp::Ordering::Greater => right_index += 1,
                std::cmp::Ordering::Equal => {
                    let member = (left_index, right.1);
                    if let Some(slot) = inline.get_mut(count) {
                        *slot = member;
                    } else {
                        if larger.is_empty() {
                            larger.reserve_exact(self.members.len().min(other.members.len()));
                            larger.extend_from_slice(&inline);
                        }
                        larger.push(member);
                    }
                    count += 1;
                    left_index += 1;
                    right_index += 1;
                }
            }
        }
        if count < 2 {
            return Self::default();
        }

        // A pair of input labels survives only if it occurs at least twice.
        // Reuse the right label slot for a one-based output label (zero drops).
        let matches = if larger.is_empty() {
            &mut inline[..count]
        } else {
            &mut larger[..]
        };
        let pair = |&(index, right_group): &(usize, usize)| (self.members[index].1, right_group);
        matches.sort_unstable_by_key(pair);
        let mut groups = 0;
        let mut kept = 0;
        for class in matches.chunk_by_mut(|first, second| pair(first) == pair(second)) {
            if class.len() == 1 {
                class[0].1 = 0;
            } else {
                groups += 1;
                kept += class.len();
                for (_, label) in class {
                    *label = groups;
                }
            }
        }
        if kept == 0 {
            return Self::default();
        }
        matches.sort_unstable_by_key(|&(index, _)| index);
        let mut members = Vec::with_capacity(kept);
        for &(index, label) in matches.iter() {
            if label != 0 {
                members.push((self.members[index].0.clone(), label - 1));
            }
        }
        Self { members, groups }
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
        storage: &Storage,
        source: &DescriptorLocation,
        destination: &DescriptorLocation,
    ) -> bool {
        match self {
            Self::Operation { position, .. } => {
                if machine.calls.contains_key(&position) {
                    return false;
                }
                let has_storage_derivation = storage.has_storage_derivation_at(position);
                let has_projection = storage.has_projection_at(position);
                let has_contents_query = storage.has_contents_query_at(position);
                if !has_storage_derivation && !has_projection && !has_contents_query {
                    return true;
                }
                let key = (position, source.clone(), destination.clone());
                !(has_storage_derivation && machine.storage_derivations.contains(&key))
                    && !(has_projection && machine.projections.contains_key(&key))
                    && !(has_contents_query && machine.contents_queries.contains_key(&key))
            }
            Self::Arrival { edge, .. } => edge
                .bindings
                .iter()
                .any(|binding| binding.locations() == Some((source, destination))),
        }
    }

    pub(crate) fn copies_transported_value(
        self,
        source: &DescriptorLocation,
        destination: &DescriptorLocation,
    ) -> bool {
        match self {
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
    copyable_case_types: Vec<StructuralTypeId>,
    typed_callees: Vec<MachineId>,
    projection_positions: Vec<DescriptorPosition>,
    storage_derivation_positions: Vec<DescriptorPosition>,
    contents_query_positions: Vec<DescriptorPosition>,
    pub(crate) limit: usize,
}

fn sorted_unique_positions(
    positions: impl Iterator<Item = DescriptorPosition>,
) -> Vec<DescriptorPosition> {
    let mut unique = Vec::new();
    for position in positions {
        if unique.last().copied() != Some(position) {
            unique.push(position);
        }
    }
    unique
}

impl Storage {
    pub(crate) fn new(dataflow: &DescriptorDataflow<'_>, machine: &DescriptorMachine) -> Self {
        let mut roots = Vec::with_capacity(machine.places.len());
        let local_roots = std::cell::LazyCell::new(|| owned_local_roots(machine));
        let mut ordinary_types: Vec<(StructuralTypeId, bool)> = Vec::new();
        let mut case_types: Vec<(StructuralTypeId, bool)> = Vec::new();
        let mut active = Vec::new();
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
            let ordinary = match ordinary_types.binary_search_by_key(structural_type, |(id, _)| *id)
            {
                Ok(index) => ordinary_types[index].1,
                Err(index) => {
                    active.clear();
                    let result = ordinary_type(dataflow, *structural_type, &mut active);
                    ordinary_types.insert(index, (*structural_type, result));
                    result
                }
            };
            if owned {
                roots.push((row.place, ordinary));
            }
            if !ordinary {
                continue;
            }
            active.clear();
            contains_case(
                &*dataflow.type_index,
                *structural_type,
                &mut case_types,
                &mut active,
            );
        }
        if roots.len() > 1 && !roots.is_sorted_by_key(|(place, _)| *place) {
            roots.sort_unstable_by_key(|(place, _)| *place);
        }
        Self {
            roots,
            typed_callees: Self::typed_callees(dataflow, machine),
            copyable_case_types: case_types
                .into_iter()
                .filter_map(|(identity, tagged)| {
                    (tagged
                        && dataflow
                            .type_index
                            .find(identity)
                            .is_some_and(|row| row.is_copyable()))
                    .then_some(identity)
                })
                .collect(),
            projection_positions: sorted_unique_positions(
                machine.projections.keys().map(|(position, _, _)| *position),
            ),
            storage_derivation_positions: sorted_unique_positions(
                machine
                    .storage_derivations
                    .iter()
                    .map(|(position, _, _)| *position),
            ),
            contents_query_positions: sorted_unique_positions(
                machine
                    .contents_queries
                    .keys()
                    .map(|(position, _, _)| *position),
            ),
            limit: machine.flow.len().saturating_mul(4096).max(4096),
        }
    }

    pub(crate) fn has_projection_at(&self, position: DescriptorPosition) -> bool {
        self.projection_positions.binary_search(&position).is_ok()
    }

    pub(crate) fn has_storage_derivation_at(&self, position: DescriptorPosition) -> bool {
        self.storage_derivation_positions
            .binary_search(&position)
            .is_ok()
    }

    pub(crate) fn has_contents_query_at(&self, position: DescriptorPosition) -> bool {
        self.contents_query_positions
            .binary_search(&position)
            .is_ok()
    }

    // Untyped native writes and unknown callees can reach beyond an argument's
    // declared value. Preserve private tags only across fully known Omega calls.
    fn typed_callees(
        dataflow: &DescriptorDataflow<'_>,
        machine: &DescriptorMachine,
    ) -> Vec<MachineId> {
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
        if callees.is_empty() {
            return callees;
        }
        if callees.len() > 1 {
            callees.sort_unstable();
            callees.dedup();
        }
        callees.retain(|&callee| {
            let mut pending = vec![callee];
            let mut seen = Vec::new();
            while let Some(next) = pending.pop() {
                let Err(index) = seen.binary_search(&next) else {
                    continue;
                };
                seen.insert(index, next);
                let Some(body) = dataflow.machine(next) else {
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
            Some(true) => !location
                .path
                .iter()
                .any(|segment| matches!(segment, DescriptorPathSegment::Referent)),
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
            && !location
                .path
                .iter()
                .any(|segment| matches!(segment, DescriptorPathSegment::Referent))
    }

    pub(crate) fn has_copyable_case_types(&self) -> bool {
        !self.copyable_case_types.is_empty()
    }

    pub(crate) fn copy_type(
        &self,
        dataflow: &DescriptorDataflow<'_>,
        machine: &DescriptorMachine,
        source: &DescriptorLocation,
        destination: &DescriptorLocation,
    ) -> bool {
        if self.copyable_case_types.is_empty()
            || !self.contains(source)
            || !self.contains(destination)
        {
            return false;
        }
        let Some(source_type) = location_type(dataflow, machine, source) else {
            return false;
        };
        self.copyable_case_types.binary_search(&source_type).is_ok()
            && location_type(dataflow, machine, destination) == Some(source_type)
    }
}

fn location_type(
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    location: &DescriptorLocation,
) -> Option<StructuralTypeId> {
    machine.location_type_indexed(&dataflow.type_index, location, None)
}

pub(crate) fn transported_subject(
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    subject: &DescriptorLocation,
    source: &DescriptorLocation,
    destination: &DescriptorLocation,
) -> Option<DescriptorLocation> {
    let target = subject.transported(source, destination)?;
    if subject.path[source.path.len()..]
        .iter()
        .any(|segment| matches!(segment, DescriptorPathSegment::Referent))
    {
        return None;
    }
    let source_type = location_type(dataflow, machine, subject)?;
    (location_type(dataflow, machine, &target) == Some(source_type)).then_some(target)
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
        if bindings.len() > 1 {
            bindings.sort_unstable();
        }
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
    if arrivals.len() > 1 {
        arrivals.sort_unstable();
        arrivals.dedup_by_key(|(root, _)| *root);
    }
    let mut roots: Vec<_> = arrivals
        .into_iter()
        .filter_map(|(root, owned)| owned.then_some(root))
        .chain(machine.payload_producers.values().copied())
        .collect();
    if roots.len() > 1 {
        roots.sort_unstable();
        roots.dedup();
    }
    roots
}

pub(crate) fn contains_case<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    structural_type: StructuralTypeId,
    complete: &mut Vec<(StructuralTypeId, bool)>,
    active: &mut Vec<StructuralTypeId>,
) -> bool {
    if let Ok(index) = complete.binary_search_by_key(&structural_type, |(id, _)| *id) {
        return complete[index].1;
    }
    if active.contains(&structural_type) {
        return false;
    }
    active.push(structural_type);
    let Some(declaration) = types.find_declaration(structural_type) else {
        active.pop();
        return false;
    };
    let mut child = |field: &terminal_psi::StructuralFieldDeclaration| match field.field_type {
        StructuralFieldType::Structural(child) => {
            contains_case(types.clone(), child, complete, active)
        }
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
    active.pop();
    if let Err(index) = complete.binary_search_by_key(&structural_type, |(id, _)| *id) {
        complete.insert(index, (structural_type, result));
    }
    result
}

fn ordinary_type(
    dataflow: &DescriptorDataflow<'_>,
    structural_type: StructuralTypeId,
    active: &mut Vec<StructuralTypeId>,
) -> bool {
    if !plain_owned_shape_indexed(&dataflow.type_index, structural_type)
        || active.contains(&structural_type)
    {
        return false;
    }
    let Some(declaration) = dataflow.type_index.find(structural_type) else {
        return false;
    };
    active.push(structural_type);
    let mut child = |field: &terminal_psi::StructuralFieldDeclaration| match field.field_type {
        StructuralFieldType::Structural(child) => ordinary_type(dataflow, child, active),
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
        StructuralTypeShape::FixedArray { element, .. } => {
            ordinary_type(dataflow, *element, active)
        }
        _ => true,
    };
    active.pop();
    ordinary
}

/// A store to a payload field can change its contents while preserving
/// the case that owns it. A store to the entire sum can replace its tag.
pub(crate) fn path_overwrites_tag(
    write: &[DescriptorPathSegment],
    subject: &[DescriptorPathSegment],
) -> bool {
    if let Some(
        [DescriptorPathSegment::Field(_), ..]
        | [
            DescriptorPathSegment::Case(_),
            DescriptorPathSegment::Field(_),
            ..,
        ],
    ) = write.strip_prefix(subject)
    {
        return false;
    }
    crate::storage::place_paths::may_overlap(&Default::default(), write, subject)
}

pub(crate) fn overwrites_tag(write: &DescriptorLocation, subject: &DescriptorLocation) -> bool {
    write.root == subject.root && path_overwrites_tag(&write.path, &subject.path)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn locations(places: &[u64]) -> Vec<DescriptorLocation> {
        let mut out: Vec<DescriptorLocation> = places
            .iter()
            .map(|place| DescriptorLocation::whole(PlaceId::new(*place).unwrap()))
            .collect();
        out.sort();
        out.dedup();
        out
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
    fn expanding_a_projected_copy_still_follows_its_root() {
        let root = |id| DescriptorLocation::whole(PlaceId::new(id).unwrap());
        let element = |id| DescriptorLocation {
            root: root(id).root,
            path: vec![DescriptorPathSegment::FixedIndex(2)],
        };
        let mut copies = Copies::default();
        copies.insert_class(vec![root(1), element(2)], 8).unwrap();
        copies.insert_class(vec![root(2), root(3)], 8).unwrap();
        assert_eq!(
            copies.equivalents(&root(1), 8).unwrap(),
            vec![root(1), element(2), element(3)],
        );
    }

    #[test]
    fn join_keeps_only_members_equal_on_both_edges() {
        let mut left = Copies::default();
        left.insert_class(locations(&[1, 2, 3, 4]), 8).unwrap();
        left.insert_class(locations(&[5, 6]), 8).unwrap();
        let mut right = Copies::default();
        right.insert_class(locations(&[1, 2, 5]), 8).unwrap();
        right.insert_class(locations(&[3, 4, 6]), 8).unwrap();

        let mut joined = left.meet(&right);
        assert_groups(&joined, &[&[1, 2], &[3, 4]]);
        assert!(joined == right.meet(&left));
        let removed = locations(&[1]);
        joined.retain(|location| !removed.contains(location));
        assert_groups(&joined, &[&[3, 4]]);
    }

    #[test]
    fn join_preserves_location_order_across_interleaved_classes() {
        let mut left = Copies::default();
        left.insert_class(locations(&[2, 4, 6, 8]), 8).unwrap();
        left.insert_class(locations(&[1, 3, 5, 7]), 8).unwrap();
        let mut right = Copies::default();
        right.insert_class(locations(&[2, 3, 4, 5, 6]), 8).unwrap();
        right.insert_class(locations(&[7, 9]), 8).unwrap();

        let joined = left.meet(&right);
        assert_groups(&joined, &[&[2, 4, 6], &[3, 5]]);
        assert!(joined == right.meet(&left));

        let mut split = Copies::default();
        split.insert_class(locations(&[2, 3]), 8).unwrap();
        split.insert_class(locations(&[4, 5]), 8).unwrap();
        assert!(left.meet(&split).is_empty());
    }

    #[test]
    fn join_spans_more_than_eight_projected_members() {
        let element = |index| DescriptorLocation {
            root: PlaceId::new(1).unwrap(),
            path: vec![DescriptorPathSegment::FixedIndex(index)],
        };
        let mut left = Copies::default();
        left.insert_class((0..12).map(element).collect(), 12)
            .unwrap();
        let mut right = Copies::default();
        right
            .insert_class((0..12).step_by(2).map(element).collect(), 12)
            .unwrap();
        right
            .insert_class((1..12).step_by(2).map(element).collect(), 12)
            .unwrap();
        assert!(left.meet(&right) == right);
        assert!(right.meet(&left) == right);
    }

    #[test]
    fn reordered_labels_preserve_large_partitions_but_split_classes_do_not() {
        let mut forward = Copies::default();
        let mut backward = Copies::default();
        for index in 1..=9 {
            forward
                .insert_class(locations(&[index, index + 9]), 18)
                .unwrap();
            backward
                .insert_class(locations(&[10 - index, 19 - index]), 18)
                .unwrap();
        }
        assert!(forward == backward);
        let (first, remaining) = backward.members.split_at_mut(1);
        std::mem::swap(&mut first[0].1, &mut remaining[0].1);
        assert!(forward != backward);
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
