// Tracks value-equality partitions (`Copies`) and owned-storage metadata (`Storage`)
// so case-flow analysis can propagate sum tags across copies and skip non-ordinary roots.

use super::*;
use crate::descriptors::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorPathSegment};

#[derive(Clone, Default)]
pub(crate) struct Copies {
    members: Vec<(DescriptorLocation, usize)>, // Sorted by location; equal labels mean equal values, and every label 0..groups appears at least twice.
    groups: usize, // Dense partition count; normalized so singleton classes are dropped immediately.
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
        if self.members.is_empty() || self.groups == 0 {
            self.members.clear();
            self.groups = 0;
            return;
        }
        let mut inline = [0usize; 32];
        let mut larger;
        let scratch = if self.groups <= inline.len() {
            &mut inline[..self.groups]
        } else {
            larger = vec![0usize; self.groups];
            &mut larger[..]
        };
        for (_, group) in &self.members {
            scratch[*group] += 1;
        }
        self.members.retain(|(_, group)| scratch[*group] > 1);
        scratch.fill(usize::MAX);
        let mut next = 0;
        for (_, group) in &mut self.members {
            let slot = &mut scratch[*group];
            if *slot == usize::MAX {
                *slot = next;
                next += 1;
            }
            *group = *slot;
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
        if members.len() > 1 && !members.windows(2).all(|pair| pair[0] < pair[1]) {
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
    roots: Vec<(PlaceId, bool)>, // Sorted by PlaceId; true means the owned root has plain value shape with no interior references or access views.
    copyable_case_types: Vec<StructuralTypeId>, // Sorted; only copyable types containing a sum/mixed case participate in value-copy tracking.
    typed_callees: Vec<MachineId>, // Sorted; callees whose transitive call graph never performs untyped memory writes.
    projection_positions: Vec<DescriptorPosition>, // Sorted unique positions; lets transports_value skip map lookups at ordinary steps.
    storage_derivation_positions: Vec<DescriptorPosition>, // Sorted unique positions; paired with machine.storage_derivations.
    contents_query_positions: Vec<DescriptorPosition>, // Sorted unique positions; paired with machine.contents_queries.
    pub(crate) limit: usize, // Hard cap on copy-class expansion per machine (4096 * flow.len(), floor 4096).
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

const CASE_FLOW_INLINE_LIMIT: usize = 16;

fn mix_u64_key(raw: u64) -> usize {
    let mut mixed = raw.wrapping_add(0x9e37_79b9_7f4a_7c15);
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (mixed ^ (mixed >> 31)) as usize
}

// Small-table map from StructuralTypeId to bool that stays on the stack for <= 16
// types and spills to a power-of-two linear-probing table at 75% load.
enum TypeFlagTable {
    Inline {
        entries: [(StructuralTypeId, bool); CASE_FLOW_INLINE_LIMIT],
        len: usize, // Valid prefix of `entries`; remaining slots hold a dummy placeholder id.
    },
    Table {
        slots: Vec<Option<(StructuralTypeId, bool)>>, // Always a power-of-two length so probing uses `& (len - 1)`.
        len: usize,
    },
}

impl Default for TypeFlagTable {
    fn default() -> Self {
        let placeholder = StructuralTypeId::new(1).expect("nonzero structural type placeholder");
        Self::Inline {
            entries: [(placeholder, false); CASE_FLOW_INLINE_LIMIT],
            len: 0,
        }
    }
}

impl TypeFlagTable {
    fn get(&self, id: StructuralTypeId) -> Option<bool> {
        match self {
            Self::Inline { entries, len } => entries[..*len]
                .iter()
                .find_map(|&(existing, flag)| (existing == id).then_some(flag)),
            Self::Table { slots, .. } => {
                let mask = slots.len() - 1;
                let mut slot_index = mix_u64_key(id.get()) & mask;
                loop {
                    match slots[slot_index] {
                        Some((existing, flag)) if existing == id => return Some(flag),
                        Some(_) => slot_index = (slot_index + 1) & mask,
                        None => return None,
                    }
                }
            }
        }
    }

    fn insert_into_slots(
        slots: &mut [Option<(StructuralTypeId, bool)>],
        id: StructuralTypeId,
        flag: bool,
    ) -> bool {
        let mask = slots.len() - 1;
        let mut slot_index = mix_u64_key(id.get()) & mask;
        loop {
            match slots[slot_index] {
                Some((existing, _)) if existing == id => return false,
                Some(_) => slot_index = (slot_index + 1) & mask,
                None => {
                    slots[slot_index] = Some((id, flag));
                    return true;
                }
            }
        }
    }

    fn insert_if_absent(&mut self, id: StructuralTypeId, flag: bool) {
        match self {
            Self::Inline { entries, len } => {
                if entries[..*len].iter().any(|&(existing, _)| existing == id) {
                    return;
                }
                if *len < CASE_FLOW_INLINE_LIMIT {
                    entries[*len] = (id, flag);
                    *len += 1;
                    return;
                }
                let mut slots = vec![None; 64];
                for &(existing, existing_flag) in &entries[..*len] {
                    let _ = Self::insert_into_slots(&mut slots, existing, existing_flag);
                }
                let _ = Self::insert_into_slots(&mut slots, id, flag);
                let next_len = *len + 1;
                *self = Self::Table {
                    slots,
                    len: next_len,
                };
            }
            Self::Table { slots, len } => {
                if (*len + 1) * 4 >= slots.len() * 3 {
                    let mut grown = vec![None; slots.len() * 2];
                    for (existing, existing_flag) in slots.iter().flatten().copied() {
                        let _ = Self::insert_into_slots(&mut grown, existing, existing_flag);
                    }
                    *slots = grown;
                }
                if Self::insert_into_slots(slots, id, flag) {
                    *len += 1;
                }
            }
        }
    }

    #[cfg(test)]
    fn collect_sorted_true_ids(
        self,
        mut predicate: impl FnMut(StructuralTypeId) -> bool,
    ) -> Vec<StructuralTypeId> {
        let mut ids = Vec::new();
        match self {
            Self::Inline { entries, len } => {
                for &(identity, tagged) in &entries[..len] {
                    if tagged && predicate(identity) {
                        ids.push(identity);
                    }
                }
            }
            Self::Table { slots, .. } => {
                for (identity, tagged) in slots.into_iter().flatten() {
                    if tagged && predicate(identity) {
                        ids.push(identity);
                    }
                }
            }
        }
        if ids.len() > 1 && !ids.is_sorted() {
            ids.sort_unstable();
        }
        ids
    }
}

// Reusable set of visited MachineIds during transitive callee walks; tracks
// occupied slot indices so `clear()` zeroes only written slots instead of the whole table.
enum SeenMachineSet {
    Inline {
        entries: [u64; CASE_FLOW_INLINE_LIMIT],
        len: usize,
    },
    Table {
        slots: Vec<u64>, // Power-of-two open-addressed table; 0 is the empty sentinel (MachineId is NonZeroU64).
        occupied: Vec<u32>, // Indices of nonzero slots in `slots` for O(len) clearing between callees.
        len: usize,
    },
}

impl Default for SeenMachineSet {
    fn default() -> Self {
        Self::Inline {
            entries: [0; CASE_FLOW_INLINE_LIMIT],
            len: 0,
        }
    }
}

impl SeenMachineSet {
    fn clear(&mut self) {
        match self {
            Self::Inline { len, .. } => *len = 0,
            Self::Table {
                slots,
                occupied,
                len,
            } => {
                for slot_index in occupied.drain(..) {
                    slots[slot_index as usize] = 0;
                }
                *len = 0;
            }
        }
    }

    fn insert_into_slots(slots: &mut [u64], occupied: &mut Vec<u32>, raw: u64) -> bool {
        debug_assert!(raw != 0);
        let mask = slots.len() - 1;
        let mut slot_index = mix_u64_key(raw) & mask;
        loop {
            let existing = slots[slot_index];
            if existing == raw {
                return false;
            }
            if existing == 0 {
                slots[slot_index] = raw;
                occupied.push(u32::try_from(slot_index).expect("seen machine slot index fits u32"));
                return true;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn insert_unique(&mut self, machine: MachineId) -> bool {
        let raw = machine.get();
        match self {
            Self::Inline { entries, len } => {
                if entries[..*len].contains(&raw) {
                    return false;
                }
                if *len < CASE_FLOW_INLINE_LIMIT {
                    entries[*len] = raw;
                    *len += 1;
                    return true;
                }
                let mut slots = vec![0u64; 64];
                let mut occupied = Vec::with_capacity(CASE_FLOW_INLINE_LIMIT + 1);
                for &existing in &entries[..*len] {
                    let _ = Self::insert_into_slots(&mut slots, &mut occupied, existing);
                }
                let _ = Self::insert_into_slots(&mut slots, &mut occupied, raw);
                let next_len = *len + 1;
                *self = Self::Table {
                    slots,
                    occupied,
                    len: next_len,
                };
                true
            }
            Self::Table {
                slots,
                occupied,
                len,
            } => {
                if (*len + 1) * 4 >= slots.len() * 3 {
                    let mut grown = vec![0u64; slots.len() * 2];
                    let mut next_occupied = Vec::with_capacity(*len + 1);
                    for slot_index in occupied.drain(..) {
                        let existing = std::mem::take(&mut slots[slot_index as usize]);
                        if existing != 0 {
                            let _ =
                                Self::insert_into_slots(&mut grown, &mut next_occupied, existing);
                        }
                    }
                    *slots = grown;
                    *occupied = next_occupied;
                }
                if Self::insert_into_slots(slots, occupied, raw) {
                    *len += 1;
                    true
                } else {
                    false
                }
            }
        }
    }
}

impl Storage {
    pub(crate) fn new(dataflow: &DescriptorDataflow<'_>, machine: &DescriptorMachine) -> Self {
        let mut roots = Vec::with_capacity(machine.places.len());
        let local_roots = std::cell::LazyCell::new(|| owned_local_roots(machine));
        let mut copyable_case_types: Vec<StructuralTypeId> = Vec::new();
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
            let ordinary = dataflow.type_index.is_ordinary_type(*structural_type);
            if owned {
                roots.push((row.place, ordinary));
            }
            if !ordinary {
                continue;
            }
            let subtypes = dataflow.type_index.copyable_case_subtypes(*structural_type);
            if !subtypes.is_empty() {
                copyable_case_types.extend_from_slice(subtypes);
            }
        }
        if roots.len() > 1 && !roots.is_sorted_by_key(|(place, _)| *place) {
            roots.sort_unstable_by_key(|(place, _)| *place);
        }
        if copyable_case_types.len() > 1 {
            if !copyable_case_types.is_sorted() {
                copyable_case_types.sort_unstable();
            }
            copyable_case_types.dedup();
        }
        Self {
            roots,
            typed_callees: Self::typed_callees(dataflow, machine),
            copyable_case_types,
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
        let shared = dataflow.shared;
        let precomputed_status = dataflow.precomputed_typed_storage;
        let load_status = |id: MachineId| -> Option<bool> {
            if let Some(shared) = shared {
                return shared.typed_storage_status(id);
            }
            let table = precomputed_status?;
            let slot = table.get(usize::try_from(id.get()).ok()?)?;
            match slot.load(std::sync::atomic::Ordering::Relaxed) {
                1 => Some(true),
                2 => Some(false),
                _ => None,
            }
        };
        let store_status = |id: MachineId, typed_ok: bool| {
            if let Some(shared) = shared {
                shared.record_typed_storage_status(id, typed_ok);
            } else if let Some(table) = precomputed_status
                && let Ok(index) = usize::try_from(id.get())
                && let Some(slot) = table.get(index)
            {
                slot.store(
                    if typed_ok { 1 } else { 2 },
                    std::sync::atomic::Ordering::Relaxed,
                );
            }
        };
        let track_status = shared.is_some() || precomputed_status.is_some();
        let mut pending = Vec::new();
        let mut seen = SeenMachineSet::default();
        let mut visited_ids = Vec::new();
        callees.retain(|&callee| {
            if let Some(status) = load_status(callee) {
                return status;
            }
            pending.clear();
            seen.clear();
            visited_ids.clear();
            pending.push(callee);
            let mut is_typed_ok = true;
            while let Some(next) = pending.pop() {
                if !seen.insert_unique(next) {
                    continue;
                }
                if let Some(status) = load_status(next) {
                    if status {
                        continue;
                    }
                    is_typed_ok = false;
                    break;
                }
                if track_status {
                    visited_ids.push(next);
                }
                let Some(body) = dataflow.machine(next) else {
                    is_typed_ok = false;
                    break;
                };
                if !body.private_storage.typed_memory || !body.unresolved_contents_writes.is_empty()
                {
                    is_typed_ok = false;
                    break;
                }
                for calls in body.calls.values() {
                    let Some(calls) = calls else {
                        is_typed_ok = false;
                        break;
                    };
                    for call in calls {
                        let DescriptorInvocationTarget::Machine(target) = call.target else {
                            is_typed_ok = false;
                            break;
                        };
                        pending.push(target);
                    }
                    if !is_typed_ok {
                        break;
                    }
                }
                if !is_typed_ok {
                    break;
                }
            }
            if track_status {
                if is_typed_ok {
                    // Every node reachable from a transitively typed-safe callee is
                    // itself transitively typed-safe.
                    for visited in &visited_ids {
                        store_status(*visited, true);
                    }
                } else {
                    store_status(callee, false);
                }
            }
            is_typed_ok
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
                && !bindings
                    .get(first + 1)
                    .is_some_and(|(root, _)| *root == parameter.root);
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

fn contains_case_in_table<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    structural_type: StructuralTypeId,
    complete: &mut TypeFlagTable,
    active: &mut Vec<StructuralTypeId>,
) -> bool {
    if let Some(found) = complete.get(structural_type) {
        return found;
    }
    if active.contains(&structural_type) {
        return false;
    }
    active.push(structural_type);
    let Some(declaration) = types.find_declaration(structural_type) else {
        active.pop();
        return false;
    };
    // Visit every field even after finding a case. Storage also needs the
    // complete set of nested types that participate in copy tracking.
    let result = match &declaration.shape {
        StructuralTypeShape::FixedArray { element, .. } => {
            contains_case_in_table(types, *element, complete, active)
        }
        shape => shape
            .fields()
            .filter_map(|field| field.field_type.as_structural())
            .fold(!shape.cases().is_empty(), |found, child| {
                contains_case_in_table(types.clone(), child, complete, active) | found
            }),
    };
    active.pop();
    complete.insert_if_absent(structural_type, result);
    result
}

pub(crate) fn contains_case<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    structural_type: StructuralTypeId,
) -> bool {
    contains_case_in_table(
        types,
        structural_type,
        &mut TypeFlagTable::default(),
        &mut Vec::new(),
    )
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
    // Tracks value-equality partitions (`Copies`) and owned-storage metadata (`Storage`)
    // so case-flow analysis can propagate sum tags across copies and skip non-ordinary roots.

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

    #[test]
    fn type_flag_table_and_seen_machine_set_spill_and_clear_cleanly() {
        let mut flags = TypeFlagTable::default();
        for ordinal in (1u64..=24u64).rev() {
            let id = StructuralTypeId::new(ordinal).unwrap();
            assert_eq!(flags.get(id), None);
            flags.insert_if_absent(id, ordinal % 2 == 0);
            flags.insert_if_absent(id, ordinal % 2 != 0);
            assert_eq!(flags.get(id), Some(ordinal % 2 == 0));
        }
        let sorted_even = flags.collect_sorted_true_ids(|id| id.get() <= 10);
        let raw_even: Vec<u64> = sorted_even.into_iter().map(|id| id.get()).collect();
        assert_eq!(raw_even, vec![2, 4, 6, 8, 10]);

        let mut seen = SeenMachineSet::default();
        for ordinal in 1u64..=24u64 {
            assert!(seen.insert_unique(MachineId::new(ordinal).unwrap()));
        }
        assert!(!seen.insert_unique(MachineId::new(1).unwrap()));
        assert!(!seen.insert_unique(MachineId::new(24).unwrap()));
        seen.clear();
        assert!(seen.insert_unique(MachineId::new(1).unwrap()));
        assert!(seen.insert_unique(MachineId::new(24).unwrap()));
        assert!(!seen.insert_unique(MachineId::new(24).unwrap()));
    }

    #[test]
    fn copy_normalize_inline_and_spilled_groups_relabel_densely() {
        // Exercise both inline (<= 32 groups) and spilled (> 32 groups) paths in Copies::normalize.
        let mut copies = Copies::default();
        for group_index in 0u64..40u64 {
            let first_member = group_index * 2 + 1;
            let second_member = group_index * 2 + 2;
            copies
                .insert_class(locations(&[first_member, second_member]), 100)
                .unwrap();
        }
        assert_eq!(copies.groups, 40);
        // Drop one member from every even-indexed group (making 20 singletons) and keep 20 pairs.
        copies.retain(|loc| {
            let id = loc.root.get();
            !(id % 4 == 1)
        });
        assert_eq!(copies.groups, 20);
        assert_eq!(copies.members.len(), 40);
        for (idx, (_, label)) in copies.members.iter().enumerate() {
            assert_eq!(*label, idx / 2);
        }
        // Now shrink further inside the inline (<= 32 groups) path to 2 pairs.
        copies.retain(|loc| loc.root.get() <= 8);
        assert_eq!(copies.groups, 2);
        assert_groups(&copies, &[&[3, 4], &[7, 8]]);
        // Dropping everything resets groups to 0 cleanly.
        copies.retain(|_| false);
        assert!(copies.is_empty());
        assert_eq!(copies.groups, 0);
    }

    #[test]
    fn structural_type_index_ordinary_and_copyable_case_subtypes_match_semantics() {
        use terminal_psi::{
            StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
            StructuralMultiplicity, StructuralRecordStorage, StructuralTypeDeclaration,
            StructuralTypeShape, TerminalIdentityIndex,
        };
        let copyable_sum_id = StructuralTypeId::new(10).unwrap();
        let non_copyable_sum_id = StructuralTypeId::new(11).unwrap();
        let wrapper_id = StructuralTypeId::new(12).unwrap();
        let plain_id = StructuralTypeId::new(13).unwrap();
        let cyclic_id = StructuralTypeId::new(14).unwrap();
        let field_1 = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
        let field_2 = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
        let case_1 = semantic_vocabulary::StructuralCaseId::new(1).unwrap();

        let make_decl = |id, multiplicity, shape| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id,
            identity: TerminalIdentityIndex(id.get() as u32),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape,
        };
        let make_field = |id, structural_type| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id,
            identity: TerminalIdentityIndex(id.get() as u32),
            relevance: language_core::BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(structural_type),
            storage: None,
        };
        let sum_shape = || StructuralTypeShape::Sum {
            cases: vec![StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: case_1,
                identity: TerminalIdentityIndex(1),
                fields: Vec::new(),
            }],
        };

        let declarations = vec![
            make_decl(
                copyable_sum_id,
                StructuralMultiplicity::Unrestricted,
                sum_shape(),
            ),
            make_decl(
                non_copyable_sum_id,
                StructuralMultiplicity::Affine,
                sum_shape(),
            ),
            make_decl(
                wrapper_id,
                StructuralMultiplicity::Affine,
                StructuralTypeShape::Record {
                    fields: vec![
                        make_field(field_1, copyable_sum_id),
                        make_field(field_2, non_copyable_sum_id),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_decl(
                plain_id,
                StructuralMultiplicity::Unrestricted,
                StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_decl(
                cyclic_id,
                StructuralMultiplicity::Unrestricted,
                StructuralTypeShape::Record {
                    fields: vec![make_field(field_1, cyclic_id)],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
        ];
        let index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&declarations);

        assert!(index.is_ordinary_type(plain_id));
        assert!(index.is_ordinary_type(copyable_sum_id));
        assert!(index.is_ordinary_type(wrapper_id));
        assert!(!index.is_ordinary_type(cyclic_id));

        assert!(!index.contains_sum_case(plain_id));
        assert!(index.contains_sum_case(copyable_sum_id));
        assert!(index.contains_sum_case(non_copyable_sum_id));
        assert!(index.contains_sum_case(wrapper_id));
        assert!(!index.contains_sum_case(cyclic_id));

        assert_eq!(index.copyable_case_subtypes(plain_id), &[]);
        assert_eq!(
            index.copyable_case_subtypes(copyable_sum_id),
            &[copyable_sum_id]
        );
        assert_eq!(index.copyable_case_subtypes(non_copyable_sum_id), &[]);
        assert_eq!(index.copyable_case_subtypes(wrapper_id), &[copyable_sum_id]);
    }
}
