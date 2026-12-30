//! Dataflow state snapshots, slot maps, storage resolution records, and state merges.

use super::super::location_map::LocationId;
use super::*;

/// A saved operation keeps its value IDs when later writes replace slots.
#[derive(Clone, Debug, Default)]
pub(crate) struct Slots {
    pub(super) values: LocationMap<Value>,
    pub(super) alias_index: Option<AliasIndex>,
    /// Conservative sorted set of roots that may hold an unknown projection.
    /// Skip prefix probes when the root is absent.
    pub(super) unknown_projected_roots: Arc<Vec<PlaceId>>,
}

/// Missing roots conservatively redirect, including the whole place.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum RootStorage {
    #[default]
    Dependent,
    DirectRoot,
    DirectFields,
}

impl RootStorage {
    #[inline]
    fn may_redirect(self, path: &[DescriptorPathSegment]) -> bool {
        match self {
            Self::Dependent => true,
            Self::DirectRoot => !path.is_empty(),
            Self::DirectFields => {
                matches!(path.last(), Some(DescriptorPathSegment::UnknownContents))
                    || path.contains(&DescriptorPathSegment::Referent)
            }
        }
    }
}

const DENSE_INDEPENDENT_ROOT_LIMIT: usize = 4096;

#[derive(Clone, Debug)]
pub(super) enum IndependentRoots {
    Dense(Arc<[RootStorage]>),
    Sparse(Arc<[(PlaceId, RootStorage)]>),
}

impl IndependentRoots {
    pub(super) fn from_sorted(entries: Vec<(PlaceId, RootStorage)>) -> Self {
        let Some(&(last_root, _)) = entries.last() else {
            return Self::Dense(Arc::from([]));
        };
        if let Ok(max_id) = usize::try_from(last_root.get())
            && max_id <= DENSE_INDEPENDENT_ROOT_LIMIT
        {
            let mut table = vec![RootStorage::Dependent; max_id + 1];
            for (root, storage) in entries {
                table[root.get() as usize] = storage;
            }
            return Self::Dense(Arc::from(table));
        }
        Self::Sparse(Arc::from(entries))
    }

    #[inline]
    fn get(&self, root: PlaceId) -> RootStorage {
        match self {
            Self::Dense(table) => usize::try_from(root.get())
                .ok()
                .and_then(|index| table.get(index).copied())
                .unwrap_or(RootStorage::Dependent),
            Self::Sparse(entries) => entries
                .binary_search_by_key(&root, |row| row.0)
                .map_or(RootStorage::Dependent, |index| entries[index].1),
        }
    }

    #[inline]
    pub(super) fn may_redirect(&self, location: &DescriptorLocation) -> bool {
        self.get(location.root).may_redirect(&location.path)
    }
}

#[derive(Clone, Debug)]
pub(super) struct AliasIndex {
    /// Independent root storage classification. Dependent roots map to `Dependent`.
    pub(super) independent: IndependentRoots,
    pub(super) indirect: Arc<Vec<LocationId>>, // Sorted unique keys currently in `Slots::values` whose path may redirect through a borrow or opaque packet.
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SlotWrite {
    Insert,
    ReplaceSubtrees,
}

impl AliasIndex {
    #[inline]
    pub(super) fn may_redirect(&self, location: &DescriptorLocation) -> bool {
        self.independent.may_redirect(location)
    }

    /// The value table owns the paths, including retired descendants. This
    /// index keeps only IDs visible in the current snapshot, in path order.
    fn update(
        &mut self,
        values: &LocationMap<Value>,
        id: LocationId,
        inserted: bool,
        pruned: bool,
    ) {
        let location = values.key(id);
        let add = inserted && self.may_redirect(location);
        if !add && !pruned {
            return;
        }
        let start = self
            .indirect
            .partition_point(|&existing| values.key(existing) < location);
        let first_child = start + usize::from(self.indirect.get(start) == Some(&id));
        if pruned {
            let count = self.indirect[first_child..]
                .partition_point(|&child| location.contains(values.key(child)));
            if count > 0 {
                Arc::make_mut(&mut self.indirect).drain(first_child..first_child + count);
            }
        }
        if add {
            Arc::make_mut(&mut self.indirect).insert(start, id);
        }
    }
}

impl PartialEq for Slots {
    fn eq(&self, other: &Self) -> bool {
        self.values == other.values
    }
}

impl Eq for Slots {}

impl Slots {
    pub(in crate::descriptors::dataflow) fn get(
        &self,
        location: &DescriptorLocation,
    ) -> Option<&Value> {
        self.values.get(location)
    }

    #[inline]
    pub(in crate::descriptors::dataflow) fn get_by_parts(
        &self,
        root: PlaceId,
        path: &[DescriptorPathSegment],
    ) -> Option<&Value> {
        self.values.get_by_parts(root, path)
    }

    pub(in crate::descriptors::dataflow) fn get_whole(&self, root: PlaceId) -> Option<&Value> {
        self.values.get_whole(root)
    }

    pub(in crate::descriptors::dataflow) fn has_singleton(
        &self,
        location: &DescriptorLocation,
        origin: &Origin,
    ) -> bool {
        matches!(
            self.get(location),
            Some(Some(existing)) if existing.len() == 1 && existing.contains(origin)
        )
    }

    pub(in crate::descriptors::dataflow) fn has_origins(
        &self,
        location: &DescriptorLocation,
        origins: &OriginSet,
    ) -> bool {
        matches!(self.get(location), Some(Some(existing)) if existing == origins)
    }

    pub(in crate::descriptors::dataflow) fn insert(
        &mut self,
        location: DescriptorLocation,
        value: Value,
    ) {
        self.write(location, value, SlotWrite::Insert);
    }

    fn write(&mut self, location: DescriptorLocation, value: Value, operation: SlotWrite) {
        if !location.path.is_empty() && value.is_none() {
            self.record_unknown_projected(location.root);
        }
        let (id, change) =
            self.values
                .write(location, value, operation == SlotWrite::ReplaceSubtrees);
        if let Some(index) = &mut self.alias_index {
            index.update(
                &self.values,
                id,
                change.inserted_root,
                change.removed_descendants,
            );
        }
    }

    pub(in crate::descriptors::dataflow) fn insert_sorted_batch(
        &mut self,
        entries: impl IntoIterator<Item = (DescriptorLocation, Value)>,
    ) {
        for (location, value) in entries {
            self.insert(location, value);
        }
    }

    fn record_unknown_projected(&mut self, root: PlaceId) {
        if !self
            .unknown_projected_roots
            .last()
            .is_some_and(|last| *last >= root)
        {
            Arc::make_mut(&mut self.unknown_projected_roots).push(root);
            return;
        }
        if let Err(insert_index) = self.unknown_projected_roots.binary_search(&root) {
            Arc::make_mut(&mut self.unknown_projected_roots).insert(insert_index, root);
        }
    }

    pub(super) fn may_have_unknown_projected(&self, root: PlaceId) -> bool {
        !self.unknown_projected_roots.is_empty()
            && self.unknown_projected_roots.binary_search(&root).is_ok()
    }

    /// Whether `location` is an independent non-redirecting storage path whose
    /// canonical storage coordinate is guaranteed to be itself.
    #[inline]
    pub(in crate::descriptors::dataflow) fn is_direct_storage(
        &self,
        location: &DescriptorLocation,
    ) -> bool {
        self.alias_index
            .as_ref()
            .is_some_and(|index| !index.may_redirect(location))
    }

    pub(in crate::descriptors::dataflow) fn indirect_keys(
        &self,
    ) -> Option<impl ExactSizeIterator<Item = &DescriptorLocation>> {
        self.alias_index
            .as_ref()
            .map(|index| index.indirect.iter().map(|&id| self.values.key(id)))
    }

    /// Append aliases of `definitions` using pre-resolved `(key, coordinate)`
    /// entries for `alias_index.indirect`, avoiding redundant storage
    /// resolution on independent descendants and unchanged states.
    pub(in crate::descriptors::dataflow) fn push_direct_and_cached_aliases(
        &self,
        definitions: &[DescriptorLocation],
        cached_indirect: &[(&DescriptorLocation, DescriptorLocation)],
        out: &mut Vec<DescriptorLocation>,
    ) {
        let Some(index) = &self.alias_index else {
            return;
        };
        if definitions.is_empty() {
            return;
        }
        if let [single] = definitions {
            for (key, _) in self.values.descendants(single) {
                if key != single && !index.may_redirect(key) {
                    out.push(key.clone());
                }
            }
            for (key, coordinate) in cached_indirect {
                if single.contains(coordinate) {
                    out.push((*key).clone());
                }
            }
            return;
        }
        let mut ordered: Vec<_> = definitions.iter().collect();
        if ordered.len() > 1 && !ordered.is_sorted() {
            ordered.sort_unstable();
        }
        let mut prefixes: Vec<&DescriptorLocation> = Vec::with_capacity(ordered.len());
        for definition in ordered {
            if !prefixes
                .last()
                .is_some_and(|parent| parent.contains(definition))
            {
                prefixes.push(definition);
            }
        }
        for &prefix in &prefixes {
            for (key, _) in self.values.descendants(prefix) {
                if key != prefix && !index.may_redirect(key) {
                    out.push(key.clone());
                }
            }
        }
        for (key, coordinate) in cached_indirect {
            let end = prefixes.partition_point(|prefix| *prefix <= coordinate);
            if prefixes[..end]
                .last()
                .is_some_and(|prefix| prefix.contains(coordinate))
            {
                out.push((*key).clone());
            }
        }
    }

    /// Independent storage can match only below a written prefix. Every
    /// indirect slot still goes through the snapshot's normal resolution.
    pub(in crate::descriptors::dataflow) fn aliases(
        &self,
        definitions: &[DescriptorLocation],
        mut resolve: impl FnMut(&DescriptorLocation) -> Option<DescriptorLocation>,
    ) -> Vec<DescriptorLocation> {
        if definitions.is_empty() {
            return Vec::new();
        }
        let single;
        let ordered_prefixes: Vec<&DescriptorLocation>;
        let prefixes: &[&DescriptorLocation] = if let [only] = definitions {
            single = [only];
            &single
        } else {
            let mut ordered: Vec<_> = definitions.iter().collect();
            if ordered.len() > 1 && !ordered.is_sorted() {
                ordered.sort_unstable();
            }
            let mut disjoint: Vec<&DescriptorLocation> = Vec::with_capacity(ordered.len());
            for definition in ordered {
                if !disjoint
                    .last()
                    .is_some_and(|parent| parent.contains(definition))
                {
                    disjoint.push(definition);
                }
            }
            ordered_prefixes = disjoint;
            &ordered_prefixes
        };
        let mut candidates: Vec<_> = if let Some(index) = &self.alias_index {
            let mut keys: Vec<_> = index
                .indirect
                .iter()
                .map(|&id| self.values.key(id))
                .collect();
            for &prefix in prefixes {
                keys.extend(self.values.descendants(prefix).map(|(key, _)| key));
            }
            keys
        } else {
            self.keys().collect()
        };
        if candidates.len() > 1 && candidates.windows(2).any(|pair| pair[0] >= pair[1]) {
            candidates.sort_unstable();
            candidates.dedup();
        }
        candidates
            .into_iter()
            .filter_map(|key| {
                let coordinate = resolve(key)?;
                // The prefixes are disjoint. Only the last one at or below the
                // coordinate can contain it in lexicographic path order.
                let end = prefixes.partition_point(|prefix| *prefix <= &coordinate);
                prefixes[..end]
                    .last()?
                    .contains(&coordinate)
                    .then(|| key.clone())
            })
            .collect()
    }

    /// Search strict prefixes of the interned location. A stored unknown is a match.
    pub(super) fn nearest_ancestor(&self, location: &DescriptorLocation) -> Option<&Value> {
        let page = &self.values;
        (0..location.path.len()).rev().find_map(|prefix_length| {
            page.get_by_parts(location.root, &location.path[..prefix_length])
        })
    }

    pub(super) fn has_unknown_ancestor(&self, location: &DescriptorLocation) -> bool {
        if location.path.len() < 2 || !self.may_have_unknown_projected(location.root) {
            return false;
        }
        let page = &self.values;
        (1..location.path.len()).any(|prefix_length| {
            page.get_by_parts(location.root, &location.path[..prefix_length])
                .is_some_and(|value| value.is_none())
        })
    }

    pub(in crate::descriptors::dataflow) fn keys(
        &self,
    ) -> impl Iterator<Item = &DescriptorLocation> {
        self.values.keys()
    }

    pub(in crate::descriptors::dataflow) fn replace_subtree(
        &mut self,
        root: DescriptorLocation,
        value: Value,
    ) {
        self.write(root, value, SlotWrite::ReplaceSubtrees);
    }

    pub(in crate::descriptors::dataflow) fn replace_subtrees_sorted(
        &mut self,
        entries: Vec<(DescriptorLocation, Value)>,
    ) {
        for (location, value) in entries {
            self.replace_subtree(location, value);
        }
    }
}

/// Contiguous sorted unique-key map replacing `BTreeMap` for dataflow state
/// snapshots (`MutableStates`, `InvocationStates`, and `State::contents`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FlatSortedMap<K, V> {
    entries: Vec<(K, V)>, // Strictly sorted by `K` with unique keys; lookups binary search and ascending inserts append in O(1).
}

impl<K, V> Default for FlatSortedMap<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
        }
    }
}

impl<K: Ord, V> FlatSortedMap<K, V> {
    #[inline]
    pub(crate) fn new() -> Self {
        Self::default()
    }

    #[inline]
    #[cfg(test)]
    pub(crate) fn from_sorted_unique(entries: Vec<(K, V)>) -> Self {
        debug_assert!(entries.windows(2).all(|pair| pair[0].0 < pair[1].0));
        Self { entries }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub(crate) fn as_slice(&self) -> &[(K, V)] {
        &self.entries
    }

    #[inline]
    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        let index = self
            .entries
            .binary_search_by(|(existing, _)| existing.cmp(key))
            .ok()?;
        Some(&self.entries[index].1)
    }

    #[inline]
    #[cfg(test)]
    pub(crate) fn contains_key(&self, key: &K) -> bool {
        self.entries
            .binary_search_by(|(existing, _)| existing.cmp(key))
            .is_ok()
    }

    /// Ordered writes append or revisit the last entry without searching the prefix.
    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        use std::cmp::Ordering;
        if let Some(((last_key, last_value), prefix)) = self.entries.split_last_mut() {
            match key.cmp(last_key) {
                Ordering::Equal => return Some(std::mem::replace(last_value, value)),
                Ordering::Less => {
                    match prefix.binary_search_by(|(existing, _)| existing.cmp(&key)) {
                        Ok(index) => return Some(std::mem::replace(&mut prefix[index].1, value)),
                        Err(index) => self.entries.insert(index, (key, value)),
                    }
                    return None;
                }
                Ordering::Greater => {}
            }
        }
        self.entries.push((key, value));
        None
    }

    #[cfg(test)]
    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        self.entries.retain_mut(|(key, value)| keep(key, value));
    }

    #[inline]
    pub(crate) fn keys(&self) -> std::iter::Map<std::slice::Iter<'_, (K, V)>, fn(&(K, V)) -> &K> {
        self.entries.iter().map(|(key, _)| key)
    }

    #[inline]
    pub(crate) fn values(&self) -> std::iter::Map<std::slice::Iter<'_, (K, V)>, fn(&(K, V)) -> &V> {
        self.entries.iter().map(|(_, value)| value)
    }
}

impl<K: Ord, V> std::ops::Index<&K> for FlatSortedMap<K, V> {
    type Output = V;

    #[inline]
    fn index(&self, key: &K) -> &Self::Output {
        self.get(key).expect("no entry found for key")
    }
}

impl<K: Ord, V, const N: usize> From<[(K, V); N]> for FlatSortedMap<K, V> {
    fn from(items: [(K, V); N]) -> Self {
        let mut map = Self {
            entries: Vec::with_capacity(N),
        };
        for (key, value) in items {
            map.insert(key, value);
        }
        map
    }
}

impl<'a, K: Ord, V> IntoIterator for &'a FlatSortedMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = std::iter::Map<std::slice::Iter<'a, (K, V)>, fn(&'a (K, V)) -> (&'a K, &'a V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.iter().map(|(key, value)| (key, value))
    }
}

pub(crate) type ContentsMap = FlatSortedMap<DescriptorContentsQuery, Value>;

#[derive(Clone, Default, Eq)]
pub(crate) struct State {
    pub(crate) cases: Arc<super::super::case_flow::CurrentCases>, // Known sum tags, copy partitions, and symbolic zeroed subtrees at this point.
    pub(crate) slots: Arc<Slots>, // Abstract origin sets for concrete descriptor slots (None = unknown/invalidated).
    /// Borrowed non-descriptor headers hold addresses independently of
    /// the values stored through them. Replacing a referent must not
    /// replace the header's captured backing with the replacement value.
    pub(crate) arrival_backing: Arc<Slots>,
    pub(crate) contents: Arc<ContentsMap>, // Symbolic incoming-contents updates for caller parameters written through views/arrays.
    pub(crate) contents_invalidated: bool, // Monotone poison flag set when an unresolved or frozen write prevents exact contents tracking.
}

impl PartialEq for State {
    fn eq(&self, other: &Self) -> bool {
        self.contents_invalidated == other.contents_invalidated
            && (Arc::ptr_eq(&self.cases, &other.cases) || self.cases == other.cases)
            && (Arc::ptr_eq(&self.slots, &other.slots) || self.slots == other.slots)
            && (Arc::ptr_eq(&self.arrival_backing, &other.arrival_backing)
                || self.arrival_backing == other.arrival_backing)
            && (Arc::ptr_eq(&self.contents, &other.contents) || self.contents == other.contents)
    }
}
/// Arrivals and normal exits are updated independently during the fixed point.
pub(crate) type MutableStates = FlatSortedMap<DescriptorPosition, State>;

/// Whether a position snapshot came from a reachable execution or a case-pruned
/// exhaustive arm. Reachable-only consumers (write frames, access frames, and
/// summary invalidation) ignore `PrunedCaseArm` entries while general snapshot
/// lookups resolve both from one sorted table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Reachability {
    Reachable,
    PrunedCaseArm,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct StateEntry {
    pub(super) position: DescriptorPosition,
    pub(super) state_id: u32,
    pub(super) reachability: Reachability,
}

/// Per-position snapshots in source order, tagged by [`Reachability`]. Multiple
/// rows may share one immutable state; reachable unique states occupy the prefix
/// `unique[..reachable_unique_len]` and pruned-arm unique states occupy the tail.
#[derive(Default)]
pub(crate) struct States {
    pub(super) unique: Box<[State]>,
    pub(super) entries: Box<[StateEntry]>,
    pub(super) reachable_unique_len: usize,
}

impl States {
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(crate) fn get(&self, position: &DescriptorPosition) -> Option<&State> {
        let row = self
            .entries
            .binary_search_by_key(position, |entry| entry.position)
            .ok()?;
        Some(&self.unique[self.entries[row].state_id as usize])
    }

    pub(crate) fn get_reachable(&self, position: &DescriptorPosition) -> Option<&State> {
        let row = self
            .entries
            .binary_search_by_key(position, |entry| entry.position)
            .ok()?;
        let entry = self.entries[row];
        (entry.reachability == Reachability::Reachable)
            .then(|| &self.unique[entry.state_id as usize])
    }

    #[cfg(test)]
    pub(crate) fn reachability(&self, position: &DescriptorPosition) -> Option<Reachability> {
        let row = self
            .entries
            .binary_search_by_key(position, |entry| entry.position)
            .ok()?;
        Some(self.entries[row].reachability)
    }

    #[cfg(test)]
    pub(crate) fn contains_key(&self, position: &DescriptorPosition) -> bool {
        self.get(position).is_some()
    }

    /// Advance a monotone scan to the first row at or after the requested position.
    pub(crate) fn get_at_cursor(
        &self,
        position: DescriptorPosition,
        cursor: &mut usize,
    ) -> Option<&State> {
        while let Some(&entry) = self.entries.get(*cursor) {
            if entry.position >= position {
                return (entry.position == position).then(|| &self.unique[entry.state_id as usize]);
            }
            *cursor += 1;
        }
        None
    }

    pub(crate) fn reachable_keys(&self) -> impl Iterator<Item = &DescriptorPosition> {
        self.entries
            .iter()
            .filter(|entry| entry.reachability == Reachability::Reachable)
            .map(|entry| &entry.position)
    }

    pub(crate) fn any_reachable_invalidates_contents(&self) -> bool {
        self.unique[..self.reachable_unique_len]
            .iter()
            .any(|state| state.contents_invalidated)
    }

    #[cfg(test)]
    pub(crate) fn keys(&self) -> impl ExactSizeIterator<Item = &DescriptorPosition> {
        self.entries.iter().map(|entry| &entry.position)
    }

    #[cfg(test)]
    pub(crate) fn iter(&self) -> impl Iterator<Item = (&DescriptorPosition, &State)> {
        self.entries
            .iter()
            .map(|entry| (&entry.position, &self.unique[entry.state_id as usize]))
    }
}

impl PartialEq for States {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len()
            && self
                .entries
                .iter()
                .zip(other.entries.iter())
                .all(|(left, right)| {
                    left.position == right.position
                        && left.reachability == right.reachability
                        && self.unique[left.state_id as usize]
                            == other.unique[right.state_id as usize]
                })
    }
}

impl Eq for States {}

#[cfg(test)]
impl From<[(DescriptorPosition, State); 1]> for States {
    fn from([(position, state)]: [(DescriptorPosition, State); 1]) -> Self {
        Self {
            unique: Box::new([state]),
            entries: Box::new([StateEntry {
                position,
                state_id: 0,
                reachability: Reachability::Reachable,
            }]),
            reachable_unique_len: 1,
        }
    }
}

#[cfg(test)]
impl std::ops::Index<&DescriptorPosition> for States {
    type Output = State;
    fn index(&self, position: &DescriptorPosition) -> &State {
        self.get(position).expect("missing descriptor position")
    }
}
pub(crate) type InvocationStates =
    FlatSortedMap<(DescriptorPosition, DescriptorInvocationOwner), State>;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum StorageResolution {
    Unique(DescriptorLocation),
    CapturedEntry {
        location: DescriptorLocation,
        entry: DescriptorLocation,
    },
    Projected(DescriptorCallOrigin),
    Alternatives(Vec<DescriptorCallOrigin>),
    /// These preserve the logical-coordinate query without claiming
    /// that its current/opaque pointer is a complete captured address.
    OpaqueLocation(DescriptorLocation, &'static str),
    OpaqueProjection(DescriptorCallOrigin, &'static str),
    OpaqueAlternatives(Vec<DescriptorCallOrigin>, &'static str),
}

pub(super) enum TransferDestination {
    /// Exact local or parameter storage slot.
    Slot(DescriptorLocation),
    /// Singular projected address carrying tracked slots whose underlying
    /// storage targets were resolved (for example an indexed element of a
    /// caller view or local array).
    ProjectedSlot {
        slot: DescriptorLocation,
        targets: super::super::contents_queries::PayloadTargetSet,
        relative_slots: crate::borrowed_storage::SegmentPool<DescriptorPathSegment>,
    },
    /// Singular projected address carrying tracked slots whose underlying
    /// targets could not be resolved; keeps local slot tracking and marks
    /// `contents_invalidated` so stored effects stay conservative.
    UnresolvedProjectedSlot(DescriptorLocation),
    /// Multiple captured addresses carrying tracked slots.
    TargetFamily {
        targets: super::super::contents_queries::PayloadTargetSet,
        relative_slots: crate::borrowed_storage::SegmentPool<DescriptorPathSegment>,
    },
    /// A write to one of several captured addresses, whose value has no
    /// descriptor slots. It can change a case, but cannot replace a loan.
    UntrackedFamily,
}

/// The singular coordinate visible to logical storage and origin queries.
/// Capture authority stays on the resolution and is checked by checked_storage_family.
pub(in crate::descriptors::dataflow) enum StorageCoordinate<'a> {
    Local(&'a DescriptorLocation),
    Projected(&'a DescriptorCallOrigin),
}

impl StorageCoordinate<'_> {
    pub(in crate::descriptors::dataflow) fn origin(self) -> Origin {
        match self {
            Self::Local(location) => Origin::Storage(location.clone()),
            Self::Projected(origin) => Origin::Backing(origin.clone()),
        }
    }

    pub(super) fn projection(
        self,
        dataflow: &DescriptorDataflow<'_>,
        machine: &DescriptorMachine,
    ) -> Option<DescriptorCallOrigin> {
        match self {
            Self::Local(location) => dataflow.storage_projection(machine, location),
            Self::Projected(origin) => Some(origin.clone()),
        }
    }
}

impl StorageResolution {
    pub(in crate::descriptors::dataflow) fn singular_coordinate(
        &self,
    ) -> Option<StorageCoordinate<'_>> {
        match self {
            Self::Unique(location)
            | Self::CapturedEntry { location, .. }
            | Self::OpaqueLocation(location, _) => Some(StorageCoordinate::Local(location)),
            Self::Projected(origin) | Self::OpaqueProjection(origin, _) => {
                Some(StorageCoordinate::Projected(origin))
            }
            Self::Alternatives(_) | Self::OpaqueAlternatives(..) => None,
        }
    }

    pub(in crate::descriptors::dataflow) fn local_coordinate(&self) -> Option<&DescriptorLocation> {
        match self.singular_coordinate()? {
            StorageCoordinate::Local(location) => Some(location),
            StorageCoordinate::Projected(_) => None,
        }
    }

    /// Move the resolved path when the caller owns the resolution. Captured
    /// entries retain the local coordinate independently of their entry path.
    pub(in crate::descriptors::dataflow) fn into_local_coordinate(
        self,
    ) -> Option<DescriptorLocation> {
        match self {
            Self::Unique(location)
            | Self::CapturedEntry { location, .. }
            | Self::OpaqueLocation(location, _) => Some(location),
            Self::Projected(_)
            | Self::OpaqueProjection(..)
            | Self::Alternatives(_)
            | Self::OpaqueAlternatives(..) => None,
        }
    }

    /// Slot transfers and unknown-contents packets use the original carrier
    /// for a singular projected address. A family has no single carrier.
    pub(in crate::descriptors::dataflow) fn into_slot_coordinate(
        self,
        carrier: DescriptorLocation,
    ) -> Option<DescriptorLocation> {
        match self {
            Self::Projected(_) | Self::OpaqueProjection(..) => Some(carrier),
            other => other.into_local_coordinate(),
        }
    }

    pub(super) fn unavailable(&self) -> Option<&'static str> {
        match self {
            Self::OpaqueLocation(_, reason)
            | Self::OpaqueProjection(_, reason)
            | Self::OpaqueAlternatives(_, reason) => Some(*reason),
            _ => None,
        }
    }
}

/// Invalidation and semantic accesses are requested independently. A
/// missing component has not been prepared; a prepared None is unknown.
/// Sharing the prepared vectors keeps ordinary Summary clones cheap.
#[derive(Clone, Default)]
pub(crate) struct StorageFrame {
    pub(crate) writes: Option<Arc<Option<Vec<StorageWriteTarget>>>>,
    pub(crate) accesses: Option<Arc<Option<Vec<(DescriptorPosition, usize)>>>>,
}

impl StorageFrame {
    pub(super) fn unknown_writes() -> Arc<Option<Vec<StorageWriteTarget>>> {
        static UNKNOWN: std::sync::OnceLock<Arc<Option<Vec<StorageWriteTarget>>>> =
            std::sync::OnceLock::new();
        Arc::clone(UNKNOWN.get_or_init(|| Arc::new(None)))
    }

    pub(super) fn unknown_accesses() -> Arc<Option<Vec<(DescriptorPosition, usize)>>> {
        static UNKNOWN: std::sync::OnceLock<Arc<Option<Vec<(DescriptorPosition, usize)>>>> =
            std::sync::OnceLock::new();
        Arc::clone(UNKNOWN.get_or_init(|| Arc::new(None)))
    }

    pub(crate) fn unknown() -> Self {
        Self {
            writes: Some(Self::unknown_writes()),
            accesses: Some(Self::unknown_accesses()),
        }
    }
}

#[derive(Clone)]
pub(crate) enum ResultObservations {
    Observed {
        slots: Option<Vec<DescriptorResultSlot>>,
        /// Whole unknown values retain their entry contents identity.
        /// These are value packets, never captured reference addresses.
        contents: Vec<DescriptorResultSlot>,
        /// These paths have no established spatial origin. Their flow
        /// conservatively retains every possible actual input loan;
        /// retaining a loan does not establish one input as the backing.
        unknown: Vec<Vec<DescriptorPathSegment>>,
    },
    /// Complete body analysis observed no normal exit. This does not change
    /// the source-visible outcome or remove the caller's continuation.
    NoNormalBodyObservation,
}

impl ResultObservations {
    pub(crate) fn contents(&self) -> &[DescriptorResultSlot] {
        match self {
            Self::Observed { contents, .. } => contents,
            Self::NoNormalBodyObservation => &[],
        }
    }
    pub(crate) fn slots(&self) -> Option<&Vec<DescriptorResultSlot>> {
        match self {
            Self::Observed { slots, .. } => slots.as_ref(),
            Self::NoNormalBodyObservation => None,
        }
    }
    /// The result slots when the result carries no contents.
    pub(crate) fn slots_without_contents(&self) -> Option<&Vec<DescriptorResultSlot>> {
        match self {
            Self::Observed {
                slots, contents, ..
            } => contents.is_empty().then_some(slots.as_ref())?,
            Self::NoNormalBodyObservation => None,
        }
    }
    pub(crate) fn unknown(&self) -> &[Vec<DescriptorPathSegment>] {
        match self {
            Self::Observed { unknown, .. } => unknown,
            Self::NoNormalBodyObservation => &[],
        }
    }
    pub(crate) fn is_unobserved(&self) -> bool {
        matches!(self, Self::NoNormalBodyObservation)
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct UnobservedWrite {
    pub(crate) parameter: usize,
    pub(crate) steps: Vec<DescriptorContentsStep>,
}

#[derive(Clone)]
pub(crate) enum EffectObservations {
    Observed(Vec<DescriptorStoredEffect>),
    Incomplete {
        observed: Vec<DescriptorStoredEffect>,
        /// None means the writable ceiling cannot be located.
        unobserved: Option<Vec<UnobservedWrite>>,
    },
}

impl EffectObservations {
    pub(in crate::descriptors::dataflow) fn known_writes(&self) -> &[DescriptorStoredEffect] {
        match self {
            Self::Observed(effects)
            | Self::Incomplete {
                observed: effects, ..
            } => effects,
        }
    }

    pub(crate) fn observed(&self) -> Option<&Vec<DescriptorStoredEffect>> {
        match self {
            Self::Observed(effects) => Some(effects),
            Self::Incomplete { .. } => None,
        }
    }
}

/// Sort `assigned` by `DescriptorLocation` and merge duplicate keys
/// (joining `Some` origin sets, widening to `None` if either is unknown)
/// in O(N log N) instead of O(N^2).
pub(super) fn sort_and_merge_assigned(assigned: &mut Vec<(DescriptorLocation, Value)>) {
    if assigned.len() <= 1 {
        return;
    }
    if !assigned.windows(2).all(|w| w[0].0 < w[1].0) {
        if !assigned.is_sorted_by(|(a, _), (b, _)| a <= b) {
            assigned.sort_by(|(a, _), (b, _)| a.cmp(b));
        }
        let mut write_cursor = 1usize;
        for read_cursor in 1..assigned.len() {
            if assigned[write_cursor - 1].0 == assigned[read_cursor].0 {
                let incoming = assigned[read_cursor].1.take();
                match (assigned[write_cursor - 1].1.as_mut(), incoming) {
                    (Some(existing), Some(incoming)) => existing.extend(incoming),
                    _ => assigned[write_cursor - 1].1 = None,
                }
            } else {
                if write_cursor != read_cursor {
                    assigned.swap(write_cursor, read_cursor);
                }
                write_cursor += 1;
            }
        }
        assigned.truncate(write_cursor);
    }
}

pub(super) fn merge_state<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    existing: &mut State,
    incoming: &State,
) -> bool {
    if Arc::ptr_eq(&existing.slots, &incoming.slots)
        && Arc::ptr_eq(&existing.arrival_backing, &incoming.arrival_backing)
        && Arc::ptr_eq(&existing.cases, &incoming.cases)
        && existing.contents_invalidated == incoming.contents_invalidated
        && existing.contents.is_empty()
        && incoming.contents.is_empty()
    {
        return false;
    }
    let mut changed = !existing.contents_invalidated && incoming.contents_invalidated;
    let prior_cases =
        (!Arc::ptr_eq(&existing.slots, &incoming.slots)).then(|| Arc::clone(&existing.cases));
    if !existing.cases.is_empty() && !Arc::ptr_eq(&existing.cases, &incoming.cases) {
        let cases = super::super::case_flow::join(types.clone(), &existing.cases, &incoming.cases);
        if cases != *existing.cases {
            existing.cases = Arc::new(cases);
            changed = true;
        }
    }
    existing.contents_invalidated |= incoming.contents_invalidated;
    if !(existing.contents.is_empty() && incoming.contents.is_empty()) {
        // Both maps are sorted by `DescriptorContentsQuery`. Walk their union
        // in lockstep and collect only changed entries so we neither allocate
        // a temporary `BTreeSet` nor clone `existing` across `contents_mut()`.
        let mut updates = Vec::new();
        let mut left_iter = existing.contents.keys().peekable();
        let mut right_iter = incoming.contents.keys().peekable();
        loop {
            let query = match (left_iter.peek().copied(), right_iter.peek().copied()) {
                (Some(left), Some(right)) => match left.cmp(right) {
                    std::cmp::Ordering::Less => {
                        left_iter.next();
                        left
                    }
                    std::cmp::Ordering::Greater => {
                        right_iter.next();
                        right
                    }
                    std::cmp::Ordering::Equal => {
                        left_iter.next();
                        right_iter.next();
                        left
                    }
                },
                (Some(left), None) => {
                    left_iter.next();
                    left
                }
                (None, Some(right)) => {
                    right_iter.next();
                    right
                }
                (None, None) => break,
            };
            let value = match (
                existing.effect_contents(query),
                incoming.effect_contents(query),
            ) {
                (Some(left), Some(right)) => Some(left.into_union(right)),
                _ => None,
            };
            if existing.contents.get(query) != Some(&value) {
                updates.push((query.clone(), value));
            }
        }
        if !updates.is_empty() {
            let contents = existing.contents_mut();
            for (query, value) in updates {
                contents.insert(query, value);
            }
            changed = true;
        }
    }
    if let Some(prior_cases) = prior_cases {
        changed |= merge_slots(
            types.clone(),
            &mut existing.slots,
            &incoming.slots,
            Some((&prior_cases, &incoming.cases)),
        );
    }
    changed |= merge_slots(
        types,
        &mut existing.arrival_backing,
        &incoming.arrival_backing,
        None,
    );
    changed
}

pub(super) fn is_empty_case_slot(origins: &OriginSet) -> bool {
    origins.len() == 1
        && matches!(
            origins.first(),
            Some(Origin::Backing(DescriptorCallOrigin::Empty))
        )
}

pub(super) fn merge_slots<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    existing: &mut Arc<Slots>,
    incoming: &Arc<Slots>,
    cases: Option<(
        &super::super::case_flow::CurrentCases,
        &super::super::case_flow::CurrentCases,
    )>,
) -> bool {
    if Arc::ptr_eq(existing, incoming) {
        return false;
    }
    use super::super::location_map::Join;
    let mut updated = None;
    let values = existing.values.join(
        &incoming.values,
        |location, previous, arriving| match (previous, arriving) {
            (Some(None), _) => Join::Keep,
            (_, Some(None)) => Join::Arriving,
            (Some(Some(left)), Some(Some(right))) => {
                if is_empty_case_slot(left)
                    && cases
                        .is_some_and(|(before, _)| before.excludes_payload(types.clone(), location))
                {
                    Join::Arriving
                } else if is_empty_case_slot(right)
                    && cases.is_some_and(|(_, incoming)| {
                        incoming.excludes_payload(types.clone(), location)
                    })
                {
                    Join::Keep
                } else {
                    match left.len().cmp(&right.len()) {
                        std::cmp::Ordering::Less if left.is_subset(right) => Join::Arriving,
                        std::cmp::Ordering::Greater if right.is_subset(left) => Join::Keep,
                        _ => Join::Set(Some(left.union_with(right))),
                    }
                }
            }
            // A missing slot on either branch is explicitly unknown at the join.
            (None, Some(Some(_))) | (Some(Some(_)), None) => Join::Set(None),
            (None, None) => unreachable!("a difference needs at least one row"),
        },
        |values, id, value, inserted| {
            let location = values.key(id);
            let slots = updated.get_or_insert_with(|| Slots {
                values: LocationMap::default(),
                alias_index: existing.alias_index.clone(),
                unknown_projected_roots: Arc::clone(&existing.unknown_projected_roots),
            });
            if !location.path.is_empty() && value.is_none() {
                slots.record_unknown_projected(location.root);
            }
            if inserted && let Some(index) = &mut slots.alias_index {
                index.update(values, id, true, false);
            }
        },
    );
    let Some(values) = values else {
        return false;
    };
    let mut slots = updated.expect("every changed row updates slot metadata");
    slots.values = values;
    if let Some(owned) = Arc::get_mut(existing) {
        *owned = slots;
    } else {
        *existing = Arc::new(slots);
    }
    true
}

fn has_dynamic_element(steps: &[DescriptorContentsStep]) -> bool {
    steps
        .iter()
        .any(|step| matches!(step, DescriptorContentsStep::Element { .. }))
}

impl State {
    /// Identity key for the state fields that affect storage resolution
    /// (`slots`, `arrival_backing`, `contents`, `contents_invalidated`),
    /// allowing `prepare_flow` to reuse resolved indirect-slot coordinates
    /// across operations that share the same descriptor snapshot.
    pub(in crate::descriptors::dataflow) fn alias_cache_key(&self) -> (usize, usize, usize, bool) {
        (
            Arc::as_ptr(&self.slots) as usize,
            Arc::as_ptr(&self.arrival_backing) as usize,
            Arc::as_ptr(&self.contents) as usize,
            self.contents_invalidated,
        )
    }

    /// A known leaf overrides unknown ancestors. Dynamic elements can match
    /// multiple fixed indices and have no single leaf to override a prefix.
    pub(crate) fn contents_path_invalidated(&self, query: &DescriptorContentsQuery) -> bool {
        let steps = query.steps.as_slice();
        if steps.is_empty() {
            return false;
        }
        if has_dynamic_element(steps) {
            return self.slots.may_have_unknown_projected(query.root)
                && self.unknown_prefixes(query, steps.len()).next().is_some();
        }
        let page = &self.slots.values;
        if let Some(leaf) = page.get_by_steps(query.root, steps) {
            return leaf.is_none();
        }
        self.slots.may_have_unknown_projected(query.root)
            && (1..steps.len()).any(|prefix_length| {
                page.get_by_steps(query.root, &steps[..prefix_length])
                    .is_some_and(|value| value.is_none())
            })
    }

    pub(crate) fn leaf_known(&self, query: &DescriptorContentsQuery) -> bool {
        self.slots
            .values
            .get_by_steps(query.root, &query.steps)
            .is_some_and(|value| value.is_some())
    }

    /// Check non-empty prefixes through the requested depth, including the
    /// final step. Exact queries probe prefixes in increasing depth order.
    pub(crate) fn any_unknown_prefix(
        &self,
        query: &DescriptorContentsQuery,
        depth: usize,
        mut predicate: impl FnMut(usize, bool) -> bool,
    ) -> bool {
        let depth = depth.min(query.steps.len());
        if depth == 0 || !self.slots.may_have_unknown_projected(query.root) {
            return false;
        }
        let steps = &query.steps[..depth];
        if has_dynamic_element(steps) {
            return self.unknown_prefixes(query, depth).any(|prefix| {
                predicate(
                    prefix.path.len(),
                    prefix.path.last() == Some(&DescriptorPathSegment::Referent),
                )
            });
        }
        let page = &self.slots.values;
        (1..=depth).any(|prefix_length| {
            page.get_by_steps(query.root, &steps[..prefix_length])
                .is_some_and(|value| value.is_none())
                && predicate(
                    prefix_length,
                    matches!(
                        steps[prefix_length - 1],
                        DescriptorContentsStep::Address(DescriptorPathSegment::Referent)
                    ),
                )
        })
    }

    /// Match dynamic element steps against fixed indices on candidate rows.
    fn unknown_prefixes<'state>(
        &'state self,
        query: &'state DescriptorContentsQuery,
        depth: usize,
    ) -> impl Iterator<Item = &'state DescriptorLocation> {
        let first_segment = match query.steps.first() {
            Some(DescriptorContentsStep::Address(actual)) => Some(*actual),
            _ => None,
        };
        self.slots
            .values
            .projected_rows_starting_with(query.root, first_segment)
            .filter_map(move |(prefix, value)| {
                (value.is_none()
                    && prefix.path.len() <= depth
                    && prefix
                        .path
                        .iter()
                        .zip(&query.steps)
                        .all(|(segment, step)| match step {
                            DescriptorContentsStep::Address(address) => address == segment,
                            DescriptorContentsStep::Element { .. } => {
                                matches!(segment, DescriptorPathSegment::FixedIndex(_))
                            }
                        }))
                .then_some(prefix)
            })
    }

    pub(crate) fn slots_mut(&mut self) -> &mut Slots {
        Arc::make_mut(&mut self.slots)
    }

    pub(crate) fn contents_mut(&mut self) -> &mut ContentsMap {
        Arc::make_mut(&mut self.contents)
    }

    /// Query order groups all observations under a location together.
    /// An element step ends the observation, so only leading addresses
    /// can match a projected result. Later steps do not affect membership.
    pub(super) fn retire_contents_under(&mut self, result: &DescriptorLocation) {
        let compare_prefix = |query: &DescriptorContentsQuery| {
            query.root.cmp(&result.root).then_with(|| {
                let mut steps = query.steps.iter();
                for segment in &result.path {
                    let Some(step) = steps.next() else {
                        return std::cmp::Ordering::Less;
                    };
                    let order = step.cmp(&DescriptorContentsStep::Address(*segment));
                    if !order.is_eq() {
                        return order;
                    }
                }
                std::cmp::Ordering::Equal
            })
        };
        let entries = self.contents.as_slice();
        let start = entries.partition_point(|(query, _)| compare_prefix(query).is_lt());
        if !entries
            .get(start)
            .is_some_and(|(query, _)| compare_prefix(query).is_eq())
        {
            return;
        }
        let end = start
            + 1
            + entries[start + 1..].partition_point(|(query, _)| compare_prefix(query).is_eq());

        if let Some(contents) = Arc::get_mut(&mut self.contents) {
            contents.entries.drain(start..end);
        } else {
            // A saved state still owns these rows. Copy only the survivors.
            let entries = self.contents.as_slice();
            let mut kept = Vec::with_capacity(entries.len() - (end - start));
            kept.extend_from_slice(&entries[..start]);
            kept.extend_from_slice(&entries[end..]);
            self.contents = Arc::new(ContentsMap { entries: kept });
        }
    }

    pub(super) fn selected_inline_updates<'a>(
        &'a self,
        location: &'a DescriptorLocation,
    ) -> impl Iterator<Item = &'a Value> {
        self.contents_for(location.root)
            .filter_map(|(written, value)| written.selects_inline_slot(location).then_some(value))
    }

    pub(crate) fn has_selected_inline_contents(&self, location: &DescriptorLocation) -> bool {
        self.selected_inline_updates(location).next().is_some()
    }

    pub(super) fn selected_inline_contents(
        &self,
        location: &DescriptorLocation,
        value: Value,
    ) -> Value {
        let mut origins = value?;
        for selected in self.selected_inline_updates(location) {
            origins.extend(selected.as_ref()?.iter().cloned());
        }
        Some(origins)
    }

    pub(super) fn contents_for(
        &self,
        root: PlaceId,
    ) -> impl Iterator<Item = (&DescriptorContentsQuery, &Value)> {
        let entries = self.contents.as_slice();
        let start = entries.partition_point(|(query, _)| query.root < root);
        entries[start..]
            .iter()
            .take_while(move |(query, _)| query.root == root)
            .map(|(query, value)| (query, value))
    }

    pub(super) fn incoming_effect(query: &DescriptorContentsQuery) -> OriginSet {
        OriginSet::singleton(Origin::IncomingContents(
            query.clone(),
            Projection::new(&[]),
        ))
    }

    pub(super) fn effect_contents(&self, query: &DescriptorContentsQuery) -> Value {
        // Publish each logical selected write once. Possible overlap is
        // accounted for at a local read or after actual arguments are
        // substituted, so it does not become a second fixed-slot write.
        if query.is_symbolic_location() {
            return self
                .contents
                .get(query)
                .cloned()
                .unwrap_or_else(|| Some(Self::incoming_effect(query)));
        }
        self.incoming_contents(query)
    }

    pub(crate) fn incoming_contents(&self, query: &DescriptorContentsQuery) -> Value {
        let selected = query.is_symbolic_location();
        let mut origins = if selected {
            self.effect_contents(query)?
        } else {
            Self::incoming_effect(query)
        };
        for (written, value) in self.contents_for(query.root) {
            if selected && written == query {
                continue;
            }
            if !written
                .steps
                .iter()
                .zip(&query.steps)
                .all(|(left, right)| left.may_match(right))
            {
                continue;
            }
            if written.steps.len() != query.steps.len() {
                return None;
            }
            origins.extend(value.as_ref()?.iter().cloned());
        }
        Some(origins)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::StructuralFieldId;

    fn loc(root: u64, path: &[DescriptorPathSegment]) -> DescriptorLocation {
        DescriptorLocation {
            root: PlaceId::new(root).expect("non-zero place"),
            path: path.to_vec(),
        }
    }

    fn field(id: u64) -> DescriptorPathSegment {
        DescriptorPathSegment::Field(StructuralFieldId::new(id).expect("non-zero field"))
    }

    fn make_alias_index() -> AliasIndex {
        AliasIndex {
            independent: IndependentRoots::from_sorted(vec![
                (PlaceId::new(1).expect("p1"), RootStorage::DirectFields),
                (PlaceId::new(2).expect("p2"), RootStorage::DirectRoot),
            ]),
            indirect: Arc::default(),
        }
    }

    fn assert_sorted_matches_sequential(
        initial: &[DescriptorLocation],
        batch: &[DescriptorLocation],
        shared: bool,
    ) {
        for operation in [SlotWrite::Insert, SlotWrite::ReplaceSubtrees] {
            let mut actual = Slots {
                alias_index: Some(make_alias_index()),
                ..Slots::default()
            };
            actual.insert_sorted_batch(initial.iter().cloned().map(|key| (key, None)));
            let snapshot = shared.then(|| actual.clone());
            let mut expected = initial.to_vec();
            for location in batch {
                if operation == SlotWrite::ReplaceSubtrees {
                    expected.retain(|key| !location.contains(key));
                }
                if !actual.is_direct_storage(location) {
                    expected.push(location.clone());
                }
            }
            expected.sort();
            expected.dedup();
            let entries = batch.iter().cloned().map(|key| (key, None));
            match operation {
                SlotWrite::Insert => actual.insert_sorted_batch(entries),
                SlotWrite::ReplaceSubtrees => actual.replace_subtrees_sorted(entries.collect()),
            }
            assert!(
                actual.indirect_keys().unwrap().eq(expected.iter()),
                "{operation:?}"
            );
            if let Some(snapshot) = snapshot {
                assert!(snapshot.indirect_keys().unwrap().eq(initial.iter()));
            }
        }
    }

    #[test]
    fn nested_alias_batches_preserve_siblings_only_on_insertion() {
        let initial = vec![
            loc(2, &[field(1)]),
            loc(2, &[field(1), field(1)]),
            loc(2, &[field(1), field(1), field(1)]),
            loc(2, &[field(1), field(1), field(2)]),
            loc(2, &[field(1), field(2)]),
            loc(2, &[field(2)]),
            loc(3, &[field(1)]),
        ];
        let candidates = [
            loc(2, &[]),
            loc(2, &[field(1)]),
            loc(2, &[field(1), field(1)]),
            loc(2, &[field(1), field(1), field(1)]),
            loc(2, &[field(1), field(3)]),
            loc(2, &[field(2)]),
            loc(3, &[]),
            loc(3, &[field(1)]),
        ];
        for mask in 0..(1usize << candidates.len()) {
            let batch: Vec<_> = candidates
                .iter()
                .enumerate()
                .filter(|(index, _)| mask & (1 << index) != 0)
                .map(|(_, key)| key.clone())
                .collect();
            for shared in [false, true] {
                assert_sorted_matches_sequential(&initial, &batch, shared);
            }
        }
    }

    #[test]
    fn alias_index_sorted_batches_match_sequential_updates() {
        let mut initial = vec![
            loc(1, &[field(1), DescriptorPathSegment::Referent]),
            loc(1, &[field(1), DescriptorPathSegment::Referent, field(2)]),
            loc(2, &[field(1)]),
            loc(2, &[field(1), field(2)]),
            loc(2, &[field(1), field(3)]),
            loc(3, &[]),
            loc(3, &[field(1)]),
            loc(3, &[field(2)]),
        ];
        initial.sort();
        let mut unchanged_batch = vec![
            loc(1, &[field(1)]),
            loc(1, &[field(1), DescriptorPathSegment::Referent, field(2)]),
            loc(2, &[]),
            loc(2, &[field(1), field(2)]),
            loc(3, &[field(2)]),
        ];
        unchanged_batch.sort();

        let mut nested_batch = vec![
            loc(1, &[field(1)]),
            loc(1, &[field(1), DescriptorPathSegment::Referent]),
            loc(1, &[field(2), DescriptorPathSegment::UnknownContents]),
            loc(2, &[field(1)]),
            loc(2, &[field(1), field(4)]),
            loc(3, &[]),
            loc(3, &[field(1)]),
            loc(3, &[field(5)]),
        ];
        nested_batch.sort();

        for shared in [false, true] {
            assert_sorted_matches_sequential(&initial, &unchanged_batch, shared);
            assert_sorted_matches_sequential(&initial, &nested_batch, shared);
            assert_sorted_matches_sequential(&[], &nested_batch, shared);
            assert_sorted_matches_sequential(&initial[..2], &nested_batch[3..], shared);
        }
    }

    #[test]
    fn subtree_replacement_prunes_only_descendant_aliases_in_the_new_snapshot() {
        let parent = loc(3, &[field(1)]);
        let sibling = loc(3, &[field(2)]);
        for child_count in [1, 64] {
            for has_parent in [false, true] {
                let mut slots = Slots {
                    alias_index: Some(make_alias_index()),
                    ..Slots::default()
                };
                if has_parent {
                    slots.insert(parent.clone(), None);
                }
                for child in 1..=child_count {
                    slots.insert(loc(3, &[field(1), field(child)]), None);
                }
                slots.insert(sibling.clone(), None);
                let saved = slots.clone();
                slots.replace_subtree(parent.clone(), None);
                assert_eq!(
                    slots.indirect_keys().unwrap().collect::<Vec<_>>(),
                    [&parent, &sibling]
                );
                assert_eq!(
                    saved.indirect_keys().unwrap().len(),
                    child_count as usize + 1 + usize::from(has_parent)
                );
                assert_eq!(saved.get(&parent).is_some(), has_parent);
                assert_eq!(saved.get(&loc(3, &[field(1), field(1)])), Some(&None));

                let pruned = slots.clone();
                slots.replace_subtree(parent.clone(), Some(OriginSet::new()));
                assert!(Arc::ptr_eq(
                    &slots.alias_index.as_ref().unwrap().indirect,
                    &pruned.alias_index.as_ref().unwrap().indirect,
                ));
            }
        }
    }

    #[test]
    fn sorted_slot_writes_keep_values_aliases_and_unknown_roots_in_sync() {
        let child = loc(3, &[field(1), field(1)]);
        let mut initial = Slots {
            alias_index: Some(make_alias_index()),
            ..Slots::default()
        };
        initial.insert(child.clone(), Some(OriginSet::new()));
        let updates = vec![
            (loc(1, &[field(1)]), None),
            (loc(1, &[field(2)]), None),
            (loc(2, &[]), None),
            (loc(2, &[field(1)]), Some(OriginSet::new())),
            (loc(3, &[field(1)]), None),
            (loc(3, &[field(2)]), None),
        ];
        for operation in [SlotWrite::Insert, SlotWrite::ReplaceSubtrees] {
            let mut sequential = initial.clone();
            let mut actual = initial.clone();
            for (location, value) in updates.clone() {
                match operation {
                    SlotWrite::Insert => sequential.insert(location, value),
                    SlotWrite::ReplaceSubtrees => sequential.replace_subtree(location, value),
                }
            }
            match operation {
                SlotWrite::Insert => actual.insert_sorted_batch(updates.clone()),
                SlotWrite::ReplaceSubtrees => actual.replace_subtrees_sorted(updates.clone()),
            }
            assert_eq!(actual.get(&child).is_some(), operation == SlotWrite::Insert);
            assert_eq!(actual, sequential);
            assert_eq!(
                actual.unknown_projected_roots,
                sequential.unknown_projected_roots
            );
            assert!(
                actual
                    .indirect_keys()
                    .unwrap()
                    .eq(sequential.indirect_keys().unwrap())
            );
            assert_eq!(initial.get(&child), Some(&Some(OriginSet::new())));
        }
    }

    #[test]
    fn retiring_result_contents_matches_observation_prefixes_and_preserves_snapshots() {
        use DescriptorContentsStep::Address;
        let wildcard = DescriptorContentsStep::any_element(
            semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
        );
        let mut initial = ContentsMap::new();
        for root in [1, 3, 5] {
            for steps in [
                vec![],
                vec![Address(field(1))],
                vec![Address(field(1)), Address(field(2))],
                vec![Address(field(1)), wildcard.clone(), Address(field(2))],
                vec![Address(field(2))],
                vec![wildcard.clone(), Address(field(1))],
            ] {
                let query = DescriptorContentsQuery {
                    root: PlaceId::new(root).unwrap(),
                    steps,
                };
                let value = (!query.steps.is_empty()).then(OriginSet::new);
                initial.insert(query, value);
            }
        }

        for root in 1..=6 {
            for result in [
                loc(root, &[]),
                loc(root, &[field(1)]),
                loc(root, &[field(1), field(2)]),
                loc(root, &[field(1), DescriptorPathSegment::FixedIndex(0)]),
                loc(root, &[field(2)]),
                loc(root, &[field(3)]),
            ] {
                let mut expected = initial.clone();
                expected.retain(|query, _| !result.contains(&query.observation()));
                let mut state = State {
                    contents: Arc::new(initial.clone()),
                    ..State::default()
                };
                let saved = state.clone();
                state.retire_contents_under(&result);
                assert_eq!(state.contents.as_ref(), &expected);
                assert_eq!(saved.contents.as_ref(), &initial);
                assert_eq!(
                    Arc::ptr_eq(&saved.contents, &state.contents),
                    initial == expected
                );

                let mut owned = saved;
                drop(state);
                let original = Arc::as_ptr(&owned.contents);
                owned.retire_contents_under(&result);
                assert_eq!(owned.contents.as_ref(), &expected);
                assert_eq!(Arc::as_ptr(&owned.contents), original);
            }
        }
    }

    #[test]
    fn flat_sorted_map_maintains_sorted_unique_entries() {
        let mut map = FlatSortedMap::new();
        assert!(map.is_empty());
        assert_eq!(map.insert(3u32, 30u32), None);
        assert_eq!(map.insert(5u32, 50u32), None);
        assert_eq!(map.insert(1u32, 10u32), None);
        assert_eq!(map.insert(3u32, 31u32), Some(30));
        assert_eq!(map.insert(2u32, 20u32), None);
        assert_eq!(map.insert(2u32, 25u32), Some(20));
        assert_eq!(map.get(&1), Some(&10));
        assert_eq!(map.get(&2), Some(&25));
        assert_eq!(map.get(&3), Some(&31));
        assert_eq!(map.get(&4), None);
        assert!(map.contains_key(&5));
        assert!(!map.contains_key(&4));

        map.retain(|&k, _| k % 2 == 1);
        assert_eq!(map.as_slice(), &[(1, 10), (3, 31), (5, 50)]);

        let built = FlatSortedMap::from_sorted_unique(vec![(1, 10), (3, 31), (5, 50)]);
        assert_eq!(built, map);
        assert_eq!(
            FlatSortedMap::from([(3, 30), (1, 10), (3, 31), (5, 50)]),
            map
        );
    }

    #[test]
    fn independent_roots_matches_dense_and_sparse_place_ids() {
        let place_1 = PlaceId::new(1).unwrap();
        let place_5 = PlaceId::new(5).unwrap();
        let place_6 = PlaceId::new(6).unwrap();
        let dense = IndependentRoots::from_sorted(vec![
            (place_1, RootStorage::DirectRoot),
            (place_5, RootStorage::DirectFields),
        ]);
        assert!(matches!(dense, IndependentRoots::Dense(_)));
        assert_eq!(dense.get(place_1), RootStorage::DirectRoot);
        assert_eq!(dense.get(place_5), RootStorage::DirectFields);
        assert_eq!(dense.get(place_6), RootStorage::Dependent);

        let far = PlaceId::new((DENSE_INDEPENDENT_ROOT_LIMIT + 5) as u64).unwrap();
        let sparse = IndependentRoots::from_sorted(vec![
            (place_1, RootStorage::DirectRoot),
            (far, RootStorage::DirectFields),
        ]);
        assert!(matches!(sparse, IndependentRoots::Sparse(_)));
        assert_eq!(sparse.get(place_1), RootStorage::DirectRoot);
        assert_eq!(sparse.get(far), RootStorage::DirectFields);
        assert_eq!(sparse.get(place_6), RootStorage::Dependent);
    }
}
