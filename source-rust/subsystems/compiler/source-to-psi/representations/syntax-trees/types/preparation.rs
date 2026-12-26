// Declaration-preparation provenance keyed by original `TypeReferenceHandle`, keeping
// authored arguments paired with compiler-selected meanings across page adoption, copying,
// and relocation, backed by a lazily allocated copy-on-write lookup index.

use super::{TypeReferenceHandle, TypeReferenceNode, TypeReferenceTable};
use crate::expression::ExpressionHandle;
use crate::identifier::Identifier;
use crate::item::ItemHandle;
use crate::paged_roster::paged_roster;
use arena::{Handle, HandleSpan};
use std::hash::{BuildHasher, Hash};
use std::sync::Arc;

const EMPTY_BUCKET: u32 = u32::MAX;
const INITIAL_BUCKET_CAPACITY: usize = 8;

/// Compact zero-allocation-when-empty open-addressed map with 4-byte bucket
/// indices and backward-shift deletion.
#[derive(Debug, Clone)]
struct FlatHandleMap<K, V> {
    entries: Vec<(K, V)>, // Dense key-value storage; indices into this vec live in `buckets`.
    buckets: Vec<u32>,    // Power-of-two open-addressed table (`EMPTY_BUCKET` = empty slot).
}

impl<K, V> Default for FlatHandleMap<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }
}

impl<K, V> FlatHandleMap<K, V> {
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.entries.iter().map(|(key, value)| (key, value))
    }
}

impl<K: Eq + Hash, V> FlatHandleMap<K, V> {
    #[inline]
    fn hash_key(key: &K) -> usize {
        arena::BuildIndexHasher.hash_one(key) as usize
    }

    fn contains_key(&self, key: &K) -> bool {
        self.find_slot(key).is_some()
    }

    fn get(&self, key: &K) -> Option<&V> {
        let slot_index = self.find_slot(key)?;
        let entry_index = self.buckets[slot_index] as usize;
        Some(&self.entries[entry_index].1)
    }

    fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        let slot_index = self.find_slot(key)?;
        let entry_index = self.buckets[slot_index] as usize;
        Some(&mut self.entries[entry_index].1)
    }

    fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.ensure_capacity_for_insert();
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(&key) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                let next_entry_index =
                    u32::try_from(self.entries.len()).expect("flat handle map overflow");
                self.entries.push((key, value));
                self.buckets[slot_index] = next_entry_index;
                return None;
            }
            let (existing_key, existing_value) = &mut self.entries[entry_index as usize];
            if existing_key == &key {
                return Some(std::mem::replace(existing_value, value));
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    fn get_or_insert_with(&mut self, key: K, create: impl FnOnce() -> V) -> &mut V {
        if let Some(slot_index) = self.find_slot(&key) {
            let entry_index = self.buckets[slot_index] as usize;
            return &mut self.entries[entry_index].1;
        }
        let value = create();
        self.ensure_capacity_for_insert();
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(&key) & bucket_mask;
        while self.buckets[slot_index] != EMPTY_BUCKET {
            slot_index = (slot_index + 1) & bucket_mask;
        }
        let next_entry_index = u32::try_from(self.entries.len()).expect("flat handle map overflow");
        self.entries.push((key, value));
        self.buckets[slot_index] = next_entry_index;
        &mut self.entries[next_entry_index as usize].1
    }

    fn remove(&mut self, key: &K) -> Option<V> {
        let slot_index = self.find_slot(key)?;
        let entry_index = self.buckets[slot_index] as usize;
        self.backward_shift_delete(slot_index);
        // We swap-remove from `entries` to keep storage dense, then patch the moved
        // entry's bucket slot so its index stays valid.
        let (_, removed_value) = self.entries.swap_remove(entry_index);
        let moved_from_index = self.entries.len();
        if entry_index < moved_from_index {
            let moved_slot = self
                .find_slot_by_entry_index(moved_from_index as u32, &self.entries[entry_index].0)
                .expect("moved flat handle map entry must exist in buckets");
            self.buckets[moved_slot] = entry_index as u32;
        }
        Some(removed_value)
    }

    fn find_slot(&self, key: &K) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(key) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                return None;
            }
            if &self.entries[entry_index as usize].0 == key {
                return Some(slot_index);
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    fn find_slot_by_entry_index(&self, target_entry_index: u32, key: &K) -> Option<usize> {
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(key) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                return None;
            }
            if entry_index == target_entry_index {
                return Some(slot_index);
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    // Backward-shift deletion closes the hole immediately instead of leaving tombstones,
    // so repeated `replace_type_occurrence` rewrites do not degrade probe lengths.
    fn backward_shift_delete(&mut self, removed_slot_index: usize) {
        let bucket_mask = self.buckets.len() - 1;
        let mut hole_slot_index = removed_slot_index;
        let mut scan_slot_index = (hole_slot_index + 1) & bucket_mask;
        loop {
            let candidate_entry_index = self.buckets[scan_slot_index];
            if candidate_entry_index == EMPTY_BUCKET {
                self.buckets[hole_slot_index] = EMPTY_BUCKET;
                return;
            }
            let ideal_slot_index =
                Self::hash_key(&self.entries[candidate_entry_index as usize].0) & bucket_mask;
            let distance_to_hole = hole_slot_index.wrapping_sub(ideal_slot_index) & bucket_mask;
            let distance_to_scan = scan_slot_index.wrapping_sub(ideal_slot_index) & bucket_mask;
            if distance_to_hole < distance_to_scan {
                self.buckets[hole_slot_index] = candidate_entry_index;
                hole_slot_index = scan_slot_index;
            }
            scan_slot_index = (scan_slot_index + 1) & bucket_mask;
        }
    }

    fn ensure_capacity_for_insert(&mut self) {
        // :LoadFactor70 Integer 70% load-factor check (`(len + 1) / cap >= 7 / 10`) avoids
        // floating-point math and integer division on every insert.
        if self.buckets.is_empty() || (self.entries.len() + 1) * 10 >= self.buckets.len() * 7 {
            let next_capacity = (self.buckets.len() * 2).max(INITIAL_BUCKET_CAPACITY);
            self.rehash(next_capacity);
        }
    }

    fn rehash(&mut self, next_bucket_capacity: usize) {
        debug_assert!(next_bucket_capacity.is_power_of_two());
        let mut next_buckets = vec![EMPTY_BUCKET; next_bucket_capacity];
        let bucket_mask = next_bucket_capacity - 1;
        for (entry_index, (key, _)) in self.entries.iter().enumerate() {
            let mut slot_index = Self::hash_key(key) & bucket_mask;
            while next_buckets[slot_index] != EMPTY_BUCKET {
                slot_index = (slot_index + 1) & bucket_mask;
            }
            next_buckets[slot_index] = entry_index as u32;
        }
        self.buckets = next_buckets;
    }
}

/// Compact zero-allocation-when-empty open-addressed handle set.
#[derive(Debug, Clone)]
struct FlatHandleSet<K> {
    entries: Vec<K>,   // Dense key storage; indices into this vec live in `buckets`.
    buckets: Vec<u32>, // Power-of-two open-addressed table (`EMPTY_BUCKET` = empty slot).
}

impl<K> Default for FlatHandleSet<K> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }
}

impl<K: Eq + Hash> FlatHandleSet<K> {
    #[inline]
    fn hash_key(key: &K) -> usize {
        arena::BuildIndexHasher.hash_one(key) as usize
    }

    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn iter(&self) -> std::slice::Iter<'_, K> {
        self.entries.iter()
    }

    fn contains(&self, key: &K) -> bool {
        if self.buckets.is_empty() {
            return false;
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(key) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                return false;
            }
            if &self.entries[entry_index as usize] == key {
                return true;
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    fn insert(&mut self, key: K) -> bool {
        // :LoadFactor70
        if self.buckets.is_empty() || (self.entries.len() + 1) * 10 >= self.buckets.len() * 7 {
            let next_capacity = (self.buckets.len() * 2).max(INITIAL_BUCKET_CAPACITY);
            self.rehash(next_capacity);
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(&key) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                let next_entry_index =
                    u32::try_from(self.entries.len()).expect("flat handle set overflow");
                self.entries.push(key);
                self.buckets[slot_index] = next_entry_index;
                return true;
            }
            if self.entries[entry_index as usize] == key {
                return false;
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    fn rehash(&mut self, next_bucket_capacity: usize) {
        debug_assert!(next_bucket_capacity.is_power_of_two());
        let mut next_buckets = vec![EMPTY_BUCKET; next_bucket_capacity];
        let bucket_mask = next_bucket_capacity - 1;
        for (entry_index, key) in self.entries.iter().enumerate() {
            let mut slot_index = Self::hash_key(key) & bucket_mask;
            while next_buckets[slot_index] != EMPTY_BUCKET {
                slot_index = (slot_index + 1) & bucket_mask;
            }
            next_buckets[slot_index] = entry_index as u32;
        }
        self.buckets = next_buckets;
    }
}

/// Inline-first handle list bucket so single-entry keys avoid allocating a `Vec`.
#[derive(Debug)]
enum InlineHandleBucket<T> {
    Single(Handle<T>),
    // Shared handle list so the dominant single-handle bucket stays compact inline.
    Multiple(Arc<Vec<Handle<T>>>),
}

impl<T> Clone for InlineHandleBucket<T> {
    fn clone(&self) -> Self {
        match self {
            Self::Single(handle) => Self::Single(*handle),
            Self::Multiple(handles) => Self::Multiple(Arc::clone(handles)),
        }
    }
}

impl<T> InlineHandleBucket<T> {
    fn from_vec(mut handles: Vec<Handle<T>>) -> Option<Self> {
        match handles.len() {
            0 => None,
            1 => Some(Self::Single(handles.pop().unwrap())),
            _ => Some(Self::Multiple(Arc::new(handles))),
        }
    }

    fn as_slice(&self) -> &[Handle<T>] {
        match self {
            Self::Single(handle) => std::slice::from_ref(handle),
            Self::Multiple(handles) => handles.as_slice(),
        }
    }

    fn push(&mut self, handle: Handle<T>) {
        match self {
            Self::Single(existing) => {
                *self = Self::Multiple(Arc::new(vec![*existing, handle]));
            }
            Self::Multiple(handles) => Arc::make_mut(handles).push(handle),
        }
    }

    fn extend_from_slice(&mut self, additional: &[Handle<T>]) {
        if additional.is_empty() {
            return;
        }
        match self {
            Self::Single(existing) => {
                let mut handles = Vec::with_capacity(1 + additional.len());
                handles.push(*existing);
                handles.extend_from_slice(additional);
                *self = Self::Multiple(Arc::new(handles));
            }
            Self::Multiple(handles) => Arc::make_mut(handles).extend_from_slice(additional),
        }
    }
}

fn push_into_bucket_map<T>(
    map: &mut FlatHandleMap<TypeReferenceHandle, InlineHandleBucket<T>>,
    key: TypeReferenceHandle,
    handle: Handle<T>,
) {
    if let Some(bucket) = map.get_mut(&key) {
        bucket.push(handle);
    } else {
        map.insert(key, InlineHandleBucket::Single(handle));
    }
}

fn extend_bucket_map<T>(
    map: &mut FlatHandleMap<TypeReferenceHandle, InlineHandleBucket<T>>,
    key: TypeReferenceHandle,
    handles: &[Handle<T>],
) {
    let Some((&first, rest)) = handles.split_first() else {
        return;
    };
    if let Some(bucket) = map.get_mut(&key) {
        bucket.extend_from_slice(handles);
    } else if rest.is_empty() {
        map.insert(key, InlineHandleBucket::Single(first));
    } else {
        map.insert(
            key,
            InlineHandleBucket::Multiple(Arc::new(handles.to_vec())),
        );
    }
}

paged_roster! {
    struct TypePreparationArenas => TypePreparationArenasAppendCheckpoint {
        arena generic_application_origins: GenericApplicationOrigin,
        arena const_argument_normalizations: RetainedConstArgumentNormalization,
        arena const_argument_origins: ConstArgumentOrigin,
        arena const_argument_builtin_operators: source_text::SourceSpan,
        arena pending_const_arguments: PendingConstArgument,
        arena supplied_operand_owners: SuppliedOperandOwner,
        arena type_alias_applications: TypeAliasApplicationOrigin,
        arena alias_header_references: TypeReferenceHandle,
    }
}

// Derived lookup indices over `TypePreparationArenas`, shared via `Arc` so forest clones
// stay O(1) while preparation queries and `replace_type_occurrence` avoid full arena scans.
// Equality and wire encoding ignore this index because it is completely determined by the
// arenas and rebuilt on `read`, `rewind_appended`, and `relocate_page`.
#[derive(Debug, Clone, Default)]
struct TypePreparationIndex {
    alias_header_references: FlatHandleSet<TypeReferenceHandle>,
    type_alias_applications:
        FlatHandleMap<TypeReferenceHandle, InlineHandleBucket<TypeAliasApplicationOrigin>>,
    // Refcount of active `TypeAliasApplicationOrigin` rows targeting each application handle,
    // so `generic_nodes()` can skip already-originated applications in O(1).
    type_alias_application_targets: FlatHandleMap<TypeReferenceHandle, u32>,
    supplied_operand_owners: FlatHandleMap<TypeReferenceHandle, Handle<SuppliedOperandOwner>>,
    pending_const_arguments:
        FlatHandleMap<TypeReferenceHandle, InlineHandleBucket<PendingConstArgument>>,
    const_argument_normalizations:
        FlatHandleMap<TypeReferenceHandle, Handle<RetainedConstArgumentNormalization>>,
    // Fixed 2-slot array indexed by `ApplicationOriginKind::slot()` (`ClosedInstance`, `NestedData`).
    generic_application_origins:
        FlatHandleMap<TypeReferenceHandle, [Handle<GenericApplicationOrigin>; 2]>,
    // Refcount of active `GenericApplicationOrigin` rows targeting each application handle.
    generic_application_targets: FlatHandleMap<TypeReferenceHandle, u32>,
}

impl TypePreparationIndex {
    fn is_empty(&self) -> bool {
        self.alias_header_references.is_empty()
            && self.type_alias_applications.is_empty()
            && self.supplied_operand_owners.is_empty()
            && self.pending_const_arguments.is_empty()
            && self.const_argument_normalizations.is_empty()
            && self.generic_application_origins.is_empty()
    }

    fn rebuild(arenas: &TypePreparationArenas) -> Self {
        let mut index = Self::default();
        for (_, &reference) in arenas.alias_header_references.iter() {
            index.alias_header_references.insert(reference);
        }
        for (handle, origin) in arenas.type_alias_applications.iter() {
            push_into_bucket_map(&mut index.type_alias_applications, origin.instance, handle);
            increment_target(
                &mut index.type_alias_application_targets,
                origin.application,
            );
        }
        for (handle, row) in arenas.supplied_operand_owners.iter() {
            index
                .supplied_operand_owners
                .get_or_insert_with(row.operand, || handle);
        }
        for (handle, pending) in arenas.pending_const_arguments.iter() {
            push_into_bucket_map(&mut index.pending_const_arguments, pending.position, handle);
        }
        for (handle, retained) in arenas.const_argument_normalizations.iter() {
            index
                .const_argument_normalizations
                .get_or_insert_with(retained.argument, || handle);
        }
        for (handle, origin) in arenas.generic_application_origins.iter() {
            let slot = origin.kind.slot();
            let entry = index
                .generic_application_origins
                .get_or_insert_with(origin.instance, || [Handle::invalid(), Handle::invalid()]);
            if !entry[slot].is_valid() {
                entry[slot] = handle;
            }
            increment_target(&mut index.generic_application_targets, origin.application);
        }
        index
    }

    fn merge(&mut self, other: &Self) {
        for &reference in other.alias_header_references.iter() {
            self.alias_header_references.insert(reference);
        }
        for (&instance, bucket) in other.type_alias_applications.iter() {
            extend_bucket_map(
                &mut self.type_alias_applications,
                instance,
                bucket.as_slice(),
            );
        }
        for (&target, &count) in other.type_alias_application_targets.iter() {
            *self
                .type_alias_application_targets
                .get_or_insert_with(target, || 0) += count;
        }
        for (&operand, &handle) in other.supplied_operand_owners.iter() {
            self.supplied_operand_owners
                .get_or_insert_with(operand, || handle);
        }
        for (&position, bucket) in other.pending_const_arguments.iter() {
            extend_bucket_map(
                &mut self.pending_const_arguments,
                position,
                bucket.as_slice(),
            );
        }
        for (&argument, &handle) in other.const_argument_normalizations.iter() {
            self.const_argument_normalizations
                .get_or_insert_with(argument, || handle);
        }
        for (&instance, &pair) in other.generic_application_origins.iter() {
            let entry = self
                .generic_application_origins
                .get_or_insert_with(instance, || [Handle::invalid(), Handle::invalid()]);
            for slot in 0..2 {
                if !entry[slot].is_valid() && pair[slot].is_valid() {
                    entry[slot] = pair[slot];
                }
            }
        }
        for (&target, &count) in other.generic_application_targets.iter() {
            *self
                .generic_application_targets
                .get_or_insert_with(target, || 0) += count;
        }
    }
}

fn increment_target(
    targets: &mut FlatHandleMap<TypeReferenceHandle, u32>,
    target: TypeReferenceHandle,
) {
    *targets.get_or_insert_with(target, || 0) += 1;
}

fn decrement_target(
    targets: &mut FlatHandleMap<TypeReferenceHandle, u32>,
    target: TypeReferenceHandle,
) {
    if let Some(count) = targets.get_mut(&target) {
        if *count <= 1 {
            targets.remove(&target);
        } else {
            *count -= 1;
        }
    }
}

impl TypePreparationArenas {
    fn is_empty(&self) -> bool {
        self.alias_header_references.is_empty()
            && self.type_alias_applications.is_empty()
            && self.supplied_operand_owners.is_empty()
            && self.pending_const_arguments.is_empty()
            && self.const_argument_normalizations.is_empty()
            && self.const_argument_origins.is_empty()
            && self.const_argument_builtin_operators.is_empty()
            && self.generic_application_origins.is_empty()
    }
}

#[derive(Debug, Clone)]
pub(super) struct TypePreparation {
    first_generation: u32,
    current_generation: u32,
    arenas: Option<Arc<TypePreparationArenas>>, // Lazily allocated; `None` throughout Stage 01 parsing.
    index: Option<Arc<TypePreparationIndex>>, // Lazily allocated; `None` when no preparation rows exist.
}

pub(super) struct TypePreparationAppendCheckpoint(Option<TypePreparationArenasAppendCheckpoint>);

impl crate::SyntaxEquivalent for TypePreparation {
    fn same_syntax(
        &self,
        other: &Self,
        left_text: &crate::SyntaxTextOwner,
        right_text: &crate::SyntaxTextOwner,
    ) -> bool {
        if self.first_generation != other.first_generation
            || self.current_generation != other.current_generation
        {
            return false;
        }
        match (&self.arenas, &other.arenas) {
            (None, None) => true,
            (Some(left), Some(right)) => left.same_syntax(right, left_text, right_text),
            (Some(arenas), None) | (None, Some(arenas)) => arenas.is_empty(),
        }
    }
}

impl record_storage::Record for TypePreparation {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.first_generation.write(output)?;
            self.current_generation.write(output)?;
            self.arenas.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let first_generation = u32::read(input)?;
            let current_generation = u32::read(input)?;
            if first_generation == 0 || current_generation < first_generation {
                return Err(input.error("type preparation has invalid page generations"));
            }
            let arenas = Option::<Arc<TypePreparationArenas>>::read(input)?;
            let index = arenas.as_deref().and_then(|arenas| {
                let rebuilt = TypePreparationIndex::rebuild(arenas);
                (!rebuilt.is_empty()).then(|| Arc::new(rebuilt))
            });
            Ok(Self {
                first_generation,
                current_generation,
                arenas,
                index,
            })
        })
    }
}

impl TypePreparation {
    #[inline]
    fn arenas_ref(&self) -> Option<&TypePreparationArenas> {
        self.arenas.as_deref()
    }

    #[cold]
    #[inline(never)]
    fn materialize_arenas(&mut self) -> &mut TypePreparationArenas {
        let first = self.first_generation;
        let current = self.current_generation;
        let arc = self.arenas.get_or_insert_with(|| {
            let mut arenas = TypePreparationArenas::new_with_generation(first);
            if current > first {
                arenas.begin_page(current);
            }
            Arc::new(arenas)
        });
        Arc::make_mut(arc)
    }

    #[inline]
    fn arenas_mut(&mut self) -> &mut TypePreparationArenas {
        if self.arenas.is_none() {
            return self.materialize_arenas();
        }
        Arc::make_mut(
            self.arenas
                .as_mut()
                .expect("materialized type preparation arenas"),
        )
    }

    #[inline]
    fn index_ref(&self) -> Option<&TypePreparationIndex> {
        self.index.as_deref()
    }

    #[inline]
    fn index_mut(&mut self) -> &mut TypePreparationIndex {
        let arc = self
            .index
            .get_or_insert_with(|| Arc::new(TypePreparationIndex::default()));
        Arc::make_mut(arc)
    }

    #[inline]
    fn arenas_and_index_mut(&mut self) -> (&mut TypePreparationArenas, &mut TypePreparationIndex) {
        if self.arenas.is_none() {
            let _ = self.materialize_arenas();
        }
        let arenas = Arc::make_mut(
            self.arenas
                .as_mut()
                .expect("materialized type preparation arenas"),
        );
        let arc = self
            .index
            .get_or_insert_with(|| Arc::new(TypePreparationIndex::default()));
        (arenas, Arc::make_mut(arc))
    }

    #[inline]
    pub(crate) fn append_checkpoint(&self) -> TypePreparationAppendCheckpoint {
        TypePreparationAppendCheckpoint(
            self.arenas
                .as_deref()
                .map(TypePreparationArenas::append_checkpoint),
        )
    }

    #[inline]
    pub(crate) fn rewind_appended(&mut self, checkpoint: TypePreparationAppendCheckpoint) {
        match checkpoint.0 {
            Some(cp) => {
                let arenas = Arc::make_mut(
                    self.arenas
                        .as_mut()
                        .expect("type preparation checkpoint requires materialized arenas"),
                );
                arenas.rewind_appended(cp);
                if self.index.is_some() {
                    let rebuilt = TypePreparationIndex::rebuild(arenas);
                    self.index = (!rebuilt.is_empty()).then(|| Arc::new(rebuilt));
                }
            }
            None => {
                if let Some(arenas) = self.arenas.as_mut().map(Arc::make_mut) {
                    if self.current_generation == self.first_generation {
                        arenas.reset_retain_capacity_with_generation(self.first_generation);
                    } else {
                        let mut fresh =
                            TypePreparationArenas::new_with_generation(self.first_generation);
                        fresh.begin_page(self.current_generation);
                        *arenas = fresh;
                    }
                    self.index = None;
                }
            }
        }
    }

    pub(crate) fn share_pages(&mut self) {
        if let Some(arenas) = self.arenas.as_mut().map(Arc::make_mut) {
            arenas.share_pages();
        }
    }

    #[inline]
    pub(crate) fn new_with_generation(generation: u32) -> Self {
        assert!(
            generation != 0,
            "type preparation generation must be nonzero"
        );
        Self {
            first_generation: generation,
            current_generation: generation,
            arenas: None,
            index: None,
        }
    }

    pub(crate) fn adopt(&mut self, other: Self) {
        let other_current = other.current_generation;
        let other_first = other.first_generation;
        match (&mut self.arenas, other.arenas) {
            (None, None) => {}
            (Some(left), Some(right)) => Arc::make_mut(left).adopt(Arc::unwrap_or_clone(right)),
            (None, Some(right)) => {
                self.materialize_arenas().adopt(Arc::unwrap_or_clone(right));
            }
            (Some(left), None) => {
                Arc::make_mut(left).adopt(TypePreparationArenas::new_with_generation(other_first));
            }
        }
        self.current_generation = self.current_generation.max(other_current);
        let Some(other_index) = other.index else {
            return;
        };
        if other_index.is_empty() {
            return;
        }
        if self
            .index
            .as_deref()
            .is_none_or(TypePreparationIndex::is_empty)
        {
            self.index = Some(other_index);
        } else {
            self.index_mut().merge(&other_index);
        }
    }

    pub(crate) fn begin_page(&mut self, generation: u32) {
        assert!(
            generation != 0,
            "type preparation generation must be nonzero"
        );
        assert!(
            generation > self.first_generation,
            "type preparation extension must exceed first generation"
        );
        if let Some(arenas) = self.arenas.as_mut().map(Arc::make_mut) {
            arenas.begin_page(generation);
        }
        self.current_generation = generation;
    }

    pub(crate) fn relocate_page(
        &mut self,
        relocation: &crate::PageRelocation,
    ) -> Result<(), &'static str> {
        if let Some(arenas) = self.arenas.as_mut().map(Arc::make_mut) {
            arenas.relocate_page(relocation)?;
            if self.index.is_some() {
                let rebuilt = TypePreparationIndex::rebuild(arenas);
                self.index = (!rebuilt.is_empty()).then(|| Arc::new(rebuilt));
            }
        } else if self.current_generation != self.first_generation {
            return Err("only a single-page arena set can move generation");
        }
        self.first_generation = relocation.generation;
        self.current_generation = relocation.generation;
        Ok(())
    }

    pub(crate) fn reset_retain_capacity_with_generation(&mut self, generation: u32) {
        assert!(
            generation != 0,
            "type preparation generation must be nonzero"
        );
        self.first_generation = generation;
        self.current_generation = generation;
        if let Some(arenas) = self.arenas.as_mut().map(Arc::make_mut) {
            arenas.reset_retain_capacity_with_generation(generation);
        }
        self.index = None;
    }
}

#[derive(
    Debug,
    Clone,
    PartialEq,
    Eq,
    Default,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TypeAliasApplicationOrigin {
    pub instance: TypeReferenceHandle,
    pub application: TypeReferenceHandle,
    pub declaration: source_text::SourceSpan,
    pub definition_references: Vec<source_text::SourceSpan>,
}

#[derive(
    Debug,
    Clone,
    PartialEq,
    Eq,
    Default,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
struct SuppliedOperandOwner {
    operand: TypeReferenceHandle,
    declaration: ItemHandle,
}

#[derive(
    Debug,
    Clone,
    PartialEq,
    Eq,
    Default,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
struct PendingConstArgument {
    position: TypeReferenceHandle,
    original: TypeReferenceHandle,
}

#[derive(
    Debug,
    Clone,
    PartialEq,
    Eq,
    Default,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct ConstArgumentOrigin {
    pub reference: source_text::SourceSpan,
    pub declaration: source_text::SourceSpan,
    pub initializer: source_text::SourceSpan,
    pub evaluated_value: numeric_literals::EvaluatedConstant,
}

#[derive(
    Debug,
    Clone,
    PartialEq,
    Eq,
    Default,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
struct RetainedConstArgumentNormalization {
    argument: TypeReferenceHandle,
    normalization: ConstArgumentNormalization,
}

#[derive(
    Debug,
    Clone,
    PartialEq,
    Eq,
    Default,
    record_storage::Record,
    syntax_trees_derive::SyntaxRelocate,
)]
pub struct ConstArgumentNormalization {
    pub authored_expression: ExpressionHandle,
    pub materialized_expression: ExpressionHandle,
    pub reference: source_text::SourceSpan,
    pub canonical_result_encoding: Box<str>,
    pub selections: HandleSpan<ConstArgumentOrigin>,
    pub builtin_operators: HandleSpan<source_text::SourceSpan>,
}

#[derive(
    Debug,
    Clone,
    PartialEq,
    Eq,
    Default,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
struct GenericApplicationOrigin {
    kind: ApplicationOriginKind,
    instance: TypeReferenceHandle,
    application: TypeReferenceHandle,
}

#[derive(
    Clone,
    Copy,
    Default,
    Debug,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
enum ApplicationOriginKind {
    #[default]
    ClosedInstance,
    NestedData,
}

impl ApplicationOriginKind {
    const fn slot(self) -> usize {
        match self {
            Self::ClosedInstance => 0,
            Self::NestedData => 1,
        }
    }
}

impl TypeReferenceTable {
    pub fn retain_alias_header_reference(&mut self, reference: TypeReferenceHandle) {
        if !self.is_alias_header_reference(reference) {
            let (arenas, index) = self.preparation.arenas_and_index_mut();
            arenas.alias_header_references.insert(reference);
            index.alias_header_references.insert(reference);
        }
    }

    pub fn is_alias_header_reference(&self, reference: TypeReferenceHandle) -> bool {
        self.preparation
            .index_ref()
            .is_some_and(|index| index.alias_header_references.contains(&reference))
    }

    pub fn type_alias_applications(
        &self,
        reference: TypeReferenceHandle,
    ) -> impl Iterator<Item = &TypeAliasApplicationOrigin> {
        let arenas = self.preparation.arenas_ref();
        self.preparation
            .index_ref()
            .and_then(|index| index.type_alias_applications.get(&reference))
            .map(InlineHandleBucket::as_slice)
            .unwrap_or(&[])
            .iter()
            .map(move |&handle| {
                arenas
                    .expect("indexed type alias applications require arenas")
                    .type_alias_applications
                    .get(handle)
            })
    }

    pub fn retain_type_alias_application(&mut self, origin: TypeAliasApplicationOrigin) {
        assert!(
            origin.instance.is_valid()
                && origin.application.is_valid()
                && origin.instance != origin.application
        );
        if !self
            .type_alias_applications(origin.instance)
            .any(|row| row == &origin)
        {
            let instance = origin.instance;
            let application = origin.application;
            let (arenas, index) = self.preparation.arenas_and_index_mut();
            let handle = arenas.type_alias_applications.insert(origin);
            push_into_bucket_map(&mut index.type_alias_applications, instance, handle);
            increment_target(&mut index.type_alias_application_targets, application);
        }
    }

    pub fn supplied_operand_owner(
        &self,
        operand: TypeReferenceHandle,
    ) -> Result<ItemHandle, &'static str> {
        let Some(&handle) = self
            .preparation
            .index_ref()
            .and_then(|index| index.supplied_operand_owners.get(&operand))
        else {
            return Ok(ItemHandle::invalid());
        };
        let row = self
            .preparation
            .arenas_ref()
            .expect("indexed supplied operand owner requires arenas")
            .supplied_operand_owners
            .get(handle);
        if row.declaration.is_valid() {
            Ok(row.declaration)
        } else {
            Err("supplied operand lost its declaration during syntax copying")
        }
    }

    pub fn retain_supplied_operand_owner(
        &mut self,
        operand: TypeReferenceHandle,
        declaration: ItemHandle,
    ) {
        if operand.is_valid() && declaration.is_valid() {
            if let Some(&handle) = self
                .preparation
                .index_ref()
                .and_then(|index| index.supplied_operand_owners.get(&operand))
            {
                let row = self
                    .preparation
                    .arenas_mut()
                    .supplied_operand_owners
                    .get_mut(handle);
                if row.declaration != declaration {
                    row.declaration = ItemHandle::invalid();
                }
                return;
            }
            let (arenas, index) = self.preparation.arenas_and_index_mut();
            let handle = arenas.supplied_operand_owners.insert(SuppliedOperandOwner {
                operand,
                declaration,
            });
            index.supplied_operand_owners.insert(operand, handle);
        }
    }

    pub fn retain_copied_operand_owner(
        &mut self,
        source: TypeReferenceHandle,
        destination: TypeReferenceHandle,
    ) {
        match self.supplied_operand_owner(source) {
            Ok(owner) => self.retain_supplied_operand_owner(destination, owner),
            Err(_) => self.retain_unresolved_supplied_operand_owner(destination),
        }
    }

    pub(crate) fn retain_unresolved_supplied_operand_owner(
        &mut self,
        operand: TypeReferenceHandle,
    ) {
        if let Some(&handle) = self
            .preparation
            .index_ref()
            .and_then(|index| index.supplied_operand_owners.get(&operand))
        {
            self.preparation
                .arenas_mut()
                .supplied_operand_owners
                .get_mut(handle)
                .declaration = ItemHandle::invalid();
            return;
        }
        let (arenas, index) = self.preparation.arenas_and_index_mut();
        let handle = arenas.supplied_operand_owners.insert(SuppliedOperandOwner {
            operand,
            declaration: ItemHandle::invalid(),
        });
        index.supplied_operand_owners.insert(operand, handle);
    }

    pub(crate) fn supplied_operand_owner_frontier(&self) -> usize {
        self.preparation
            .arenas_ref()
            .map_or(0, |arenas| arenas.supplied_operand_owners.len())
    }

    pub(crate) fn remap_supplied_operand_owners(
        &mut self,
        frontier: usize,
        declarations: &[(ItemHandle, ItemHandle)],
    ) {
        let Some(arenas) = self.preparation.arenas.as_mut().map(Arc::make_mut) else {
            return;
        };
        if arenas.supplied_operand_owners.len() <= frontier {
            return;
        }
        let rows = arenas
            .supplied_operand_owners
            .iter()
            .skip(frontier)
            .map(|(handle, _)| handle)
            .collect::<Vec<_>>();
        for handle in rows {
            let row = arenas.supplied_operand_owners.get_mut(handle);
            row.declaration = declarations
                .iter()
                .find(|(source, _)| *source == row.declaration)
                .map(|(_, destination)| *destination)
                .unwrap_or_default();
        }
    }

    pub fn retain_pending_const_argument(
        &mut self,
        position: TypeReferenceHandle,
        original: TypeReferenceHandle,
    ) {
        if !self
            .pending_const_arguments(position)
            .any(|pending| pending == original)
        {
            let (arenas, index) = self.preparation.arenas_and_index_mut();
            let handle = arenas
                .pending_const_arguments
                .insert(PendingConstArgument { position, original });
            push_into_bucket_map(&mut index.pending_const_arguments, position, handle);
        }
    }

    pub fn pending_const_arguments(
        &self,
        position: TypeReferenceHandle,
    ) -> impl Iterator<Item = TypeReferenceHandle> + '_ {
        let arenas = self.preparation.arenas_ref();
        self.preparation
            .index_ref()
            .and_then(|index| index.pending_const_arguments.get(&position))
            .map(InlineHandleBucket::as_slice)
            .unwrap_or(&[])
            .iter()
            .filter_map(move |&handle| {
                let pending = arenas
                    .expect("indexed pending const arguments require arenas")
                    .pending_const_arguments
                    .get(handle);
                pending.original.is_valid().then_some(pending.original)
            })
    }

    pub fn const_argument_normalization(
        &self,
        argument: TypeReferenceHandle,
    ) -> Option<&ConstArgumentNormalization> {
        let &handle = self
            .preparation
            .index_ref()?
            .const_argument_normalizations
            .get(&argument)?;
        Some(
            &self
                .preparation
                .arenas_ref()
                .expect("indexed const argument normalization requires arenas")
                .const_argument_normalizations
                .get(handle)
                .normalization,
        )
    }

    pub fn const_argument_origins(
        &self,
        selections: HandleSpan<ConstArgumentOrigin>,
    ) -> &[ConstArgumentOrigin] {
        match self.preparation.arenas_ref() {
            Some(arenas) => arenas.const_argument_origins.span_or_empty(selections),
            None if selections.is_empty() => &[],
            None => panic!("const argument origins span unresolved in empty preparation table"),
        }
    }

    pub fn retain_const_argument_normalization(
        &mut self,
        argument: TypeReferenceHandle,
        reference: source_text::SourceSpan,
        canonical_result_encoding: Box<str>,
        origins: impl IntoIterator<Item = ConstArgumentOrigin>,
        builtin_operators: impl IntoIterator<Item = source_text::SourceSpan>,
    ) {
        assert!(argument.is_valid());
        assert!(self.const_argument_normalization(argument).is_none());
        let (arenas, index) = self.preparation.arenas_and_index_mut();
        let selections = arenas.const_argument_origins.insert_many(origins);
        let builtin_operators = arenas
            .const_argument_builtin_operators
            .insert_many(builtin_operators);
        let handle =
            arenas
                .const_argument_normalizations
                .insert(RetainedConstArgumentNormalization {
                    argument,
                    normalization: ConstArgumentNormalization {
                        authored_expression: ExpressionHandle::invalid(),
                        materialized_expression: ExpressionHandle::invalid(),
                        reference,
                        canonical_result_encoding,
                        selections,
                        builtin_operators,
                    },
                });
        index.const_argument_normalizations.insert(argument, handle);
    }

    pub fn retain_const_argument_expression(
        &mut self,
        argument: TypeReferenceHandle,
        expression: ExpressionHandle,
    ) {
        let handle = *self
            .preparation
            .index_ref()
            .and_then(|index| index.const_argument_normalizations.get(&argument))
            .expect("structural expression belongs to a retained normalization");
        let normalization = &mut self
            .preparation
            .arenas_mut()
            .const_argument_normalizations
            .get_mut(handle)
            .normalization;
        assert!(!normalization.authored_expression.is_valid());
        normalization.authored_expression = expression;
    }

    pub fn retain_const_argument_materialized_expression(
        &mut self,
        argument: TypeReferenceHandle,
        expression: ExpressionHandle,
    ) {
        let handle = *self
            .preparation
            .index_ref()
            .and_then(|index| index.const_argument_normalizations.get(&argument))
            .expect("materialized value belongs to a retained normalization");
        let normalization = &mut self
            .preparation
            .arenas_mut()
            .const_argument_normalizations
            .get_mut(handle)
            .normalization;
        assert!(!normalization.materialized_expression.is_valid());
        normalization.materialized_expression = expression;
    }

    pub fn const_argument_builtin_operators(
        &self,
        operators: HandleSpan<source_text::SourceSpan>,
    ) -> &[source_text::SourceSpan] {
        match self.preparation.arenas_ref() {
            Some(arenas) => arenas
                .const_argument_builtin_operators
                .span_or_empty(operators),
            None if operators.is_empty() => &[],
            None => panic!(
                "const argument builtin operators span unresolved in empty preparation table"
            ),
        }
    }

    pub fn generic_application_origin(&self, instance: TypeReferenceHandle) -> TypeReferenceHandle {
        self.application_origin(instance, ApplicationOriginKind::ClosedInstance)
    }

    /// The authored selector keeps each enclosing data argument on its own declaration.
    pub fn nested_data_application_origin(
        &self,
        instance: TypeReferenceHandle,
    ) -> TypeReferenceHandle {
        self.application_origin(instance, ApplicationOriginKind::NestedData)
    }

    fn application_origin(
        &self,
        instance: TypeReferenceHandle,
        kind: ApplicationOriginKind,
    ) -> TypeReferenceHandle {
        let Some(pair) = self
            .preparation
            .index_ref()
            .and_then(|index| index.generic_application_origins.get(&instance))
        else {
            return TypeReferenceHandle::invalid();
        };
        let handle = pair[kind.slot()];
        if handle.is_valid() {
            self.preparation
                .arenas_ref()
                .expect("indexed generic application origin requires arenas")
                .generic_application_origins
                .get(handle)
                .application
        } else {
            TypeReferenceHandle::invalid()
        }
    }

    pub fn retain_generic_application_origin(
        &mut self,
        instance: TypeReferenceHandle,
        application: TypeReferenceHandle,
    ) {
        self.retain_application_origin(
            instance,
            application,
            ApplicationOriginKind::ClosedInstance,
        );
    }

    pub fn retain_nested_data_application_origin(
        &mut self,
        instance: TypeReferenceHandle,
        application: TypeReferenceHandle,
    ) {
        self.retain_application_origin(instance, application, ApplicationOriginKind::NestedData);
    }

    fn retain_application_origin(
        &mut self,
        instance: TypeReferenceHandle,
        application: TypeReferenceHandle,
        kind: ApplicationOriginKind,
    ) {
        assert!(instance.is_valid() && application.is_valid() && instance != application);
        assert!(!self.application_origin(instance, kind).is_valid());
        let (arenas, index) = self.preparation.arenas_and_index_mut();
        let handle = arenas
            .generic_application_origins
            .insert(GenericApplicationOrigin {
                kind,
                instance,
                application,
            });
        let entry = index
            .generic_application_origins
            .get_or_insert_with(instance, || [Handle::invalid(), Handle::invalid()]);
        entry[kind.slot()] = handle;
        increment_target(&mut index.generic_application_targets, application);
    }

    pub fn generic_nodes(&self) -> Vec<TypeReferenceHandle> {
        let index = self.preparation.index_ref();
        self.type_references
            .iter()
            .filter_map(|(handle, node)| {
                (matches!(node, TypeReferenceNode::Generic { .. })
                    && index.is_none_or(|index| {
                        !index.alias_header_references.contains(&handle)
                            && !index.generic_application_targets.contains_key(&handle)
                            && !index.type_alias_application_targets.contains_key(&handle)
                    }))
                .then_some(handle)
            })
            .collect()
    }

    pub fn fresh_type_occurrence(&mut self, source: TypeReferenceHandle) -> TypeReferenceHandle {
        let fresh = self.insert(self.type_reference(source).clone());
        self.replace_type_occurrence(fresh, source);
        fresh
    }

    pub fn alias_use_at(
        &mut self,
        source: TypeReferenceHandle,
        declaration: source_text::SourceSpan,
        head: Identifier,
    ) -> Option<TypeReferenceHandle> {
        let mut applications = self
            .type_alias_applications(source)
            .filter(|row| row.declaration == declaration)
            .cloned();
        let original = applications.next()?;
        if applications.next().is_some() {
            return None;
        }
        drop(applications);
        let application = self.fresh_type_occurrence(original.application);
        let mut node = self.type_reference(application).clone();
        match &mut node {
            TypeReferenceNode::Named(name) => *name = head,
            TypeReferenceNode::Generic { base_name, .. } => *base_name = head,
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => return None,
        }
        self.replace_type_reference(application, node);
        let instance = self.fresh_type_occurrence(source);
        let row = self
            .preparation
            .index_ref()?
            .type_alias_applications
            .get(&instance)?
            .as_slice()
            .iter()
            .copied()
            .find(|&handle| {
                let row = self
                    .preparation
                    .arenas_ref()
                    .expect("indexed type alias application requires arenas")
                    .type_alias_applications
                    .get(handle);
                row.declaration == declaration && row.application == original.application
            })?;
        let (arenas, index) = self.preparation.arenas_and_index_mut();
        arenas.type_alias_applications.get_mut(row).application = application;
        decrement_target(
            &mut index.type_alias_application_targets,
            original.application,
        );
        increment_target(&mut index.type_alias_application_targets, application);
        Some(instance)
    }

    pub fn replace_type_occurrence(
        &mut self,
        destination: TypeReferenceHandle,
        source: TypeReferenceHandle,
    ) {
        assert!(destination != source);
        let node = self.type_reference(source).clone();
        self.replace_type_reference(destination, node);

        if self.preparation.index_ref().is_none() {
            return;
        }

        // Transfer single-row maps (`supplied_operand_owners`, `const_argument_normalizations`).
        if self.preparation.index_ref().is_some_and(|index| {
            index.supplied_operand_owners.contains_key(&source)
                || index.supplied_operand_owners.contains_key(&destination)
        }) {
            let source_row = self
                .preparation
                .index_ref()
                .and_then(|index| index.supplied_operand_owners.get(&source))
                .map(|&handle| {
                    self.preparation
                        .arenas_ref()
                        .expect("indexed supplied operand owner requires arenas")
                        .supplied_operand_owners
                        .get(handle)
                        .clone()
                });
            let (arenas, index) = self.preparation.arenas_and_index_mut();
            if let Some(old) = index.supplied_operand_owners.remove(&destination) {
                arenas.supplied_operand_owners.free(old);
            }
            if let Some(mut row) = source_row {
                row.operand = destination;
                let handle = arenas.supplied_operand_owners.insert(row);
                index.supplied_operand_owners.insert(destination, handle);
            }
        }

        if self.preparation.index_ref().is_some_and(|index| {
            index.generic_application_origins.contains_key(&source)
                || index.generic_application_origins.contains_key(&destination)
        }) {
            let mut source_rows: [Option<GenericApplicationOrigin>; 2] = [None, None];
            let mut has_source_rows = false;
            if let Some(pair) = self
                .preparation
                .index_ref()
                .and_then(|index| index.generic_application_origins.get(&source))
            {
                for (slot, &handle) in pair.iter().enumerate() {
                    if handle.is_valid() {
                        source_rows[slot] = Some(
                            self.preparation
                                .arenas_ref()
                                .expect("indexed generic application origin requires arenas")
                                .generic_application_origins
                                .get(handle)
                                .clone(),
                        );
                        has_source_rows = true;
                    }
                }
            }
            let (arenas, index) = self.preparation.arenas_and_index_mut();
            if let Some(old_pair) = index.generic_application_origins.remove(&destination) {
                for handle in old_pair.into_iter().filter(|handle| handle.is_valid()) {
                    let target = arenas.generic_application_origins.get(handle).application;
                    decrement_target(&mut index.generic_application_targets, target);
                    arenas.generic_application_origins.free(handle);
                }
            }
            if has_source_rows {
                let mut new_pair = [Handle::invalid(), Handle::invalid()];
                for mut row in source_rows.into_iter().flatten() {
                    let slot = row.kind.slot();
                    let target = row.application;
                    row.instance = destination;
                    let handle = arenas.generic_application_origins.insert(row);
                    new_pair[slot] = handle;
                    increment_target(&mut index.generic_application_targets, target);
                }
                index
                    .generic_application_origins
                    .insert(destination, new_pair);
            }
        }

        if self.preparation.index_ref().is_some_and(|index| {
            index.const_argument_normalizations.contains_key(&source)
                || index
                    .const_argument_normalizations
                    .contains_key(&destination)
        }) {
            let source_row = self
                .preparation
                .index_ref()
                .and_then(|index| index.const_argument_normalizations.get(&source))
                .map(|&handle| {
                    self.preparation
                        .arenas_ref()
                        .expect("indexed const argument normalization requires arenas")
                        .const_argument_normalizations
                        .get(handle)
                        .clone()
                });
            let (arenas, index) = self.preparation.arenas_and_index_mut();
            if let Some(old) = index.const_argument_normalizations.remove(&destination) {
                arenas.const_argument_normalizations.free(old);
            }
            if let Some(mut row) = source_row {
                row.argument = destination;
                let handle = arenas.const_argument_normalizations.insert(row);
                index
                    .const_argument_normalizations
                    .insert(destination, handle);
            }
        }

        if self.preparation.index_ref().is_some_and(|index| {
            index.pending_const_arguments.contains_key(&source)
                || index.pending_const_arguments.contains_key(&destination)
        }) {
            let source_rows: Vec<PendingConstArgument> = self
                .preparation
                .index_ref()
                .and_then(|index| index.pending_const_arguments.get(&source))
                .map(InlineHandleBucket::as_slice)
                .unwrap_or(&[])
                .iter()
                .map(|&handle| {
                    self.preparation
                        .arenas_ref()
                        .expect("indexed pending const arguments require arenas")
                        .pending_const_arguments
                        .get(handle)
                        .clone()
                })
                .collect();
            let (arenas, index) = self.preparation.arenas_and_index_mut();
            if let Some(old_handles) = index.pending_const_arguments.remove(&destination) {
                for &handle in old_handles.as_slice() {
                    arenas.pending_const_arguments.free(handle);
                }
            }
            if !source_rows.is_empty() {
                let mut new_handles = Vec::with_capacity(source_rows.len());
                for mut row in source_rows {
                    row.position = destination;
                    new_handles.push(arenas.pending_const_arguments.insert(row));
                }
                if let Some(bucket) = InlineHandleBucket::from_vec(new_handles) {
                    index.pending_const_arguments.insert(destination, bucket);
                }
            }
        }

        if self.preparation.index_ref().is_some_and(|index| {
            index.type_alias_applications.contains_key(&source)
                || index.type_alias_applications.contains_key(&destination)
        }) {
            let source_rows: Vec<TypeAliasApplicationOrigin> = self
                .preparation
                .index_ref()
                .and_then(|index| index.type_alias_applications.get(&source))
                .map(InlineHandleBucket::as_slice)
                .unwrap_or(&[])
                .iter()
                .map(|&handle| {
                    self.preparation
                        .arenas_ref()
                        .expect("indexed type alias applications require arenas")
                        .type_alias_applications
                        .get(handle)
                        .clone()
                })
                .collect();
            let (arenas, index) = self.preparation.arenas_and_index_mut();
            if let Some(old_handles) = index.type_alias_applications.remove(&destination) {
                for &handle in old_handles.as_slice() {
                    let target = arenas.type_alias_applications.get(handle).application;
                    decrement_target(&mut index.type_alias_application_targets, target);
                    arenas.type_alias_applications.free(handle);
                }
            }
            if !source_rows.is_empty() {
                let mut new_handles = Vec::with_capacity(source_rows.len());
                for mut row in source_rows {
                    let target = row.application;
                    row.instance = destination;
                    new_handles.push(arenas.type_alias_applications.insert(row));
                    increment_target(&mut index.type_alias_application_targets, target);
                }
                if let Some(bucket) = InlineHandleBucket::from_vec(new_handles) {
                    index.type_alias_applications.insert(destination, bucket);
                }
            }
        }
    }
}
