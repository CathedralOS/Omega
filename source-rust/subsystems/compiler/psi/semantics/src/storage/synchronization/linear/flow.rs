//! Propagate owned tokens along control edges. Bind symbolic input roots at
//! every call, including calls crossing a component installation.
use super::*;
use crate::module_analyses::MachineSlots;
use semantic_vocabulary::{CrashCause, PlaceId, StructuralTypeId, Termination};
use terminal_psi::{
    OperationKind, StructuralAccess, StructuralArgument, StructuralPathSegment,
    StructuralTypeShape, TargetMachineCallable as Target, TerminalMachine, Terminator,
};

#[path = "flow_body.rs"]
mod body;
#[path = "flow_classification.rs"]
mod classification;
use classification::{
    CoreOperation, TaskBoundary, carries_token, core_operation, is_task_type, kind, kind_rank,
    location_body, owner, root, start_outcome_task_path, task_boundary, task_worker, token_kinds,
    type_position,
};

/// Compact `Copy` handle for `PlacePath` inside a single machine's flow pass.
/// Unextended paths (`root(index)` and `unknown()`) never allocate or clone a `Vec`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum OriginHandle {
    Unknown,
    Root(usize),
    Extended(u32),
}

#[derive(Default)]
struct OriginArena {
    extended: Vec<PlacePath>,
    next_field_seq: u32,
}

impl OriginArena {
    fn reset(&mut self) {
        self.extended.clear();
        self.next_field_seq = 0;
    }

    fn intern(&mut self, path: PlacePath) -> OriginHandle {
        if path.path.is_empty() {
            return match path.root {
                Some(index) => OriginHandle::Root(index),
                None => OriginHandle::Unknown,
            };
        }
        if let Some(slot) = self
            .extended
            .iter()
            .position(|existing| existing.root == path.root && existing.path == path.path)
        {
            return OriginHandle::Extended(slot as u32);
        }
        let slot = u32::try_from(self.extended.len()).expect("extended path pool fits u32");
        self.extended.push(path);
        OriginHandle::Extended(slot)
    }

    fn root_of(&self, key: OriginHandle) -> Option<usize> {
        match key {
            OriginHandle::Unknown => None,
            OriginHandle::Root(index) => Some(index),
            OriginHandle::Extended(slot) => self.extended[slot as usize].root,
        }
    }

    fn has_root(&self, key: OriginHandle) -> bool {
        self.root_of(key).is_some()
    }

    fn materialize(&self, key: OriginHandle) -> PlacePath {
        match key {
            OriginHandle::Unknown => unknown(),
            OriginHandle::Root(index) => root(index),
            OriginHandle::Extended(slot) => self.extended[slot as usize].clone(),
        }
    }

    fn segments(&self, key: OriginHandle) -> &[terminal_psi::ResolvedStructuralPathSegment] {
        match key {
            OriginHandle::Unknown | OriginHandle::Root(_) => &[],
            OriginHandle::Extended(slot) => &self.extended[slot as usize].path,
        }
    }

    fn must_equal(&self, key: OriginHandle) -> bool {
        match key {
            OriginHandle::Unknown => false,
            OriginHandle::Root(_) => true,
            OriginHandle::Extended(slot) => {
                let path = &self.extended[slot as usize];
                dag::must_equal(path, path)
            }
        }
    }

    fn push_segment(
        &mut self,
        key: OriginHandle,
        segment: terminal_psi::ResolvedStructuralPathSegment,
    ) -> OriginHandle {
        let mut path = self.materialize(key);
        path.path.push(segment);
        self.intern(path)
    }

    fn next_seq(&mut self) -> u32 {
        let seq = self.next_field_seq;
        self.next_field_seq = self.next_field_seq.wrapping_add(1);
        seq
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct HeldKey {
    kind_order: u8,
    kind: Kind,
    resource: OriginHandle,
}

impl HeldKey {
    fn new(kind: Kind, resource: OriginHandle) -> Self {
        Self {
            kind_order: kind_rank(kind),
            kind,
            resource,
        }
    }
}

impl Ord for HeldKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.kind_order
            .cmp(&other.kind_order)
            .then_with(|| self.resource.cmp(&other.resource))
    }
}

impl PartialOrd for HeldKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FieldEntry {
    root: Option<usize>,
    key: OriginHandle,
    target: OriginHandle,
    seq: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Occupancy {
    KnownEmpty,
    KnownFull,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct OriginMeta {
    key: OriginHandle,
    task_pool: Option<OriginHandle>,
    occupancy: Option<Occupancy>,
}

/// Keep all tables sorted by key so lookups are O(log N) and CFG merges are O(N + M).
/// Monotonic SSA inserts append in O(1); rare out-of-order inserts shift via slice rotate.
#[inline]
fn insert_sorted<T>(entries: &mut Vec<T>, position: usize, item: T) {
    entries.push(item);
    entries[position..].rotate_right(1);
}

#[derive(Clone, Default, PartialEq, Eq)]
struct State {
    live: Vec<(PlaceId, HeldKey)>,
    origins: Vec<(PlaceId, OriginHandle)>,
    fields: Vec<FieldEntry>,
    origin_meta: Vec<OriginMeta>,
}

impl State {
    fn clear(&mut self) {
        self.live.clear();
        self.origins.clear();
        self.fields.clear();
        self.origin_meta.clear();
    }

    fn copy_from(&mut self, source: &Self) {
        self.live.clear();
        self.live.extend_from_slice(&source.live);
        self.origins.clear();
        self.origins.extend_from_slice(&source.origins);
        self.fields.clear();
        self.fields.extend_from_slice(&source.fields);
        self.origin_meta.clear();
        self.origin_meta.extend_from_slice(&source.origin_meta);
    }

    fn trim_oversized(&mut self, limit: usize) {
        self.clear();
        if self.live.capacity() > limit {
            self.live = Vec::new();
        }
        if self.origins.capacity() > limit {
            self.origins = Vec::new();
        }
        if self.fields.capacity() > limit {
            self.fields = Vec::new();
        }
        if self.origin_meta.capacity() > limit {
            self.origin_meta = Vec::new();
        }
    }
    fn push_tokens(&mut self, place: PlaceId, kinds: &[Kind], resource: OriginHandle) {
        for &kind in kinds {
            let entry = (place, HeldKey::new(kind, resource));
            match self.live.binary_search(&entry) {
                Ok(_) => {}
                Err(position) => {
                    if position == self.live.len() {
                        self.live.push(entry);
                    } else {
                        insert_sorted(&mut self.live, position, entry);
                    }
                }
            }
        }
    }

    fn set_occupancy(&mut self, pool: &OriginArena, path: OriginHandle, next: Occupancy) {
        if !pool.must_equal(path) {
            return;
        }
        match self
            .origin_meta
            .binary_search_by_key(&path, |entry| entry.key)
        {
            Ok(index) => self.origin_meta[index].occupancy = Some(next),
            Err(position) => {
                let entry = OriginMeta {
                    key: path,
                    task_pool: None,
                    occupancy: Some(next),
                };
                if position == self.origin_meta.len() {
                    self.origin_meta.push(entry);
                } else {
                    insert_sorted(&mut self.origin_meta, position, entry);
                }
            }
        }
    }

    fn get_occupancy(&self, pool: &OriginArena, path: OriginHandle) -> Occupancy {
        if !pool.must_equal(path) {
            return Occupancy::Unknown;
        }
        self.origin_meta
            .binary_search_by_key(&path, |entry| entry.key)
            .ok()
            .and_then(|index| self.origin_meta[index].occupancy)
            .unwrap_or(Occupancy::Unknown)
    }

    fn degrade_occupancy_for(&mut self, pool: &OriginArena, path: OriginHandle) {
        if self.origin_meta.is_empty() {
            return;
        }
        let target_root = pool.root_of(path);
        for entry in &mut self.origin_meta {
            if entry.occupancy.is_some()
                && (target_root.is_none() || pool.root_of(entry.key) == target_root)
            {
                entry.occupancy = Some(Occupancy::Unknown);
            }
        }
    }

    fn bind_field(&mut self, pool: &mut OriginArena, key: OriginHandle, origin: OriginHandle) {
        let root = pool.root_of(key);
        let seq = pool.next_seq();
        match self
            .fields
            .binary_search_by_key(&(root, key), |entry| (entry.root, entry.key))
        {
            Ok(index) => {
                self.fields[index].target = origin;
                self.fields[index].seq = seq;
            }
            Err(position) => {
                let entry = FieldEntry {
                    root,
                    key,
                    target: origin,
                    seq,
                };
                if position == self.fields.len() {
                    self.fields.push(entry);
                } else {
                    insert_sorted(&mut self.fields, position, entry);
                }
            }
        }
    }

    fn bind_task_pool(&mut self, task: OriginHandle, task_pool: OriginHandle) {
        match self
            .origin_meta
            .binary_search_by_key(&task, |entry| entry.key)
        {
            Ok(index) => self.origin_meta[index].task_pool = Some(task_pool),
            Err(position) => {
                let entry = OriginMeta {
                    key: task,
                    task_pool: Some(task_pool),
                    occupancy: None,
                };
                if position == self.origin_meta.len() {
                    self.origin_meta.push(entry);
                } else {
                    insert_sorted(&mut self.origin_meta, position, entry);
                }
            }
        }
    }

    fn lookup_task_pool(&self, task: OriginHandle) -> Option<OriginHandle> {
        self.origin_meta
            .binary_search_by_key(&task, |entry| entry.key)
            .ok()
            .and_then(|index| self.origin_meta[index].task_pool)
    }

    fn resolve_field(&self, pool: &mut OriginArena, mut path: OriginHandle) -> OriginHandle {
        if self.fields.is_empty() {
            return path;
        }
        // Record initializers capture their inputs before the owned record moves.
        // Preserve reverse binding order (`seq` strictly descending) across chained rules.
        let mut last_seq = u32::MAX;
        loop {
            let path_root = pool.root_of(path);
            let start = self.fields.partition_point(|entry| entry.root < path_root);
            let mut best: Option<&FieldEntry> = None;
            let path_segments = pool.segments(path);
            for entry in &self.fields[start..] {
                if entry.root != path_root {
                    break;
                }
                if entry.seq >= last_seq {
                    continue;
                }
                if let Some(current) = best
                    && entry.seq <= current.seq
                {
                    continue;
                }
                if path_segments.starts_with(pool.segments(entry.key)) {
                    best = Some(entry);
                }
            }
            let Some(matched) = best else {
                break;
            };
            last_seq = matched.seq;
            let prefix_len = pool.segments(matched.key).len();
            if prefix_len == path_segments.len() {
                path = matched.target;
            } else {
                let mut resolved = pool.materialize(matched.target);
                resolved
                    .path
                    .extend_from_slice(&pool.segments(path)[prefix_len..]);
                path = pool.intern(resolved);
            }
        }
        path
    }

    fn origin(&self, place: PlaceId) -> Option<OriginHandle> {
        self.origins
            .binary_search_by_key(&place, |(id, _)| *id)
            .ok()
            .map(|index| self.origins[index].1)
    }

    fn bind(&mut self, place: PlaceId, origin: OriginHandle) {
        if self.origins.is_empty()
            || matches!(self.origins.last(), Some(&(last_place, _)) if last_place < place)
        {
            self.origins.push((place, origin));
            return;
        }
        match self.origins.binary_search_by_key(&place, |(id, _)| *id) {
            Ok(index) => self.origins[index].1 = origin,
            Err(position) => insert_sorted(&mut self.origins, position, (place, origin)),
        }
    }

    fn join(&mut self, pool: &OriginArena, scratch: &mut Self, other: &Self) -> bool {
        let mut changed = false;

        // Origins: keep entries unique to either side; widen mismatches to Unknown.
        scratch.origins.clear();
        scratch
            .origins
            .reserve(self.origins.len() + other.origins.len());
        let (mut left_index, mut right_index) = (0usize, 0usize);
        while left_index < self.origins.len() && right_index < other.origins.len() {
            let (left_place, left_origin) = self.origins[left_index];
            let (right_place, right_origin) = other.origins[right_index];
            match left_place.cmp(&right_place) {
                std::cmp::Ordering::Less => {
                    scratch.origins.push((left_place, left_origin));
                    left_index += 1;
                }
                std::cmp::Ordering::Greater => {
                    scratch.origins.push((right_place, right_origin));
                    changed = true;
                    right_index += 1;
                }
                std::cmp::Ordering::Equal => {
                    let merged = if pool.has_root(left_origin) && left_origin != right_origin {
                        changed = true;
                        OriginHandle::Unknown
                    } else {
                        left_origin
                    };
                    scratch.origins.push((left_place, merged));
                    left_index += 1;
                    right_index += 1;
                }
            }
        }
        scratch
            .origins
            .extend_from_slice(&self.origins[left_index..]);
        if right_index < other.origins.len() {
            scratch
                .origins
                .extend_from_slice(&other.origins[right_index..]);
            changed = true;
        }
        std::mem::swap(&mut self.origins, &mut scratch.origins);

        // Fields: missing in either side or differing target widens to Unknown.
        if !self.fields.is_empty() || !other.fields.is_empty() {
            scratch.fields.clear();
            scratch
                .fields
                .reserve(self.fields.len() + other.fields.len());
            let (mut left_index, mut right_index) = (0usize, 0usize);
            while left_index < self.fields.len() && right_index < other.fields.len() {
                let left = self.fields[left_index];
                let right = other.fields[right_index];
                match (left.root, left.key).cmp(&(right.root, right.key)) {
                    std::cmp::Ordering::Less => {
                        let target = if pool.has_root(left.target) {
                            changed = true;
                            OriginHandle::Unknown
                        } else {
                            left.target
                        };
                        scratch.fields.push(FieldEntry { target, ..left });
                        left_index += 1;
                    }
                    std::cmp::Ordering::Greater => {
                        scratch.fields.push(FieldEntry {
                            target: OriginHandle::Unknown,
                            ..right
                        });
                        changed = true;
                        right_index += 1;
                    }
                    std::cmp::Ordering::Equal => {
                        let target = if pool.has_root(left.target) && left.target != right.target {
                            changed = true;
                            OriginHandle::Unknown
                        } else {
                            left.target
                        };
                        scratch.fields.push(FieldEntry { target, ..left });
                        left_index += 1;
                        right_index += 1;
                    }
                }
            }
            for &left in &self.fields[left_index..] {
                let target = if pool.has_root(left.target) {
                    changed = true;
                    OriginHandle::Unknown
                } else {
                    left.target
                };
                scratch.fields.push(FieldEntry { target, ..left });
            }
            if right_index < other.fields.len() {
                for &right in &other.fields[right_index..] {
                    scratch.fields.push(FieldEntry {
                        target: OriginHandle::Unknown,
                        ..right
                    });
                }
                changed = true;
            }
            std::mem::swap(&mut self.fields, &mut scratch.fields);
        }

        // Task pools and channel occupancy: missing on either side or differing values widen to Unknown.
        if !self.origin_meta.is_empty() || !other.origin_meta.is_empty() {
            let merge_task_pool = |left: Option<OriginHandle>,
                                   right: Option<OriginHandle>,
                                   changed: &mut bool| match (
                left, right,
            ) {
                (Some(left_pool), Some(right_pool)) => {
                    if pool.has_root(left_pool) && left_pool != right_pool {
                        *changed = true;
                        Some(OriginHandle::Unknown)
                    } else {
                        Some(left_pool)
                    }
                }
                (Some(left_pool), None) => {
                    if pool.has_root(left_pool) {
                        *changed = true;
                        Some(OriginHandle::Unknown)
                    } else {
                        Some(left_pool)
                    }
                }
                (None, Some(_)) => {
                    *changed = true;
                    Some(OriginHandle::Unknown)
                }
                (None, None) => None,
            };
            let merge_occupancy =
                |left: Option<Occupancy>, right: Option<Occupancy>, changed: &mut bool| match (
                    left, right,
                ) {
                    (Some(left_occ), Some(right_occ)) => {
                        if left_occ != Occupancy::Unknown && left_occ != right_occ {
                            *changed = true;
                            Some(Occupancy::Unknown)
                        } else {
                            Some(left_occ)
                        }
                    }
                    (Some(left_occ), None) => {
                        if left_occ != Occupancy::Unknown {
                            *changed = true;
                            Some(Occupancy::Unknown)
                        } else {
                            Some(left_occ)
                        }
                    }
                    (None, Some(_)) => {
                        *changed = true;
                        Some(Occupancy::Unknown)
                    }
                    (None, None) => None,
                };

            scratch.origin_meta.clear();
            scratch
                .origin_meta
                .reserve(self.origin_meta.len() + other.origin_meta.len());
            let (mut left_index, mut right_index) = (0usize, 0usize);
            while left_index < self.origin_meta.len() && right_index < other.origin_meta.len() {
                let left = self.origin_meta[left_index];
                let right = other.origin_meta[right_index];
                match left.key.cmp(&right.key) {
                    std::cmp::Ordering::Less => {
                        scratch.origin_meta.push(OriginMeta {
                            key: left.key,
                            task_pool: merge_task_pool(left.task_pool, None, &mut changed),
                            occupancy: merge_occupancy(left.occupancy, None, &mut changed),
                        });
                        left_index += 1;
                    }
                    std::cmp::Ordering::Greater => {
                        scratch.origin_meta.push(OriginMeta {
                            key: right.key,
                            task_pool: merge_task_pool(None, right.task_pool, &mut changed),
                            occupancy: merge_occupancy(None, right.occupancy, &mut changed),
                        });
                        right_index += 1;
                    }
                    std::cmp::Ordering::Equal => {
                        scratch.origin_meta.push(OriginMeta {
                            key: left.key,
                            task_pool: merge_task_pool(
                                left.task_pool,
                                right.task_pool,
                                &mut changed,
                            ),
                            occupancy: merge_occupancy(
                                left.occupancy,
                                right.occupancy,
                                &mut changed,
                            ),
                        });
                        left_index += 1;
                        right_index += 1;
                    }
                }
            }
            for &left in &self.origin_meta[left_index..] {
                scratch.origin_meta.push(OriginMeta {
                    key: left.key,
                    task_pool: merge_task_pool(left.task_pool, None, &mut changed),
                    occupancy: merge_occupancy(left.occupancy, None, &mut changed),
                });
            }
            for &right in &other.origin_meta[right_index..] {
                scratch.origin_meta.push(OriginMeta {
                    key: right.key,
                    task_pool: merge_task_pool(None, right.task_pool, &mut changed),
                    occupancy: merge_occupancy(None, right.occupancy, &mut changed),
                });
            }
            std::mem::swap(&mut self.origin_meta, &mut scratch.origin_meta);
        }

        // Live tokens: union of sorted sets.
        if !other.live.is_empty() {
            scratch.live.clear();
            scratch.live.reserve(self.live.len() + other.live.len());
            let (mut left_index, mut right_index) = (0usize, 0usize);
            while left_index < self.live.len() && right_index < other.live.len() {
                let left = self.live[left_index];
                let right = other.live[right_index];
                match left.cmp(&right) {
                    std::cmp::Ordering::Less => {
                        scratch.live.push(left);
                        left_index += 1;
                    }
                    std::cmp::Ordering::Greater => {
                        scratch.live.push(right);
                        changed = true;
                        right_index += 1;
                    }
                    std::cmp::Ordering::Equal => {
                        scratch.live.push(left);
                        left_index += 1;
                        right_index += 1;
                    }
                }
            }
            scratch.live.extend_from_slice(&self.live[left_index..]);
            if right_index < other.live.len() {
                scratch.live.extend_from_slice(&other.live[right_index..]);
                changed = true;
            }
            std::mem::swap(&mut self.live, &mut scratch.live);
        }

        changed
    }

    fn consume<F: Fn(BoundaryMachineId) -> Option<TokenCall>>(
        &mut self,
        analysis: &Analysis<'_, F>,
        machine: &TerminalMachine,
        argument: &StructuralArgument,
    ) {
        if argument.access != StructuralAccess::Owned || self.live.is_empty() {
            return;
        }
        if argument.path.is_empty() {
            self.live.retain(|(place, _)| *place != argument.place);
            return;
        }
        let moved_kinds = machine
            .structural_place_type(argument.place)
            .and_then(|root| {
                crate::runtime_structural_path_tip(
                    analysis.module.types.structural_types.iter(),
                    root,
                    &argument.path,
                )
            })
            .map_or(&[][..], |ty| analysis.token_kinds(ty.id));
        if !moved_kinds.is_empty() {
            self.live.retain(|(place, held)| {
                *place != argument.place || !moved_kinds.contains(&held.kind)
            });
        }
    }

    fn snapshot(
        &self,
        pool: &OriginArena,
        machine: MachineId,
        operation: OperationId,
        action: Action,
    ) -> Snapshot {
        Snapshot {
            machine,
            operation,
            action,
            live: self
                .live
                .iter()
                .map(|(_, held)| Held {
                    kind: held.kind,
                    resource: pool.materialize(held.resource),
                })
                .collect(),
            spawned: false,
        }
    }
}

/// Reusable per-machine arena for linear synchronization token flow.
/// Keeps `OriginArena`, per-block entry states, work/edge states, worklist, and
/// call-argument buffers warm across machines via `MachineSemanticArena`.
struct SyncLinearArena {
    pool: OriginArena,
    join_scratch: State,
    work_state: State,
    outgoing_state: State,
    entries: Vec<State>,
    entry_seen: arena::EpochMarks,
    pending: Vec<usize>,
    actual_keys: Vec<OriginHandle>,
    visited_token_free: arena::EpochMarks,
}

impl Default for SyncLinearArena {
    fn default() -> Self {
        Self {
            pool: OriginArena::default(),
            join_scratch: State::default(),
            work_state: State::default(),
            outgoing_state: State::default(),
            entries: Vec::new(),
            entry_seen: arena::EpochMarks::new(0),
            pending: Vec::new(),
            actual_keys: Vec::new(),
            visited_token_free: arena::EpochMarks::new(0),
        }
    }
}

const SYNC_LINEAR_ENTRY_RETENTION_LIMIT: usize = 512;
const SYNC_LINEAR_STATE_RETENTION_LIMIT: usize = 2_048;

impl crate::machine_arena::ReusableArena for SyncLinearArena {
    fn reset(&mut self) {
        self.pool.reset();
        self.join_scratch.clear();
        self.work_state.clear();
        self.outgoing_state.clear();
        self.pending.clear();
        self.actual_keys.clear();
    }

    fn trim_oversized(&mut self) {
        self.reset();
        if self.pool.extended.capacity() > SYNC_LINEAR_STATE_RETENTION_LIMIT {
            self.pool.extended = Vec::new();
        }
        self.join_scratch
            .trim_oversized(SYNC_LINEAR_STATE_RETENTION_LIMIT);
        self.work_state
            .trim_oversized(SYNC_LINEAR_STATE_RETENTION_LIMIT);
        self.outgoing_state
            .trim_oversized(SYNC_LINEAR_STATE_RETENTION_LIMIT);
        if self.entries.len() > SYNC_LINEAR_ENTRY_RETENTION_LIMIT {
            self.entries.truncate(SYNC_LINEAR_ENTRY_RETENTION_LIMIT);
            self.entries.shrink_to_fit();
        }
        for entry_state in &mut self.entries {
            entry_state.trim_oversized(SYNC_LINEAR_STATE_RETENTION_LIMIT);
        }
        if self.pending.capacity() > SYNC_LINEAR_STATE_RETENTION_LIMIT {
            self.pending = Vec::new();
        }
        if self.actual_keys.capacity() > SYNC_LINEAR_STATE_RETENTION_LIMIT {
            self.actual_keys = Vec::new();
        }
        if self.entry_seen.len() > SYNC_LINEAR_ENTRY_RETENTION_LIMIT {
            self.entry_seen = arena::EpochMarks::new(0);
        }
        if self.visited_token_free.len() > SYNC_LINEAR_ENTRY_RETENTION_LIMIT {
            self.visited_token_free = arena::EpochMarks::new(0);
        }
    }
}

thread_local! {
    static SYNC_LINEAR_POOL: std::cell::RefCell<Vec<SyncLinearArena>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = SYNC_LINEAR_POOL.try_with(|pool| {
        if let Ok(mut entries) = pool.try_borrow_mut() {
            *entries = Vec::new();
        }
    });
}

type CallbackProgram<'a> = (
    crate::callable_values::CallableValueProgram<'a>,
    Option<terminal_psi::execution::callable_reach::ReachableCallableInvocations>,
);

struct MachineFlowMeta {
    summary: Option<TokenSummary>,
    offset: usize,
    core_op: Option<CoreOperation>,
}

#[derive(Clone, Copy)]
struct TypeSlotMeta {
    token_kinds: &'static [Kind],
    carries_token: bool,
    is_task: bool,
}

struct Analysis<'a, F> {
    slots: MachineSlots,
    module: &'a TerminalModule,
    entry: Option<MachineId>,
    resolve: F,
    machines: Vec<MachineFlowMeta>,
    task_offset: usize,
    callable_values: std::cell::OnceCell<Option<CallbackProgram<'a>>>,
    type_slots: Vec<TypeSlotMeta>,
    token_free_module: bool, // True when zero token types, task types, core sync ops, or owned-activation boundaries exist.
}

impl<F: Fn(BoundaryMachineId) -> Option<TokenCall>> Analysis<'_, F> {
    #[inline]
    fn type_slot(&self, identity: StructuralTypeId) -> Option<usize> {
        type_position(&self.module.types.structural_types, identity)
    }

    #[inline]
    fn token_kinds(&self, identity: StructuralTypeId) -> &'static [Kind] {
        self.type_slot(identity)
            .map_or(&[], |slot| self.type_slots[slot].token_kinds)
    }

    #[inline]
    fn carries_token(&self, identity: StructuralTypeId) -> bool {
        // Unknown structural types conservatively report carrying a token (fail closed).
        if let Some(slot) = self.type_slot(identity) {
            self.type_slots[slot].carries_token
        } else {
            true
        }
    }

    #[inline]
    fn is_task_type(&self, identity: StructuralTypeId) -> bool {
        self.type_slot(identity)
            .is_some_and(|slot| self.type_slots[slot].is_task)
    }

    #[inline]
    fn core_operation(&self, machine_id: MachineId) -> Option<CoreOperation> {
        self.slots
            .slot(machine_id)
            .and_then(|slot| self.machines[slot].core_op)
    }

    fn task_completion_root(&self, worker: MachineId) -> Option<PlacePath> {
        self.slots
            .slot(worker)
            .map(|slot| root(self.task_offset + slot))
    }

    fn is_task_completion_root(&self, path: &PlacePath) -> bool {
        path.root.is_some_and(|index| index >= self.task_offset)
    }

    fn substitute_path(
        pool: &mut OriginArena,
        state: &State,
        summary_inputs: usize,
        actuals: &[PlacePath],
        imported: bool,
        resource: &PlacePath,
    ) -> PlacePath {
        let Some(index) = resource.root else {
            return unknown();
        };
        if index >= summary_inputs {
            return if imported {
                unknown()
            } else {
                resource.clone()
            };
        }
        let Some(actual) = actuals.get(index) else {
            return unknown();
        };
        let mut path = actual.clone();
        // Foreign field IDs are local to the producer. Widen a projected
        // argument to its caller root unless the path is portable.
        if !imported
            || resource.path.iter().all(|segment| {
                matches!(
                    segment,
                    terminal_psi::ResolvedStructuralPathSegment::FixedIndex(_)
                )
            })
        {
            path.path.extend_from_slice(&resource.path);
        }
        let key = pool.intern(path);
        let resolved = state.resolve_field(pool, key);
        pool.materialize(resolved)
    }

    fn resolve_capacity_target(
        &self,
        pool: &mut OriginArena,
        state: &State,
        caller_inputs: usize,
        mapped: PlacePath,
    ) -> PlacePath {
        let mapped_key = pool.intern(mapped.clone());
        if let Some(task_pool) = state.lookup_task_pool(mapped_key) {
            pool.materialize(task_pool)
        } else if mapped.root.is_some_and(|index| index < caller_inputs) {
            mapped
        } else if self.is_task_completion_root(&mapped) {
            unknown()
        } else {
            mapped
        }
    }

    fn project(
        &self,
        pool: &mut OriginArena,
        machine_slot: usize,
        machine: &TerminalMachine,
        state: &State,
        place: PlaceId,
        path: &[StructuralPathSegment],
    ) -> OriginHandle {
        let bound_origin = state.origin(place);
        let mut origin = bound_origin.unwrap_or_else(|| {
            OriginHandle::Root(self.machines[machine_slot].offset + place.get() as usize)
        });
        if !path.is_empty() {
            let Some(identity) = machine.structural_place_type(place) else {
                return OriginHandle::Unknown;
            };
            // Both halves of a one-shot or channel borrow the same Slot.
            // Their field positions describe ownership, not separate resources.
            if matches!(
                owner(self.module, identity),
                Some("toolchain::Completion" | "toolchain::Channel")
            ) {
                return origin;
            }
            let Ok(segments) = crate::resolved_structural_path(
                self.module.types.structural_types.iter(),
                identity,
                path,
            ) else {
                return OriginHandle::Unknown;
            };
            if segments.contains(&terminal_psi::ResolvedStructuralPathSegment::Referent)
                && bound_origin.is_none()
            {
                return OriginHandle::Unknown;
            }
            let mut materialized = None;
            for segment in segments {
                if segment != terminal_psi::ResolvedStructuralPathSegment::Referent {
                    materialized
                        .get_or_insert_with(|| pool.materialize(origin))
                        .path
                        .push(segment);
                }
            }
            if let Some(extended) = materialized {
                origin = pool.intern(extended);
            }
        }
        state.resolve_field(pool, origin)
    }

    fn arguments_keys_into(
        &self,
        pool: &mut OriginArena,
        machine_slot: usize,
        machine: &TerminalMachine,
        state: &State,
        arguments: &[StructuralArgument],
        out: &mut Vec<OriginHandle>,
    ) {
        out.clear();
        out.reserve(arguments.len());
        for argument in arguments {
            out.push(self.project(
                pool,
                machine_slot,
                machine,
                state,
                argument.place,
                &argument.path,
            ));
        }
    }

    fn materialize_keys(&self, pool: &OriginArena, keys: &[OriginHandle]) -> Vec<PlacePath> {
        keys.iter().map(|&key| pool.materialize(key)).collect()
    }

    fn callback(
        &self,
        machine: &TerminalMachine,
        operation: &terminal_psi::Operation,
    ) -> Option<MachineId> {
        let call = operation.kind.callable_invocation()?;
        let body = crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(
            self.module,
            machine,
        );
        let mut selection = None;
        'find_sel: for block_slot in 0..body.len() {
            for op_index in 0..body.block_op_count(block_slot) {
                if let Some((_, row)) = body.slab_op_row(block_slot, op_index)
                    && row.result_kind != 1
                {
                    continue;
                }
                let candidate = body.op_at(block_slot, op_index);
                if candidate
                    .result
                    .as_scalar()
                    .is_some_and(|value| value.id == call.callee)
                {
                    selection = Some(candidate);
                    break 'find_sel;
                }
            }
        }
        let selection = selection?;
        let OperationKind::SelectMachine { descriptor } = selection.kind else {
            return None;
        };
        let selected = self.module.execution.callables.descriptor(descriptor)?;
        (selected.contract == call.contract).then_some(selected.machine)
    }

    fn callbacks(
        &self,
        machine: &TerminalMachine,
        operation: &terminal_psi::Operation,
    ) -> Option<Vec<MachineId>> {
        if let Some(callback) = self.callback(machine, operation) {
            return Some(vec![callback]);
        }
        let call = operation.kind.callable_invocation()?;
        let (program, reachable) = self
            .callable_values
            .get_or_init(|| {
                let implementations: Vec<_> = self
                    .module
                    .interfaces
                    .boundary_machines
                    .iter()
                    .filter_map(|boundary| {
                        let machine = match (self.resolve)(boundary.id) {
                            Some(TokenCall::Local(machine)) => machine,
                            Some(TokenCall::PendingProvider) => {
                                let bodies =
                                    crate::descriptor_results::selected_checked_provider_bodies(
                                        self.module,
                                        boundary,
                                    )?;
                                match bodies.as_slice() {
                                    [machine] => *machine,
                                    [] | [_, _, ..] => return None,
                                }
                            }
                            Some(TokenCall::Imported(_) | TokenCall::UnresolvedImport) | None => {
                                return None;
                            }
                        };
                        Some(crate::callable_values::CallableBoundaryImplementation {
                            boundary: boundary.id,
                            machine,
                        })
                    })
                    .collect();
                let program = if implementations.is_empty() {
                    crate::callable_values::terminal_callable_values(self.module).ok()?
                } else {
                    crate::callable_values::terminal_callable_values_with_boundary_implementations(
                        self.module,
                        &implementations,
                    )
                    .ok()?
                };
                let reachable = self.entry.and_then(|entry_id| {
                    crate::callable_values::reachable_callable_invocations(&program, [entry_id])
                        .ok()
                });
                Some((program, reachable))
            })
            .as_ref()?;
        let descriptors =
            program
                .closed_descriptors(machine.id, call.callee, call.contract)
                .or_else(|| {
                    // Interrupt registrations introduce roots outside the entry call graph.
                    if !self
                        .module
                        .interfaces
                        .installed_interrupt_registrations
                        .is_empty()
                    {
                        return None;
                    }
                    let summary = reachable.as_ref()?;
                    let reached = program
                        .checked_operation(summary, machine.id, operation.id)
                        .ok()??;
                    if !reached.targets_are_resolved() {
                        return None;
                    }
                    match &reached.target {
                    terminal_psi::execution::callable_reach::ReachedCallableTarget::Callable(
                        values,
                    ) => Some(values.descriptors.clone()),
                    terminal_psi::execution::callable_reach::ReachedCallableTarget::Declaration(_)
                    | terminal_psi::execution::callable_reach::ReachedCallableTarget::Opaque => {
                        None
                    }
                }
                })?;
        let mut machines = Vec::with_capacity(descriptors.len());
        for descriptor in descriptors {
            let selected = self.module.execution.callables.descriptor(descriptor)?;
            if selected.contract != call.contract {
                return None;
            }
            if !machines.contains(&selected.machine) {
                machines.push(selected.machine);
            }
        }
        (!machines.is_empty()).then_some(machines)
    }

    fn reaches_wait_wake(&self, reach: &[semantic_vocabulary::ServiceId]) -> bool {
        for service_id in reach {
            let Some(service) = self.module.service(*service_id) else {
                return true;
            };
            if self.module.is_core_wait_wake_service(service) {
                return true;
            }
            for parent in &service.parents {
                let Some(row) = self.module.service(*parent) else {
                    return true;
                };
                if self.module.is_core_wait_wake_service(row) {
                    return true;
                }
            }
        }
        false
    }

    fn pure_callback_contract(
        &self,
        contract_id: semantic_vocabulary::CallableContractId,
        caller_holds_tokens: bool,
    ) -> bool {
        let Some(contract) = self.module.execution.callables.contract(contract_id) else {
            return false;
        };
        let envelope = &contract.envelope;
        let proof = &contract.proof;
        let has_no_wait_wake = |reach: &[semantic_vocabulary::ServiceId]| {
            reach.iter().all(|service_id| {
                self.module.service(*service_id).is_some_and(|service| {
                    !self.module.is_core_wait_wake_service(service)
                        && service.parents.iter().all(|parent| {
                            self.module
                                .service(*parent)
                                .is_some_and(|row| !self.module.is_core_wait_wake_service(row))
                        })
                })
            })
        };
        let services_allowed = if caller_holds_tokens {
            envelope.service_reach.is_empty()
                && envelope.invocations.is_empty()
                && proof.published_service_ceiling.is_empty()
                && proof.published_synchronous_entries.is_empty()
                && proof.termination_premises.is_empty()
                && proof
                    .crash_routes
                    .iter()
                    .all(|route| route.cause != CrashCause::Trap)
        } else {
            has_no_wait_wake(&envelope.service_reach)
                && has_no_wait_wake(&proof.published_service_ceiling)
                && has_no_wait_wake(&proof.published_synchronous_entries)
        };
        // A pure callback contract guarantees termination, never blocks/suspends,
        // and neither accepts nor returns linear synchronization tokens. When the
        // caller holds live tokens, the contract must also reach or invoke no
        // services, carry no termination premises, and have no recoverable trap
        // crashes. When the caller holds no tokens, non-waiting services (never
        // `WaitWake`), trap crashes, and call-site-discharged termination
        // premises cannot affect caller token progress.
        !envelope.suspends
            && !envelope.blocks
            && !proof.published_may_suspend
            && !proof.published_may_block
            && matches!(
                envelope.termination,
                terminal_psi::TerminalCallableTermination::Terminates { .. }
            )
            && proof.termination == Termination::Terminates
            && services_allowed
            && contract
                .structural_parameters
                .iter()
                .all(|param| !carries_token(self.module, param.structural_type))
            && !matches!(
                &contract.proof_result,
                terminal_psi::TerminalMachineResult::Structural(result)
                    if carries_token(self.module, result.structural_type)
            )
    }

    fn body_token_free(&self, machine: &TerminalMachine) -> TokenSummary {
        let mut summary = TokenSummary {
            inputs: machine.structural_parameters.len(),
            ..Default::default()
        };
        let mut arena = crate::machine_arena::MachineSemanticArena::acquire(&SYNC_LINEAR_POOL);
        let SyncLinearArena {
            visited_token_free,
            pending,
            ..
        } = &mut *arena;
        let body = crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(
            self.module,
            machine,
        );
        visited_token_free.clear_and_resize(body.len());
        let entry = body.block_slot(machine.entry).expect("checked entry");
        visited_token_free.mark(entry as u32);
        let dominators = (machine.termination == Termination::NoGuarantee
            && machine.ranked_scc.is_none())
        .then(|| crate::control_graph::dominators_body(machine, body));
        pending.push(entry);
        while let Some(slot) = pending.pop() {
            let block = body.block_at(slot);
            let mut at = location_body(body);
            for operation in &block.operations {
                at = operation.id;
                if let Some(call) = operation.declared_invocation() {
                    self.call_token_free(&mut summary, machine.id, at, call.callee);
                } else if let Some(call) = operation.kind.callable_invocation() {
                    if let Some(callbacks) = self.callbacks(machine, operation) {
                        for callback in callbacks {
                            let first = summary.sites.len();
                            self.call_token_free(
                                &mut summary,
                                machine.id,
                                at,
                                Target::Machine(callback),
                            );
                            for site in &mut summary.sites[first..] {
                                if let Action::Wait(wait) = &site.action {
                                    site.action = Action::Callback(wait.clone());
                                }
                            }
                        }
                    } else if self.pure_callback_contract(call.contract, false) {
                        // Verified pure callback contract cannot wait, block,
                        // suspend, crash recoverably, or touch sync tokens.
                    } else {
                        summary.sites.push(Snapshot {
                            machine: machine.id,
                            operation: at,
                            live: Vec::new(),
                            action: Action::Unknown,
                            spawned: false,
                        });
                    }
                } else if matches!(operation.kind, OperationKind::TrappingInteger { .. }) {
                    summary.sites.push(Snapshot {
                        machine: machine.id,
                        operation: at,
                        live: Vec::new(),
                        action: Action::Crash,
                        spawned: false,
                    });
                }
                if operation.suspension_crossing.is_some() {
                    summary.sites.push(Snapshot {
                        machine: machine.id,
                        operation: at,
                        live: Vec::new(),
                        action: Action::Suspend,
                        spawned: false,
                    });
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation() {
                self.call_token_free(&mut summary, machine.id, at, call.callee);
            }
            if let Terminator::Crash { cause, .. } = block.terminator {
                summary.sites.push(Snapshot {
                    machine: machine.id,
                    operation: at,
                    live: Vec::new(),
                    action: match cause {
                        CrashCause::Trap => Action::Crash,
                        CrashCause::Abort => Action::Abort,
                    },
                    spawned: false,
                });
            }
            let cleanup =
                |summary: &mut TokenSummary,
                 actions: &[terminal_psi::TerminalAffineCleanupAction]| {
                    for action in actions {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) =
                            action
                        {
                            self.call_token_free(
                                summary,
                                machine.id,
                                at,
                                Target::Machine(invocation.cleanup_machine),
                            );
                        }
                    }
                };
            if let Terminator::Return {
                cleanup_actions, ..
            }
            | Terminator::ReturnUnit {
                cleanup_actions, ..
            }
            | Terminator::ReturnStructural {
                cleanup_actions, ..
            } = &block.terminator
            {
                cleanup(&mut summary, cleanup_actions);
            }
            for edge in crate::control_graph::forwarded_bindings(&block) {
                let target = edge.target;
                cleanup(&mut summary, edge.cleanup_actions);
                let next = body.block_slot(target).expect("checked successor");
                if dominators
                    .as_ref()
                    .is_some_and(|tree| tree.dominates(target, block.id))
                {
                    summary.sites.push(Snapshot {
                        machine: machine.id,
                        operation: at,
                        live: Vec::new(),
                        action: Action::BackEdge,
                        spawned: false,
                    });
                }
                if !visited_token_free.is_marked(next as u32) {
                    visited_token_free.mark(next as u32);
                    pending.push(next);
                }
            }
        }
        summary
    }

    fn call_token_free(
        &self,
        output: &mut TokenSummary,
        machine: MachineId,
        operation: OperationId,
        target: Target,
    ) {
        let selection = match target {
            Target::Machine(callee) => Some(TokenCall::Local(callee)),
            Target::Boundary(slot) => (self.resolve)(slot),
        };
        let imported = matches!(selection, Some(TokenCall::Imported(_)));
        let summary = match &selection {
            Some(TokenCall::Imported(summary)) => summary.as_ref(),
            Some(TokenCall::Local(callee)) => {
                let Some(summary) = self
                    .slots
                    .slot(*callee)
                    .and_then(|slot| self.machines[slot].summary.as_ref())
                else {
                    let action = match self.module.machine(*callee) {
                        Some(body)
                            if body.termination == Termination::Terminates
                                || body.ranked_scc.is_some() =>
                        {
                            Action::Ranked
                        }
                        Some(_) => Action::BackEdge,
                        None => Action::Unknown,
                    };
                    output.sites.push(Snapshot {
                        machine,
                        operation,
                        live: Vec::new(),
                        action,
                        spawned: false,
                    });
                    return;
                };
                summary
            }
            Some(TokenCall::UnresolvedImport) => {
                output.sites.push(Snapshot {
                    machine,
                    operation,
                    live: Vec::new(),
                    action: Action::MissingImport,
                    spawned: false,
                });
                return;
            }
            Some(TokenCall::PendingProvider) | None => {
                let Target::Boundary(slot) = target else {
                    unreachable!()
                };
                let Some(boundary) = self.module.boundary_machine(slot) else {
                    output.sites.push(Snapshot {
                        machine,
                        operation,
                        live: Vec::new(),
                        action: Action::MissingImport,
                        spawned: false,
                    });
                    return;
                };
                let mut record = |action| {
                    output.sites.push(Snapshot {
                        machine,
                        operation,
                        live: Vec::new(),
                        action,
                        spawned: false,
                    });
                };
                if boundary
                    .crash_routes
                    .iter()
                    .any(|route| route.cause == CrashCause::Trap)
                {
                    record(Action::Crash);
                }
                if let Some(declaration) = &boundary.declaration {
                    if declaration.source.published_may_block {
                        let reaches_wait_wake = self
                            .reaches_wait_wake(&boundary.fixed_service_reach)
                            || self.reaches_wait_wake(&boundary.published_service_ceiling)
                            || boundary
                                .owning_service
                                .is_some_and(|service_id| self.reaches_wait_wake(&[service_id]));
                        if reaches_wait_wake {
                            record(Action::InternalWaitWake);
                        } else {
                            record(Action::Block);
                        }
                    }
                    if declaration.source.published_may_suspend {
                        record(Action::Suspend);
                    }
                }
                let Ok(bodies) = self.callees(slot) else {
                    record(Action::Unknown);
                    return;
                };
                for body in bodies {
                    self.call_token_free(output, machine, operation, Target::Machine(body));
                }
                return;
            }
        };
        if !summary.sites.is_empty() {
            for site in &summary.sites {
                let mut nested = site.clone();
                if imported {
                    nested.machine = machine;
                    nested.operation = operation;
                }
                if !output.sites.contains(&nested) {
                    output.sites.push(nested);
                }
            }
        }
        if !summary.handlers.is_empty() {
            output.handlers.push(unknown());
        }
    }
}

pub(super) fn collect(
    module: &TerminalModule,
    entry: Option<MachineId>,
    resolve: impl Fn(BoundaryMachineId) -> Option<TokenCall>,
    exporting: bool,
) -> TokenSummary {
    let mut result = TokenSummary::default();
    let has_tokens = module
        .types
        .structural_types
        .iter()
        .any(|ty| kind(module, ty.id).is_some());
    if !has_tokens
        && !exporting
        && module.interfaces.boundary_machines.is_empty()
        && module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
    {
        return result;
    }
    let mut offset = module
        .machines
        .iter()
        .map(|machine| machine.structural_parameters.len())
        .max()
        .unwrap_or(0);
    let machines: Vec<MachineFlowMeta> = module
        .machines
        .iter()
        .map(|machine| {
            let first = offset;
            offset += machine
                .structural_places
                .iter()
                .map(|place| place.id.get() as usize)
                .max()
                .unwrap_or(0)
                + 1;
            MachineFlowMeta {
                summary: None,
                offset: first,
                core_op: core_operation(module, machine),
            }
        })
        .collect();
    let task_offset = offset;
    let Ok(slots) = MachineSlots::new(module) else {
        if let Some(machine) = module.machines.first() {
            result.sites.push(Snapshot {
                machine: machine.id,
                operation: location_body(
                    crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(
                        module, machine,
                    ),
                ),
                action: Action::Unknown,
                live: Vec::new(),
                spawned: false,
            });
        }
        return result;
    };
    let catalog = &module.types.structural_types;
    let mut type_slots: Vec<TypeSlotMeta> = catalog
        .iter()
        .map(|row| {
            let kinds = token_kinds(module, row.id);
            TypeSlotMeta {
                token_kinds: kinds,
                carries_token: !kinds.is_empty(),
                is_task: is_task_type(module, row.id),
            }
        })
        .collect();
    let mut reverse_edges: Vec<Vec<usize>> = vec![Vec::new(); catalog.len()];
    let mut bfs_queue: Vec<usize> = type_slots
        .iter()
        .enumerate()
        .filter_map(|(slot, meta)| meta.carries_token.then_some(slot))
        .collect();
    for (slot, row) in catalog.iter().enumerate() {
        if let StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::ElementView { element, .. }
        | StructuralTypeShape::Reference {
            referent: element, ..
        } = row.shape
            && let Some(child_slot) = type_position(catalog, element)
        {
            reverse_edges[child_slot].push(slot);
        }
        for field in row.shape.fields() {
            if let Some(child) = field.field_type.as_structural().or(field.inline_carrier)
                && let Some(child_slot) = type_position(catalog, child)
            {
                reverse_edges[child_slot].push(slot);
            }
        }
    }
    while let Some(child_slot) = bfs_queue.pop() {
        for &parent_slot in &reverse_edges[child_slot] {
            if !type_slots[parent_slot].carries_token {
                type_slots[parent_slot].carries_token = true;
                bfs_queue.push(parent_slot);
            }
        }
    }
    let token_free_module = !type_slots
        .iter()
        .any(|meta| meta.carries_token || meta.is_task)
        && !machines.iter().any(|meta| meta.core_op.is_some())
        && !module.interfaces.boundary_machines.iter().any(|boundary| {
            task_boundary(module, boundary).is_some()
                || matches!(
                    boundary.declaration.as_ref().map(|decl| decl.execution),
                    Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(_))
                )
        });
    let mut analysis = Analysis {
        slots,
        module,
        entry,
        resolve,
        machines,
        task_offset,
        callable_values: std::cell::OnceCell::new(),
        type_slots,
        token_free_module,
    };
    if let Some(entry) = entry {
        analysis.build(entry);
        if let Some(summary) = analysis
            .slots
            .slot(entry)
            .and_then(|slot| analysis.machines[slot].summary.as_ref())
        {
            result = summary.clone();
        } else {
            result.sites.push(Snapshot {
                machine: entry,
                operation: OperationId::new(1).expect("nonzero"),
                action: Action::Unknown,
                live: Vec::new(),
                spawned: false,
            });
        }
    }
    for registration in &module.interfaces.installed_interrupt_registrations {
        let unresolved = || Snapshot {
            machine: registration.machine,
            operation: registration.operation,
            action: Action::Unknown,
            live: Vec::new(),
            spawned: false,
        };
        let Some(installer) = module
            .boundary_machine(registration.installer)
            .and_then(|boundary| boundary.declaration.as_ref())
        else {
            result.sites.push(unresolved());
            continue;
        };
        // An installation can be the only root. Bind all of its selected work
        // and callbacks, including when the module has no executable entry.
        for argument in &installer.method_arguments {
            if matches!(argument, terminal_psi::ClosedReachArgument::Machine { .. }) {
                if let Some(machine) = module
                    .machines
                    .iter()
                    .find(|body| argument.checked_body(module, body.id).is_some())
                {
                    analysis.append_root(machine, &mut result, false);
                } else {
                    result.sites.push(unresolved());
                }
            }
        }
        for callback in &registration.callbacks {
            if let Some(handler) = module
                .machines
                .iter()
                .find(|machine| machine.declaration.as_ref() == Some(&callback.body))
            {
                analysis.append_root(handler, &mut result, true);
            } else {
                result.sites.push(unresolved());
            }
        }
    }
    if !exporting {
        for site in &mut result.sites {
            if let Action::Wait(wait) | Action::Callback(wait) = &mut site.action
                && wait.role == ResourceRole::WorkerCapacity
                && analysis.is_task_completion_root(&wait.target)
            {
                wait.target = unknown();
            }
        }
    }
    result
}
