//! Propagate owned tokens along control edges. Bind symbolic input roots at
//! every call, including calls crossing a component installation.
use super::*;
use crate::module_analyses::MachineSlots;
use semantic_vocabulary::{CrashCause, PlaceId, StructuralTypeId, Termination};
use terminal_psi::{
    OperationKind, StructuralAccess, StructuralArgument, StructuralPathSegment,
    StructuralTypeShape, TargetMachineCallable as Target, TerminalMachine, Terminator,
};

#[inline]
fn type_position(
    types: &[terminal_psi::StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<usize> {
    if let Some(slot) = usize::try_from(id.get())
        .ok()
        .and_then(|value| value.checked_sub(1))
        && let Some(declaration) = types.get(slot)
        && declaration.id == id
        && (slot == 0 || types[slot - 1].id < id)
    {
        return Some(slot);
    }
    types.iter().position(|declaration| declaration.id == id)
}

fn location(machine: &TerminalMachine) -> OperationId {
    machine.operations().next().map_or_else(
        || OperationId::new(1).expect("nonzero"),
        |operation| operation.id,
    )
}

fn owner(module: &TerminalModule, identity: StructuralTypeId) -> Option<&str> {
    module
        .identities
        .text(module.structural_type(identity)?.declaration_identity)
}

// These identities are issued by collect_toolchain_record_identities for
// admitted bundled Core declarations, independent of the local type spelling.
fn token_kinds(module: &TerminalModule, identity: StructuralTypeId) -> &'static [Kind] {
    match owner(module, identity) {
        Some("toolchain::Guard" | "toolchain::ReleaseSeal") => &[Kind::Guard],
        Some("toolchain::Obligation" | "toolchain::Completion" | "toolchain::FulfillmentSeal") => {
            &[Kind::Obligation]
        }
        Some("toolchain::ChannelSender" | "toolchain::CloseSeal") => &[Kind::ChannelSender],
        Some("toolchain::ChannelReceiver" | "toolchain::ReceiverCloseSeal") => {
            &[Kind::ChannelReceiver]
        }
        Some("toolchain::Channel") => &[Kind::ChannelSender, Kind::ChannelReceiver],
        Some("toolchain::Permit" | "toolchain::CapacitySeal") => &[Kind::Permit],
        Some("toolchain::InterruptMaskGuard") => &[Kind::InterruptMaskGuard],
        _ => &[],
    }
}

fn kind(module: &TerminalModule, identity: StructuralTypeId) -> Option<Kind> {
    token_kinds(module, identity).first().copied()
}

// A token inside an aggregate still crosses the boundary. Follow borrowed
// descriptors as well as owned fields when deciding whether a call leaks one.
fn carries_token(module: &TerminalModule, identity: StructuralTypeId) -> bool {
    let catalog = &module.types.structural_types;
    let mut pending = crate::slot_worklist::SlotWorklist::default();
    if !pending.enqueue_type(catalog, identity) {
        return true;
    }
    while let Some(slot) = pending.pop() {
        let row = &catalog[slot];
        if !token_kinds(module, row.id).is_empty() {
            return true;
        }
        if let StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::ElementView { element, .. }
        | StructuralTypeShape::Reference {
            referent: element, ..
        } = row.shape
            && !pending.enqueue_type(catalog, element)
        {
            return true;
        }
        for field in row.shape.fields() {
            if let Some(child) = field.field_type.as_structural().or(field.inline_carrier)
                && !pending.enqueue_type(catalog, child)
            {
                return true;
            }
        }
    }
    false
}

// Only the exact bundled implementation can hide its internal park/retry
// loop behind a primitive wait. Wrappers always contribute their own effects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CoreOperation {
    Acquire,
    AcquirePermit,
    Wait,
    Receive,
    TryReceive,
    Release,
    ReleasePermit,
    Fulfill,
    Close,
    CloseReceiver,
    Oneshot,
    Channel,
    Send,
    TrySend,
}

fn core_operation(module: &TerminalModule, machine: &TerminalMachine) -> Option<CoreOperation> {
    use application_identity::type_identity::{
        encoding::{atom, byte_atom, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    let identity = module
        .identities
        .text(machine.declaration.as_ref()?.machine.identity())?;
    static OPERATIONS: std::sync::LazyLock<Vec<(CoreOperation, String)>> =
        std::sync::LazyLock::new(|| {
            [
                (CoreOperation::Acquire, "acquire"),
                (CoreOperation::AcquirePermit, "acquire_permit"),
                (CoreOperation::Wait, "wait"),
                (CoreOperation::Receive, "receive"),
                (CoreOperation::TryReceive, "try_receive"),
                (CoreOperation::Release, "release"),
                (CoreOperation::ReleasePermit, "release_permit"),
                (CoreOperation::Fulfill, "fulfill"),
                (CoreOperation::Close, "close"),
                (CoreOperation::CloseReceiver, "close_receiver"),
                (CoreOperation::Oneshot, "oneshot"),
                (CoreOperation::Channel, "channel"),
                (CoreOperation::Send, "send"),
                (CoreOperation::TrySend, "try_send"),
            ]
            .into_iter()
            .map(|(operation, name)| {
                let path = format!("concurrency/synchronization.omg::{name}");
                (
                    operation,
                    compound(
                        NameForm::Nominal,
                        [
                            byte_atom(
                                OwnerForm::ToolchainSource,
                                &language_core::bundled_files::core_revision::SYNCHRONIZATION,
                            ),
                            atom(Label::Path, &path),
                        ],
                    ),
                )
            })
            .collect()
        });
    OPERATIONS
        .iter()
        .find_map(|(operation, owner)| (owner == identity).then_some(*operation))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TaskBoundary {
    Start,
    TryStart,
    Finish,
    RequestCancel,
}

fn task_core_nominal(path: &str) -> String {
    use application_identity::type_identity::{
        encoding::{atom, byte_atom, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    compound(
        NameForm::Nominal,
        [
            byte_atom(
                OwnerForm::ToolchainSource,
                &language_core::bundled_files::core_revision::TASK,
            ),
            atom(Label::Path, path),
        ],
    )
}

fn is_task_type(module: &TerminalModule, identity: StructuralTypeId) -> bool {
    static TASK_TYPE: std::sync::LazyLock<String> =
        std::sync::LazyLock::new(|| task_core_nominal("concurrency/task.omg::Task"));
    owner(module, identity) == Some(TASK_TYPE.as_str())
}

fn task_boundary(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Option<TaskBoundary> {
    static OWNERS: std::sync::LazyLock<(String, String)> = std::sync::LazyLock::new(|| {
        (
            task_core_nominal("TaskRuntime"),
            task_core_nominal("TaskLifecycle"),
        )
    });
    let service_id = boundary.owning_service?;
    let service = module.service(service_id)?;
    let schema = module
        .interfaces
        .service_schemas
        .iter()
        .find(|schema| schema.application == service.identity)?;
    let declaration = module.identities.text(schema.declaration)?;
    let identity = module.identities.text(boundary.identity)?;
    if declaration == OWNERS.0 {
        if identity == "TaskRuntime::start" || identity.starts_with("TaskRuntime::start#") {
            Some(TaskBoundary::Start)
        } else if identity == "TaskRuntime::try_start"
            || identity.starts_with("TaskRuntime::try_start#")
        {
            Some(TaskBoundary::TryStart)
        } else {
            None
        }
    } else if declaration == OWNERS.1 {
        if identity == "TaskLifecycle::finish" || identity.starts_with("TaskLifecycle::finish#") {
            Some(TaskBoundary::Finish)
        } else if identity == "TaskLifecycle::request_cancel"
            || identity.starts_with("TaskLifecycle::request_cancel#")
        {
            Some(TaskBoundary::RequestCancel)
        } else {
            None
        }
    } else {
        None
    }
}

fn task_worker(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Option<MachineId> {
    let declaration = boundary.declaration.as_ref()?;
    declaration.method_arguments.iter().find_map(|argument| {
        if !matches!(argument, terminal_psi::ClosedReachArgument::Machine { .. }) {
            return None;
        }
        module
            .machines
            .iter()
            .find(|body| argument.checked_body(module, body.id).is_some())
            .map(|body| body.id)
    })
}

fn start_outcome_task_path(
    module: &TerminalModule,
    ty: StructuralTypeId,
) -> Option<(
    semantic_vocabulary::StructuralCaseId,
    semantic_vocabulary::StructuralFieldId,
)> {
    let StructuralTypeShape::Sum { cases } = &module.structural_type(ty)?.shape else {
        return None;
    };
    cases.iter().find_map(|case| {
        let name = module.identities.text(case.identity)?;
        if name != "Started" && !name.ends_with("::Started") {
            return None;
        }
        let [field] = case.fields.as_slice() else {
            return None;
        };
        Some((case.id, field.id))
    })
}

fn root(index: usize) -> PlacePath {
    PlacePath {
        root: Some(index),
        path: Vec::new(),
    }
}

fn kind_rank(kind: Kind) -> u8 {
    match kind {
        Kind::Guard => 0,
        Kind::Obligation => 1,
        Kind::ChannelSender => 2,
        Kind::ChannelReceiver => 3,
        Kind::Permit => 4,
        Kind::InterruptMaskGuard => 5,
        Kind::TaskCompletion => 6,
        Kind::WorkerCapacity => 7,
    }
}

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

/// Reusable scratch buffers for O(N + M) sorted state merges without `Vec::insert`.
#[derive(Default)]
struct JoinScratch {
    origins: Vec<(PlaceId, OriginHandle)>,
    fields: Vec<FieldEntry>,
    task_pools: Vec<(OriginHandle, OriginHandle)>,
    occupancy: Vec<(OriginHandle, Occupancy)>,
    live: Vec<(PlaceId, HeldKey)>,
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
    task_pools: Vec<(OriginHandle, OriginHandle)>,
    occupancy: Vec<(OriginHandle, Occupancy)>,
}

impl State {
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
        match self.occupancy.binary_search_by_key(&path, |(key, _)| *key) {
            Ok(index) => self.occupancy[index].1 = next,
            Err(position) => {
                if position == self.occupancy.len() {
                    self.occupancy.push((path, next));
                } else {
                    insert_sorted(&mut self.occupancy, position, (path, next));
                }
            }
        }
    }

    fn get_occupancy(&self, pool: &OriginArena, path: OriginHandle) -> Occupancy {
        if !pool.must_equal(path) {
            return Occupancy::Unknown;
        }
        self.occupancy
            .binary_search_by_key(&path, |(key, _)| *key)
            .map_or(Occupancy::Unknown, |index| self.occupancy[index].1)
    }

    fn degrade_occupancy_for(&mut self, pool: &OriginArena, path: OriginHandle) {
        if self.occupancy.is_empty() {
            return;
        }
        let target_root = pool.root_of(path);
        for (slot, state) in &mut self.occupancy {
            if target_root.is_none() || pool.root_of(*slot) == target_root {
                *state = Occupancy::Unknown;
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
        match self.task_pools.binary_search_by_key(&task, |(key, _)| *key) {
            Ok(index) => self.task_pools[index].1 = task_pool,
            Err(position) => {
                if position == self.task_pools.len() {
                    self.task_pools.push((task, task_pool));
                } else {
                    insert_sorted(&mut self.task_pools, position, (task, task_pool));
                }
            }
        }
    }

    fn lookup_task_pool(&self, task: OriginHandle) -> Option<OriginHandle> {
        self.task_pools
            .binary_search_by_key(&task, |(key, _)| *key)
            .ok()
            .map(|index| self.task_pools[index].1)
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

    fn join(&mut self, pool: &OriginArena, scratch: &mut JoinScratch, other: &Self) -> bool {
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

        // Task pools: missing in either side or differing pool widens to Unknown.
        if !self.task_pools.is_empty() || !other.task_pools.is_empty() {
            scratch.task_pools.clear();
            scratch
                .task_pools
                .reserve(self.task_pools.len() + other.task_pools.len());
            let (mut left_index, mut right_index) = (0usize, 0usize);
            while left_index < self.task_pools.len() && right_index < other.task_pools.len() {
                let (left_key, left_pool) = self.task_pools[left_index];
                let (right_key, right_pool) = other.task_pools[right_index];
                match left_key.cmp(&right_key) {
                    std::cmp::Ordering::Less => {
                        let merged = if pool.has_root(left_pool) {
                            changed = true;
                            OriginHandle::Unknown
                        } else {
                            left_pool
                        };
                        scratch.task_pools.push((left_key, merged));
                        left_index += 1;
                    }
                    std::cmp::Ordering::Greater => {
                        scratch.task_pools.push((right_key, OriginHandle::Unknown));
                        changed = true;
                        right_index += 1;
                    }
                    std::cmp::Ordering::Equal => {
                        let merged = if pool.has_root(left_pool) && left_pool != right_pool {
                            changed = true;
                            OriginHandle::Unknown
                        } else {
                            left_pool
                        };
                        scratch.task_pools.push((left_key, merged));
                        left_index += 1;
                        right_index += 1;
                    }
                }
            }
            for &(left_key, left_pool) in &self.task_pools[left_index..] {
                let merged = if pool.has_root(left_pool) {
                    changed = true;
                    OriginHandle::Unknown
                } else {
                    left_pool
                };
                scratch.task_pools.push((left_key, merged));
            }
            if right_index < other.task_pools.len() {
                for &(right_key, _) in &other.task_pools[right_index..] {
                    scratch.task_pools.push((right_key, OriginHandle::Unknown));
                }
                changed = true;
            }
            std::mem::swap(&mut self.task_pools, &mut scratch.task_pools);
        }

        // Occupancy: missing in either side or differing state widens to Unknown.
        if !self.occupancy.is_empty() || !other.occupancy.is_empty() {
            scratch.occupancy.clear();
            scratch
                .occupancy
                .reserve(self.occupancy.len() + other.occupancy.len());
            let (mut left_index, mut right_index) = (0usize, 0usize);
            while left_index < self.occupancy.len() && right_index < other.occupancy.len() {
                let (left_key, left_occ) = self.occupancy[left_index];
                let (right_key, right_occ) = other.occupancy[right_index];
                match left_key.cmp(&right_key) {
                    std::cmp::Ordering::Less => {
                        let merged = if left_occ != Occupancy::Unknown {
                            changed = true;
                            Occupancy::Unknown
                        } else {
                            left_occ
                        };
                        scratch.occupancy.push((left_key, merged));
                        left_index += 1;
                    }
                    std::cmp::Ordering::Greater => {
                        scratch.occupancy.push((right_key, Occupancy::Unknown));
                        changed = true;
                        right_index += 1;
                    }
                    std::cmp::Ordering::Equal => {
                        let merged = if left_occ != Occupancy::Unknown && left_occ != right_occ {
                            changed = true;
                            Occupancy::Unknown
                        } else {
                            left_occ
                        };
                        scratch.occupancy.push((left_key, merged));
                        left_index += 1;
                        right_index += 1;
                    }
                }
            }
            for &(left_key, left_occ) in &self.occupancy[left_index..] {
                let merged = if left_occ != Occupancy::Unknown {
                    changed = true;
                    Occupancy::Unknown
                } else {
                    left_occ
                };
                scratch.occupancy.push((left_key, merged));
            }
            if right_index < other.occupancy.len() {
                for &(right_key, _) in &other.occupancy[right_index..] {
                    scratch.occupancy.push((right_key, Occupancy::Unknown));
                }
                changed = true;
            }
            std::mem::swap(&mut self.occupancy, &mut scratch.occupancy);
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

type CallbackProgram<'a> = (
    crate::callable_values::CallableValueProgram<'a>,
    Option<terminal_psi::execution::callable_reach::ReachableCallableInvocations>,
);

struct Analysis<'a, F> {
    slots: MachineSlots,
    module: &'a TerminalModule,
    entry: Option<MachineId>,
    resolve: F,
    summaries: Vec<Option<TokenSummary>>,
    offsets: Vec<usize>,
    task_offset: usize,
    callable_values: std::cell::OnceCell<Option<CallbackProgram<'a>>>,
    token_kinds_by_slot: Vec<&'static [Kind]>,
    carries_token_by_slot: Vec<bool>,
    is_task_by_slot: Vec<bool>,
    core_op_by_machine: Vec<Option<CoreOperation>>,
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
            .map_or(&[], |slot| self.token_kinds_by_slot[slot])
    }

    #[inline]
    fn carries_token(&self, identity: StructuralTypeId) -> bool {
        // Unknown structural types conservatively report carrying a token (fail closed).
        if let Some(slot) = self.type_slot(identity) {
            self.carries_token_by_slot[slot]
        } else {
            true
        }
    }

    #[inline]
    fn is_task_type(&self, identity: StructuralTypeId) -> bool {
        self.type_slot(identity)
            .is_some_and(|slot| self.is_task_by_slot[slot])
    }

    #[inline]
    fn core_operation(&self, machine_id: MachineId) -> Option<CoreOperation> {
        self.slots
            .slot(machine_id)
            .and_then(|slot| self.core_op_by_machine[slot])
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
            OriginHandle::Root(self.offsets[machine_slot] + place.get() as usize)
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

    fn arguments_keys(
        &self,
        pool: &mut OriginArena,
        machine_slot: usize,
        machine: &TerminalMachine,
        state: &State,
        arguments: &[StructuralArgument],
    ) -> Vec<OriginHandle> {
        arguments
            .iter()
            .map(|argument| {
                self.project(
                    pool,
                    machine_slot,
                    machine,
                    state,
                    argument.place,
                    &argument.path,
                )
            })
            .collect()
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
        let selection = machine.operations().find(|candidate| {
            candidate
                .result
                .as_scalar()
                .is_some_and(|value| value.id == call.callee)
        })?;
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
        let mut visited = vec![false; machine.blocks.len()];
        let entry = machine.block_slot(machine.entry).expect("checked entry");
        visited[entry] = true;
        let dominators = (machine.termination == Termination::NoGuarantee
            && machine.ranked_scc.is_none())
        .then(|| crate::control_graph::dominators(machine));
        let mut pending = vec![entry];
        while let Some(slot) = pending.pop() {
            let block = &machine.blocks[slot];
            let mut at = location(machine);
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
            for edge in crate::control_graph::forwarded_bindings(block) {
                let target = edge.target;
                cleanup(&mut summary, edge.cleanup_actions);
                let next = machine.block_slot(target).expect("checked successor");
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
                if !visited[next] {
                    visited[next] = true;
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
                    .and_then(|slot| self.summaries[slot].as_ref())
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
                if boundary
                    .crash_routes
                    .iter()
                    .any(|route| route.cause == CrashCause::Trap)
                {
                    record(Action::Crash);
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

    fn body(&self, machine: &TerminalMachine) -> TokenSummary {
        if self.token_free_module {
            return self.body_token_free(machine);
        }
        let mut summary = TokenSummary {
            inputs: machine.structural_parameters.len(),
            ..Default::default()
        };
        let machine_slot = self.slots.slot(machine.id).expect("checked machine");
        if let Some(primitive) = self.core_op_by_machine[machine_slot] {
            let payload_carries_token = machine
                .structural_parameters
                .iter()
                .skip(1)
                .any(|parameter| self.carries_token(parameter.structural_type));
            let action = match primitive {
                CoreOperation::Acquire => {
                    Action::Wait(WaitTarget::new(ResourceRole::Lock, root(0)))
                }
                CoreOperation::AcquirePermit => {
                    Action::Wait(WaitTarget::new(ResourceRole::Permit, root(0)))
                }
                CoreOperation::Wait => {
                    Action::Wait(WaitTarget::new(ResourceRole::Obligation, root(0)))
                }
                CoreOperation::Receive => {
                    Action::Wait(WaitTarget::new(ResourceRole::ChannelSender, root(0)))
                }
                CoreOperation::Send | CoreOperation::Fulfill | CoreOperation::TrySend
                    if payload_carries_token =>
                {
                    Action::Store
                }
                CoreOperation::Send => {
                    Action::Wait(WaitTarget::new(ResourceRole::ChannelReceiver, root(0)))
                }
                CoreOperation::TryReceive
                | CoreOperation::Release
                | CoreOperation::ReleasePermit
                | CoreOperation::Fulfill
                | CoreOperation::Close
                | CoreOperation::CloseReceiver
                | CoreOperation::Oneshot
                | CoreOperation::Channel
                | CoreOperation::TrySend => Action::Local,
            };
            summary.sites.push(Snapshot {
                machine: machine.id,
                operation: location(machine),
                action,
                live: Vec::new(),
                spawned: false,
            });
            return summary;
        }
        let mut pool = OriginArena::default();
        let mut join_scratch = JoinScratch::default();
        let mut initial = State::default();
        for (index, input) in machine.structural_parameters.iter().enumerate() {
            let input_root = OriginHandle::Root(index);
            initial.bind(input.place, input_root);
            let kinds = self.token_kinds(input.structural_type);
            if !kinds.is_empty() {
                initial.push_tokens(input.place, kinds, input_root);
            }
        }
        if !initial.live.is_empty() {
            summary.sites.push(initial.snapshot(
                &pool,
                machine.id,
                location(machine),
                Action::Local,
            ));
        }
        let mut entries = vec![None; machine.blocks.len()];
        let entry = machine.block_slot(machine.entry).expect("checked entry");
        entries[entry] = Some(initial);
        let dominators = (machine.termination == Termination::NoGuarantee
            && machine.ranked_scc.is_none())
        .then(|| crate::control_graph::dominators(machine));
        let mut pending = vec![entry];
        while let Some(slot) = pending.pop() {
            let block = &machine.blocks[slot];
            let mut state = entries[slot].clone().expect("scheduled entry");
            let mut at = location(machine);
            for operation in &block.operations {
                at = operation.id;
                let result = operation.result.as_structural();
                let mut origin = None;
                if let Some(call) = operation.declared_invocation() {
                    let actuals = self.arguments_keys(
                        &mut pool,
                        machine_slot,
                        machine,
                        &state,
                        call.structural_arguments,
                    );
                    if let Target::Boundary(slot) = call.callee
                        && let Some(boundary) = self.module.boundary_machine(slot)
                        && let Some(result) = result
                        && let Some(arguments) = actuals.first()
                        && matches!(
                            boundary.declaration.as_ref().map(|decl| decl.execution),
                            Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                                language_core::sealed_intrinsics::ActivationOperation::Prepare
                            ))
                        )
                        && let Ok(prepared) =
                            crate::calls::owned_activation::prepare_shape(self.module, boundary)
                    {
                        let key = self.project(
                            &mut pool,
                            machine_slot,
                            machine,
                            &state,
                            result.place,
                            &[],
                        );
                        let mut key_path = pool.materialize(key);
                        key_path
                            .path
                            .push(terminal_psi::ResolvedStructuralPathSegment::Case(
                                prepared.ready,
                            ));
                        key_path
                            .path
                            .push(terminal_psi::ResolvedStructuralPathSegment::Field(
                                prepared.owner,
                            ));
                        let key = pool.intern(key_path);
                        state.bind_field(&mut pool, key, *arguments);
                    }
                    let result_kinds =
                        result.map_or(&[][..], |output| self.token_kinds(output.structural_type));
                    let result_kind = result_kinds.first().copied();
                    let input = call.structural_arguments.first().and_then(|arg| {
                        let root = machine.structural_place_type(arg.place)?;
                        let ty = crate::runtime_structural_path_tip(
                            self.module.types.structural_types.iter(),
                            root,
                            &arg.path,
                        )?;
                        let identity =
                            if let StructuralTypeShape::Reference { referent, .. } = ty.shape {
                                referent
                            } else {
                                ty.id
                            };
                        owner(self.module, identity)
                    });
                    let callee_core = match call.callee {
                        Target::Machine(callee) => self.core_operation(callee),
                        Target::Boundary(_) => None,
                    };
                    let acquiring = matches!(
                        (input, result_kind),
                        (Some("toolchain::Lock"), Some(Kind::Guard))
                            | (Some("toolchain::PermitPool"), Some(Kind::Permit))
                    );
                    let payload_carries_token =
                        call.structural_arguments.iter().skip(1).any(|argument| {
                            machine
                                .structural_place_type(argument.place)
                                .is_some_and(|ty| self.carries_token(ty))
                        });
                    let first_actual = actuals.first().copied().unwrap_or(OriginHandle::Unknown);
                    if let Some(primitive) = callee_core {
                        match primitive {
                            CoreOperation::Channel => {
                                state.set_occupancy(&pool, first_actual, Occupancy::KnownEmpty);
                            }
                            CoreOperation::Send => {
                                if payload_carries_token {
                                    summary.sites.push(state.snapshot(
                                        &pool,
                                        machine.id,
                                        at,
                                        Action::Store,
                                    ));
                                }
                                match state.get_occupancy(&pool, first_actual) {
                                    Occupancy::KnownEmpty => {
                                        // Known available capacity: no wait edge, but `blocks?`
                                        // still forbids calling while `InterruptMaskGuard` is held.
                                        summary.sites.push(state.snapshot(
                                            &pool,
                                            machine.id,
                                            at,
                                            Action::Block,
                                        ));
                                        state.set_occupancy(
                                            &pool,
                                            first_actual,
                                            Occupancy::KnownFull,
                                        );
                                    }
                                    Occupancy::KnownFull | Occupancy::Unknown => {
                                        let mut wait_site = state.snapshot(
                                            &pool,
                                            machine.id,
                                            at,
                                            Action::Wait(WaitTarget::new(
                                                ResourceRole::ChannelReceiver,
                                                pool.materialize(first_actual),
                                            )),
                                        );
                                        wait_site.record_paired_channel_slots();
                                        summary.sites.push(wait_site);
                                        state.degrade_occupancy_for(&pool, first_actual);
                                    }
                                }
                            }
                            CoreOperation::Receive => {
                                match state.get_occupancy(&pool, first_actual) {
                                    Occupancy::KnownFull => {
                                        summary.sites.push(state.snapshot(
                                            &pool,
                                            machine.id,
                                            at,
                                            Action::Block,
                                        ));
                                        state.set_occupancy(
                                            &pool,
                                            first_actual,
                                            Occupancy::KnownEmpty,
                                        );
                                    }
                                    Occupancy::KnownEmpty | Occupancy::Unknown => {
                                        let mut wait_site = state.snapshot(
                                            &pool,
                                            machine.id,
                                            at,
                                            Action::Wait(WaitTarget::new(
                                                ResourceRole::ChannelSender,
                                                pool.materialize(first_actual),
                                            )),
                                        );
                                        wait_site.record_paired_channel_slots();
                                        summary.sites.push(wait_site);
                                        state.degrade_occupancy_for(&pool, first_actual);
                                    }
                                }
                            }
                            CoreOperation::TrySend => {
                                if payload_carries_token {
                                    summary.sites.push(state.snapshot(
                                        &pool,
                                        machine.id,
                                        at,
                                        Action::Store,
                                    ));
                                }
                                state.degrade_occupancy_for(&pool, first_actual);
                            }
                            CoreOperation::TryReceive
                            | CoreOperation::Close
                            | CoreOperation::CloseReceiver => {
                                state.degrade_occupancy_for(&pool, first_actual);
                            }
                            CoreOperation::Acquire => {
                                summary.sites.push(state.snapshot(
                                    &pool,
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::Lock,
                                        pool.materialize(first_actual),
                                    )),
                                ));
                            }
                            CoreOperation::AcquirePermit => {
                                summary.sites.push(state.snapshot(
                                    &pool,
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::Permit,
                                        pool.materialize(first_actual),
                                    )),
                                ));
                            }
                            CoreOperation::Wait => {
                                summary.sites.push(state.snapshot(
                                    &pool,
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::Obligation,
                                        pool.materialize(first_actual),
                                    )),
                                ));
                            }
                            CoreOperation::Fulfill => {
                                if payload_carries_token {
                                    summary.sites.push(state.snapshot(
                                        &pool,
                                        machine.id,
                                        at,
                                        Action::Store,
                                    ));
                                }
                            }
                            CoreOperation::Release
                            | CoreOperation::ReleasePermit
                            | CoreOperation::Oneshot => {
                                // Non-blocking lifecycle operations; token custody is tracked via
                                // structural argument/result movement below.
                            }
                        }
                    } else if let Target::Boundary(slot) = call.callee
                        && let Some(boundary) = self.module.boundary_machine(slot)
                        && let Some(kind) = task_boundary(self.module, boundary)
                    {
                        match kind {
                            TaskBoundary::Start | TaskBoundary::TryStart => {
                                if let Some(worker) = task_worker(self.module, boundary)
                                    && let Some(completion_root) = self.task_completion_root(worker)
                                {
                                    let pool_root_key =
                                        actuals.first().copied().unwrap_or(OriginHandle::Unknown);
                                    let pool_root = pool.materialize(pool_root_key);
                                    let worker_actuals = self
                                        .materialize_keys(&pool, actuals.get(1..).unwrap_or(&[]));
                                    let completion_key = pool.intern(completion_root.clone());
                                    let _caller_snap =
                                        state.snapshot(&pool, machine.id, at, Action::Local);
                                    self.spawn_task(
                                        &mut pool,
                                        &state,
                                        summary.inputs,
                                        &mut summary,
                                        _caller_snap,
                                        worker,
                                        &completion_root,
                                        &pool_root,
                                        &worker_actuals,
                                    );
                                    state.bind_task_pool(completion_key, pool_root_key);
                                    if kind == TaskBoundary::Start {
                                        origin = Some(completion_key);
                                    } else if let Some(result) = result
                                        && let Some((started_case, task_field)) =
                                            start_outcome_task_path(
                                                self.module,
                                                result.structural_type,
                                            )
                                    {
                                        let base = self.project(
                                            &mut pool,
                                            machine_slot,
                                            machine,
                                            &state,
                                            result.place,
                                            &[],
                                        );
                                        let mut key_path = pool.materialize(base);
                                        key_path.path.push(
                                            terminal_psi::ResolvedStructuralPathSegment::Case(
                                                started_case,
                                            ),
                                        );
                                        key_path.path.push(
                                            terminal_psi::ResolvedStructuralPathSegment::Field(
                                                task_field,
                                            ),
                                        );
                                        let key = pool.intern(key_path);
                                        state.bind_field(&mut pool, key, completion_key);
                                    }
                                } else {
                                    summary.sites.push(state.snapshot(
                                        &pool,
                                        machine.id,
                                        at,
                                        Action::Unknown,
                                    ));
                                }
                                {
                                    let _cs = state.snapshot(&pool, machine.id, at, Action::Local);
                                    let _ma = self.materialize_keys(&pool, &actuals);
                                    self.call(
                                        &mut pool,
                                        &state,
                                        &mut summary,
                                        _cs,
                                        call.callee,
                                        &_ma,
                                    );
                                }
                            }
                            TaskBoundary::Finish => {
                                let task_origin = pool.materialize(first_actual);
                                let pool_origin = state
                                    .lookup_task_pool(first_actual)
                                    .map(|key| pool.materialize(key))
                                    .unwrap_or_else(|| {
                                        if task_origin
                                            .root
                                            .is_some_and(|index| index < summary.inputs)
                                        {
                                            task_origin.clone()
                                        } else {
                                            unknown()
                                        }
                                    });
                                summary.sites.push(state.snapshot(
                                    &pool,
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::TaskCompletion,
                                        task_origin,
                                    )),
                                ));
                                summary.sites.push(state.snapshot(
                                    &pool,
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::WorkerCapacity,
                                        pool_origin,
                                    )),
                                ));
                                {
                                    let _cs = state.snapshot(&pool, machine.id, at, Action::Local);
                                    let _ma = self.materialize_keys(&pool, &actuals);
                                    self.call(
                                        &mut pool,
                                        &state,
                                        &mut summary,
                                        _cs,
                                        call.callee,
                                        &_ma,
                                    );
                                }
                            }
                            TaskBoundary::RequestCancel => {
                                let _cs = state.snapshot(&pool, machine.id, at, Action::Local);
                                let _ma = self.materialize_keys(&pool, &actuals);
                                self.call(&mut pool, &state, &mut summary, _cs, call.callee, &_ma);
                            }
                        }
                        for path in &actuals {
                            state.degrade_occupancy_for(&pool, *path);
                        }
                    } else {
                        let first_owned = call
                            .structural_arguments
                            .first()
                            .is_some_and(|arg| arg.access == StructuralAccess::Owned);
                        let synthetic_wait_role = match (input, result_kind) {
                            (Some("toolchain::Lock"), Some(Kind::Guard)) => {
                                Some(ResourceRole::Lock)
                            }
                            (Some("toolchain::PermitPool"), Some(Kind::Permit)) => {
                                Some(ResourceRole::Permit)
                            }
                            (Some("toolchain::Await"), _) => Some(ResourceRole::Obligation),
                            (Some("toolchain::ChannelReceiver"), _) if !first_owned => {
                                Some(ResourceRole::ChannelSender)
                            }
                            _ => None,
                        };
                        if matches!(
                            input,
                            Some("toolchain::ChannelSender" | "toolchain::Obligation")
                        ) && payload_carries_token
                        {
                            summary.sites.push(state.snapshot(
                                &pool,
                                machine.id,
                                at,
                                Action::Store,
                            ));
                        }
                        if let Some(role) = synthetic_wait_role {
                            let mut wait_site = state.snapshot(
                                &pool,
                                machine.id,
                                at,
                                Action::Wait(WaitTarget::new(role, pool.materialize(first_actual))),
                            );
                            wait_site.record_paired_channel_slots();
                            summary.sites.push(wait_site);
                        }
                        {
                            let _cs = state.snapshot(&pool, machine.id, at, Action::Local);
                            let _ma = self.materialize_keys(&pool, &actuals);
                            self.call(&mut pool, &state, &mut summary, _cs, call.callee, &_ma);
                        }
                        if let Target::Machine(callee_id) = call.callee
                            && let Some(callee_summary) = self
                                .slots
                                .slot(callee_id)
                                .and_then(|slot| self.summaries[slot].as_ref())
                            && let Some(returned) = &callee_summary.returned_origin
                        {
                            let materialized_actuals = self.materialize_keys(&pool, &actuals);
                            let mapped_origin = Self::substitute_path(
                                &mut pool,
                                &state,
                                callee_summary.inputs,
                                &materialized_actuals,
                                false,
                                returned,
                            );
                            let mapped_origin_key = pool.intern(mapped_origin);
                            if let Some(returned_pool) = &callee_summary.returned_task_pool {
                                let mapped_pool = Self::substitute_path(
                                    &mut pool,
                                    &state,
                                    callee_summary.inputs,
                                    &materialized_actuals,
                                    false,
                                    returned_pool,
                                );
                                let mapped_pool_key = pool.intern(mapped_pool);
                                state.bind_task_pool(mapped_origin_key, mapped_pool_key);
                            }
                            origin = Some(mapped_origin_key);
                        }
                        // Passing either channel endpoint or its slot to any non-core
                        // callable (helper, callback, spawn, boundary) can mutate or
                        // share occupancy concurrently; degrade its local summary.
                        for path in &actuals {
                            state.degrade_occupancy_for(&pool, *path);
                        }
                    }
                    for argument in call.structural_arguments {
                        state.consume(self, machine, argument);
                    }
                    if origin.is_none()
                        && (!result_kinds.is_empty()
                            || result.is_some_and(|output| {
                                self.is_task_type(output.structural_type)
                                    || matches!(
                                        self.module
                                            .structural_type(output.structural_type)
                                            .map(|ty| &ty.shape),
                                        Some(StructuralTypeShape::Reference { .. })
                                    )
                            }))
                    {
                        origin = Some(if acquiring || matches!(input, Some("toolchain::Slot")) {
                            first_actual
                        } else {
                            OriginHandle::Unknown
                        });
                    }
                } else if let Some(call) = operation.kind.callable_invocation() {
                    let actuals = self.arguments_keys(
                        &mut pool,
                        machine_slot,
                        machine,
                        &state,
                        call.structural_arguments,
                    );
                    if let Some(callbacks) = self.callbacks(machine, operation) {
                        for callback in callbacks {
                            let first = summary.sites.len();
                            {
                                let _cs = state.snapshot(&pool, machine.id, at, Action::Local);
                                let _ma = self.materialize_keys(&pool, &actuals);
                                self.call(
                                    &mut pool,
                                    &state,
                                    &mut summary,
                                    _cs,
                                    Target::Machine(callback),
                                    &_ma,
                                );
                            }
                            for site in &mut summary.sites[first..] {
                                if let Action::Wait(wait) = &site.action {
                                    site.action = Action::Callback(wait.clone());
                                }
                            }
                        }
                    } else if self.pure_callback_contract(call.contract, !state.live.is_empty())
                        && call.structural_arguments.iter().all(|argument| {
                            machine
                                .structural_place_type(argument.place)
                                .is_some_and(|ty| !self.carries_token(ty))
                        })
                    {
                        // Verified pure callback contract cannot wait, block, suspend,
                        // crash recoverably, or manipulate synchronization tokens.
                    } else {
                        summary
                            .sites
                            .push(state.snapshot(&pool, machine.id, at, Action::Unknown));
                    }
                    for path in &actuals {
                        state.degrade_occupancy_for(&pool, *path);
                    }
                    for argument in call.structural_arguments {
                        state.consume(self, machine, argument);
                    }
                } else if let OperationKind::EstablishReference { source, .. }
                | OperationKind::MoveStructuralValue { source } = &operation.kind
                {
                    origin = Some(self.project(
                        &mut pool,
                        machine_slot,
                        machine,
                        &state,
                        source.place,
                        &source.path,
                    ));
                    state.consume(self, machine, source);
                } else if let OperationKind::StructuralLeafCopy { source, path } = &operation.kind {
                    origin =
                        Some(self.project(&mut pool, machine_slot, machine, &state, *source, path));
                } else if let OperationKind::MoveStructuralField { source, path, .. } =
                    &operation.kind
                {
                    origin =
                        Some(self.project(&mut pool, machine_slot, machine, &state, *source, path));
                    if let Some(output) = result {
                        let moved_kinds = self.token_kinds(output.structural_type);
                        if !moved_kinds.is_empty() {
                            state.live.retain(|(place, held)| {
                                place != source || !moved_kinds.contains(&held.kind)
                            });
                        }
                    }
                } else if let OperationKind::DecomposeStructuralValue { subject } = &operation.kind
                {
                    state.consume(self, machine, subject);
                } else if let OperationKind::StoreStructuralField {
                    value,
                    destination,
                    path,
                    field,
                    ..
                } = &operation.kind
                {
                    if (state.live.iter().any(|(place, _)| *place == value.place)
                        || machine
                            .structural_place_type(value.place)
                            .is_some_and(|ty| self.carries_token(ty)))
                        && (machine.structural_parameter(*destination).is_some()
                            || path.contains(&StructuralPathSegment::Referent))
                    {
                        let escaped = self.project(
                            &mut pool,
                            machine_slot,
                            machine,
                            &state,
                            value.place,
                            &value.path,
                        );
                        state.degrade_occupancy_for(&pool, escaped);
                        summary
                            .sites
                            .push(state.snapshot(&pool, machine.id, at, Action::Store));
                    } else if path.is_empty()
                        && field.is_none()
                        && value.access == StructuralAccess::Owned
                    {
                        // Initializing a local moves the debt from the temporary.
                        let resource = self.project(
                            &mut pool,
                            machine_slot,
                            machine,
                            &state,
                            value.place,
                            &value.path,
                        );
                        state.consume(self, machine, value);
                        state.bind(*destination, resource);
                        if let Some(dest_type) = machine.structural_place_type(*destination) {
                            let dest_kinds = self.token_kinds(dest_type);
                            if !dest_kinds.is_empty() {
                                state.live.retain(|(place, _)| place != destination);
                                state.push_tokens(*destination, dest_kinds, resource);
                            }
                        }
                    } else {
                        let stored = self.project(
                            &mut pool,
                            machine_slot,
                            machine,
                            &state,
                            value.place,
                            &value.path,
                        );
                        state.degrade_occupancy_for(&pool, stored);
                    }
                } else if let OperationKind::EstablishRecord { fields } = &operation.kind
                    && let Some(record) = result
                {
                    for field in fields {
                        if let Some(argument) = field.value.as_structural() {
                            let key = self.project(
                                &mut pool,
                                machine_slot,
                                machine,
                                &state,
                                record.place,
                                &[],
                            );
                            let key = pool.push_segment(
                                key,
                                terminal_psi::ResolvedStructuralPathSegment::Field(field.field),
                            );
                            let value = self.project(
                                &mut pool,
                                machine_slot,
                                machine,
                                &state,
                                argument.place,
                                &argument.path,
                            );
                            state.degrade_occupancy_for(&pool, value);
                            state.bind_field(&mut pool, key, value);
                        }
                    }
                } else if matches!(operation.kind, OperationKind::TrappingInteger { .. }) {
                    summary
                        .sites
                        .push(state.snapshot(&pool, machine.id, at, Action::Crash));
                }
                if operation.suspension_crossing.is_some() {
                    summary
                        .sites
                        .push(state.snapshot(&pool, machine.id, at, Action::Suspend));
                }
                if let Some(result) = result {
                    if !matches!(operation.kind, OperationKind::EstablishStructuralLocal {}) {
                        let kinds = self.token_kinds(result.structural_type);
                        if !kinds.is_empty() {
                            let resource = origin.unwrap_or(OriginHandle::Unknown);
                            state.push_tokens(result.place, kinds, resource);
                            summary.sites.push(state.snapshot(
                                &pool,
                                machine.id,
                                at,
                                Action::Local,
                            ));
                        }
                    }
                    if let Some(origin) = origin {
                        state.bind(result.place, origin);
                    }
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation() {
                let _t_snap = state.snapshot(&pool, machine.id, at, Action::Local);
                let _t_keys = self.arguments_keys(
                    &mut pool,
                    machine_slot,
                    machine,
                    &state,
                    call.structural_arguments,
                );
                let _t_args = self.materialize_keys(&pool, &_t_keys);
                self.call(
                    &mut pool,
                    &state,
                    &mut summary,
                    _t_snap,
                    call.callee,
                    &_t_args,
                );
            }
            if let Terminator::Crash { cause, .. } = block.terminator {
                summary.sites.push(state.snapshot(
                    &pool,
                    machine.id,
                    at,
                    match cause {
                        CrashCause::Trap => Action::Crash,
                        CrashCause::Abort => Action::Abort,
                    },
                ));
            }
            let cleanup =
                |pool: &mut OriginArena,
                 summary: &mut TokenSummary,
                 actions: &[terminal_psi::TerminalAffineCleanupAction]| {
                    for action in actions {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) =
                            action
                        {
                            let _cl_snap = state.snapshot(pool, machine.id, at, Action::Local);
                            let _cl_keys = self.arguments_keys(
                                pool,
                                machine_slot,
                                machine,
                                &state,
                                std::slice::from_ref(&invocation.subject),
                            );
                            let _cl_args = self.materialize_keys(pool, &_cl_keys);
                            self.call(
                                pool,
                                &state,
                                summary,
                                _cl_snap,
                                Target::Machine(invocation.cleanup_machine),
                                &_cl_args,
                            );
                        }
                    }
                };
            if let Terminator::ReturnStructural { source, .. } = &block.terminator {
                let returned = self.project(&mut pool, machine_slot, machine, &state, *source, &[]);
                let returned_pool = state.lookup_task_pool(returned);
                let returned_path = pool.materialize(returned);
                if self.is_task_completion_root(&returned_path) || returned_pool.is_some() {
                    match &mut summary.returned_origin {
                        Some(prior) if prior != &returned_path => *prior = unknown(),
                        Some(_) => {}
                        None => summary.returned_origin = Some(returned_path),
                    }
                    if let Some(task_pool) = returned_pool {
                        let task_pool_path = pool.materialize(task_pool);
                        match &mut summary.returned_task_pool {
                            Some(prior) if prior != &task_pool_path => *prior = unknown(),
                            Some(_) => {}
                            None => summary.returned_task_pool = Some(task_pool_path),
                        }
                    } else if let Some(prior) = &mut summary.returned_task_pool {
                        *prior = unknown();
                    }
                }
            }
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
                cleanup(&mut pool, &mut summary, cleanup_actions);
            }
            for edge in crate::control_graph::forwarded_bindings(block) {
                let target = edge.target;
                let arguments = edge.structural_arguments;
                cleanup(&mut pool, &mut summary, edge.cleanup_actions);
                let next = machine.block_slot(target).expect("checked successor");
                let mut outgoing = state.clone();
                for (argument, parameter) in arguments
                    .iter()
                    .zip(&machine.blocks[next].structural_parameters)
                {
                    let resource = self.project(
                        &mut pool,
                        machine_slot,
                        machine,
                        &state,
                        argument.place,
                        &argument.path,
                    );
                    outgoing.consume(self, machine, argument);
                    outgoing.bind(parameter.place, resource);
                    let kinds = self.token_kinds(parameter.structural_type);
                    if !kinds.is_empty() {
                        outgoing.push_tokens(parameter.place, kinds, resource);
                    }
                }
                if dominators
                    .as_ref()
                    .is_some_and(|tree| tree.dominates(target, block.id))
                {
                    summary
                        .sites
                        .push(outgoing.snapshot(&pool, machine.id, at, Action::BackEdge));
                }
                if let Some(prior) = &mut entries[next] {
                    if !prior.join(&pool, &mut join_scratch, &outgoing) {
                        continue;
                    }
                } else {
                    entries[next] = Some(outgoing);
                }
                pending.push(next);
            }
        }
        summary
    }

    fn callees(&self, slot: BoundaryMachineId) -> Result<Vec<MachineId>, &'static str> {
        let boundary = self
            .module
            .boundary_machine(slot)
            .ok_or("missing synchronization boundary")?;
        if let Some(worker) = crate::calls::owned_activation::step_worker(self.module, boundary)? {
            return Ok(vec![worker]);
        }
        Ok(match (self.resolve)(slot) {
            Some(TokenCall::Local(machine)) => vec![machine],
            Some(TokenCall::PendingProvider) => {
                crate::descriptor_results::selected_checked_provider_bodies(self.module, boundary)
                    .unwrap_or_default()
            }
            None | Some(TokenCall::Imported(_) | TokenCall::UnresolvedImport) => Vec::new(),
        })
    }

    fn spawn_task(
        &self,
        pool: &mut OriginArena,
        state: &State,
        caller_inputs: usize,
        output: &mut TokenSummary,
        caller: Snapshot,
        worker: MachineId,
        completion_root: &PlacePath,
        pool_root: &PlacePath,
        worker_actuals: &[PlacePath],
    ) {
        let task_held = [
            Held {
                kind: Kind::TaskCompletion,
                resource: completion_root.clone(),
            },
            Held {
                kind: Kind::WorkerCapacity,
                resource: pool_root.clone(),
            },
        ];
        let Some(summary) = self
            .slots
            .slot(worker)
            .and_then(|slot| self.summaries[slot].as_ref())
        else {
            // Recursive spawn cycle (e.g., worker spawns itself directly or
            // mutually recursively). If the worker has no termination guarantee
            // or rank, record an unranked back-edge carrying its TaskCompletion
            // obligation so diverging recursive spawns fail closed.
            let action = match self.module.machine(worker) {
                Some(body)
                    if body.termination == Termination::Terminates || body.ranked_scc.is_some() =>
                {
                    Action::Ranked
                }
                Some(_) => Action::BackEdge,
                None => Action::Unknown,
            };
            output.sites.push(Snapshot {
                machine: caller.machine,
                operation: caller.operation,
                live: task_held.to_vec(),
                action,
                spawned: true,
            });
            return;
        };
        for site in &summary.sites {
            let mut nested = site.clone();
            nested.map_paths(|resource| {
                Self::substitute_path(pool, state, summary.inputs, worker_actuals, false, resource)
            });
            if let Action::Wait(wait) | Action::Callback(wait) = &mut nested.action
                && wait.role == ResourceRole::WorkerCapacity
            {
                wait.target =
                    self.resolve_capacity_target(pool, state, caller_inputs, wait.target.clone());
            }
            if !nested.spawned {
                for held in &task_held {
                    if !nested.live.contains(held) {
                        nested.live.push(held.clone());
                    }
                }
            }
            nested.spawned = true;
            nested.record_paired_channel_slots();
            if !output.sites.contains(&nested) {
                output.sites.push(nested);
            }
        }
        if !summary.handlers.is_empty() {
            output.handlers.push(unknown());
        }
    }

    fn call(
        &self,
        pool: &mut OriginArena,
        state: &State,
        output: &mut TokenSummary,
        caller: Snapshot,
        target: Target,
        actuals: &[PlacePath],
    ) {
        self.call_inner(pool, state, output, caller, target, actuals, false);
    }

    fn call_inner(
        &self,
        pool: &mut OriginArena,
        state: &State,
        output: &mut TokenSummary,
        mut caller: Snapshot,
        target: Target,
        actuals: &[PlacePath],
        separate_activation: bool,
    ) {
        let selection = match target {
            Target::Machine(machine) => Some(TokenCall::Local(machine)),
            Target::Boundary(slot) => (self.resolve)(slot),
        };
        let imported = matches!(selection, Some(TokenCall::Imported(_)));
        let summary = match &selection {
            Some(TokenCall::Imported(summary)) => summary.as_ref(),
            Some(TokenCall::Local(machine)) => {
                let Some(summary) = self
                    .slots
                    .slot(*machine)
                    .and_then(|slot| self.summaries[slot].as_ref())
                else {
                    caller.action = match self.module.machine(*machine) {
                        Some(body)
                            if body.termination == Termination::Terminates
                                || body.ranked_scc.is_some() =>
                        {
                            Action::Ranked
                        }
                        Some(_) => Action::BackEdge,
                        None => Action::Unknown,
                    };
                    output.sites.push(caller);
                    return;
                };
                summary
            }
            Some(TokenCall::UnresolvedImport) => {
                caller.action = Action::MissingImport;
                output.sites.push(caller);
                return;
            }
            Some(TokenCall::PendingProvider) | None => {
                let Target::Boundary(slot) = target else {
                    unreachable!()
                };
                let Some(boundary) = self.module.boundary_machine(slot) else {
                    caller.action = Action::MissingImport;
                    output.sites.push(caller);
                    return;
                };
                let mut record = |action| {
                    output.sites.push(Snapshot {
                        action,
                        ..caller.clone()
                    })
                };
                let is_internal_park = matches!(
                    boundary.declaration.as_ref().map(|decl| decl.execution),
                    Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                        language_core::sealed_intrinsics::ActivationOperation::Park
                            | language_core::sealed_intrinsics::ActivationOperation::ParkShared
                            | language_core::sealed_intrinsics::ActivationOperation::ParkMutable
                    ))
                );
                let is_step_worker = matches!(
                    boundary.declaration.as_ref().map(|decl| decl.execution),
                    Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                        language_core::sealed_intrinsics::ActivationOperation::StepFixed
                            | language_core::sealed_intrinsics::ActivationOperation::StepFixedProgress
                            | language_core::sealed_intrinsics::ActivationOperation::StepSplit
                            | language_core::sealed_intrinsics::ActivationOperation::StepSplitProgress
                    ))
                );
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
                    if is_internal_park {
                        record(Action::InternalPark);
                    } else if declaration.source.published_may_suspend {
                        record(Action::Suspend);
                    }
                }
                if boundary
                    .crash_routes
                    .iter()
                    .any(|route| route.cause == CrashCause::Trap)
                {
                    record(Action::Crash);
                }
                // The selected body contributes its waits in addition to the
                // boundary's declared blocking, suspension and crash effects.
                let Ok(bodies) = self.callees(slot) else {
                    record(Action::Unknown);
                    return;
                };
                if !bodies.is_empty() {
                    for body in bodies {
                        self.call_inner(
                            pool,
                            state,
                            output,
                            caller.clone(),
                            Target::Machine(body),
                            actuals,
                            is_step_worker,
                        );
                    }
                    return;
                }
                if selection.is_none()
                    && task_boundary(self.module, boundary).is_none()
                    && boundary.structural_parameters.iter().any(|input| {
                        carries_token(self.module, input.structural_type)
                            && !(kind(self.module, input.structural_type)
                                == Some(Kind::InterruptMaskGuard)
                                && boundary.declaration.as_ref().is_some_and(|declaration| {
                                    declaration.execution
                                        == terminal_psi::CheckedBoundaryExecution::Provider
                                }))
                    })
                {
                    record(Action::Foreign);
                }
                if !boundary.published_synchronous_entries.is_empty() && !caller.live.is_empty() {
                    record(Action::Unknown);
                }
                return;
            }
        };
        for site in &summary.sites {
            let mut nested = site.clone();
            nested.map_paths(|resource| {
                Self::substitute_path(pool, state, summary.inputs, actuals, imported, resource)
            });
            if let Action::Wait(wait) | Action::Callback(wait) = &mut nested.action
                && wait.role == ResourceRole::WorkerCapacity
            {
                wait.target =
                    self.resolve_capacity_target(pool, state, output.inputs, wait.target.clone());
            }
            if imported {
                nested.machine = caller.machine;
                nested.operation = caller.operation;
            }
            // A stepped worker parks its own activation and returns `Parked`
            // synchronously to the scheduler; the scheduler's held tokens stay
            // on the scheduler's stack and do not cross the worker's park.
            // Spawned tasks execute in independent concurrent activations and
            // never inherit the spawner's held stack tokens either.
            let merge_caller_tokens =
                !nested.spawned && !(separate_activation && nested.action == Action::InternalPark);
            if merge_caller_tokens {
                for held in &caller.live {
                    if !nested.live.contains(held) {
                        nested.live.push(held.clone());
                    }
                }
            }
            nested.record_paired_channel_slots();
            if !output.sites.contains(&nested) {
                output.sites.push(nested);
            }
        }
        if !summary.handlers.is_empty() {
            output.handlers.push(unknown());
        }
    }

    fn append_root(&mut self, machine: &TerminalMachine, result: &mut TokenSummary, handler: bool) {
        self.build(machine.id);
        let slot = self.slots.slot(machine.id).expect("checked registration");
        let summary = self.summaries[slot].as_ref().expect("built registration");
        for site in &summary.sites {
            let mut snapshot = site.clone();
            snapshot.record_paired_channel_slots();
            snapshot.map_paths(|path| {
                if path.root.is_some_and(|root| root < summary.inputs) {
                    unknown()
                } else {
                    path.clone()
                }
            });
            if handler && let Action::Wait(wait) | Action::Callback(wait) = &snapshot.action {
                result.handlers.push(wait.target.clone());
            }
            result.sites.push(snapshot);
        }
    }

    fn build(&mut self, entry: MachineId) {
        let mut active = vec![false; self.module.machines.len()];
        let mut pending = vec![(entry, false)];
        while let Some((identity, finish)) = pending.pop() {
            // Missing callees produce Unknown at the exact calling site.
            let Some(index) = self.slots.slot(identity) else {
                continue;
            };
            let machine = &self.module.machines[index];
            if self.summaries[index].is_some() {
                continue;
            }
            if finish {
                self.summaries[index] = Some(self.body(machine));
                active[index] = false;
            } else if !active[index] {
                active[index] = true;
                pending.push((identity, true));
                pending.extend(
                    machine
                        .module_invocations()
                        .map(|call| (call.inputs.callee, false)),
                );
                pending.extend(
                    machine
                        .operations()
                        .filter_map(|operation| self.callbacks(machine, operation))
                        .flatten()
                        .map(|callee| (callee, false)),
                );
                for call in machine.boundary_invocations() {
                    if let Some(boundary) = self.module.boundary_machine(call.boundary)
                        && matches!(
                            task_boundary(self.module, boundary),
                            Some(TaskBoundary::Start | TaskBoundary::TryStart)
                        )
                        && let Some(worker) = task_worker(self.module, boundary)
                    {
                        pending.push((worker, false));
                    }
                    // Failed resolution is reported at the exact site in call().
                    if let Ok(bodies) = self.callees(call.boundary) {
                        pending.extend(bodies.into_iter().map(|callee| (callee, false)));
                    }
                }
            }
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
    let offsets = module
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
            first
        })
        .collect();
    let task_offset = offset;
    let Ok(slots) = MachineSlots::new(module) else {
        if let Some(machine) = module.machines.first() {
            result.sites.push(Snapshot {
                machine: machine.id,
                operation: location(machine),
                action: Action::Unknown,
                live: Vec::new(),
                spawned: false,
            });
        }
        return result;
    };
    let catalog = &module.types.structural_types;
    let token_kinds_by_slot: Vec<&'static [Kind]> = catalog
        .iter()
        .map(|row| token_kinds(module, row.id))
        .collect();
    let is_task_by_slot: Vec<bool> = catalog
        .iter()
        .map(|row| is_task_type(module, row.id))
        .collect();
    let mut carries_token_by_slot: Vec<bool> = token_kinds_by_slot
        .iter()
        .map(|kinds| !kinds.is_empty())
        .collect();
    let mut reverse_edges: Vec<Vec<usize>> = vec![Vec::new(); catalog.len()];
    let mut bfs_queue: Vec<usize> = carries_token_by_slot
        .iter()
        .enumerate()
        .filter_map(|(slot, &has)| has.then_some(slot))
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
            if !carries_token_by_slot[parent_slot] {
                carries_token_by_slot[parent_slot] = true;
                bfs_queue.push(parent_slot);
            }
        }
    }
    let core_op_by_machine: Vec<Option<CoreOperation>> = module
        .machines
        .iter()
        .map(|machine| core_operation(module, machine))
        .collect();
    let token_free_module = !carries_token_by_slot.iter().any(|&has| has)
        && !is_task_by_slot.iter().any(|&has| has)
        && !core_op_by_machine.iter().any(Option::is_some)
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
        summaries: vec![None; module.machines.len()],
        offsets,
        task_offset,
        callable_values: std::cell::OnceCell::new(),
        token_kinds_by_slot,
        carries_token_by_slot,
        is_task_by_slot,
        token_free_module,
        core_op_by_machine,
    };
    if let Some(entry) = entry {
        analysis.build(entry);
        if let Some(summary) = analysis
            .slots
            .slot(entry)
            .and_then(|slot| analysis.summaries[slot].as_ref())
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
