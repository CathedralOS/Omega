// Operation-permission checking for governed structural and scalar domains.
// We trace every memory access in a machine back to the live storage backings
// that supply it, then walk callers through `PermissionsContext::incoming`
// (both direct calls and `prepare`-captured activation inputs) to verify that
// every execution path satisfies the domain's access policy: reader/writer
// allowlists, field observation demands (Inaccessible, Stable, External,
// Atomic), binding-private exposure, and boundary reach.
//
// Each rule is checked independently via `RuleJudgment` and `Permissions::route`:
// only two Booleans (`granted`, `encountered`) travel through each `(Subject,
// granted, encountered)` memo key. That keeps the search bounded over the
// subject graph instead of enumerating call-string combinations across callers.
// Each validation owns its graph, completed unrestricted branches and shared
// permission states. Workers clear their caller substitutions after each machine.

// Scope boundary: this module enforces access policies on memory operations.
// Exact membership transfers, cast establishment routes, and whole-value routed
// replacements are checked in the parent `structural_qualifications` module.

use super::*;
use crate::borrowed_storage::Projection;
use crate::descriptor_lifetimes::{
    ActivationAccess, DescriptorContentsQuery, DescriptorContentsStep, DescriptorFlowSource,
    DescriptorPosition,
};
use crate::descriptor_results::contents::ByteSequenceAccess;
use crate::descriptor_results::{
    DescriptorActualInputs, DescriptorAnalysis, DescriptorCallOrigin, DescriptorDefinition,
    DescriptorMachine, DescriptorPayloadTarget, DescriptorSlotKind, DescriptorSourceOrigin,
    contents_membership_path, require_unchanged_produced_payload_in, terminal_payload_contract,
};
use crate::module_analyses::DescriptorRowView;
use access_vocabulary::AccessOperation;

use std::hash::{BuildHasher, Hash};

const FLAT_MAP_INLINE_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

// Inline-16-to-open-addressed flat map for permission answers, callers, and
// visited subjects. Storing the 64-bit hash beside each key lets misses skip
// deep `Subject` path comparisons, and the linear scan stays allocation-free
// for the small tables that dominate per-rule judgments.
struct FlatMap<K, V> {
    rows: Vec<(u64, K, V)>, // Dense insertion-order `(hash, key, value)` entries.
    slots: Option<Box<[u32]>>, // Power-of-two linear-probing index into `rows`; `None` while `rows.len() <= FLAT_MAP_INLINE_LIMIT`.
}

impl<K, V> Default for FlatMap<K, V> {
    fn default() -> Self {
        Self {
            rows: Vec::new(),
            slots: None,
        }
    }
}

impl<K: Eq + Hash, V> FlatMap<K, V> {
    #[inline]
    fn key_hash(key: &K) -> u64 {
        arena::BuildIndexHasher.hash_one(key)
    }

    fn get(&self, key: &K) -> Option<&V> {
        let key_hash = Self::key_hash(key);
        self.get_by(key_hash, |existing_key| existing_key == key)
    }

    fn get_by(&self, key_hash: u64, matches: impl Fn(&K) -> bool) -> Option<&V> {
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut slot_index = (key_hash as usize) & mask;
            loop {
                let slot_value = slots[slot_index];
                if slot_value == EMPTY_SLOT {
                    return None;
                }
                let (existing_hash, existing_key, existing_value) = &self.rows[slot_value as usize];
                if *existing_hash == key_hash && matches(existing_key) {
                    return Some(existing_value);
                }
                slot_index = (slot_index + 1) & mask;
            }
        }
        self.rows
            .iter()
            .find_map(|(existing_hash, existing_key, existing_value)| {
                (*existing_hash == key_hash && matches(existing_key)).then_some(existing_value)
            })
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_SLOT; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (row_index, (entry_hash, _, _)) in self.rows.iter().enumerate() {
            let mut slot_index = (*entry_hash as usize) & mask;
            while slots[slot_index] != EMPTY_SLOT {
                slot_index = (slot_index + 1) & mask;
            }
            slots[slot_index] = row_index as u32;
        }
        self.slots = Some(slots);
    }

    fn insert(&mut self, key: K, value: V) {
        let key_hash = Self::key_hash(&key);
        if let Some(slots) = &mut self.slots {
            let mask = slots.len() - 1;
            let mut slot_index = (key_hash as usize) & mask;
            loop {
                let slot_value = slots[slot_index];
                if slot_value == EMPTY_SLOT {
                    let row_index = self.rows.len();
                    self.rows.push((key_hash, key, value));
                    // 70% load factor without float math or integer division.
                    if self.rows.len() * 10 >= slots.len() * 7 {
                        let next_slot_count = slots.len() * 2;
                        self.rebuild_slots(next_slot_count);
                    } else {
                        slots[slot_index] = row_index as u32;
                    }
                    return;
                }
                let (existing_hash, existing_key, existing_value) =
                    &mut self.rows[slot_value as usize];
                if *existing_hash == key_hash && *existing_key == key {
                    *existing_value = value;
                    return;
                }
                slot_index = (slot_index + 1) & mask;
            }
        }

        for (existing_hash, existing_key, existing_value) in &mut self.rows {
            if *existing_hash == key_hash && *existing_key == key {
                *existing_value = value;
                return;
            }
        }
        self.rows.push((key_hash, key, value));
        if self.rows.len() > FLAT_MAP_INLINE_LIMIT {
            let initial_slot_count = (self.rows.len() * 2)
                .next_power_of_two()
                .max(FLAT_MAP_INLINE_LIMIT * 4);
            self.rebuild_slots(initial_slot_count);
        }
    }

    #[cfg(test)]
    fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    fn clear(&mut self) {
        self.rows.clear();
        if let Some(slots) = &mut self.slots {
            slots.fill(EMPTY_SLOT);
        }
    }
}

pub(super) fn sorted_contains<T: Ord>(sorted: &[T], target: &T) -> bool {
    let Some(first) = sorted.first() else {
        return false;
    };
    match target.cmp(first) {
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => {}
    }
    let last_index = sorted.len() - 1;
    match target.cmp(&sorted[last_index]) {
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => {}
    }
    if last_index <= 1 {
        return false;
    }
    sorted[1..last_index].binary_search(target).is_ok()
}

pub(super) fn sorted_index_by_u64_id<T>(
    sorted: &[T],
    target: u64,
    key: impl Fn(&T) -> u64,
) -> Option<usize> {
    let first = key(sorted.first()?);
    if target <= first {
        return (target == first).then_some(0);
    }
    let last_index = sorted.len() - 1;
    let last = key(&sorted[last_index]);
    if target >= last {
        return (target == last).then_some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    // Probe dense 1-based (`target - 1`) and dense-offset (`target - first`)
    // positions in O(1) before falling back to binary search on sparse slices.
    if let Some(slot) = target
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted
            .get(slot)
            .is_some_and(|candidate| key(candidate) == target)
    {
        return Some(slot);
    }
    if let Some(offset) = target
        .checked_sub(first)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted
            .get(offset)
            .is_some_and(|candidate| key(candidate) == target)
    {
        return Some(offset);
    }
    sorted[1..last_index]
        .binary_search_by_key(&target, key)
        .ok()
        .map(|slot| 1 + slot)
}

pub(super) fn equal_range_bounds_by_key<T, K: Ord>(
    rows: &[T],
    target: &K,
    key: impl Fn(&T) -> K,
) -> std::ops::Range<usize> {
    let Some(first) = rows.first() else {
        return 0..0;
    };
    let first_key = key(first);
    if *target < first_key {
        return 0..0;
    }
    let last_index = rows.len() - 1;
    let last_key = key(&rows[last_index]);
    if *target > last_key {
        return rows.len()..rows.len();
    }
    if *target == first_key {
        if *target == last_key {
            return 0..rows.len();
        }
        if key(&rows[1]) != *target {
            return 0..1;
        }
        let end = 2 + rows[2..last_index].partition_point(|row| key(row) == *target);
        return 0..end;
    }
    if last_index <= 1 {
        return if *target == last_key { 1..2 } else { 1..1 };
    }
    let start = 1 + rows[1..last_index].partition_point(|row| key(row) < *target);
    if *target == last_key {
        return start..rows.len();
    }
    if key(&rows[start]) != *target {
        return start..start;
    }
    if key(&rows[start + 1]) != *target {
        return start..(start + 1);
    }
    let end = start + 2 + rows[start + 2..last_index].partition_point(|row| key(row) == *target);
    start..end
}

pub(super) fn insert_sorted_unique<T: Ord>(sorted: &mut Vec<T>, value: T) -> bool {
    let Some(last) = sorted.last() else {
        sorted.push(value);
        return true;
    };
    match last.cmp(&value) {
        std::cmp::Ordering::Less => {
            sorted.push(value);
            return true;
        }
        std::cmp::Ordering::Equal => return false,
        std::cmp::Ordering::Greater => {}
    }
    match value.cmp(&sorted[0]) {
        std::cmp::Ordering::Less => {
            sorted.insert(0, value);
            return true;
        }
        std::cmp::Ordering::Equal => return false,
        std::cmp::Ordering::Greater => {}
    }
    let last_index = sorted.len() - 1;
    if last_index <= 1 {
        sorted.insert(1, value);
        return true;
    }
    match sorted[1..last_index].binary_search(&value) {
        Ok(_) => false,
        Err(pos) => {
            sorted.insert(1 + pos, value);
            true
        }
    }
}

// Reuse a judgment only for this function, instruction and value. The
// same helper can receive different storage on its separate invocations.
#[derive(Clone, Default)]
struct SubjectCallers {
    subjects: Vec<Subject>,
    has_empty_actuals: bool,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Subject {
    machine: MachineId,
    position: DescriptorPosition,
    source: DescriptorSourceOrigin,
    /// A preparation can identify the caller's storage after its activation
    /// has returned. That caller is then no longer an executing principal.
    active_principal: bool,
    /// The public input selected at this caller's invocation. Its policy
    /// applies to this argument even if the realization uses a bare formal.
    public_input: Option<PublicInput>,
}
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct PublicInput {
    contract: PublicRequirement,
    ordinal: usize,
    selected: Vec<StructuralPathSegment>,
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum PublicRequirement {
    Checked(semantic_vocabulary::ContractId),
    Boundary(semantic_vocabulary::BoundaryMachineId),
    // Available only while proving the source conformance whose generated
    // entry forwards the requirement's formal to this implementation.
    SourceWitness {
        entry: MachineId,
        declaration: terminal_psi::TerminalIdentityIndex,
        callable: terminal_psi::TerminalIdentityIndex,
    },
}

impl PublicRequirement {
    fn formals(
        self,
        module: &TerminalModule,
    ) -> Option<&[terminal_psi::StructuralParameterDeclaration]> {
        match self {
            Self::Checked(id) => Some(&module.declaration_contract(id)?.structural_parameters),
            Self::Boundary(id) => Some(&module.boundary_machine(id)?.structural_parameters),
            Self::SourceWitness { entry, .. } => {
                Some(&module.machine(entry)?.structural_parameters)
            }
        }
    }
}

type Caller = (
    schema_reflection::CallableDescription,
    StructuralEstablishmentRoute,
);

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum PolicyRequirement {
    Structural(StructuralDomainId, Vec<StructuralPathSegment>, bool),
    Scalar(semantic_vocabulary::ScalarDomainId),
}

struct RuleJudgment<'a> {
    target: &'a Subject,
    allowed: &'a [Caller],
    original: &'a Subject,
    denial: &'static str,
    // `None` marks an in-flight DFS visit (cycle detection); `Some(res)` is a completed answer.
    answers: FlatMap<(Subject, bool, bool), Option<Judged<bool>>>,
}

enum IncomingAccess<'a> {
    Direct(
        Judged<Option<PublicRequirement>>,
        DescriptorActualInputs<'a>,
    ),
    Prepared(DescriptorActualInputs<'a>),
}

// During one validation the descriptor graph, incoming arguments and public
// contracts are fixed. Share only the direct substitutions for an exact
// subject. Each access still walks these edges under its own policy, with
// its own principal, recursion and retained-owner state.
#[derive(Default)]
struct CallerShard {
    edges: FlatMap<Subject, std::sync::Arc<SubjectCallers>>,
    subjects: usize,
}

impl CallerShard {
    fn remember(&mut self, subject: &Subject, callers: &std::sync::Arc<SubjectCallers>) {
        // Bound both keys and fan-out. The per-machine table still covers
        // leaves, large substitutions and any evicted edges.
        let cost = 1 + callers.subjects.len();
        if cost > 1024 || self.edges.get(subject).is_some() {
            return;
        }
        if cost > 1024 - self.subjects {
            self.edges.clear();
            self.subjects = 0;
        }
        self.edges.insert(subject.clone(), callers.clone());
        self.subjects += cost;
    }
}

// Only declared, unqualified inputs with no producing instruction can
// share a path judgment across call sites. Keep the same uniqueness and
// carrier checks as terminal_payload_contract, query and requirements.
const WHOLE_ARG_READ_OK: u8 = 1 << 0;
const WHOLE_ARG_WRITE_OK: u8 = 1 << 1;
const WHOLE_ARG_READ_BLOCKED: u8 = 1 << 2;
const WHOLE_ARG_WRITE_BLOCKED: u8 = 1 << 3;
const WHOLE_INCOMING_READ_OK: u8 = 1 << 4;
const WHOLE_INCOMING_WRITE_OK: u8 = 1 << 5;
const WHOLE_INCOMING_READ_BLOCKED: u8 = 1 << 6;
const WHOLE_INCOMING_WRITE_BLOCKED: u8 = 1 << 7;

#[inline]
fn whole_bits(is_incoming: bool, may_write: bool) -> (u8, u8, u8) {
    match (is_incoming, may_write) {
        (false, false) => (WHOLE_ARG_READ_OK, WHOLE_ARG_READ_BLOCKED, WHOLE_ARG_READ_OK),
        (false, true) => (
            WHOLE_ARG_WRITE_OK,
            WHOLE_ARG_WRITE_BLOCKED,
            WHOLE_ARG_WRITE_OK | WHOLE_ARG_READ_OK,
        ),
        (true, false) => (
            WHOLE_INCOMING_READ_OK,
            WHOLE_INCOMING_READ_BLOCKED,
            WHOLE_INCOMING_READ_OK,
        ),
        (true, true) => (
            WHOLE_INCOMING_WRITE_OK,
            WHOLE_INCOMING_WRITE_BLOCKED,
            WHOLE_INCOMING_WRITE_OK | WHOLE_INCOMING_READ_OK,
        ),
    }
}

#[derive(Default)]
struct BareParameters {
    machines: Vec<BareInputs>,
    whole_states: Box<[std::sync::atomic::AtomicU8]>,
}

struct BareInputs {
    machine: MachineId,
    entry: BlockId,
    inputs: Vec<(PlaceId, StructuralTypeId, u32)>,
}

impl BareParameters {
    fn new(context: &PermissionsContext<'_>) -> Self {
        let mut next_slot: u32 = 0;
        let machines = context
            .by_id
            .iter()
            .filter_map(|descriptor| {
                let body = context.machine(descriptor.id).ok()?;
                let mut inputs = Vec::new();
                for formal in &body.structural_parameters {
                    let root = formal.place;
                    if formal.qualifications.is_empty()
                        && formal.projected_qualifications.is_empty()
                        && descriptor.place_types.get(&root) == Some(&formal.structural_type)
                        && descriptor.unique_place(root).is_some_and(|row| {
                            row.producer.is_none()
                                && matches!(row.definition, DescriptorDefinition::Parameter { .. })
                        })
                        && crate::arrival_parameter(body, root)
                            .is_some_and(|declared| std::ptr::eq(declared, formal))
                    {
                        let slot = next_slot;
                        next_slot = next_slot.saturating_add(1);
                        inputs.push((root, formal.structural_type, slot));
                    }
                }
                Some(BareInputs {
                    machine: body.id,
                    entry: body.entry,
                    inputs,
                })
            })
            .collect();
        let whole_states = (0..next_slot as usize)
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect();
        Self {
            machines,
            whole_states,
        }
    }

    fn whole_slot(
        &self,
        machine: MachineId,
        root: PlaceId,
    ) -> Option<(BlockId, StructuralTypeId, usize)> {
        let index = sorted_index_by_u64_id(&self.machines, machine.get(), |row| row.machine.get())?;
        let BareInputs { entry, inputs, .. } = &self.machines[index];
        let &(_, carrier, slot) = inputs.iter().find(|(place, _, _)| *place == root)?;
        Some((*entry, carrier, slot as usize))
    }

    fn get(&self, subject: &Subject) -> Option<(BlockId, StructuralTypeId)> {
        if subject.public_input.is_some() {
            return None;
        }
        let root = match &subject.source {
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument { source, .. }) => {
                *source
            }
            DescriptorSourceOrigin::IncomingContents { query, .. } => query.root,
            DescriptorSourceOrigin::IncomingSlot(location) => location.root,
            DescriptorSourceOrigin::Backing(_)
            | DescriptorSourceOrigin::OwnerBacking(_)
            | DescriptorSourceOrigin::Provider(_) => return None,
        };
        let (entry, carrier, _) = self.whole_slot(subject.machine, root)?;
        Some((entry, carrier))
    }
}

// A successful, position-independent projection of a bare parameter has
// the same type and scalar policies in every machine in this validation.
// Retain only paths which produced no requirements. Caller substitution,
// principal checks and the DFS still use the original source and position.
#[derive(PartialEq, Eq, Hash)]
struct UnrestrictedBinding {
    carrier: StructuralTypeId,
    contents: Option<Vec<DescriptorContentsStep>>,
    projection: Projection,
    include_contents: bool,
}

struct PermissionsContext<'a> {
    shared_callers: Box<[std::sync::Mutex<CallerShard>]>,
    unrestricted: UnrestrictedBranches,
    module: &'a TerminalModule,
    any_scalar_rules: bool,
    governed_scalars: GovernedScalars<'a>,
    graph: DescriptorRowView<'a>,
    // All checked alternatives, including those without a policy route.
    checked_boundaries: std::sync::OnceLock<Vec<semantic_vocabulary::BoundaryMachineId>>,
    // Each public requirement accounts for every selected target body.
    routed_providers: Vec<(semantic_vocabulary::BoundaryMachineId, MachineId)>,
    // Inventory roots never participate in executable boundary dispatch.
    review_members: Vec<(semantic_vocabulary::BoundaryMachineId, MachineId)>,
    // Sorted private helpers that cannot be entered directly from outside a
    // package (never public, separately callable, or provider realizations).
    private_helpers: Vec<MachineId>,
    /// The same rows sorted by machine, for lookup and for checking callers
    /// in a fixed order.
    by_id: Vec<&'a DescriptorMachine>,
    // One borrowed lookup serves this pass. Source declarations and
    // blocks keep their original order in the module.
    declarations: Vec<(&'a TerminalMachine, Vec<&'a terminal_psi::Block>)>,
    // These rows borrow original calls. No operand vectors, descriptor
    // queries or transitive call paths are copied into this index.
    incoming: Vec<(
        MachineId,
        MachineId,
        DescriptorPosition,
        terminal_psi::InvocationOwner,
        IncomingAccess<'a>,
    )>,
}

struct Permissions<'ctx, 'a> {
    ctx: &'ctx PermissionsContext<'a>,
    analysis: DescriptorAnalysis<'a>,
    unrestricted_bindings: FlatMap<UnrestrictedBinding, ()>,
    subject_callers: FlatMap<Subject, std::sync::Arc<SubjectCallers>>,
}

impl<'a> std::ops::Deref for Permissions<'_, 'a> {
    type Target = PermissionsContext<'a>;

    fn deref(&self) -> &Self::Target {
        self.ctx
    }
}

impl<'ctx, 'a> Permissions<'ctx, 'a> {
    fn new(ctx: &'ctx PermissionsContext<'a>, analysis: DescriptorAnalysis<'a>) -> Self {
        Self {
            ctx,
            analysis,
            unrestricted_bindings: FlatMap::default(),
            subject_callers: FlatMap::default(),
        }
    }
}

fn failure(machine: MachineId, detail: &'static str) -> StructuralQualificationError {
    StructuralQualificationError {
        violation: None,
        machine: Some(machine),
        detail,
    }
}
impl<'a> PermissionsContext<'a> {
    fn direct_calling_signature(&self, boundary: semantic_vocabulary::BoundaryMachineId) -> bool {
        let Ok(signature) = self.module.boundary_calling_abi(boundary) else {
            return false;
        };
        let Ok(storage) = &signature.storage else {
            return false;
        };
        if signature
            .formals
            .iter()
            .any(|formal| formal.callback.is_some())
            || !storage.telescope.binders.is_empty()
            || !storage.telescope.direct_callbacks.is_empty()
        {
            return false;
        }

        // A checked provider can have a calling signature too. The routed
        // subset contains only requirements named by an access policy.
        // Do not use absence from that subset as evidence of a native call.
        let checked = self.checked_boundaries.get_or_init(|| {
            let interfaces = &self.module.interfaces;
            let mut boundaries: Vec<_> = interfaces
                .provider_candidates
                .iter()
                .map(|candidate| candidate.boundary)
                .chain(
                    interfaces
                        .provider_exports
                        .iter()
                        .flat_map(|export| &export.members)
                        .map(|member| member.boundary),
                )
                .chain(self.review_members.iter().map(|member| member.0))
                .collect();
            boundaries.sort_unstable();
            boundaries.dedup();
            boundaries
        });
        !sorted_contains(checked, &boundary)
    }

    fn declaration(&self, identity: MachineId) -> Judged<usize> {
        sorted_index_by_u64_id(&self.declarations, identity.get(), |(body, _)| {
            body.id.get()
        })
        .ok_or_else(|| {
            failure(
                identity,
                "the compiler cannot find the function performing this access",
            )
        })
    }
    fn machine(&self, identity: MachineId) -> Judged<&'a TerminalMachine> {
        Ok(self.declarations[self.declaration(identity)?].0)
    }
    fn block(&self, identity: MachineId, block: BlockId) -> Judged<&'a terminal_psi::Block> {
        let blocks = &self.declarations[self.declaration(identity)?].1;
        sorted_index_by_u64_id(blocks, block.get(), |row| row.id.get())
            .map(|index| blocks[index])
            .ok_or_else(|| failure(identity, "memory access has no original block"))
    }
    fn original_call(
        &self,
        caller: MachineId,
        position: DescriptorPosition,
        owner: terminal_psi::InvocationOwner,
    ) -> Judged<terminal_psi::ModuleInvocationInputs<'a>> {
        let block = self.block(caller, position.0)?;
        match owner {
            terminal_psi::InvocationOwner::Operation(id) => block.operations
                .get(position.1 as usize)
                .filter(|operation| operation.id == id)
                .and_then(|operation| operation.module_invocation()),
            terminal_psi::InvocationOwner::InvokeNoNormal(edge)
                if position.1 as usize == block.operations.len()
                    && matches!(block.terminator, terminal_psi::Terminator::InvokeNoNormal { edge: actual, .. } if actual == edge) =>
            {
                block.terminator.module_invocation()
            }
            _ => None,
        }.ok_or_else(|| failure(caller,
            "memory access call has no supported original invocation"))
    }
    fn descriptor(&self, identity: MachineId) -> Judged<&'a DescriptorMachine> {
        sorted_index_by_u64_id(&self.by_id, identity.get(), |row| row.id.get())
            .map(|index| self.by_id[index])
            .ok_or_else(|| {
                failure(
                    identity,
                    "the compiler cannot trace this value through its storage history",
                )
            })
    }
}
impl<'a> Permissions<'_, 'a> {
    fn requirements(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
        include_contents: bool,
        requirements: &mut Vec<PolicyRequirement>,
    ) -> Judged<()> {
        let body = self.machine(machine)?;
        let contract = terminal_payload_contract(body, query.root).ok_or_else(|| {
            failure(
                machine,
                "the compiler cannot identify the access rules on this value",
            )
        })?;
        query
            .validate_indexed(self.analysis.type_index(), contract.carrier)
            .ok_or_else(|| {
                failure(
                    machine,
                    "this operation does not select a part of its declared value",
                )
            })?;
        // Reserving a home declares what a later store must deliver; it
        // does not install that value's rules on empty storage. Exempt
        // only a positively proved, untouched empty producer. A moved-out
        // hole or an unknown write cannot recreate that initial state.
        let descriptor = self.descriptor(machine)?;
        let producer = sorted_index_by_u64_id(&descriptor.places, query.root.get(), |place| {
            place.place.get()
        })
        .and_then(|index| descriptor.places[index].producer);
        if let Some(producer) = producer {
            let empty = self
                .block(machine, producer.0)?
                .operations
                .get(producer.1 as usize)
                .is_some_and(|operation| {
                    matches!(operation.kind, OperationKind::EstablishStructuralLocal {})
                });
            if empty
                && require_unchanged_produced_payload_in(
                    &self.module.types.structural_types,
                    self.graph,
                    &mut self.analysis,
                    machine,
                    producer,
                    position,
                    &crate::descriptor_lifetimes::DescriptorLocation::whole(query.root),
                )
                .is_ok()
            {
                return Ok(());
            }
        }
        let selected =
            contents_membership_path(self.analysis.type_index(), contract.carrier, &query.steps)
                .ok_or_else(|| {
                    failure(
                        machine,
                        "the compiler cannot match this access to its declared field",
                    )
                })?;
        self.policy_requirements(
            machine,
            &selected,
            &contract.qualifications,
            contract.projected_qualifications.iter(),
            include_contents,
            requirements,
        )?;
        self.scalar_policy_requirements(
            contract.carrier,
            &selected,
            include_contents,
            requirements,
        );
        Ok(())
    }

    fn push_scalar_set(
        &self,
        set: semantic_vocabulary::ScalarQualificationSetId,
        requirements: &mut Vec<PolicyRequirement>,
    ) {
        push_scalar_set(self.module, set, requirements);
    }

    fn scalar_policy_requirements(
        &self,
        carrier: StructuralTypeId,
        selected: &[StructuralPathSegment],
        include_contents: bool,
        requirements: &mut Vec<PolicyRequirement>,
    ) {
        if !self.any_scalar_rules {
            return;
        }
        let types = self.analysis.type_index();
        let (base_carrier, tail) = match selected
            .iter()
            .rposition(|segment| matches!(segment, StructuralPathSegment::AllElements))
        {
            Some(index) => {
                let Some(resolved) =
                    crate::qualification_path_carrier(types, carrier, &selected[..=index])
                else {
                    return;
                };
                (resolved, &selected[index + 1..])
            }
            None => (carrier, selected),
        };
        if let Some(field) = crate::runtime_structural_field(types, base_carrier, tail) {
            self.push_scalar_set(
                crate::scalar_qualifications::field_qualifications(self.module, field.id),
                requirements,
            );
        } else if let Some(tip) = crate::runtime_structural_path_tip(types, base_carrier, tail) {
            match &tip.shape {
                StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::AtomicCell(_) => {
                    self.push_scalar_set(
                        crate::scalar_qualifications::primitive_qualifications(self.module, tip.id),
                        requirements,
                    );
                }
                _ if include_contents => {
                    collect_governed_scalar_requirements(self.module, types, tip.id, requirements);
                }
                _ => {}
            }
        }
        if requirements.len() > 1 {
            requirements.sort();
            requirements.dedup();
        }
    }

    fn policy_requirements<'input>(
        &self,
        machine: MachineId,
        selected: &[StructuralPathSegment],
        whole: &[StructuralDomainId],
        projected: impl Iterator<Item = &'input StructuralPathQualification>,
        include_contents: bool,
        requirements: &mut Vec<PolicyRequirement>,
    ) -> Judged<()> {
        let mut add = |id, prefix: &[StructuralPathSegment]| -> Judged<()> {
            let row = domain(self.module, id)
                .ok_or_else(|| failure(machine, "memory access names an absent domain"))?;
            if row.access_policy.is_none() {
                return Ok(());
            }
            let relative = if prefix.len() <= selected.len()
                && (StructuralPathQualification::selected_suffix(prefix, &selected[..prefix.len()])
                    .is_some()
                    || StructuralPathQualification::selected_suffix(
                        &selected[..prefix.len()],
                        prefix,
                    )
                    .is_some())
            {
                selected[prefix.len()..].to_vec()
            } else if include_contents
                && selected.len() < prefix.len()
                && (StructuralPathQualification::selected_suffix(prefix, selected).is_some()
                    || StructuralPathQualification::selected_suffix(
                        selected,
                        &prefix[..selected.len()],
                    )
                    .is_some())
            {
                // Observing a whole value also observes its governed parts.
                Vec::new()
            } else {
                return Ok(());
            };
            if relative
                .iter()
                .any(|segment| matches!(segment, StructuralPathSegment::Referent))
            {
                return Err(failure(
                    machine,
                    "access through a reference stored inside this value has not been checked yet",
                ));
            }
            requirements.push(PolicyRequirement::Structural(
                id,
                relative,
                include_contents,
            ));
            Ok(())
        };
        for id in whole {
            add(*id, &[])?;
        }
        for row in projected {
            add(row.domain, &row.path)?;
        }
        if requirements.len() > 1 {
            requirements.sort();
            requirements.dedup();
        }
        Ok(())
    }
    // A shared slice formed here from an opaque native address has no
    // lending activation. Check reads against the typed formation. A
    // parameter, captured backing or upgraded loan still needs its lender.
    fn local_native_slice(&self, machine: MachineId, source: &DescriptorSourceOrigin) -> bool {
        let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::NativeAddress {
            machine: owner,
            opaque: true,
            parameters,
            place,
            carrier,
            projection,
            ..
        }) = source
        else {
            return false;
        };
        if *owner != machine
            || !parameters.is_empty()
            || projection.upgraded_mutability
            || projection.is_native_enclosing_storage()
            || !self
                .descriptor(machine)
                .is_ok_and(|body| body.place_types.get(place) == Some(carrier))
        {
            return false;
        }
        let types = self.analysis.type_index();
        types.find(*carrier).is_some_and(|ty| {
            ty.shape.native_slice_access() == Some(terminal_psi::StructuralAccess::SharedBorrow)
                && match ty.shape {
                    StructuralTypeShape::ElementView { element, .. } => {
                        boundary_accesses::inline_data(types, element)
                            && crate::shared_mutation_indexed(types, element, &[])
                                == crate::SharedMutation::None
                    }
                    StructuralTypeShape::ByteSequence(_) => true,
                    _ => false,
                }
        })
    }

    fn backing_requirements(
        &mut self,
        subject: &Subject,
        include_contents: bool,
        requirements: &mut Vec<PolicyRequirement>,
    ) -> Judged<PlaceId> {
        let candidate = self
            .unrestricted
            .parameters
            .get(subject)
            .and_then(|(_, carrier)| {
                let (root, contents, projection) = match &subject.source {
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        source,
                        projection,
                    }) => (*source, None, projection),
                    DescriptorSourceOrigin::IncomingContents { query, projection } => {
                        (query.root, Some(query.steps.as_slice()), projection)
                    }
                    DescriptorSourceOrigin::IncomingSlot(_)
                    | DescriptorSourceOrigin::Backing(_)
                    | DescriptorSourceOrigin::OwnerBacking(_)
                    | DescriptorSourceOrigin::Provider(_) => return None,
                };
                Some((carrier, root, contents, projection))
            });
        if let Some((carrier, root, contents, projection)) = candidate {
            let binding_hash = {
                use std::hash::Hasher;
                let mut hasher = arena::BuildIndexHasher.build_hasher();
                carrier.hash(&mut hasher);
                contents.hash(&mut hasher);
                projection.hash(&mut hasher);
                include_contents.hash(&mut hasher);
                hasher.finish()
            };
            if self
                .unrestricted_bindings
                .get_by(binding_hash, |known| {
                    known.carrier == carrier
                        && known.include_contents == include_contents
                        && known.contents.as_deref() == contents
                        && known.projection == *projection
                })
                .is_some()
            {
                return Ok(root);
            }
            let mut used_position = false;
            let query = self.bind_query(subject.machine, &subject.source, &mut used_position)?;
            self.requirements(
                subject.machine,
                subject.position,
                &query,
                include_contents,
                requirements,
            )?;
            if !used_position && requirements.is_empty() {
                if self.unrestricted_bindings.rows.len() >= 1024 {
                    self.unrestricted_bindings.clear();
                }
                self.unrestricted_bindings.insert(
                    UnrestrictedBinding {
                        carrier,
                        contents: contents.map(<[_]>::to_vec),
                        projection: projection.clone(),
                        include_contents,
                    },
                    (),
                );
            }
            return Ok(query.root);
        }
        let mut used_position = false;
        let query = self.bind_query(subject.machine, &subject.source, &mut used_position)?;
        self.requirements(
            subject.machine,
            subject.position,
            &query,
            include_contents,
            requirements,
        )?;
        Ok(query.root)
    }

    fn query(
        &self,
        machine: MachineId,
        origin: &DescriptorSourceOrigin,
    ) -> Judged<DescriptorContentsQuery> {
        self.bind_query(machine, origin, &mut false)
    }

    fn bind_query(
        &self,
        machine: MachineId,
        origin: &DescriptorSourceOrigin,
        used_position: &mut bool,
    ) -> Judged<DescriptorContentsQuery> {
        let storage;
        let (query, projection) = match origin {
            DescriptorSourceOrigin::IncomingSlot(location) => {
                return Ok(DescriptorContentsQuery::from_location(location));
            }
            DescriptorSourceOrigin::IncomingContents { query, projection } => (query, projection),
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::NativeAddress {
                place,
                projection,
                ..
            }) if self.local_native_slice(machine, origin) => {
                storage = DescriptorContentsQuery {
                    root: *place,
                    steps: Vec::new(),
                };
                (&storage, projection)
            }
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                source,
                projection,
            }) => {
                storage = DescriptorContentsQuery {
                    root: *source,
                    steps: Vec::new(),
                };
                (&storage, projection)
            }
            _ => {
                return Err(failure(
                    machine,
                    "memory access backing or invocation scope is unresolved",
                ));
            }
        };
        let record = self.descriptor(machine)?;
        let root = *record
            .place_types
            .get(&query.root)
            .ok_or_else(|| failure(machine, "memory access backing has no declared carrier"))?;
        query
            .access_bound(
                self.analysis.type_index(),
                root,
                projection,
                matches!(origin, DescriptorSourceOrigin::IncomingContents { .. }),
                |at| {
                    *used_position = true;
                    record.flow.contains_key(&at)
                },
            )
            .ok_or_else(|| failure(machine, "memory access backing path is unresolved"))
    }

    fn public_input(
        &self,
        public: PublicRequirement,
        callee: MachineId,
        query: &DescriptorContentsQuery,
    ) -> Judged<PublicInput> {
        let body = self.machine(callee)?;
        let ordinal = body
            .structural_parameters
            .iter()
            .position(|formal| formal.place == query.root)
            .ok_or_else(|| failure(callee, "the accessed input has no realization formal"))?;
        let realized = &body.structural_parameters[ordinal];
        let formal = public
            .formals(self.module)
            .and_then(|formals| formals.get(ordinal))
            .filter(|formal| {
                formal.position == realized.position
                    && formal.structural_type == realized.structural_type
                    && formal.access == realized.access
                    && formal.multiplicity == realized.multiplicity
            })
            .ok_or_else(|| {
                failure(
                    callee,
                    "the public input does not match the accessed realization formal",
                )
            })?;
        let selected = contents_membership_path(
            self.analysis.type_index(),
            formal.structural_type,
            &query.steps,
        )
        .ok_or_else(|| failure(callee, "the public input has no exact accessed field"))?;
        Ok(PublicInput {
            contract: public,
            ordinal,
            selected,
        })
    }

    fn callers(&mut self, subject: &Subject) -> Judged<SubjectCallers> {
        self.callers_with_root(subject, None)
    }

    fn callers_with_root(
        &mut self,
        subject: &Subject,
        checked_root: Option<PlaceId>,
    ) -> Judged<SubjectCallers> {
        // Completed proofs already cover repeated ungoverned paths. Hand
        // projected inputs directly to the walk instead of duplicating
        // their fan-out in two more tables. Rule routes still memoize.
        if checked_root.is_some()
            && self.unrestricted.parameters.get(subject).is_some()
            && match &subject.source {
                DescriptorSourceOrigin::IncomingContents { .. } => true,
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    projection,
                    ..
                }) => !projection.path.is_empty(),
                DescriptorSourceOrigin::IncomingSlot(_)
                | DescriptorSourceOrigin::Backing(_)
                | DescriptorSourceOrigin::OwnerBacking(_)
                | DescriptorSourceOrigin::Provider(_) => false,
            }
        {
            #[cfg(feature = "publication-profile")]
            let _solve = crate::publication_profile::CALLER_SOLVE.start(1);
            return self.resolve_callers(subject, checked_root);
        }
        if let Some(known) = self.subject_callers.get(subject) {
            #[cfg(feature = "publication-profile")]
            let _copy = crate::publication_profile::CALLER_HIT.start(known.subjects.len());
            return Ok(known.as_ref().clone());
        }

        let shards = &self.ctx.shared_callers;
        // FlatMap uses the low bits for its own probe sequence.
        let index = (arena::BuildIndexHasher.hash_one(subject) >> 32) as usize % shards.len();
        let shard = || shards[index].lock().expect("caller shard poisoned");
        // Never hold a lock while resolving descriptors or copying paths.
        // Concurrent misses may compute the same complete answer.
        let known = shard().edges.get(subject).cloned();
        let result = if let Some(known) = known {
            #[cfg(feature = "publication-profile")]
            let _hit = crate::publication_profile::CALLER_HIT.start(known.subjects.len());
            known
        } else {
            #[cfg(feature = "publication-profile")]
            let _solve = crate::publication_profile::CALLER_SOLVE.start(1);
            let resolved = std::sync::Arc::new(self.resolve_callers(subject, checked_root)?);
            if !resolved.subjects.is_empty() {
                shard().remember(subject, &resolved);
            }
            resolved
        };
        self.subject_callers.insert(subject.clone(), result.clone());
        Ok(result.as_ref().clone())
    }

    fn is_extent_access_view_boundary(
        &self,
        boundary_id: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<terminal_psi::StructuralAccess> {
        let boundary = self.module.boundary_machine(boundary_id)?;
        let decl = boundary.declaration.as_ref()?;
        if decl.execution != terminal_psi::CheckedBoundaryExecution::AccessView {
            return None;
        }
        let param0 = boundary.structural_parameters.first()?;
        let ty = self.analysis.type_index().find(param0.structural_type)?;
        let ident = self.module.identities.text(ty.declaration_identity);
        (matches!(ident, Some("toolchain::Extent" | "toolchain::BackedRange"))
            || crate::references::resident_references::backing_range_region_field(
                self.module,
                param0.structural_type,
            )
            .is_some())
        .then_some(param0.access)
    }

    fn borrowed_provider_access(
        &self,
        id: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<terminal_psi::StructuralAccess> {
        use language_core::sealed_intrinsics::{
            CoreEachOperation, CoreResidentOperation, RunSliceOperation,
        };
        let execution = self
            .module
            .boundary_machine(id)?
            .declaration
            .as_ref()?
            .execution;
        match execution {
            terminal_psi::CheckedBoundaryExecution::RunSlice(operation) => Some(match operation {
                RunSliceOperation::Shared => terminal_psi::StructuralAccess::SharedBorrow,
                RunSliceOperation::Mutable => terminal_psi::StructuralAccess::MutableBorrow,
            }),
            terminal_psi::CheckedBoundaryExecution::CoreResident(operation) => match operation {
                CoreResidentOperation::BorrowShared
                | CoreResidentOperation::PinnedAsRef
                | CoreResidentOperation::BorrowSlice => {
                    Some(terminal_psi::StructuralAccess::SharedBorrow)
                }
                CoreResidentOperation::BorrowMut
                | CoreResidentOperation::BorrowPinnedMut
                | CoreResidentOperation::BorrowSliceMut => {
                    Some(terminal_psi::StructuralAccess::MutableBorrow)
                }
                CoreResidentOperation::Initialize
                | CoreResidentOperation::InitializePinned
                | CoreResidentOperation::MoveOut
                | CoreResidentOperation::DestroyTake
                | CoreResidentOperation::StackBackingOpen
                | CoreResidentOperation::StackBackingClose
                | CoreResidentOperation::AdoptZeroed
                | CoreResidentOperation::ZeroInitialize
                | CoreResidentOperation::RetirePlain
                | CoreResidentOperation::Relocate => None,
            },
            terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. } => {
                Some(terminal_psi::StructuralAccess::MutableBorrow)
            }
            terminal_psi::CheckedBoundaryExecution::CoreEach(operation) => match operation {
                CoreEachOperation::BorrowOne | CoreEachOperation::SparseBorrowOne => {
                    Some(terminal_psi::StructuralAccess::SharedBorrow)
                }
                CoreEachOperation::BorrowOneMut | CoreEachOperation::SparseBorrowOneMut => {
                    Some(terminal_psi::StructuralAccess::MutableBorrow)
                }
                CoreEachOperation::EmptyQuantity
                | CoreEachOperation::RetireEmptyQuantity
                | CoreEachOperation::FromOneQuantity
                | CoreEachOperation::IntoOneQuantity
                | CoreEachOperation::SplitQuantity
                | CoreEachOperation::MergeQuantity
                | CoreEachOperation::Empty
                | CoreEachOperation::RetireEmpty
                | CoreEachOperation::FromOne
                | CoreEachOperation::IntoOne
                | CoreEachOperation::Split
                | CoreEachOperation::Merge
                | CoreEachOperation::ShiftLeft
                | CoreEachOperation::ShiftRight
                | CoreEachOperation::SparseEmpty
                | CoreEachOperation::SparseRetireEmpty
                | CoreEachOperation::SparseFromOne
                | CoreEachOperation::SparseFromRange
                | CoreEachOperation::SparseIntoRange
                | CoreEachOperation::SparseMerge
                | CoreEachOperation::SparseSplitOne => None,
            },
            terminal_psi::CheckedBoundaryExecution::AccessView => {
                self.is_extent_access_view_boundary(id)
            }
            terminal_psi::CheckedBoundaryExecution::Provider
            | terminal_psi::CheckedBoundaryExecution::NumericPrimitive
            | terminal_psi::CheckedBoundaryExecution::LayoutTargetFacts
            | terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
            | terminal_psi::CheckedBoundaryExecution::HostedPrimitive { .. }
            | terminal_psi::CheckedBoundaryExecution::AccessInitialize
            | terminal_psi::CheckedBoundaryExecution::AccessMoveOut
            | terminal_psi::CheckedBoundaryExecution::AccessRelocate
            | terminal_psi::CheckedBoundaryExecution::EmptyRunRelease
            | terminal_psi::CheckedBoundaryExecution::RunPartition(_)
            | terminal_psi::CheckedBoundaryExecution::ByteRun(_)
            | terminal_psi::CheckedBoundaryExecution::ZeroedRun { .. }
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptInstall
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptContext
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptBeginCompletion
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptFinishCompletion
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptArrivalFrame
            | terminal_psi::CheckedBoundaryExecution::AlphaConsoleReadByte
            | terminal_psi::CheckedBoundaryExecution::AlphaConsoleWriteByte => None,
        }
    }

    fn resolve_callers(
        &mut self,
        subject: &Subject,
        checked_root: Option<PlaceId>,
    ) -> Judged<SubjectCallers> {
        // Literal storage has no lending activation. Its declaration can be in
        // another machine, so its place cannot be looked up in this frame.
        if matches!(
            subject.source,
            DescriptorSourceOrigin::Backing(
                DescriptorCallOrigin::Literal { .. } | DescriptorCallOrigin::Empty
            )
        ) || matches!(
            &subject.source,
            DescriptorSourceOrigin::Provider(provider)
                if self.borrowed_provider_access(provider.boundary).is_some()
        ) {
            return Ok(SubjectCallers::default());
        }
        let current = self.descriptor(subject.machine)?;
        // A returning step releases the storage packed into its incoming owner.
        // The owner identifies which caller to follow. Argument substitution
        // below keeps the backing selection until it reaches that preparation.
        let root = match &subject.source {
            DescriptorSourceOrigin::OwnerBacking(held) => {
                held.owner_query()
                    .ok_or_else(|| {
                        failure(
                            subject.machine,
                            "the step has no identifiable incoming owner",
                        )
                    })?
                    .root
            }
            // Rule routes can arrive without a preceding access check.
            source => match checked_root {
                Some(root) => root,
                None => self.query(subject.machine, source)?.root,
            },
        };
        if !matches!(
            current.place_definition(root),
            Some(DescriptorDefinition::Parameter { .. })
        ) {
            return Ok(SubjectCallers::default());
        }
        let range = equal_range_bounds_by_key(&self.incoming, &subject.machine, |row| row.0);
        if range.is_empty()
            && let Some(boundary) = self.uncalled_routed_boundary(subject)?
        {
            let query = self.query(subject.machine, &subject.source)?;
            let public_input = self.public_input(
                PublicRequirement::Boundary(boundary),
                subject.machine,
                &query,
            )?;
            return Ok(SubjectCallers {
                subjects: vec![Subject {
                    machine: subject.machine,
                    position: subject.position,
                    source: subject.source.clone(),
                    active_principal: subject.active_principal,
                    public_input: Some(public_input),
                }],
                has_empty_actuals: false,
            });
        }
        let mut result = SubjectCallers::default();
        for index in range {
            let (_, caller, position, owner, ref invocation) = self.incoming[index];
            let (actuals, active_principal, public_input) = match invocation {
                IncomingAccess::Direct(public, arguments) => {
                    let public_input = public
                        .as_ref()
                        .map_err(Clone::clone)?
                        .map(|contract| {
                            let query = self.query(subject.machine, &subject.source)?;
                            self.public_input(contract, subject.machine, &query)
                        })
                        .transpose()?;
                    (
                        if public_input.is_some() {
                            self.analysis.substitute_input_source(
                                caller,
                                position,
                                subject.machine,
                                *arguments,
                                &subject.source,
                            )
                        } else {
                            self.analysis.substitute_call_source_at(
                                caller,
                                position,
                                owner,
                                &subject.source,
                            )
                        },
                        subject.active_principal,
                        public_input,
                    )
                }
                IncomingAccess::Prepared(inputs) => (
                    self.analysis.substitute_input_source(
                        caller,
                        position,
                        subject.machine,
                        *inputs,
                        &subject.source,
                    ),
                    false,
                    None,
                ),
            };
            let actuals = actuals.ok_or_else(|| {
                failure(
                    caller,
                    "the compiler cannot trace every argument to the storage supplied to this helper",
                )
            })?;
            let mut non_empty = actuals.into_iter().filter(|source| {
                !matches!(
                    source,
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty)
                )
            });
            let mut had_non_empty = false;
            for source in &mut non_empty {
                had_non_empty = true;
                result.subjects.push(Subject {
                    machine: caller,
                    position,
                    source,
                    active_principal,
                    public_input: public_input.clone(),
                });
            }
            if !had_non_empty {
                result.has_empty_actuals = true;
            }
        }
        Ok(result)
    }
    fn uncalled_routed_boundary(
        &self,
        subject: &Subject,
    ) -> Judged<Option<semantic_vocabulary::BoundaryMachineId>> {
        if sorted_index_by_u64_id(&self.incoming, subject.machine.get(), |row| row.0.get())
            .is_some()
        {
            return Ok(None);
        }
        self.routed_boundary(subject)
    }
    fn routed_boundary(
        &self,
        subject: &Subject,
    ) -> Judged<Option<semantic_vocabulary::BoundaryMachineId>> {
        if subject.public_input.is_some()
            || self.module.entry == Some(TargetMachineCallable::Machine(subject.machine))
            || matches!(subject.source, DescriptorSourceOrigin::OwnerBacking(_))
            || matches!(
                subject.source,
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal { .. })
            )
        {
            return Ok(None);
        }
        let exported = self
            .module
            .interfaces
            .provider_exports
            .iter()
            .any(|export| {
                export
                    .members
                    .iter()
                    .any(|member| member.machine == subject.machine)
            });
        let boundary = if !exported
            && let Some(&(boundary, _)) = self
                .routed_providers
                .iter()
                .find(|&&(_, body)| body == subject.machine)
        {
            boundary
        } else if let Some(&(boundary, _)) = self
            .review_members
            .iter()
            .find(|&&(_, body)| body == subject.machine)
            && !self
                .module
                .interfaces
                .provider_exports
                .iter()
                .any(|export| {
                    export.members.iter().any(|member| {
                        member.machine == subject.machine && member.boundary != boundary
                    })
                })
        {
            boundary
        } else {
            return Ok(None);
        };
        let current = self.descriptor(subject.machine)?;
        let root = self.query(subject.machine, &subject.source)?.root;
        if !matches!(
            current.place_definition(root),
            Some(DescriptorDefinition::Parameter { .. })
        ) {
            return Ok(None);
        }
        Ok(Some(boundary))
    }
    fn is_entry(&self, subject: &Subject) -> Judged<bool> {
        if self.module.entry.is_none()
            && sorted_index_by_u64_id(&self.private_helpers, subject.machine.get(), |id| id.get())
                .is_none()
        {
            return Ok(self.routed_boundary(subject)?.is_none());
        }
        if self.module.entry == Some(TargetMachineCallable::Machine(subject.machine)) {
            return Ok(true);
        }
        let current = self.machine(subject.machine)?;
        Ok(current.declaration.as_ref().is_some_and(|declaration| {
            self.module
                .interfaces
                .callback_applications
                .iter()
                .any(|application| {
                    declaration.same_identity_as(
                        &self.module.identities,
                        &application.body,
                        &self.module.identities,
                    )
                })
        }))
    }
    fn caller_matches(&self, subject: &Subject, caller: &Caller) -> Judged<bool> {
        let (description, route) = caller;
        let (owner, callable) = match route {
            StructuralEstablishmentRoute::ExactMachine { .. } => {
                return caller_matches_machine(self.module, subject.machine, caller);
            }
            StructuralEstablishmentRoute::BoundaryRequirement {
                declaration,
                requirement_identity,
            } => {
                let Some(input) = &subject.public_input else {
                    return Ok(false);
                };
                if let PublicRequirement::SourceWitness {
                    entry,
                    declaration: issued,
                    callable,
                } = input.contract
                {
                    if entry != subject.machine
                        || issued != declaration.identity()
                        || callable != *requirement_identity
                        || !description.0
                        || self.module.identities.text(callable).map(str::as_bytes)
                            != Some(description.1[1].as_slice())
                    {
                        return Ok(false);
                    }
                    // A generated witness lends only its own formal. A value
                    // independently acquired by the implementation has no
                    // lineage back to that formal.
                    if matches!(
                        subject.source,
                        DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal { .. })
                    ) {
                        return Ok(false);
                    }
                    let root = self.query(subject.machine, &subject.source)?.root;
                    return Ok(boundary_accesses::witness_supplies_root(
                        self.machine(entry)?,
                        input.ordinal,
                        root,
                    ));
                }
                let PublicRequirement::Boundary(id) = input.contract else {
                    return Ok(false);
                };
                let Some(header) = self.module.boundary_machine(id) else {
                    return Err(failure(
                        subject.machine,
                        "the selected boundary requirement is absent",
                    ));
                };
                let Some(checked) = &header.declaration else {
                    return Ok(false);
                };
                if header.identity != *requirement_identity || &checked.source.state != declaration
                {
                    return Ok(false);
                }
                return self.requirement_caller(
                    subject,
                    description,
                    declaration,
                    *requirement_identity,
                    checked.source.semantic_declaration,
                );
            }
            StructuralEstablishmentRoute::CheckedRequirement {
                declaration,
                requirement_identity,
            } => (declaration, *requirement_identity),
        };
        // Only this invocation through the selected public requirement lends
        // its authority. A direct call to the same implementation cannot.
        let Some(input) = &subject.public_input else {
            return Ok(false);
        };
        let PublicRequirement::Checked(id) = input.contract else {
            return Ok(false);
        };
        let public = self.module.declaration_contract(id).ok_or_else(|| {
            failure(
                subject.machine,
                "the selected caller lost its public contract",
            )
        })?;
        let dispatch = public
            .selected_application
            .as_ref()
            .ok_or_else(|| failure(subject.machine, "the selected caller lost its application"))?;
        let declaration = public.declaration.as_ref().ok_or_else(|| {
            failure(
                subject.machine,
                "the selected caller lost its checked declaration",
            )
        })?;
        let (entry, semantic) = match &declaration.specialization {
            Some(applied) => (
                &applied.template_entry,
                applied.template_semantic_declaration,
            ),
            None => (&declaration.state, declaration.semantic_declaration),
        };
        if entry != owner
            || (callable != dispatch.public_requirement_identity
                && callable != dispatch.requirement_identity)
        {
            return Ok(false);
        }
        self.requirement_caller(subject, description, owner, callable, semantic)
    }

    fn requirement_caller(
        &self,
        subject: &Subject,
        description: &schema_reflection::CallableDescription,
        owner: &terminal_psi::NominalDeclarationIdentity,
        callable: terminal_psi::TerminalIdentityIndex,
        semantic: terminal_psi::TerminalIdentityIndex,
    ) -> Judged<bool> {
        let identities = &self.module.identities;
        if !description.0
            || identities.text(semantic).map(str::as_bytes) != Some(description.1[0].as_slice())
            || identities.text(callable).map(str::as_bytes) != Some(description.1[1].as_slice())
        {
            return Err(failure(
                subject.machine,
                "the public caller description does not name its selected requirement",
            ));
        }
        let exact = identities.text(owner.identity()).ok_or_else(|| {
            failure(
                subject.machine,
                "the selected requirement has no source identity",
            )
        })?;
        let mut nominal = MachineCallerDescription {
            remaining: exact.len().saturating_mul(3),
            ..Default::default()
        };
        visit_type_identity_package_owners(exact, &mut nominal).map_err(|_| {
            failure(
                subject.machine,
                "the selected requirement has an invalid source identity",
            )
        })?;
        let [source] = nominal.machine.as_slice() else {
            return Err(failure(
                subject.machine,
                "the selected requirement has no unique source owner",
            ));
        };
        Ok(match source.0 {
            OwnerForm::Package => source.1.is_some(),
            OwnerForm::ToolchainSource => {
                source.1
                    == Some(source_provenance::toolchain_source_revision_digest(
                        &description.1[2],
                    ))
            }
            _ => false,
        })
    }
    // Check one rule independently. Only two facts travel through each
    // actual subject context: this occurrence was reached, and a live
    // function on that lineage is explicitly permitted by this rule.
    // Merging principal lists would enumerate exponentially many call
    // strings; checking each conjunct this way does not retain them.
    fn route(
        &mut self,
        subject: Subject,
        mut granted: bool,
        mut encountered: bool,
        rule: &mut RuleJudgment<'_>,
    ) -> Judged<bool> {
        encountered |= subject == *rule.target;
        if !granted && subject.active_principal {
            let mut unavailable = None;
            for caller in rule.allowed {
                match self.caller_matches(&subject, caller) {
                    Ok(true) => {
                        granted = true;
                        break;
                    }
                    Ok(false) => {}
                    Err(error) => unavailable = Some(error),
                }
            }
            if !granted && let Some(error) = unavailable {
                return Err(error);
            }
        }
        let key = (subject.clone(), granted, encountered);
        if let Some(result) = rule.answers.get(&key) {
            return result.clone().unwrap_or_else(|| {
                Err(failure(
                    subject.machine,
                    "recursive memory access has no completed permission judgment",
                ))
            });
        }
        rule.answers.insert(key.clone(), None);
        let result = (|| {
            let callers = self.callers(&subject)?;
            let entry = self.is_entry(&subject)?
                || (callers.subjects.is_empty() && !callers.has_empty_actuals);
            if entry && encountered && !granted {
                // The unauthorized instruction or terminator owns this refusal.
                // An outer caller ending the search is not that site.
                let at = rule.original;
                let block = self.block(at.machine, at.position.0)?;
                let violation =
                    if let Some(operation) = block.operations.get(at.position.1 as usize) {
                        QualificationViolation::Operation {
                            machine: at.machine,
                            operation: operation.id,
                        }
                    } else if at.position.1 as usize == block.operations.len() {
                        QualificationViolation::Block {
                            machine: at.machine,
                            block: at.position.0,
                        }
                    } else {
                        return Err(failure(
                            at.machine,
                            "memory access has no original operation",
                        ));
                    };
                return Err(StructuralQualificationError {
                    machine: Some(at.machine),
                    detail: rule.denial,
                    violation: Some(violation),
                });
            }
            let mut found = (entry || callers.has_empty_actuals) && encountered;
            for caller in callers.subjects {
                found |= self.route(caller, granted, encountered, rule)?;
            }
            Ok(found)
        })();
        rule.answers.insert(key, Some(result.clone()));
        result
    }
    fn rules(
        &mut self,
        original: &Subject,
        subject: &Subject,
        operation: AccessOperation,
        requirements: Vec<PolicyRequirement>,
    ) -> Judged<()> {
        let module = self.module;
        let (read, write) = operation.reads_and_writes();
        let intact_transfer = operation == AccessOperation::Take
            && self
                .block(original.machine, original.position.0)?
                .operations
                .get(original.position.1 as usize)
                .is_some_and(|instruction| {
                    matches!(
                        instruction.kind,
                        OperationKind::MoveStructuralValue { .. }
                            | OperationKind::MoveStructuralField { .. }
                            | OperationKind::StoreStructuralField { .. }
                            | OperationKind::EstablishRecord { .. }
                            | OperationKind::EstablishStructuralCase { .. }
                            | OperationKind::EstablishStructuralArray { .. }
                    ) || matches!(
                        &instruction.kind,
                        terminal_psi::call_structural_argument_variants!(_arguments)
                    )
                });
        for requirement in requirements {
            let (plan, selected, include_contents, is_access_view) = match requirement {
                PolicyRequirement::Structural(id, selected, include_contents) => {
                    // The transferred value carries its own domains, including those on
                    // nested members. Removing it from a governed parent still takes a
                    // strict subpath of that parent's subject and needs its permission.
                    if intact_transfer && selected.is_empty() {
                        continue;
                    }
                    let declaration = domain(module, id).ok_or_else(|| {
                        failure(subject.machine, "memory access domain disappeared")
                    })?;
                    let Some(plan) = &declaration.access_policy else {
                        continue;
                    };
                    let is_access_view =
                        module
                            .structural_type(declaration.carrier)
                            .is_some_and(|row| {
                                matches!(
                                    row.shape,
                                    terminal_psi::StructuralTypeShape::Record {
                                        storage: terminal_psi::StructuralRecordStorage::AccessView(
                                            _
                                        ),
                                        ..
                                    }
                                )
                            });
                    (plan, selected, include_contents, is_access_view)
                }
                PolicyRequirement::Scalar(id) => {
                    if intact_transfer {
                        continue;
                    }
                    let declaration = crate::scalar_qualifications::scalar_domain(module, id)
                        .ok_or_else(|| {
                            failure(subject.machine, "memory access domain disappeared")
                        })?;
                    let Some(plan) = &declaration.access_policy else {
                        continue;
                    };
                    (plan, Vec::new(), true, false)
                }
            };
            let mut enforce = |path: &[StructuralPathSegment], allowed: &[Caller], denied| {
                if (path.len() > selected.len() && !include_contents)
                    || (StructuralPathQualification::selected_suffix(path, &selected).is_none()
                        && StructuralPathQualification::selected_suffix(&selected, path).is_none())
                {
                    return Ok(());
                }
                let mut judgment = RuleJudgment {
                    target: subject,
                    allowed,
                    original,
                    denial: denied,
                    answers: FlatMap::default(),
                };
                if self.route(original.clone(), false, false, &mut judgment)? {
                    Ok(())
                } else {
                    Err(failure(
                        subject.machine,
                        "the compiler cannot match this access to the value supplied by its caller",
                    ))
                }
            };
            if plan.reach.services().len() != 0 && !is_access_view {
                enforce(
                    &[],
                    &[],
                    "this memory access requires boundary reach not supplied by ordinary storage",
                )?;
            }
            // Enforce field observation rules (Inaccessible, Stable, External, Atomic)
            // and BindingPrivate exposure. An erased field has no runtime storage path.
            for ((_, path), demand) in &plan.observations {
                let Some(path) = path else {
                    continue;
                };
                match demand {
                    None => enforce(path, &[], "this field is inaccessible")?,
                    Some((
                        access_vocabulary::ObservationDemand::Stable {
                            read: allow_read,
                            take: allow_take,
                            write: allow_write,
                            swap: allow_swap,
                        },
                        exposure,
                    )) => {
                        if *exposure == access_vocabulary::AccessExposure::BindingPrivate
                            && !is_access_view
                        {
                            enforce(
                                path,
                                &[],
                                "binding-private field access requires its policy's access view",
                            )?;
                        }
                        match operation {
                            AccessOperation::Read if !*allow_read => {
                                enforce(path, &[], "this field observation does not permit reads")?;
                            }
                            AccessOperation::Write if !*allow_write => {
                                enforce(
                                    path,
                                    &[],
                                    "this field observation does not permit writes",
                                )?;
                            }
                            AccessOperation::Take if !*allow_take => {
                                enforce(path, &[], "this field observation does not permit takes")?;
                            }
                            AccessOperation::Swap if !*allow_swap => {
                                enforce(path, &[], "this field observation does not permit swaps")?;
                            }
                            AccessOperation::CompoundMutation if !(*allow_read && *allow_write) => {
                                enforce(
                                    path,
                                    &[],
                                    "this field observation does not permit compound mutations",
                                )?;
                            }
                            AccessOperation::Atomic(_) => {
                                enforce(
                                    path,
                                    &[],
                                    "atomic access requires an atomic observation rule",
                                )?;
                            }
                            _ => {}
                        }
                    }
                    Some((
                        access_vocabulary::ObservationDemand::External {
                            read: external_read,
                            write: allow_write,
                        },
                        _,
                    )) => {
                        if !is_access_view {
                            enforce(
                                path,
                                &[],
                                "external field observation requires an access view, not ordinary storage access",
                            )?;
                        } else {
                            match operation {
                                AccessOperation::Read
                                    if *external_read != access_vocabulary::ExternalRead::Read =>
                                {
                                    enforce(
                                        path,
                                        &[],
                                        "this external field observation does not permit reads",
                                    )?;
                                }
                                AccessOperation::Take
                                    if *external_read != access_vocabulary::ExternalRead::Take =>
                                {
                                    enforce(
                                        path,
                                        &[],
                                        "this external field observation does not permit takes",
                                    )?;
                                }
                                AccessOperation::Write if !*allow_write => {
                                    enforce(
                                        path,
                                        &[],
                                        "this external field observation does not permit writes",
                                    )?;
                                }
                                AccessOperation::Swap
                                | AccessOperation::CompoundMutation
                                | AccessOperation::Atomic(_) => {
                                    enforce(
                                        path,
                                        &[],
                                        "this external field observation does not permit this operation",
                                    )?;
                                }
                                _ => {}
                            }
                        }
                    }
                    Some((access_vocabulary::ObservationDemand::Atomic(atomic_ops), exposure)) => {
                        if *exposure == access_vocabulary::AccessExposure::BindingPrivate
                            && !is_access_view
                        {
                            enforce(
                                path,
                                &[],
                                "binding-private field access requires its policy's access view",
                            )?;
                        }
                        match operation {
                            AccessOperation::Atomic(atomic_op) => {
                                if !atomic_permissions_permit(*atomic_ops, atomic_op) {
                                    enforce(
                                        path,
                                        &[],
                                        "this atomic field observation does not permit this atomic operation",
                                    )?;
                                }
                            }
                            _ => {
                                enforce(
                                    path,
                                    &[],
                                    "ordinary non-atomic access cannot touch an atomic-observed field",
                                )?;
                            }
                        }
                    }
                }
            }
            for (needed, rules, denied) in [
                (
                    read,
                    &plan.readers,
                    "this function is not allowed to read this value",
                ),
                (
                    write,
                    &plan.writers,
                    "this function is not allowed to write this value",
                ),
            ] {
                if needed {
                    for ((_, path), allowed) in rules {
                        let path = path.as_deref().ok_or_else(|| {
                            failure(
                                subject.machine,
                                "these access rules name a field without supported runtime storage",
                            )
                        })?;
                        enforce(path, allowed, denied)?;
                    }
                }
            }
        }
        Ok(())
    }
    fn is_whole_walk_contents_steps(steps: &[DescriptorContentsStep]) -> bool {
        use crate::descriptor_lifetimes::DescriptorPathSegment;
        steps.iter().all(|step| match step {
            DescriptorContentsStep::Address(segment) => match segment {
                DescriptorPathSegment::Field(_)
                | DescriptorPathSegment::FixedIndex(_)
                | DescriptorPathSegment::FixedRange { .. }
                | DescriptorPathSegment::RuntimeIndex { .. }
                | DescriptorPathSegment::Case(_)
                | DescriptorPathSegment::AnyElement
                | DescriptorPathSegment::Extent => true,
                DescriptorPathSegment::Referent
                | DescriptorPathSegment::RepresentationView { .. }
                | DescriptorPathSegment::UnknownContents => false,
            },
            DescriptorContentsStep::Element { .. } => true,
        })
    }

    fn is_inline_only_contents_steps(steps: &[DescriptorContentsStep]) -> bool {
        use crate::descriptor_lifetimes::DescriptorPathSegment;
        steps.iter().all(|step| match step {
            DescriptorContentsStep::Address(segment) => match segment {
                DescriptorPathSegment::Field(_)
                | DescriptorPathSegment::FixedIndex(_)
                | DescriptorPathSegment::FixedRange { .. }
                | DescriptorPathSegment::RuntimeIndex { .. }
                | DescriptorPathSegment::Case(_)
                | DescriptorPathSegment::AnyElement
                | DescriptorPathSegment::Extent => true,
                DescriptorPathSegment::Referent
                | DescriptorPathSegment::RepresentationView { .. }
                | DescriptorPathSegment::UnknownContents => false,
            },
            DescriptorContentsStep::Element { .. } => false,
        })
    }

    fn is_inline_only_projection(projection: &Projection) -> bool {
        projection.captured_at.is_none()
            && !projection.upgraded_mutability
            && !projection.is_native_enclosing_storage()
            && !projection
                .path
                .iter()
                .any(|segment| matches!(segment, StructuralPathSegment::Referent))
    }

    // If the whole bare parameter and every reachable inline caller backing carry
    // no structural or scalar access rules (and no write-prohibited backings),
    // then every inline sub-projection of that parameter is automatically allowed.
    fn whole_param_is_unrestricted(
        &mut self,
        machine: MachineId,
        root: PlaceId,
        is_incoming: bool,
        may_write: bool,
    ) -> bool {
        use std::sync::atomic::Ordering::Relaxed;
        let Some((entry, carrier, root_slot)) =
            self.ctx.unrestricted.parameters.whole_slot(machine, root)
        else {
            return false;
        };
        let (root_ok_bit, root_blocked_bit, _) = whole_bits(is_incoming, may_write);
        let state = self.ctx.unrestricted.parameters.whole_states[root_slot].load(Relaxed);
        if state & root_ok_bit != 0 {
            return true;
        }
        if state & root_blocked_bit != 0 {
            return false;
        }
        if self.any_scalar_rules && self.governed_scalars.contains(carrier) {
            self.ctx.unrestricted.parameters.whole_states[root_slot]
                .fetch_or(root_blocked_bit, Relaxed);
            return false;
        }
        let start = Subject {
            machine,
            position: (entry, 0),
            source: if is_incoming {
                DescriptorSourceOrigin::IncomingContents {
                    query: DescriptorContentsQuery {
                        root,
                        steps: Vec::new(),
                    },
                    projection: Projection::new(&[]),
                }
            } else {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    source: root,
                    projection: Projection::new(&[]),
                })
            },
            active_principal: true,
            public_input: None,
        };
        let mut pending = vec![start];
        let mut visited: FlatMap<Subject, ()> = FlatMap::default();
        let mut visited_bare_slots: Vec<(usize, bool)> = Vec::new();
        let mut requirements = Vec::new();
        while let Some(current) = pending.pop() {
            if current.public_input.is_some() || !current.active_principal {
                self.ctx.unrestricted.parameters.whole_states[root_slot]
                    .fetch_or(root_blocked_bit, Relaxed);
                return false;
            }
            let whole_bare = match &current.source {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection,
                }) if projection.path.is_empty() && Self::is_inline_only_projection(projection) => {
                    Some((*source, false))
                }
                DescriptorSourceOrigin::IncomingContents { query, projection }
                    if query.steps.is_empty()
                        && projection.path.is_empty()
                        && Self::is_inline_only_projection(projection) =>
                {
                    Some((query.root, true))
                }
                _ => None,
            };
            if let Some((source, current_incoming)) = whole_bare
                && let Some((_, current_carrier, current_slot)) = self
                    .ctx
                    .unrestricted
                    .parameters
                    .whole_slot(current.machine, source)
            {
                let (cur_ok, cur_blocked, _) = whole_bits(current_incoming, may_write);
                let current_state =
                    self.ctx.unrestricted.parameters.whole_states[current_slot].load(Relaxed);
                if current_state & cur_ok != 0 {
                    continue;
                }
                if current_state & cur_blocked != 0
                    || (self.any_scalar_rules && self.governed_scalars.contains(current_carrier))
                {
                    self.ctx.unrestricted.parameters.whole_states[root_slot]
                        .fetch_or(root_blocked_bit, Relaxed);
                    return false;
                }
                visited_bare_slots.push((current_slot, current_incoming));
            }
            if visited.get(&current).is_some() {
                continue;
            }
            visited.insert(current.clone(), ());
            requirements.clear();
            match &current.source {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty) => continue,
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal {
                    machine: literal_machine,
                    place,
                }) => {
                    if may_write {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    }
                    let Ok(desc) = self.descriptor(*literal_machine) else {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    };
                    if !matches!(
                        desc.place_definition(*place),
                        Some(DescriptorDefinition::Literal)
                    ) {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    }
                    let Some(contract) = self
                        .machine(*literal_machine)
                        .ok()
                        .and_then(|body| terminal_payload_contract(body, *place))
                    else {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    };
                    if self
                        .policy_requirements(
                            *literal_machine,
                            &[],
                            &contract.qualifications,
                            contract.projected_qualifications.iter(),
                            true,
                            &mut requirements,
                        )
                        .is_err()
                        || !requirements.is_empty()
                    {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    }
                }
                DescriptorSourceOrigin::Provider(provider) => {
                    let Some(access) = self.borrowed_provider_access(provider.boundary) else {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    };
                    if access == terminal_psi::StructuralAccess::SharedBorrow && may_write {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    }
                    let Some(boundary) = self.module.boundary_machine(provider.boundary) else {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    };
                    if let terminal_psi::BoundaryMachineResult::Structural(result) =
                        &boundary.result
                        && (self
                            .policy_requirements(
                                current.machine,
                                &[],
                                &result.qualifications,
                                result.projected_qualifications.iter(),
                                true,
                                &mut requirements,
                            )
                            .is_err()
                            || (self.any_scalar_rules
                                && self.governed_scalars.contains(result.structural_type))
                            || !requirements.is_empty())
                    {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    }
                }
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::NativeAddress { .. }) => {
                    if may_write || !self.local_native_slice(current.machine, &current.source) {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    }
                    let Ok(checked_root) =
                        self.backing_requirements(&current, true, &mut requirements)
                    else {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    };
                    let Some(ty) = self
                        .descriptor(current.machine)
                        .ok()
                        .and_then(|d| d.place_types.get(&checked_root).copied())
                    else {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    };
                    if !requirements.is_empty()
                        || (self.any_scalar_rules && self.governed_scalars.contains(ty))
                    {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    }
                }
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection,
                }) => {
                    if !Self::is_inline_only_projection(projection) {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    }
                    let source = *source;
                    let Some(ty) = self
                        .descriptor(current.machine)
                        .ok()
                        .and_then(|d| d.place_types.get(&source).copied())
                    else {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    };
                    if self.any_scalar_rules && self.governed_scalars.contains(ty) {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    }
                    let Ok(checked_root) =
                        self.backing_requirements(&current, true, &mut requirements)
                    else {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    };
                    if !requirements.is_empty() {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    }
                    let Ok(callers) = self.callers_with_root(&current, Some(checked_root)) else {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    };
                    pending.extend(callers.subjects);
                }
                DescriptorSourceOrigin::IncomingContents { query, projection } => {
                    if !Self::is_whole_walk_contents_steps(&query.steps)
                        || !Self::is_inline_only_projection(projection)
                    {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    }
                    let source = query.root;
                    let Some(ty) = self
                        .descriptor(current.machine)
                        .ok()
                        .and_then(|d| d.place_types.get(&source).copied())
                    else {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    };
                    if self.any_scalar_rules && self.governed_scalars.contains(ty) {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    }
                    let Ok(checked_root) =
                        self.backing_requirements(&current, true, &mut requirements)
                    else {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    };
                    if !requirements.is_empty() {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    }
                    let Ok(callers) = self.callers_with_root(&current, Some(checked_root)) else {
                        self.ctx.unrestricted.parameters.whole_states[root_slot]
                            .fetch_or(root_blocked_bit, Relaxed);
                        return false;
                    };
                    pending.extend(callers.subjects);
                }
                DescriptorSourceOrigin::Backing(_)
                | DescriptorSourceOrigin::IncomingSlot(_)
                | DescriptorSourceOrigin::OwnerBacking(_) => {
                    self.ctx.unrestricted.parameters.whole_states[root_slot]
                        .fetch_or(root_blocked_bit, Relaxed);
                    return false;
                }
            }
        }
        for (slot, current_incoming) in visited_bare_slots {
            let (_, _, grant_bits) = whole_bits(current_incoming, may_write);
            self.ctx.unrestricted.parameters.whole_states[slot].fetch_or(grant_bits, Relaxed);
        }
        true
    }

    fn subject(
        &mut self,
        original: Subject,
        operation: AccessOperation,
        include_contents: bool,
        requirements: Vec<PolicyRequirement>,
    ) -> Judged<()> {
        // Original displayed qualifications apply to every possible
        // backing. Further owners add independent restrictions; neither
        // alternative intersection nor a bare formal can erase them.
        self.rules(&original, &original, operation, requirements)?;
        if original.active_principal && original.public_input.is_none() {
            let whole_target = match &original.source {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection,
                }) if Self::is_inline_only_projection(projection) => Some((*source, false)),
                DescriptorSourceOrigin::IncomingContents { query, projection }
                    if Self::is_inline_only_contents_steps(&query.steps)
                        && Self::is_inline_only_projection(projection) =>
                {
                    Some((query.root, true))
                }
                _ => None,
            };
            if let Some((source, is_incoming)) = whole_target
                && self.whole_param_is_unrestricted(
                    original.machine,
                    source,
                    is_incoming,
                    operation.reads_and_writes().1,
                )
            {
                let mut local_requirements = Vec::new();
                self.backing_requirements(&original, include_contents, &mut local_requirements)?;
                if local_requirements.is_empty() {
                    return Ok(());
                }
            }
        }
        let mut walk = CallerWalk::new(
            &self.ctx.unrestricted,
            Check::Access(operation, include_contents),
            original.clone(),
        );
        while let Some(subject) = walk.next().map_err(|machine| {
            failure(
                machine,
                "the returned storage has a recursive owner without an established lender",
            )
        })? {
            if operation.reads_and_writes().1
                && self.local_native_slice(subject.machine, &subject.source)
            {
                return Err(failure(
                    subject.machine,
                    "shared native storage cannot be modified",
                ));
            }
            let retained = matches!(subject.source, DescriptorSourceOrigin::OwnerBacking(_));
            walk.enter(&subject, retained);
            if matches!(
                subject.source,
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty)
            ) {
                continue;
            }
            let mut requirements = Vec::new();
            let mut checked_root = None;
            if let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal {
                machine,
                place,
            }) = &subject.source
            {
                if operation.reads_and_writes().1 {
                    return Err(failure(
                        subject.machine,
                        "immutable byte literal storage cannot be modified",
                    ));
                }
                if !matches!(
                    self.descriptor(*machine)?.place_definition(*place),
                    Some(DescriptorDefinition::Literal)
                ) {
                    return Err(failure(
                        subject.machine,
                        "the backing has no unique byte literal declaration",
                    ));
                }
                let contract = terminal_payload_contract(self.machine(*machine)?, *place)
                    .ok_or_else(|| {
                        failure(
                            subject.machine,
                            "the byte literal has no declared access contract",
                        )
                    })?;
                self.policy_requirements(
                    *machine,
                    &[],
                    &contract.qualifications,
                    contract.projected_qualifications.iter(),
                    include_contents,
                    &mut requirements,
                )?;
            } else if let DescriptorSourceOrigin::Provider(provider) = &subject.source
                && let Some(view_access) = self.borrowed_provider_access(provider.boundary)
                && let Some(boundary) = self.module.boundary_machine(provider.boundary)
            {
                if view_access == terminal_psi::StructuralAccess::SharedBorrow
                    && operation.reads_and_writes().1
                {
                    return Err(failure(
                        subject.machine,
                        "immutable borrowed provider storage cannot be modified",
                    ));
                }
                if let terminal_psi::BoundaryMachineResult::Structural(result) = &boundary.result {
                    self.policy_requirements(
                        subject.machine,
                        &[],
                        &result.qualifications,
                        result.projected_qualifications.iter(),
                        include_contents,
                        &mut requirements,
                    )?;
                    self.scalar_policy_requirements(
                        result.structural_type,
                        &[],
                        include_contents,
                        &mut requirements,
                    );
                }
            } else if !retained {
                checked_root = Some(self.backing_requirements(
                    &subject,
                    include_contents,
                    &mut requirements,
                )?);
            }
            if let Some(input) = &subject.public_input {
                let formal = input
                    .contract
                    .formals(self.module)
                    .and_then(|formals| formals.get(input.ordinal))
                    .ok_or_else(|| {
                        failure(subject.machine, "the selected access has no public input")
                    })?;
                self.policy_requirements(
                    subject.machine,
                    &input.selected,
                    &formal.qualifications,
                    formal
                        .projected_qualifications
                        .iter()
                        .chain(&formal.additional_input_qualifications),
                    include_contents,
                    &mut requirements,
                )?;
            }
            let has_requirements = !requirements.is_empty();
            self.rules(&original, &subject, operation, requirements)?;
            // If this node is an inline sub-projection of a bare parameter whose
            // whole value (and all its caller backings) is already proven
            // unrestricted, skip caller expansion for this entire subtree.
            if !has_requirements
                && !retained
                && subject.active_principal
                && subject.public_input.is_none()
            {
                let whole_target = match &subject.source {
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        source,
                        projection,
                    }) if Self::is_inline_only_projection(projection) => Some((*source, false)),
                    DescriptorSourceOrigin::IncomingContents { query, projection }
                        if Self::is_inline_only_contents_steps(&query.steps)
                            && Self::is_inline_only_projection(projection) =>
                    {
                        Some((query.root, true))
                    }
                    _ => None,
                };
                if let Some((source, is_incoming)) = whole_target
                    && self.whole_param_is_unrestricted(
                        subject.machine,
                        source,
                        is_incoming,
                        operation.reads_and_writes().1,
                    )
                {
                    walk.follow(false, SubjectCallers::default());
                    continue;
                }
            }
            let callers = self.callers_with_root(&subject, checked_root)?;
            // Every possible owner must reach the preparation that supplied
            // the bytes. Its own address cannot settle the backing policy.
            if retained && callers.subjects.is_empty() && !callers.has_empty_actuals {
                return Err(failure(
                    subject.machine,
                    "the compiler cannot trace this worker's released storage to its preparation",
                ));
            }
            walk.follow(has_requirements, callers);
        }
        Ok(())
    }

    // Check operands against the requirement even when no target selects
    // a provider for the enclosing implementation. Each admitted view
    // still needs a traceable loan of inline data at the call. Mutable
    // byte views and nested loans stay on the public effect path.
    fn provider_operand_call(&self, boundary: semantic_vocabulary::BoundaryMachineId) -> bool {
        let Some(header) = self.module.boundary_machine(boundary) else {
            return false;
        };
        let Some(declaration) = &header.declaration else {
            return false;
        };
        let types = self.analysis.type_index();
        // A result stored entirely inline cannot return a loan of an
        // operand. The caller still checks result domains and scalar policy
        // in ungoverned_boundary_call.
        let plain_result = |result: &terminal_psi::BoundaryStructuralResultDeclaration| {
            let disposable = match result.multiplicity {
                terminal_psi::StructuralMultiplicity::Unrestricted => true,
                terminal_psi::StructuralMultiplicity::Affine => types
                    .find(result.structural_type)
                    .is_some_and(|declaration| {
                        declaration.no_code_affine_cleanup
                            && declaration.descriptor_cleanup
                            && !declaration.owns_linear_claim
                            && declaration.nominal_cleanup.is_none()
                    }),
                terminal_psi::StructuralMultiplicity::Linear => false,
            };
            disposable && boundary_accesses::inline_data(types, result.structural_type)
        };
        let requires_installation = match &header.result {
            terminal_psi::BoundaryMachineResult::Structural(result) if plain_result(result) => true,
            terminal_psi::BoundaryMachineResult::Structural(_) => return false,
            terminal_psi::BoundaryMachineResult::Unit
            | terminal_psi::BoundaryMachineResult::Scalar(_) => {
                declaration.source.published_may_block
            }
        };
        if header.service_reach_is_installation_bound
            || !header.published_synchronous_entries.is_empty()
            || declaration.source.published_may_suspend
        {
            return false;
        }
        let Some(bodies) =
            crate::descriptor_results::boundary_calls::checked_provider_bodies(self.module, header)
        else {
            return false;
        };
        if requires_installation && bodies.is_empty() {
            return false;
        }
        header.structural_parameters.iter().all(|formal| {
            if formal.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted {
                return false;
            }
            if formal.access == terminal_psi::StructuralAccess::SharedBorrow
                && types
                    .find(formal.structural_type)
                    .is_some_and(|ty| match ty.shape {
                        StructuralTypeShape::ByteSequence(carrier) => {
                            carrier.is_shared_readable_view()
                        }
                        StructuralTypeShape::ElementView {
                            element,
                            access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                        } => boundary_accesses::inline_data(types, element),
                        _ => false,
                    })
            {
                // Only a checked provider can use this path. The caller must
                // still prove reads of the view and its backing storage.
                return !bodies.is_empty();
            }
            if formal.access == terminal_psi::StructuralAccess::MutableBorrow
                && types
                    .find(formal.structural_type)
                    .is_some_and(|ty| matches!(ty.shape, StructuralTypeShape::ElementView { .. }))
            {
                // ungoverned_boundary_call checks the element type and
                // follows the slice to all of its possible backings.
                return true;
            }
            crate::borrowed_result_leaves(types, formal.structural_type, formal.multiplicity, 0)
                .is_ok_and(|leaves| leaves.is_empty())
        })
    }

    fn accesses_through_public_calls(
        &mut self,
        machine: MachineId,
        check_reads: bool,
        only_memory_rules: bool,
    ) -> Judged<Option<Vec<(DescriptorPosition, usize)>>> {
        let descriptor = self.descriptor(machine)?;
        let body = self.machine(machine)?;
        let scalars = std::cell::OnceCell::new();
        let scalar_type = |id| {
            scalars
                .get_or_init(|| crate::normal_completion::ReturnSources::new(body).ok())
                .as_ref()?
                .scalar_type(id)
        };
        let mut sites = Vec::new();
        let mut argument_accesses = Vec::new();
        for (position, call) in descriptor.known_invocations() {
            if call.callee().is_some()
                || descriptor
                    .activation_access(*position, call.owner)
                    .is_some()
            {
                continue;
            }
            let operation = self
                .block(machine, position.0)?
                .operations
                .get(position.1 as usize);
            // A selected body can account for its own writes, but it cannot
            // bound the effects of another service on a mutable operand.
            if let Some(operation) = operation
                && call.owner == terminal_psi::InvocationOwner::Operation(operation.id)
                && let OperationKind::BoundaryCall {
                    boundary,
                    structural_arguments,
                    ..
                } = &operation.kind
                && structural_arguments.iter().any(|argument| {
                    argument.access == terminal_psi::StructuralAccess::MutableBorrow
                })
                && self
                    .module
                    .boundary_machine(*boundary)
                    .is_none_or(|header| {
                        header
                            .reach_beyond_owning_supply()
                            .any(|service| !self.module.is_core_operand_bounded_service(service))
                    })
            {
                // A direct native call or a provider requirement can still
                // have entirely unrestricted operands.
                // Prove this from the caller's actual storage, independently
                // of any authority the implementation holds.
                if !(self.direct_calling_signature(*boundary)
                    || self.provider_operand_call(*boundary))
                    || !self.ungoverned_boundary_call(
                        machine,
                        *position,
                        operation,
                        call,
                        scalar_type,
                        false,
                    )?
                {
                    return Ok(None);
                }
                sites.push((*position, call.owner));
                continue;
            }
            if let Some(op) = operation
                && call.owner == terminal_psi::InvocationOwner::Operation(op.id)
                && let OperationKind::BoundaryCall { boundary, .. } = &op.kind
                && boundary_accesses::routed_bodies(&self.routed_providers, *boundary).is_some()
            {
                // This exact installation's body is itself checked on the public
                // argument lineage. Its private write frame never becomes the
                // caller's published frame.
                sites.push((*position, call.owner));
                continue;
            }
            if let Some(op) = operation
                && call.owner == terminal_psi::InvocationOwner::Operation(op.id)
                && let OperationKind::BoundaryCall { boundary, .. } = &op.kind
                && self
                    .module
                    .boundary_machine(*boundary)
                    .is_some_and(|header| {
                        header.declaration.as_ref().is_some_and(|declaration| {
                            declaration.execution
                                == terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                                    language_core::sealed_intrinsics::ActivationOperation::Park,
                                )
                        })
                    })
            {
                // Park transfers the issued request into the suspended frame.
                // It does not inspect or mutate the request's backing. The
                // sealed route and linear transfer are checked independently.
                sites.push((*position, call.owner));
                continue;
            }
            if let Some(accesses) = operation.and_then(|op| {
                self.compiler_owned_argument_accesses(op, call)
                    .or_else(|| self.access_view_accessor_argument_accesses(op, call))
            }) {
                argument_accesses.extend(accesses.into_iter().map(|actual| (*position, actual)));
                sites.push((*position, call.owner));
                continue;
            }
            if let Some(op) = operation
                && self.ungoverned_boundary_call(machine, *position, op, call, scalar_type, true)?
            {
                sites.push((*position, call.owner));
                continue;
            }
            if let Some(accesses) = operation.and_then(|op| {
                self.closed_argument_accesses(op, call, scalar_type)
                    .or_else(|| self.non_unsafe_boundary_accesses(op, call, scalar_type))
            }) {
                argument_accesses.extend(accesses.into_iter().map(|actual| (*position, actual)));
                sites.push((*position, call.owner));
                continue;
            }
            // A closed argument frame is checked by memory_query against all
            // policies on the actual backing. An empty write ceiling alone
            // cannot account for observations or required boundary reach.
            if !only_memory_rules {
                return Ok(None);
            }
            let original = self.original_call(machine, *position, call.owner).ok();
            let public = original
                .as_ref()
                .and_then(|call| call.required_contract)
                .and_then(|id| self.module.declaration_contract(id));
            // The public write ceiling belongs to the requirement. A selected
            // implementation's private frame cannot close an unpublished ceiling.
            let closed_empty_write_frame = !check_reads
                && (public.is_some_and(|header| header.published_writes.as_deref() == Some(&[]))
                    || original
                        .as_ref()
                        .is_some_and(|call| self.read_only_bodyless_call(call)));
            if !closed_empty_write_frame {
                return Ok(None);
            }
            sites.push((*position, call.owner));
        }
        sites.sort_unstable();
        sites.dedup();
        for (position, actual) in argument_accesses {
            if check_reads || !only_memory_rules || actual.operation != AccessOperation::Read {
                self.memory_query(
                    machine,
                    position,
                    actual.operation,
                    actual.query,
                    actual.bytes,
                )?;
            }
        }
        self.analysis
            .direct_accesses_outside_checked_calls(machine, &sites)
            .map_err(|detail| failure(machine, detail))
    }

    /// A boundary call whose arguments and result carry no governed memory
    /// access rules (and cannot alias governed storage through raw addresses or
    /// nested borrows) cannot violate any caller's access policy, even when the
    /// caller also owns separate governed storage such as a `Run::Live`.
    fn ungoverned_boundary_call(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        operation: &Operation,
        call: &crate::descriptor_results::DescriptorInvocation,
        scalar_type: impl Fn(ValueId) -> Option<semantic_vocabulary::ScalarType>,
        allow_boundary_authority: bool,
    ) -> Judged<bool> {
        let OperationKind::BoundaryCall {
            boundary,
            arguments,
            structural_arguments,
            ..
        } = &operation.kind
        else {
            return Ok(false);
        };
        if call.owner != terminal_psi::InvocationOwner::Operation(operation.id) {
            return Ok(false);
        }
        let Some(header) = self.module.boundary_machine(*boundary) else {
            return Ok(false);
        };
        if header.declaration.is_none()
            || header.attachment.is_some()
            || (!allow_boundary_authority && header.service_reach_is_installation_bound)
            || arguments.len() != header.scalar_parameters.len()
            || !arguments
                .iter()
                .zip(&header.scalar_parameters)
                .all(|(actual, declared)| {
                    boundary_accesses::non_address_scalar(*declared)
                        && scalar_type(*actual) == Some(*declared)
                })
            || header.structural_parameters.len() != structural_arguments.len()
            || structural_arguments.len() != call.argument_contents.len()
            || !header.reference_outputs.is_empty()
            || !header.result_reference_regions.is_empty()
            || !header.program_local_root_introductions.is_empty()
            || !header.membership_requires.is_empty()
            || !header.scalar_domain_requirements.is_empty()
            || !header.content_guarantees.is_empty()
            // A root requirement repeated on a shared formal is proved
            // against that exact operand below. Other governed requirements
            // still need an independently checked frame.
            || header.requires.iter().any(|requirement| {
                has_operation_rules(self.module, requirement.domain)
                    && !(requirement.path.is_empty()
                        && header.structural_parameters.iter().any(|formal| {
                            formal.position == requirement.argument_index
                                && self.permits_shared_read(formal, requirement.domain)
                        }))
            })
        {
            return Ok(false);
        }
        let types = self.analysis.type_index();
        match &header.result {
            terminal_psi::BoundaryMachineResult::Unit => {}
            terminal_psi::BoundaryMachineResult::Scalar(value) => {
                if !boundary_accesses::non_address_scalar(value.scalar_type) {
                    return Ok(false);
                }
            }
            terminal_psi::BoundaryMachineResult::Structural(result) => {
                let mut governed = result
                    .qualifications
                    .iter()
                    .copied()
                    .chain(result.projected_qualifications.iter().map(|row| row.domain))
                    .filter(|id| has_operation_rules(self.module, *id))
                    .peekable();
                if governed.peek().is_some() {
                    if !allow_boundary_authority
                        || !crate::borrowed_result_leaves(
                            types,
                            result.structural_type,
                            result.multiplicity,
                            0,
                        )
                        .is_ok_and(|leaves| leaves.is_empty())
                    {
                        return Ok(false);
                    }
                    // A checked provider may forward a qualification established
                    // by its issuer. With no storage inputs and no returned loan,
                    // its body can prove the transfer without caller storage.
                    if governed.any(|id| !self.boundary_authorizes_issuance(header, id))
                        && (!structural_arguments.is_empty()
                            || crate::descriptor_results::boundary_calls::selected_checked_provider_bodies(
                                self.module, header,
                            )
                            .is_none())
                    {
                        return Ok(false);
                    }
                }
                if self.governed_scalars.contains(result.structural_type) {
                    return Ok(false);
                }
            }
        }
        for ((formal, actual), query) in header
            .structural_parameters
            .iter()
            .zip(structural_arguments)
            .zip(&call.argument_contents)
        {
            let mut allowed_domains = Vec::new();
            for id in formal.qualifications.iter().copied().chain(
                formal
                    .projected_qualifications
                    .iter()
                    .chain(&formal.additional_input_qualifications)
                    .map(|row| row.domain),
            ) {
                if has_operation_rules(self.module, id) {
                    if !self.permits_shared_read(formal, id)
                        && (!allow_boundary_authority
                            || !self.boundary_authorizes_access(header, id, formal.access))
                    {
                        return Ok(false);
                    }
                    if !allowed_domains.contains(&id) {
                        allowed_domains.push(id);
                    }
                }
            }
            if formal.access != actual.access
                || self.governed_scalars.contains(formal.structural_type)
            {
                return Ok(false);
            }
            // A mutable slice transfers one loan. Check every possible
            // backing for writes before discharging that loan.
            let types = self.analysis.type_index();
            if allowed_domains.is_empty()
                && let Some(elements) = boundary_accesses::inline_view_elements(
                    types,
                    formal,
                    query.as_ref(),
                    terminal_psi::StructuralAccess::MutableBorrow,
                )
            {
                if !self.query_is_ungoverned(machine, position, &elements, true)? {
                    if !allow_boundary_authority {
                        self.memory_query(
                            machine,
                            position,
                            AccessOperation::CompoundMutation,
                            elements,
                            None,
                        )?;
                    }
                    return Ok(false);
                }
                continue;
            }
            // A shared slice of shared readable byte views (such as `@[@[u8]]`)
            // or inline data lends read-only access to the outer slice backing
            // and to each element's backing. Account for both so reader-restricted
            // arrays or nested governed byte views still fail closed.
            if allowed_domains.is_empty()
                && formal.access == terminal_psi::StructuralAccess::SharedBorrow
                && formal.multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted
                && let Some(outer_query) = query.as_ref()
                && let Some(view_declaration) = types.find(formal.structural_type)
                && let terminal_psi::StructuralTypeShape::ElementView {
                    element,
                    access: view_access,
                } = view_declaration.shape
                && matches!(
                    view_access,
                    None | Some(terminal_psi::StructuralAccess::SharedBorrow)
                )
                && !self.governed_scalars.contains(element)
                && crate::shared_mutation_indexed(types, formal.structural_type, &[])
                    == crate::SharedMutation::None
                && crate::shared_mutation_indexed(types, element, &[])
                    == crate::SharedMutation::None
                && types.find(element).is_some_and(|element_type| {
                    matches!(
                        element_type.shape,
                        terminal_psi::StructuralTypeShape::ByteSequence(carrier)
                            if carrier.is_shared_readable_view()
                    ) || crate::borrowed_result_leaves(
                        types,
                        element,
                        terminal_psi::StructuralMultiplicity::Unrestricted,
                        0,
                    )
                    .is_ok_and(|leaves| leaves.is_empty())
                })
            {
                let mut element_query = outer_query.clone();
                element_query.steps.push(DescriptorContentsStep::Element {
                    element,
                    selector: None,
                });
                for read in [outer_query, &element_query] {
                    if !self.query_is_ungoverned(machine, position, read, false)? {
                        if !allow_boundary_authority {
                            self.memory_query(
                                machine,
                                position,
                                AccessOperation::Read,
                                read.clone(),
                                None,
                            )?;
                        }
                        return Ok(false);
                    }
                }
                continue;
            }
            // A native byte slice has one backing loan, checked below with
            // the access mode of the parameter. Keep opaque provider writes
            // on the existing public-contract path.
            let direct_bytes = allowed_domains.is_empty()
                && formal.multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted
                && query.is_some()
                && types.find(formal.structural_type).is_some_and(|ty| {
                    let terminal_psi::StructuralTypeShape::ByteSequence(carrier) = ty.shape else {
                        return false;
                    };
                    match formal.access {
                        terminal_psi::StructuralAccess::SharedBorrow => {
                            carrier.is_shared_readable_view()
                        }
                        terminal_psi::StructuralAccess::MutableBorrow => {
                            matches!(
                                carrier,
                                terminal_psi::ByteSequenceCarrier::BorrowedView {
                                    access: None
                                        | Some(terminal_psi::StructuralAccess::MutableBorrow)
                                }
                            ) && self.module.boundary_calling_abi(*boundary).is_ok()
                        }
                        _ => false,
                    }
                });
            if !direct_bytes
                && !crate::borrowed_result_leaves(
                    types,
                    formal.structural_type,
                    formal.multiplicity,
                    0,
                )
                .is_ok_and(|leaves| leaves.is_empty())
            {
                return Ok(false);
            }
            let may_write = formal.access != terminal_psi::StructuralAccess::SharedBorrow
                || crate::shared_mutation_indexed(
                    self.analysis.type_index(),
                    formal.structural_type,
                    &[],
                ) != crate::SharedMutation::None;
            let view;
            let query = match query {
                Some(query) => query,
                None if !may_write && allowed_domains.is_empty() => {
                    let Some(container) =
                        self.shared_byte_element_view(machine, actual.place, &actual.path)?
                    else {
                        return Ok(false);
                    };
                    view = container;
                    &view
                }
                None => return Ok(false),
            };
            if !self.query_is_ungoverned_outside(
                machine,
                position,
                query,
                may_write,
                &allowed_domains,
            )? {
                // Report a denied operation on the caller's storage before
                // falling back to an unresolved frame.
                if !allow_boundary_authority && direct_bytes && !may_write {
                    self.memory_query(
                        machine,
                        position,
                        AccessOperation::Read,
                        query.clone(),
                        Some(ByteSequenceAccess::Bytes),
                    )?;
                }
                if !allow_boundary_authority
                    && !direct_bytes
                    && formal.access == terminal_psi::StructuralAccess::MutableBorrow
                {
                    self.memory_query(
                        machine,
                        position,
                        AccessOperation::CompoundMutation,
                        query.clone(),
                        None,
                    )?;
                }
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn boundary_route_matches(
        header: &terminal_psi::BoundaryMachineDeclaration,
        route: &StructuralEstablishmentRoute,
    ) -> bool {
        let Some(declaration) = &header.declaration else {
            return false;
        };
        matches!(
            route,
            StructuralEstablishmentRoute::BoundaryRequirement {
                declaration: route_decl,
                requirement_identity,
            } if *route_decl == declaration.source.state && *requirement_identity == header.identity
        )
    }

    fn boundary_authorizes_issuance(
        &self,
        header: &terminal_psi::BoundaryMachineDeclaration,
        domain_id: StructuralDomainId,
    ) -> bool {
        domain(self.module, domain_id)
            .and_then(|entry| entry.access_policy.as_ref())
            .is_some_and(|policy| {
                policy.issuance.as_ref().is_some_and(|routes| {
                    routes
                        .iter()
                        .any(|(_, route)| Self::boundary_route_matches(header, route))
                })
            })
    }

    // A shared operand with no interior mutation can expose any of its
    // fields to the boundary. Prove the whole read, including exposure,
    // without inferring callable authority from field permissions.
    fn permits_shared_read(
        &self,
        formal: &terminal_psi::StructuralParameterDeclaration,
        domain_id: StructuralDomainId,
    ) -> bool {
        use access_vocabulary::{AccessExposure, ObservationDemand};
        formal.access == terminal_psi::StructuralAccess::SharedBorrow
            && formal.qualifications.contains(&domain_id)
            && crate::shared_mutation_indexed(
                self.analysis.type_index(),
                formal.structural_type,
                &[],
            ) == crate::SharedMutation::None
            && domain(self.module, domain_id)
                .and_then(|entry| entry.access_policy.as_ref())
                .is_some_and(|policy| {
                    policy.readers.is_empty()
                        && policy.reach.services().len() == 0
                        && !policy.observations.is_empty()
                        && policy.observations.iter().all(|(_, demand)| {
                            matches!(
                                demand,
                                Some((
                                    ObservationDemand::Stable { read: true, .. },
                                    AccessExposure::Exported
                                ))
                            )
                        })
                })
    }

    fn boundary_authorizes_access(
        &self,
        header: &terminal_psi::BoundaryMachineDeclaration,
        domain_id: StructuralDomainId,
        access: terminal_psi::StructuralAccess,
    ) -> bool {
        let Some(policy) =
            domain(self.module, domain_id).and_then(|entry| entry.access_policy.as_ref())
        else {
            return false;
        };
        let in_writers = policy.writers.iter().any(|(_, callers)| {
            callers
                .iter()
                .any(|(_, route)| Self::boundary_route_matches(header, route))
        });
        let in_readers = policy.readers.iter().any(|(_, callers)| {
            callers
                .iter()
                .any(|(_, route)| Self::boundary_route_matches(header, route))
        });
        match access {
            terminal_psi::StructuralAccess::MutableBorrow
            | terminal_psi::StructuralAccess::WriteOnlyBorrow => {
                in_writers || (policy.writers.is_empty() && in_readers)
            }
            terminal_psi::StructuralAccess::Owned
            | terminal_psi::StructuralAccess::SharedBorrow => in_readers || in_writers,
        }
    }

    // An indexed byte is a scalar, so it has no element descriptor. A
    // shared read must still account for every backing of the containing
    // view. The index and its bounds are checked by the argument verifier.
    fn shared_byte_element_view(
        &self,
        machine: MachineId,
        place: semantic_vocabulary::PlaceId,
        path: &[StructuralPathSegment],
    ) -> Judged<Option<DescriptorContentsQuery>> {
        let Some((StructuralPathSegment::RuntimeIndex { .. }, prefix)) = path.split_last() else {
            return Ok(None);
        };
        let Some(&root) = self.descriptor(machine)?.place_types.get(&place) else {
            return Ok(None);
        };
        let types = self.analysis.type_index();
        let view = crate::descriptor_results::contents::descriptor_contents_query_indexed(
            types, place, root, prefix, None,
        );
        Ok(view.filter(|view| {
            view.access_byte_carrier_indexed(types, root)
                .flatten()
                .is_some_and(|carrier| carrier.is_shared_readable_view())
        }))
    }

    fn has_any_operation_rule_outside(
        &self,
        requirements: &[PolicyRequirement],
        allowed: &[StructuralDomainId],
    ) -> bool {
        requirements.iter().any(|requirement| match requirement {
            PolicyRequirement::Structural(id, _, _) => {
                has_operation_rules(self.module, *id) && !allowed.contains(id)
            }
            PolicyRequirement::Scalar(id) => scalar_has_operation_rules(self.module, *id),
        })
    }

    fn query_is_ungoverned(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
        may_write: bool,
    ) -> Judged<bool> {
        self.query_is_ungoverned_outside(machine, position, query, may_write, &[])
    }

    // Require every backing to be a checked provider projection or a
    // shared native slice with its own local formation contract.
    fn borrowed_view_origins(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        let root_type = *self
            .descriptor(machine)
            .ok()?
            .place_types
            .get(&query.root)?;
        let layout = query.inline_layout_indexed(self.analysis.type_index(), root_type)?;
        let prefix = if let Some(index) = query.steps.iter().position(|step| {
            matches!(
                step,
                DescriptorContentsStep::Element { .. }
                    | DescriptorContentsStep::Address(
                        crate::descriptor_lifetimes::DescriptorPathSegment::Referent
                    )
            )
        }) {
            if layout.tail_start > index + 1 {
                return None;
            }
            DescriptorContentsQuery {
                root: query.root,
                steps: query.steps[..index].to_vec(),
            }
        } else {
            // An indexed element write (e.g. `bytes[0].first = 73`) lowers through
            // a jump passing `bytes[0]` into a borrowed block-arrival parameter
            // (`Arrival { access != Owned }`). When `query` stays inline within
            // that arrival, verify the arrival root's provider backing directly.
            if !layout.is_inline()
                || !matches!(
                    self.descriptor(machine).ok()?.place_definition(query.root),
                    Some(crate::descriptor_results::DescriptorDefinition::Arrival { access })
                        if *access != terminal_psi::StructuralAccess::Owned
                )
            {
                return None;
            }
            DescriptorContentsQuery {
                root: query.root,
                steps: Vec::new(),
            }
        };
        let origins = self
            .analysis
            .symbolic_contents_origins(machine, position, &prefix)?;
        (!origins.is_empty()
            && origins.iter().all(|origin| match origin {
                DescriptorSourceOrigin::Provider(provider) => {
                    self.borrowed_provider_access(provider.boundary).is_some()
                }
                _ => self.local_native_slice(machine, origin),
            }))
        .then_some(origins)
    }

    fn query_is_ungoverned_outside(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
        may_write: bool,
        allowed_domains: &[StructuralDomainId],
    ) -> Judged<bool> {
        let mut displayed = Vec::new();
        self.requirements(machine, position, query, true, &mut displayed)?;
        if self.has_any_operation_rule_outside(&displayed, allowed_domains) {
            return Ok(false);
        }
        let root_type = match self.descriptor(machine)?.place_types.get(&query.root) {
            Some(ty) => *ty,
            None => return Ok(false),
        };
        if query
            .access_byte_carrier_indexed(self.analysis.type_index(), root_type)
            .flatten()
            .is_some_and(|carrier| carrier.is_borrowed())
        {
            let Some(origins) = self
                .analysis
                .symbolic_contents_origins(machine, position, query)
            else {
                return Ok(false);
            };
            for source in origins {
                if matches!(
                    source,
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty)
                ) {
                    continue;
                }
                if !self.origin_is_ungoverned_outside(
                    machine,
                    position,
                    source,
                    may_write,
                    allowed_domains,
                )? {
                    return Ok(false);
                }
            }
        }
        match self.analysis.payload_targets(machine, position, query) {
            Some(targets) => {
                for target in targets {
                    let source = match target {
                        DescriptorPayloadTarget::Incoming(query) => {
                            DescriptorSourceOrigin::IncomingContents {
                                query,
                                projection: Projection::new(&[]),
                            }
                        }
                        DescriptorPayloadTarget::Storage {
                            location,
                            completed: None,
                        } => {
                            let Some(path) = self.descriptor(machine)?.location_path_indexed(
                                self.analysis.type_index(),
                                &location,
                                None,
                            ) else {
                                return Ok(false);
                            };
                            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                                source: location.root,
                                projection: Projection::new(&path),
                            })
                        }
                        DescriptorPayloadTarget::Storage {
                            completed: Some(_), ..
                        } => return Ok(false),
                    };
                    if !self.origin_is_ungoverned_outside(
                        machine,
                        position,
                        source,
                        may_write,
                        allowed_domains,
                    )? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            None => {
                // A later argument may have split the block after the
                // borrow. Recover each captured byte at its formation site,
                // before the current call could observe a different view.
                if !may_write
                    && query.steps.is_empty()
                    && self
                        .analysis
                        .type_index()
                        .find(root_type)
                        .is_some_and(|ty| {
                            matches!(
                                ty.shape,
                                terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                            )
                        })
                    && let Some(origins) = self
                        .analysis
                        .symbolic_contents_origins(machine, position, query)
                    && !origins.is_empty()
                {
                    for origin in origins {
                        let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                            source,
                            projection,
                        }) = origin
                        else {
                            return Ok(false);
                        };
                        let Some(at) = projection.captured_at else {
                            return Ok(false);
                        };
                        if !projection.is_captured_element()
                            || projection != Projection::new(&projection.path).at(at)
                        {
                            return Ok(false);
                        }
                        let Some(view) =
                            self.shared_byte_element_view(machine, source, &projection.path)?
                        else {
                            return Ok(false);
                        };
                        if !self.query_is_ungoverned(machine, at, &view, false)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                let Some(origins) = self.borrowed_view_origins(machine, position, query) else {
                    return Ok(false);
                };
                for source in origins {
                    if !self.origin_is_ungoverned_outside(
                        machine,
                        position,
                        source,
                        may_write,
                        allowed_domains,
                    )? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
    }

    fn origin_is_ungoverned_outside(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        source: DescriptorSourceOrigin,
        may_write: bool,
        allowed_domains: &[StructuralDomainId],
    ) -> Judged<bool> {
        let original = Subject {
            machine,
            position,
            source,
            active_principal: true,
            public_input: None,
        };
        let mut walk = CallerWalk::new(&self.ctx.unrestricted, Check::Outside(may_write), original);
        loop {
            let subject = match walk.next() {
                Ok(Some(subject)) => subject,
                Ok(None) => break,
                Err(_) => return Ok(false),
            };
            if may_write && self.local_native_slice(subject.machine, &subject.source) {
                return Ok(false);
            }
            let retained = matches!(subject.source, DescriptorSourceOrigin::OwnerBacking(_));
            walk.enter(&subject, retained);
            if matches!(
                subject.source,
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty)
            ) {
                continue;
            }
            let mut requirements = Vec::new();
            let mut checked_root = None;
            if let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal {
                machine,
                place,
            }) = &subject.source
            {
                if may_write
                    || !matches!(
                        self.descriptor(*machine)?.place_definition(*place),
                        Some(DescriptorDefinition::Literal)
                    )
                {
                    return Ok(false);
                }
                let Some(contract) = terminal_payload_contract(self.machine(*machine)?, *place)
                else {
                    return Ok(false);
                };
                self.policy_requirements(
                    *machine,
                    &[],
                    &contract.qualifications,
                    contract.projected_qualifications.iter(),
                    true,
                    &mut requirements,
                )?;
            } else if let DescriptorSourceOrigin::Provider(provider) = &subject.source
                && let Some(boundary) = self.module.boundary_machine(provider.boundary)
                && let Some(access) = self.borrowed_provider_access(provider.boundary)
            {
                if access == terminal_psi::StructuralAccess::SharedBorrow && may_write {
                    return Ok(false);
                }
                if let terminal_psi::BoundaryMachineResult::Structural(result) = &boundary.result {
                    self.policy_requirements(
                        subject.machine,
                        &[],
                        &result.qualifications,
                        result.projected_qualifications.iter(),
                        true,
                        &mut requirements,
                    )?;
                    self.scalar_policy_requirements(
                        result.structural_type,
                        &[],
                        true,
                        &mut requirements,
                    );
                }
            } else if !retained {
                let Ok(query) = self.query(subject.machine, &subject.source) else {
                    return Ok(false);
                };
                self.requirements(
                    subject.machine,
                    subject.position,
                    &query,
                    true,
                    &mut requirements,
                )?;
                checked_root = Some(query.root);
            }
            if let Some(input) = &subject.public_input {
                let Some(formal) = input
                    .contract
                    .formals(self.module)
                    .and_then(|formals| formals.get(input.ordinal))
                else {
                    return Ok(false);
                };
                self.policy_requirements(
                    subject.machine,
                    &input.selected,
                    &formal.qualifications,
                    formal
                        .projected_qualifications
                        .iter()
                        .chain(&formal.additional_input_qualifications),
                    true,
                    &mut requirements,
                )?;
            }
            if self.has_any_operation_rule_outside(&requirements, allowed_domains) {
                return Ok(false);
            }
            let Ok(callers) = self.callers_with_root(&subject, checked_root) else {
                return Ok(false);
            };
            if retained && callers.subjects.is_empty() && !callers.has_empty_actuals {
                return Ok(false);
            }
            walk.follow(!requirements.is_empty(), callers);
        }
        Ok(true)
    }

    fn operation(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        input: usize,
    ) -> Judged<()> {
        let (operation, source) = self
            .analysis
            .storage_access(machine, (position, input))
            .ok_or_else(|| failure(machine, "memory access lost its original operand"))?;
        let query = match source {
            DescriptorFlowSource::Location(location) => {
                DescriptorContentsQuery::from_location(location)
            }
            DescriptorFlowSource::Contents(query) => query.clone(),
            DescriptorFlowSource::Unavailable(_) => {
                return Err(failure(
                    machine,
                    "the compiler cannot identify the memory this operation uses",
                ));
            }
        };
        let bytes = self
            .block(machine, position.0)?
            .operations
            .get(position.1 as usize)
            .and_then(|op| ByteSequenceAccess::for_operation(&op.kind));
        self.memory_query(machine, position, operation, query, bytes)
    }

    fn memory_query(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        operation: AccessOperation,
        query: DescriptorContentsQuery,
        bytes: Option<ByteSequenceAccess>,
    ) -> Judged<()> {
        let block = self.block(machine, position.0)?;
        if position.1 as usize == block.operations.len()
            && operation == AccessOperation::Read
            && let Terminator::StructuralCase {
                source,
                path,
                cases,
            } = &block.terminator
            && query.root == *source
            && self
                .descriptor(machine)?
                .place_types
                .get(source)
                .and_then(|root_type| {
                    contents_membership_path(self.analysis.type_index(), *root_type, &query.steps)
                })
                .as_deref()
                == Some(path)
        {
            // Matching reads the tag and the bound scalar payloads. Passing an
            // intact structural payload along an edge preserves its own policy.
            for case in cases {
                for field in &case.payload_fields {
                    use crate::descriptor_lifetimes::DescriptorPathSegment;
                    let mut payload = query.clone();
                    payload.steps.extend([
                        DescriptorContentsStep::Address(DescriptorPathSegment::Case(case.case)),
                        DescriptorContentsStep::Address(DescriptorPathSegment::Field(*field)),
                    ]);
                    self.check_query(machine, position, operation, payload, None, true)?;
                }
            }
            return self.check_query(machine, position, operation, query, bytes, false);
        }
        self.check_query(machine, position, operation, query, bytes, true)
    }

    fn check_query(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        operation: AccessOperation,
        query: DescriptorContentsQuery,
        bytes: Option<ByteSequenceAccess>,
        include_contents: bool,
    ) -> Judged<()> {
        let mut requirements = Vec::new();
        self.requirements(
            machine,
            position,
            &query,
            include_contents,
            &mut requirements,
        )?;
        let check_source = |checker: &mut Self, source| {
            checker.subject(
                Subject {
                    machine,
                    position,
                    source,
                    active_principal: true,
                    public_input: None,
                },
                operation,
                include_contents,
                requirements.clone(),
            )
        };
        let bytes = if bytes == Some(ByteSequenceAccess::Bytes) {
            let root = self
                .descriptor(machine)?
                .place_types
                .get(&query.root)
                .copied()
                .ok_or_else(|| failure(machine, "byte access has no declared carrier"))?;
            let bytes = query
                .access_byte_carrier_indexed(self.analysis.type_index(), root)
                .flatten()
                .ok_or_else(|| failure(machine, "byte access has no checked sequence carrier"))?;
            Some(bytes)
        } else {
            None
        };
        // The displayed view can carry a policy of its own. Accessing a byte
        // also checks the policy on the storage lent to this view.
        if bytes.is_some_and(|bytes| bytes.is_borrowed()) {
            let origins = self
                .analysis
                .symbolic_contents_origins(machine, position, &query)
                .ok_or_else(|| failure(machine, "byte access has no checked backing"))?;
            for source in origins {
                if matches!(
                    source,
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty)
                ) {
                    continue;
                }
                check_source(self, source)?;
            }
        }
        let targets = match self.analysis.payload_targets(machine, position, &query) {
            Some(targets) => targets,
            None => {
                // A reference returned by `lease_get` / `lease_get_mutable`
                // points into paused local storage owned by a `SuspensionLease`
                // rather than local storage of the caller. When every origin of
                // the dereferenced reference is a checked lease projection,
                // enforce the displayed payload's policy rules directly.
                let lease_projection = query
                    .steps
                    .iter()
                    .position(|step| {
                        *step
                            == DescriptorContentsStep::Address(
                                crate::descriptor_lifetimes::DescriptorPathSegment::Referent,
                            )
                    })
                    .and_then(|index| {
                        let prefix = DescriptorContentsQuery {
                            root: query.root,
                            steps: query.steps[..index].to_vec(),
                        };
                        self.analysis
                            .symbolic_contents_origins(machine, position, &prefix)
                    })
                    .is_some_and(|origins| {
                        !origins.is_empty()
                            && origins.iter().all(|origin| {
                                let DescriptorSourceOrigin::Provider(provider) = origin else {
                                    return false;
                                };
                                self.module
                                    .boundary_machine(provider.boundary)
                                    .and_then(|boundary| boundary.declaration.as_ref())
                                    .is_some_and(|decl| {
                                        matches!(
                                            decl.execution,
                                            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                                                language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                                                    | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                                            ) | terminal_psi::CheckedBoundaryExecution::CoreResident(
                                                language_core::sealed_intrinsics::CoreResidentOperation::BorrowShared
                                                    | language_core::sealed_intrinsics::CoreResidentOperation::BorrowMut
                                                    | language_core::sealed_intrinsics::CoreResidentOperation::PinnedAsRef
                                                    | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSlice
                                                    | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSliceMut
                                            ) | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                                            | terminal_psi::CheckedBoundaryExecution::CoreEach(
                                                language_core::sealed_intrinsics::CoreEachOperation::BorrowOne
                                                    | language_core::sealed_intrinsics::CoreEachOperation::BorrowOneMut
                                                    | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOne
                                                    | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOneMut
                                            )
                                        )
                                    })
                            })
                    });
                if lease_projection {
                    let subject = Subject {
                        machine,
                        position,
                        source: DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                            source: query.root,
                            projection: Projection::new(&[]),
                        }),
                        active_principal: true,
                        public_input: None,
                    };
                    self.rules(&subject, &subject, operation, requirements)?;
                    return Ok(());
                }
                if let Some(origins) = self.borrowed_view_origins(machine, position, &query) {
                    for source in origins {
                        check_source(self, source)?;
                    }
                    return Ok(());
                }
                return Err(failure(
                    machine,
                    "memory access has no complete live backing",
                ));
            }
        };
        for target in targets {
            let source = match target {
                DescriptorPayloadTarget::Incoming(query) => {
                    DescriptorSourceOrigin::IncomingContents {
                        query,
                        projection: Projection::new(&[]),
                    }
                }
                DescriptorPayloadTarget::Storage {
                    location,
                    completed: None,
                } => {
                    let path = self
                        .descriptor(machine)?
                        .location_path_indexed(self.analysis.type_index(), &location, None)
                        .ok_or_else(|| {
                            failure(machine, "memory access storage has no typed path")
                        })?;
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        source: location.root,
                        projection: Projection::new(&path),
                    })
                }
                DescriptorPayloadTarget::Storage {
                    completed: Some(_), ..
                } => {
                    return Err(failure(
                        machine,
                        "the compiler cannot check access to this earlier stored value yet",
                    ));
                }
            };
            check_source(self, source)?;
        }
        Ok(())
    }
    fn check_machine(
        &mut self,
        identity: MachineId,
        check_reads: bool,
        only_memory_rules: bool,
        static_parameters: &[terminal_psi::static_reach::StaticReachParameter],
    ) -> Judged<()> {
        let unresolved = || failure(identity, "a helper's memory accesses are unresolved");
        #[cfg(feature = "publication-profile")]
        let frame_time = crate::publication_profile::ACCESS_FRAME.start(1);
        let accesses = match self
            .analysis
            .storage_access_frame(identity)
            .map_err(|detail| failure(identity, detail))?
        {
            Some(frame) => frame.to_vec(),
            None => {
                let bounded =
                    self.accesses_through_public_calls(identity, check_reads, only_memory_rules)?;
                if let Some(frame) = bounded {
                    frame
                } else {
                    // A helper inherits its callers' access rules. Its local proof
                    // can only account for this standalone generic declaration.
                    if sorted_index_by_u64_id(&self.incoming, identity.get(), |row| row.0.get())
                        .is_some()
                    {
                        return Err(unresolved());
                    }
                    let sites = isolated_requirement::sites(
                        self.module,
                        self.analysis.type_index(),
                        self.machine(identity)?,
                        self.descriptor(identity)?,
                        static_parameters,
                    )
                    .ok_or_else(unresolved)?;
                    self.analysis
                        .accesses_outside_isolated_calls(identity, &sites)
                        .map_err(|detail| failure(identity, detail))?
                        .ok_or_else(unresolved)?
                }
            }
        };
        #[cfg(feature = "publication-profile")]
        drop(frame_time);
        #[cfg(feature = "publication-profile")]
        let _rules = crate::publication_profile::ACCESS_RULES.start(accesses.len());
        for (position, input) in accesses {
            if !check_reads
                && only_memory_rules
                && self
                    .analysis
                    .storage_access(identity, (position, input))
                    .is_some_and(|(op, _)| op == AccessOperation::Read)
            {
                continue;
            }
            self.operation(identity, position, input)?;
        }
        let _ = self.descriptor(identity)?;
        Ok(())
    }
}
mod boundary_accesses;
#[cfg(test)]
mod caller_benchmark;
mod caller_walk;
mod isolated_requirement;
#[cfg(test)]
pub(super) mod qualification_benchmark;
use caller_walk::{CallerWalk, Check, UnrestrictedBranches};

fn has_operation_rules(module: &TerminalModule, id: StructuralDomainId) -> bool {
    domain(module, id).is_none_or(|entry| {
        entry
            .access_policy
            .as_ref()
            .is_some_and(|policy| policy.has_operation_rules())
    })
}

fn scalar_has_operation_rules(
    module: &TerminalModule,
    id: semantic_vocabulary::ScalarDomainId,
) -> bool {
    crate::scalar_qualifications::scalar_domain(module, id).is_none_or(|entry| {
        entry
            .access_policy
            .as_ref()
            .is_some_and(|policy| policy.has_operation_rules())
    })
}

fn push_scalar_set(
    module: &TerminalModule,
    set: semantic_vocabulary::ScalarQualificationSetId,
    requirements: &mut Vec<PolicyRequirement>,
) {
    if set.is_empty() {
        return;
    }
    let Some(domains) = crate::scalar_qualifications::qualification_domains(module, set) else {
        return;
    };
    for id in domains {
        if scalar_has_operation_rules(module, *id) {
            requirements.push(PolicyRequirement::Scalar(*id));
        }
    }
}

fn collect_governed_scalar_requirements(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    requirements: &mut Vec<PolicyRequirement>,
) {
    let mut pending = vec![root];
    let mut visited = Vec::new();
    while let Some(ty_id) = pending.pop() {
        if visited.contains(&ty_id) {
            continue;
        }
        visited.push(ty_id);
        let Some(ty) = types.find(ty_id) else {
            continue;
        };
        match &ty.shape {
            StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::AtomicCell(_) => {
                push_scalar_set(
                    module,
                    crate::scalar_qualifications::primitive_qualifications(module, ty.id),
                    requirements,
                );
            }
            StructuralTypeShape::FixedArray { element, .. }
            | StructuralTypeShape::ElementView { element, .. } => {
                pending.push(*element);
            }
            StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. } => {
                for (_, field) in ty.shape.fields_with_case() {
                    if field.relevance.is_erased() {
                        continue;
                    }
                    if let terminal_psi::StructuralFieldType::Structural(next) = field.field_type {
                        pending.push(next);
                    } else {
                        push_scalar_set(
                            module,
                            crate::scalar_qualifications::field_qualifications(module, field.id),
                            requirements,
                        );
                    }
                }
            }
            _ => {}
        }
    }
}

// Whether a type can reach a scalar access rule is independent of the
// machine and instruction. Follow the same catalog lookup as structural_type,
// including sparse and unfinished catalogs. Build nothing until the first
// query, and share only this Boolean answer, never a permission verdict.
struct GovernedScalars<'module> {
    module: &'module TerminalModule,
    reachable: std::sync::OnceLock<Vec<bool>>,
}

impl<'module> GovernedScalars<'module> {
    fn new(module: &'module TerminalModule) -> Self {
        Self {
            module,
            reachable: Default::default(),
        }
    }

    fn contains(&self, root: StructuralTypeId) -> bool {
        let types = &self.module.types.structural_types;
        terminal_psi::types::structural_type_position(types, root)
            .is_some_and(|position| self.reachable.get_or_init(|| self.compute())[position])
    }

    // Mark direct scalar owners and propagate to their containers. Each
    // parent enters the worklist once, even through recursive references.
    fn compute(&self) -> Vec<bool> {
        let module = self.module;
        let types = &module.types.structural_types;
        let set_governed = |set| {
            crate::scalar_qualifications::qualification_domains(module, set)
                .is_some_and(|ids| ids.iter().any(|id| scalar_has_operation_rules(module, *id)))
        };
        #[cfg(test)]
        qualification_benchmark::VISITS
            .fetch_add(types.len(), std::sync::atomic::Ordering::Relaxed);
        let mut reachable = vec![false; types.len()];
        let mut pending = Vec::new();
        let mut first_parent = vec![None; types.len()];
        let mut edges = Vec::new();
        for (position, declaration) in types.iter().enumerate() {
            let mut link = |child| {
                if let Some(slot) = terminal_psi::types::structural_type_position(types, child) {
                    let next = first_parent[slot].replace(edges.len());
                    edges.push((position, next));
                }
            };
            let direct = match &declaration.shape {
                StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::AtomicCell(_) => {
                    set_governed(crate::scalar_qualifications::primitive_qualifications(
                        module,
                        declaration.id,
                    ))
                }
                StructuralTypeShape::Reference { referent, .. }
                | StructuralTypeShape::FixedArray {
                    element: referent, ..
                }
                | StructuralTypeShape::ElementView {
                    element: referent, ..
                } => {
                    link(*referent);
                    false
                }
                StructuralTypeShape::Record { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. } => {
                    declaration.shape.fields_with_case().any(|(_, field)| {
                        if field.relevance.is_erased() {
                            return false;
                        }
                        if let terminal_psi::StructuralFieldType::Structural(next) =
                            field.field_type
                        {
                            link(next);
                            false
                        } else {
                            set_governed(crate::scalar_qualifications::field_qualifications(
                                module, field.id,
                            ))
                        }
                    })
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::TypeParameter => false,
            };
            if direct {
                reachable[position] = true;
                pending.push(position);
            }
        }
        while let Some(child) = pending.pop() {
            let mut edge = first_parent[child];
            while let Some(index) = edge {
                let (parent, next) = edges[index];
                if !reachable[parent] {
                    reachable[parent] = true;
                    pending.push(parent);
                }
                edge = next;
            }
        }
        reachable
    }
}

// Inlining can leave a body with no remaining invocation. A closed product
// has its installed entry points; a source conformance witness has its one
// authenticated forwarding entry. Open declarations keep every caller.
fn closed_callers(
    rows: &DescriptorRowSource<'_, '_>,
    has_routed_providers: bool,
    source_witnesses: &[terminal_psi::ClosedConformanceApplication],
) -> Option<Vec<MachineId>> {
    let module = rows.module();
    let Some(TargetMachineCallable::Machine(entry)) = module.entry else {
        return None;
    };
    match source_witnesses {
        [] if has_routed_providers && !module.interfaces.program_entry_contracts.is_empty() => {}
        [witness] => {
            boundary_accesses::witnessed_requirement(
                module,
                source_witnesses,
                entry,
                witness.owner,
            )?;
        }
        _ => return None,
    }
    if !module.interfaces.provider_exports.is_empty()
        || !module.interfaces.callback_applications.is_empty()
        || !module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
        || !module.interfaces.boundary_application_candidates.is_empty()
        || !module.execution.task_activation_demands.is_empty()
        || !module.execution.suspension_call_sites.is_empty()
        || !module.execution.suspension_call_plans.is_empty()
        || !module.execution.packages.openings.is_empty()
        || module.interfaces.boundary_machines.iter().any(|header| {
            !header.program_local_root_introductions.is_empty()
                || header.declaration.as_ref().is_some_and(|declaration| {
                    matches!(
                        declaration.execution,
                        terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
                    )
                })
        })
    {
        return None;
    }

    // Include all candidate bodies, every declared target entry, and every
    // function available by address, whether or not the current target uses it.
    let addresses = module
        .machines
        .iter()
        .flat_map(|machine| machine.operations())
        .filter_map(|op| match op.kind {
            OperationKind::MachineAddress { machine } => Some(machine),
            _ => None,
        });
    let roots = std::iter::once(entry)
        .chain(
            module
                .interfaces
                .program_entry_contracts
                .iter()
                .map(|row| row.entry),
        )
        .chain(
            module
                .interfaces
                .provider_candidates
                .iter()
                .map(|row| row.candidate),
        )
        .chain(
            module
                .execution
                .callables
                .descriptors
                .iter()
                .map(|row| row.machine),
        )
        .chain(addresses);
    let has_dynamic_call = if worker_budget::current_workers() > 1 && module.machines.len() >= 256 {
        use worker_budget::prelude::*;
        module.machines.par_iter().any(|machine| {
            machine
                .operations()
                .any(|op| matches!(op.kind, OperationKind::CallMachine { .. }))
        })
    } else {
        module.machines.iter().any(|machine| {
            machine
                .operations()
                .any(|op| matches!(op.kind, OperationKind::CallMachine { .. }))
        })
    };
    if !has_dynamic_call {
        let analyses = rows.analyses().ok()?;
        let machine_slots = analyses.machine_slots();
        let mut visited = vec![false; module.machines.len()];
        let mut worklist = Vec::new();
        for root in roots {
            let slot = machine_slots.slot(root)?;
            if !visited[slot] {
                visited[slot] = true;
                worklist.push(slot);
            }
        }
        let mut block_visited = Vec::new();
        let mut block_queue = Vec::new();
        while let Some(slot) = worklist.pop() {
            let machine = &module.machines[slot];
            if machine.blocks.is_empty() {
                continue;
            }
            let find_block = |target_block: BlockId| -> Option<usize> {
                let dense = usize::try_from(target_block.get().wrapping_sub(1)).ok();
                if let Some(idx) = dense
                    && machine
                        .blocks
                        .get(idx)
                        .is_some_and(|b| b.id == target_block)
                {
                    return Some(idx);
                }
                machine.blocks.iter().position(|b| b.id == target_block)
            };
            let entry_index = find_block(machine.entry)?;
            block_visited.clear();
            block_visited.resize(machine.blocks.len(), false);
            block_queue.clear();
            block_visited[entry_index] = true;
            block_queue.push(entry_index);
            while let Some(block_idx) = block_queue.pop() {
                let block = &machine.blocks[block_idx];
                for op in &block.operations {
                    if let Some(call) = op.module_invocation() {
                        let callee_slot = machine_slots.slot(call.callee)?;
                        if !visited[callee_slot] {
                            visited[callee_slot] = true;
                            worklist.push(callee_slot);
                        }
                    }
                }
                if let Some(call) = block.terminator.module_invocation() {
                    let callee_slot = machine_slots.slot(call.callee)?;
                    if !visited[callee_slot] {
                        visited[callee_slot] = true;
                        worklist.push(callee_slot);
                    }
                }
                for (_, actions) in block.terminator.cleanup_rosters() {
                    for action in actions {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                            action
                        {
                            let callee_slot = machine_slots.slot(cleanup.cleanup_machine)?;
                            if !visited[callee_slot] {
                                visited[callee_slot] = true;
                                worklist.push(callee_slot);
                            }
                        }
                    }
                }
                for (_, target_block) in block.terminator.successor_edges() {
                    if let Some(next_idx) = find_block(target_block)
                        && !block_visited[next_idx]
                    {
                        block_visited[next_idx] = true;
                        block_queue.push(next_idx);
                    }
                }
            }
        }
        let mut reached: Vec<MachineId> = visited
            .iter()
            .enumerate()
            .filter_map(|(slot, &seen)| seen.then_some(module.machines[slot].id))
            .collect();
        if !reached.is_sorted() {
            reached.sort_unstable();
        }
        return Some(reached);
    }
    let values = rows.analyses().ok()?.callable_values().ok()?;
    let summary = crate::callable_values::reachable_callable_invocations(values, roots).ok()?;
    if summary
        .invocations
        .iter()
        .any(|row| row.invocation.boundary.is_none() && !row.targets_are_resolved())
    {
        return None;
    }
    Some(summary.reached_machines)
}

// Select permission roots while the transfer checker still has each
// declaration inventory. Keep only the IDs, in module order. A malformed
// inventory still fails at its original position in the permission phase.
pub(super) struct PermissionRoots<'module> {
    governed_scalars: GovernedScalars<'module>,
    any_scalar_rules: bool,
    governed_public_inputs: Vec<semantic_vocabulary::ContractId>,
    selected: Judged<Vec<MachineId>>,
}

impl<'module> PermissionRoots<'module> {
    pub(super) fn new(module: &'module TerminalModule) -> Self {
        let has_rules = |id| has_operation_rules(module, id);
        let any_scalar_rules = module
            .types
            .scalar_qualifications
            .domains
            .iter()
            .any(|entry| {
                entry
                    .access_policy
                    .as_ref()
                    .is_some_and(|policy| policy.has_operation_rules())
            });
        let governed_scalars = GovernedScalars::new(module);
        let mut governed_public_inputs: Vec<_> = module
            .execution
            .declaration_contracts
            .iter()
            .filter(|contract| {
                contract.selected_application.is_some()
                    && contract.structural_parameters.iter().any(|parameter| {
                        parameter.qualifications.iter().copied().any(has_rules)
                            || parameter
                                .projected_qualifications
                                .iter()
                                .chain(&parameter.additional_input_qualifications)
                                .any(|qualification| has_rules(qualification.domain))
                            || (any_scalar_rules
                                && governed_scalars.contains(parameter.structural_type))
                    })
            })
            .map(|contract| contract.id)
            .collect();
        governed_public_inputs.sort_unstable();
        Self {
            governed_scalars,
            any_scalar_rules,
            governed_public_inputs,
            selected: Ok(Vec::new()),
        }
    }

    pub(super) fn select(&self, declarations: &Declared<'_>) -> Option<MachineId> {
        let machine = declarations.machine;
        if machine.blocks.is_empty() {
            return None;
        }
        let has_rules = |id| has_operation_rules(self.governed_scalars.module, id);
        let governed = declarations.declared.iter().any(|(_, ty, row)| {
            row.whole.iter().any(|id| has_rules(*id))
                || row.projected.iter().any(|row| has_rules(row.domain))
                || (self.any_scalar_rules && self.governed_scalars.contains(*ty))
        }) || machine.operations().any(|operation| {
            matches!(&operation.kind, OperationKind::EstablishByteSequenceLiteral { qualifications, .. }
                if qualifications.iter().any(|id| has_rules(*id)))
        });
        (governed
            || (!self.governed_public_inputs.is_empty()
                && machine.module_invocations().any(|call| {
                    call.inputs.required_contract.is_some_and(|id| {
                        sorted_index_by_u64_id(&self.governed_public_inputs, id.get(), |row| {
                            row.get()
                        })
                        .is_some()
                    })
                })))
        .then_some(machine.id)
    }

    pub(super) fn record(&mut self, result: Judged<Option<MachineId>>) {
        if let Ok(roots) = &mut self.selected {
            match result {
                Ok(Some(machine)) => roots.push(machine),
                Ok(None) => (),
                Err(error) => self.selected = Err(error),
            }
        }
    }
}

pub(super) fn validate(
    permissions: PermissionRoots<'_>,
    rows: &DescriptorRowSource<'_, '_>,
    static_parameters: &[terminal_psi::static_reach::StaticReachParameter],
    source_witnesses: &[terminal_psi::ClosedConformanceApplication],
    private_helpers: &[MachineId],
) -> Judged<()> {
    validate_all(
        permissions,
        rows,
        static_parameters,
        source_witnesses,
        private_helpers,
        &[],
    )
    .map_err(|mut errors| errors.remove(0))
}

pub(super) fn validate_all(
    permissions: PermissionRoots<'_>,
    rows: &DescriptorRowSource<'_, '_>,
    static_parameters: &[terminal_psi::static_reach::StaticReachParameter],
    source_witnesses: &[terminal_psi::ClosedConformanceApplication],
    private_helpers: &[MachineId],
    review_members: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
) -> Result<(), Vec<StructuralQualificationError>> {
    let mut errors = Vec::new();
    if let Err(error) = validate_collecting(
        permissions,
        rows,
        static_parameters,
        source_witnesses,
        private_helpers,
        review_members,
        &mut errors,
    ) {
        errors.push(error);
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

fn validate_collecting(
    permissions: PermissionRoots<'_>,
    rows: &DescriptorRowSource<'_, '_>,
    static_parameters: &[terminal_psi::static_reach::StaticReachParameter],
    source_witnesses: &[terminal_psi::ClosedConformanceApplication],
    private_helpers: &[MachineId],
    review_members: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    errors: &mut Vec<StructuralQualificationError>,
) -> Judged<()> {
    let module = rows.module();
    #[cfg(feature = "publication-profile")]
    let setup = crate::publication_profile::PERMISSION_SETUP.start(module.machines.len());
    let PermissionRoots {
        governed_scalars,
        any_scalar_rules,
        selected,
        ..
    } = permissions;
    let mut roots = selected?;
    if roots.is_empty() {
        return Ok(());
    }
    // An opaque ready owner can be prepared and stepped by disjoint callers.
    // Include their sites even when only the preparation's actual backing
    // carries a subject policy. Each row below authenticates the operation.
    use language_core::sealed_intrinsics::ActivationOperation::{
        Prepare, StepFixed, StepFixedProgress, StepSplit, StepSplitProgress,
    };
    let mut activation_boundaries: Vec<_> = module
        .interfaces
        .boundary_machines
        .iter()
        .filter_map(|boundary| {
            matches!(
                boundary.declaration.as_ref()?.execution,
                terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                    Prepare | StepFixed | StepFixedProgress | StepSplit | StepSplitProgress
                )
            )
            .then_some(boundary.id)
        })
        .collect();
    if !activation_boundaries.is_empty() {
        activation_boundaries.sort_unstable();
        activation_boundaries.dedup();
        roots.extend(module.machines.iter().filter_map(|body| {
            body.operations()
                .any(|operation| {
                    matches!(&operation.kind, OperationKind::BoundaryCall { boundary, .. }
                        if sorted_index_by_u64_id(&activation_boundaries, boundary.get(), |id| id.get()).is_some())
                })
                .then_some(body.id)
        }));
    }
    if matches!(module.entry, Some(TargetMachineCallable::Boundary(_))) {
        return malformed(
            None,
            "the compiler cannot check access through this public entry yet",
        );
    }
    let (routed_providers, review_members) =
        boundary_accesses::routed_provider_bodies(module, review_members);
    let (live, ()) = worker_budget::join(
        || closed_callers(rows, !routed_providers.is_empty(), source_witnesses),
        || {
            if !routed_providers.is_empty() || !review_members.is_empty() {
                let mut bodies: Vec<_> = routed_providers
                    .iter()
                    .chain(&review_members)
                    .map(|(_, body)| *body)
                    .collect();
                bodies.sort_unstable();
                bodies.dedup();
                roots.extend(bodies.iter().copied());
                // Include public dispatches and direct callers even when the caller's
                // own places have no qualification. Only the former carry authority.
                use worker_budget::prelude::*;
                let callers: Vec<_> = module.machines.par_iter().filter_map(|machine| {
                    let routed = machine.operations().any(|operation| {
                        matches!(&operation.kind, OperationKind::BoundaryCall { boundary, .. }
                            if boundary_accesses::routed_bodies(&routed_providers, *boundary).is_some())
                    });
                    let calls_body = || machine.module_invocations().any(|call| {
                        sorted_index_by_u64_id(&bodies, call.inputs.callee.get(), |id| id.get()).is_some()
                    });
                    (routed || calls_body()).then_some(machine.id)
                }).collect();
                roots.extend(callers);
            }
        },
    );
    if let Some(live) = &live {
        roots.retain(|id| sorted_index_by_u64_id(live, id.get(), |row| row.get()).is_some());
    }
    let analyses = rows
        .analyses()
        .map_err(|error| StructuralQualificationError {
            violation: None,
            machine: Some(error.machine()),
            detail: error
                .detail()
                .unwrap_or("memory access storage history cannot be reconstructed"),
        })?;
    #[cfg(feature = "publication-profile")]
    let closure = crate::publication_profile::CLOSURE.start(roots.len());
    let graph = analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, roots.iter().copied())
        .map_err(|error| StructuralQualificationError {
            violation: None,
            machine: Some(error.machine()),
            detail: error
                .detail()
                .unwrap_or("memory access storage history cannot be reconstructed"),
        })?;
    #[cfg(feature = "publication-profile")]
    drop(closure);
    let mut by_id = graph.iter().collect::<Vec<_>>();
    if !by_id.is_sorted_by_key(|row| row.id) {
        by_id.sort_unstable_by_key(|row| row.id);
    }
    let mut declarations = module
        .machines
        .iter()
        .filter(|body| sorted_index_by_u64_id(&by_id, body.id.get(), |row| row.id.get()).is_some())
        .map(|body| {
            let mut blocks = body.blocks.iter().collect::<Vec<_>>();
            if !blocks.is_sorted_by_key(|block| block.id) {
                blocks.sort_unstable_by_key(|block| block.id);
            }
            if blocks.windows(2).any(|rows| rows[0].id == rows[1].id) {
                return Err(failure(
                    body.id,
                    "memory access function repeats a block identity",
                ));
            }
            Ok((body, blocks))
        })
        .collect::<Judged<Vec<_>>>()?;
    if !declarations.is_sorted_by_key(|(body, _)| body.id) {
        declarations.sort_unstable_by_key(|(body, _)| body.id);
    }
    if let Some(rows) = declarations
        .windows(2)
        .find(|rows| rows[0].0.id == rows[1].0.id)
    {
        return Err(failure(
            rows[0].0.id,
            "memory access repeats a function identity",
        ));
    }
    let mut private_helpers = private_helpers.to_vec();
    if !private_helpers.is_empty() {
        let mut separately_callable: Vec<_> = module
            .execution
            .callables
            .descriptors
            .iter()
            .map(|descriptor| descriptor.machine)
            .collect();
        for machine in &module.machines {
            separately_callable.extend(machine.operations().filter_map(|operation| {
                match &operation.kind {
                    OperationKind::MachineAddress { machine } => Some(*machine),
                    _ => None,
                }
            }));
        }
        separately_callable.sort_unstable();
        separately_callable.dedup();
        private_helpers.retain(|id| {
            sorted_index_by_u64_id(&separately_callable, id.get(), |row| row.get()).is_none()
        });
        private_helpers.sort_unstable();
        private_helpers.dedup();
    }
    let mut ctx = PermissionsContext {
        shared_callers: (0..256).map(|_| std::sync::Mutex::default()).collect(),
        unrestricted: UnrestrictedBranches::new(module.machines.len()),
        module,
        checked_boundaries: std::sync::OnceLock::new(),
        any_scalar_rules,
        governed_scalars,
        routed_providers,
        review_members,
        private_helpers,
        graph: graph.view(),
        by_id: by_id.clone(),
        declarations,
        incoming: Vec::new(),
    };
    let applications = std::cell::OnceCell::new();
    for caller in &by_id {
        for (position, call) in caller.known_invocations() {
            let original = ctx.original_call(caller.id, *position, call.owner);
            // A public result is described by its requirement, but a selected
            // call still executes one concrete body on these actual arguments.
            let selected = original
                .as_ref()
                .ok()
                .filter(|call| call.required_contract.is_some());
            if let Some(callee) = call.callee().or_else(|| selected.map(|call| call.callee)) {
                let invocation = original.and_then(|invocation| {
                    if invocation.callee != callee {
                        return Err(failure(
                            caller.id,
                            "memory access call has a different source target",
                        ));
                    }
                    let Some(id) = invocation.required_contract else {
                        let witness = boundary_accesses::witnessed_requirement(
                            module,
                            source_witnesses,
                            caller.id,
                            callee,
                        );
                        return Ok(witness);
                    };
                    let public = module
                        .invocation_machine_contract(callee, Some(id))
                        .ok_or_else(|| {
                            failure(
                                caller.id,
                                "selected access has no public contract for this realization",
                            )
                        })?;
                    let dispatch = public.selected_application.as_ref().ok_or_else(|| {
                        failure(caller.id, "the selected access has no public application")
                    })?;
                    crate::calls::closed_conformances::dispatch_application(
                        applications.get_or_init(|| {
                            crate::calls::closed_conformances::dispatch_applications(module)
                        }),
                        caller.id,
                        dispatch,
                        callee,
                    )
                    .map_err(|detail| failure(caller.id, detail))?;
                    Ok(Some(PublicRequirement::Checked(public.id)))
                });
                ctx.incoming.push((
                    callee,
                    caller.id,
                    *position,
                    call.owner,
                    IncomingAccess::Direct(invocation, call.actual_inputs()),
                ));
            } else if let Some(op) = ctx
                .block(caller.id, position.0)?
                .operations
                .get(position.1 as usize)
                && call.owner == terminal_psi::InvocationOwner::Operation(op.id)
                && let OperationKind::BoundaryCall { boundary, .. } = &op.kind
                && let Some(bodies) =
                    boundary_accesses::routed_bodies(&ctx.routed_providers, *boundary)
            {
                for &(_, callee) in bodies {
                    ctx.incoming.push((
                        callee,
                        caller.id,
                        *position,
                        call.owner,
                        IncomingAccess::Direct(
                            Ok(Some(PublicRequirement::Boundary(*boundary))),
                            call.actual_inputs(),
                        ),
                    ));
                }
            } else if let Some(ActivationAccess::Prepare(worker)) =
                caller.activation_access(*position, call.owner)
            {
                // prepare(A, backing) captures only A for the selected worker.
                // Scalar A has no structural actual; the final view is always
                // stack storage, never an argument passed to worker code.
                let mut inputs = call.actual_inputs();
                inputs.arguments = inputs
                    .arguments
                    .split_last()
                    .ok_or_else(|| failure(caller.id, "preparation has no retained stack"))?
                    .1;
                inputs.argument_contents = inputs
                    .argument_contents
                    .split_last()
                    .ok_or_else(|| {
                        failure(caller.id, "preparation has no retained stack contents")
                    })?
                    .1;
                ctx.incoming.push((
                    worker,
                    caller.id,
                    *position,
                    call.owner,
                    IncomingAccess::Prepared(inputs),
                ));
            }
        }
    }
    if let Some(live) = &live {
        ctx.incoming.retain(|(callee, caller, ..)| {
            sorted_index_by_u64_id(live, callee.get(), |row| row.get()).is_none()
                || sorted_index_by_u64_id(live, caller.get(), |row| row.get()).is_some()
        });
    } else if !ctx.private_helpers.is_empty() {
        // A private helper folded into an enclosing SCC can leave an uncalled
        // body whose stale calls would otherwise look like unauthorized callers
        // of the SCC entry (both in package mode and in entry/witness closures
        // when `closed_callers` returns `None`). Keep only private helpers
        // reachable from an entry, provider, callback, or separately callable root.
        let mut edges: Vec<(MachineId, MachineId)> = ctx
            .incoming
            .iter()
            .map(|&(callee, caller, ..)| (caller, callee))
            .chain(module.machines.iter().flat_map(|machine| {
                machine
                    .module_invocations()
                    .map(move |call| (machine.id, call.inputs.callee))
            }))
            .collect();
        edges.sort_unstable();
        edges.dedup();
        let mut machine_ids: Vec<MachineId> = module
            .machines
            .iter()
            .map(|machine| machine.id)
            .chain(edges.iter().flat_map(|&(caller, callee)| [caller, callee]))
            .collect();
        machine_ids.sort_unstable();
        machine_ids.dedup();
        let mut reachable_machines = vec![false; machine_ids.len()];
        let mut worklist: Vec<MachineId> = Vec::new();
        for machine in &module.machines {
            if sorted_index_by_u64_id(&ctx.private_helpers, machine.id.get(), |row| row.get())
                .is_none()
                && let Some(machine_index) =
                    sorted_index_by_u64_id(&machine_ids, machine.id.get(), |row| row.get())
                && !reachable_machines[machine_index]
            {
                reachable_machines[machine_index] = true;
                worklist.push(machine.id);
            }
        }
        while let Some(caller) = worklist.pop() {
            let range = equal_range_bounds_by_key(&edges, &caller, |&(from, _)| from);
            for &(_, callee) in &edges[range] {
                if let Some(callee_index) =
                    sorted_index_by_u64_id(&machine_ids, callee.get(), |row| row.get())
                    && !reachable_machines[callee_index]
                {
                    reachable_machines[callee_index] = true;
                    worklist.push(callee);
                }
            }
        }
        ctx.incoming.retain(|(_, caller, ..)| {
            sorted_index_by_u64_id(&ctx.private_helpers, caller.get(), |row| row.get()).is_none()
                || sorted_index_by_u64_id(&machine_ids, caller.get(), |row| row.get())
                    .is_some_and(|machine_index| reachable_machines[machine_index])
        });
        roots.retain(|id| {
            sorted_index_by_u64_id(&ctx.private_helpers, id.get(), |row| row.get()).is_none()
                || sorted_index_by_u64_id(&machine_ids, id.get(), |row| row.get())
                    .is_some_and(|machine_index| reachable_machines[machine_index])
        });
    }
    if !ctx
        .incoming
        .is_sorted_by_key(|row| (row.0, row.1, row.2, row.3))
    {
        ctx.incoming.sort_by_key(|row| (row.0, row.1, row.2, row.3));
    }
    // A dependency used only to recover the worker's eventual result is not
    // an executing helper. Charge the worker's own accesses only when stepped.
    let mut policies = module
        .types
        .structural_domains
        .iter()
        .filter_map(|domain| domain.access_policy.as_ref())
        .chain(
            module
                .types
                .scalar_qualifications
                .domains
                .iter()
                .filter_map(|domain| domain.access_policy.as_ref()),
        );
    let check_reads = policies.clone().any(|policy| !policy.readers.is_empty());
    let only_memory_rules =
        policies.all(|policy| policy.observations.is_empty() && policy.reach.services().len() == 0);

    let passes_storage_or_handle =
        |callee: MachineId, call: &crate::descriptor_results::DescriptorInvocation| -> bool {
            !call.arguments.is_empty()
                || module.machine(callee).is_none_or(|target| {
                    !target
                        .parameters
                        .iter()
                        .all(|param| boundary_accesses::non_address_scalar(param.scalar_type))
                })
        };
    let mut checked_declarations = vec![false; ctx.declarations.len()];
    let mut checked_missing: Vec<MachineId> = Vec::new();
    let mut work = Vec::new();
    while let Some(identity) = roots.pop() {
        match ctx.declaration(identity) {
            Ok(declaration_index) => {
                if checked_declarations[declaration_index] {
                    continue;
                }
                checked_declarations[declaration_index] = true;
                if ctx.declarations[declaration_index].0.blocks.is_empty() {
                    continue;
                }
            }
            Err(error) => {
                if !insert_sorted_unique(&mut checked_missing, identity) {
                    continue;
                }
                work.push(Err(error));
                continue;
            }
        }
        work.push(Ok(identity));
        let Ok(machine) = ctx.descriptor(identity) else {
            continue;
        };
        for (position, call) in machine.known_invocations() {
            if let Some(ActivationAccess::Step(worker)) =
                machine.activation_access(*position, call.owner)
            {
                roots.push(worker);
            } else if let Some(callee) = call.callee() {
                if passes_storage_or_handle(callee, call) {
                    roots.push(callee);
                }
            } else if let Ok(source) = ctx.original_call(identity, *position, call.owner)
                && source.required_contract.is_some()
                && passes_storage_or_handle(source.callee, call)
            {
                roots.push(source.callee);
            }
        }
    }
    ctx.unrestricted.parameters = BareParameters::new(&ctx);
    let ctx = &ctx;
    #[cfg(feature = "publication-profile")]
    drop(setup);
    let new_analysis = || analyses.analysis(DescriptorSlotKind::BorrowedStorage, &graph);
    let states = crate::descriptors::dataflow::engine::PermissionStates::new(&new_analysis());
    let new_permissions = || Permissions::new(ctx, new_analysis().with_permission_states(&states));
    if worker_budget::current_workers() > 1 && work.len() >= 2 {
        use worker_budget::prelude::*;
        let results: Vec<Judged<()>> = work
            .into_par_iter()
            .with_max_len(1)
            .map_init(new_permissions, |permissions, entry| {
                let identity = entry?;
                let result = permissions.check_machine(
                    identity,
                    check_reads,
                    only_memory_rules,
                    static_parameters,
                );
                permissions.subject_callers.clear();
                permissions.analysis.release_storage_snapshots();
                result
            })
            .collect();
        for result in results {
            if let Err(error) = result {
                errors.push(error);
            }
        }
    } else {
        let mut permissions = new_permissions();
        for entry in work {
            let identity = match entry {
                Ok(identity) => identity,
                Err(error) => {
                    errors.push(error);
                    continue;
                }
            };
            if let Err(error) = permissions.check_machine(
                identity,
                check_reads,
                only_memory_rules,
                static_parameters,
            ) {
                errors.push(error);
            }
            permissions.subject_callers.clear();
            permissions.analysis.release_storage_snapshots();
        }
    }
    Ok(())
}

fn atomic_permissions_permit(
    permissions: access_vocabulary::AtomicPermissions,
    operation: access_vocabulary::AtomicAccessOperation,
) -> bool {
    use access_vocabulary::AtomicAccessOperation;
    match operation {
        AtomicAccessOperation::Load(_) => permissions.load,
        AtomicAccessOperation::Store(_) => permissions.store,
        AtomicAccessOperation::FetchAdd(_) => permissions.fetch_add,
        AtomicAccessOperation::FetchSub(_) => permissions.fetch_sub,
        AtomicAccessOperation::FetchXor(_) => permissions.fetch_xor,
        AtomicAccessOperation::FetchOr(_) => permissions.fetch_or,
        AtomicAccessOperation::FetchAnd(_) => permissions.fetch_and,
        AtomicAccessOperation::Swap(_) => permissions.swap,
        AtomicAccessOperation::CompareExchange { .. } => permissions.compare_exchange,
        AtomicAccessOperation::CompareExchangeOnce { .. } => permissions.compare_exchange_once,
        AtomicAccessOperation::TryExchangeOnce { .. } => permissions.try_exchange_once,
    }
}

#[cfg(test)]
mod flat_map_tests {
    use super::FlatMap;

    #[test]
    fn permission_answers_keep_their_keys_when_the_index_takes_over() {
        let mut answers = FlatMap::default();
        for key in 0..16 {
            answers.insert(key * 2, Some(key));
        }
        assert!(answers.slots.is_none());
        for key in 16..128 {
            answers.insert(key * 2, Some(key));
        }
        assert!(answers.slots.is_some());
        // Insert into every gap in reverse order. None is a pending
        // judgment, distinct from an absent key or a completed answer.
        for key in (0..128).rev() {
            answers.insert(key * 2 + 1, None);
        }
        assert_eq!(answers.rows.len(), 256);
        for key in 0..128 {
            assert_eq!(answers.get(&(key * 2)), Some(&Some(key)));
            assert_eq!(answers.get(&(key * 2 + 1)), Some(&None));
            answers.insert(key * 2 + 1, Some(key + 128));
        }
        for key in 0..128 {
            assert_eq!(answers.get(&(key * 2 + 1)), Some(&Some(key + 128)));
        }
        assert_eq!(answers.get(&256), None);
        answers.clear();
        assert_eq!(answers.get(&1), None);
        answers.insert(1, None);
        assert_eq!(answers.get(&1), Some(&None));
    }

    #[test]
    fn flat_map_preserves_sorted_lookup_overwrite_and_clear() {
        let mut map: FlatMap<u32, Option<bool>> = FlatMap::default();
        assert_eq!(map.get(&5), None);

        // Tail-push fast path (strictly ascending) + out-of-order insert + overwrite.
        map.insert(2, None);
        map.insert(7, Some(false));
        map.insert(4, Some(true));
        map.insert(2, Some(true));
        map.insert(1, None);

        assert_eq!(map.get(&1), Some(&None));
        assert_eq!(map.get(&2), Some(&Some(true)));
        assert_eq!(map.get(&4), Some(&Some(true)));
        assert_eq!(map.get(&7), Some(&Some(false)));
        assert_eq!(map.get(&3), None);

        map.clear();
        assert_eq!(map.get(&2), None);
    }

    #[test]
    fn atomic_permissions_permit_matches_each_operation() {
        use access_vocabulary::{AtomicAccessOperation, AtomicPermissions};
        use language_core::atomic::MemoryOrdering;

        let empty = AtomicPermissions::default();
        assert!(!super::atomic_permissions_permit(
            empty,
            AtomicAccessOperation::Load(MemoryOrdering::NoOrdering)
        ));
        assert!(!super::atomic_permissions_permit(
            empty,
            AtomicAccessOperation::Store(MemoryOrdering::Publish)
        ));

        let load_and_compare_exchange = AtomicPermissions {
            load: true,
            compare_exchange: true,
            ..Default::default()
        };
        assert!(super::atomic_permissions_permit(
            load_and_compare_exchange,
            AtomicAccessOperation::Load(MemoryOrdering::Receive)
        ));
        assert!(super::atomic_permissions_permit(
            load_and_compare_exchange,
            AtomicAccessOperation::CompareExchange {
                success: MemoryOrdering::ReceivePublish,
                failure: MemoryOrdering::Receive,
            }
        ));
        assert!(!super::atomic_permissions_permit(
            load_and_compare_exchange,
            AtomicAccessOperation::Store(MemoryOrdering::Publish)
        ));
        assert!(!super::atomic_permissions_permit(
            load_and_compare_exchange,
            AtomicAccessOperation::FetchAdd(MemoryOrdering::NoOrdering)
        ));
    }

    #[test]
    fn governed_scalar_discovery_walks_target_sums_and_atomic_cells() {
        use language_core::BindingRelevance;
        use semantic_vocabulary::{
            DomainSemanticId, MachineId, QualifiedScalarType, ScalarDomainId,
            ScalarQualificationSetId, ScalarType, StructuralCaseId, StructuralFieldId,
            StructuralTypeId,
        };
        use terminal_psi::{
            LayoutApplicationId, ScalarDomainDeclaration, ScalarFieldQualification,
            ScalarPrimitiveQualification, ScalarQualificationSet, StructuralCaseDeclaration,
            StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
            StructuralSumStorage, StructuralTypeDeclaration, StructuralTypeShape,
            TerminalIdentityIndex, TerminalModule,
        };

        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        let governed_domain = ScalarDomainId::new(1).unwrap();
        let ungoverned_domain = ScalarDomainId::new(2).unwrap();
        let governed_set = ScalarQualificationSetId::new(1);
        let ungoverned_set = ScalarQualificationSetId::new(2);
        let policy = super::qualification_benchmark::scalar_policy();
        module.types.scalar_qualifications.domains.extend([
            ScalarDomainDeclaration {
                id: governed_domain,
                semantic_domain: DomainSemanticId::new(1).unwrap(),
                identity: TerminalIdentityIndex(1),
                carrier: ScalarType::Boolean,
                predicate: None,
                establishment_routes: None,
                required_memberships: None,
                access_policy: Some(policy),
            },
            ScalarDomainDeclaration {
                id: ungoverned_domain,
                semantic_domain: DomainSemanticId::new(2).unwrap(),
                identity: TerminalIdentityIndex(2),
                carrier: ScalarType::Boolean,
                predicate: None,
                establishment_routes: None,
                required_memberships: None,
                access_policy: None,
            },
        ]);
        module.types.scalar_qualifications.sets.extend([
            ScalarQualificationSet {
                id: governed_set,
                domains: vec![governed_domain],
            },
            ScalarQualificationSet {
                id: ungoverned_set,
                domains: vec![ungoverned_domain],
            },
        ]);

        let atomic_id = StructuralTypeId::new(1).unwrap();
        let shared_field_sum_id = StructuralTypeId::new(2).unwrap();
        let case_field_sum_id = StructuralTypeId::new(3).unwrap();
        let nested_atomic_sum_id = StructuralTypeId::new(4).unwrap();
        let erased_and_ungoverned_sum_id = StructuralTypeId::new(5).unwrap();

        let shared_field_id = StructuralFieldId::new(10).unwrap();
        let case_field_id = StructuralFieldId::new(11).unwrap();
        let erased_field_id = StructuralFieldId::new(12).unwrap();
        let ungoverned_field_id = StructuralFieldId::new(13).unwrap();
        let nested_field_id = StructuralFieldId::new(14).unwrap();

        let make_field = |id, relevance, field_type| StructuralFieldDeclaration {
            id,
            identity: TerminalIdentityIndex(id.get() as u32),
            declaration_identity: Default::default(),
            inline_carrier: None,
            relevance,
            storage: None,
            field_type,
        };
        let make_type = |id: StructuralTypeId, shape| StructuralTypeDeclaration {
            id,
            identity: TerminalIdentityIndex(id.get() as u32),
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape,
        };

        module.types.structural_types.extend([
            make_type(
                atomic_id,
                StructuralTypeShape::AtomicCell(
                    StructuralFieldType::Atomic(ScalarType::Boolean)
                        .atomic_cell_type()
                        .unwrap(),
                ),
            ),
            make_type(
                shared_field_sum_id,
                StructuralTypeShape::TargetSum {
                    storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                    fields: vec![make_field(
                        shared_field_id,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Scalar(ScalarType::Boolean),
                    )],
                    cases: Vec::new(),
                },
            ),
            make_type(
                case_field_sum_id,
                StructuralTypeShape::TargetSum {
                    storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                    fields: Vec::new(),
                    cases: vec![StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(100),
                        fields: vec![make_field(
                            case_field_id,
                            BindingRelevance::Relevant,
                            StructuralFieldType::Scalar(ScalarType::Boolean),
                        )],
                    }],
                },
            ),
            make_type(
                nested_atomic_sum_id,
                StructuralTypeShape::TargetSum {
                    storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                    fields: Vec::new(),
                    cases: vec![StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(2).unwrap(),
                        identity: TerminalIdentityIndex(101),
                        fields: vec![make_field(
                            nested_field_id,
                            BindingRelevance::Relevant,
                            StructuralFieldType::Structural(atomic_id),
                        )],
                    }],
                },
            ),
            make_type(
                erased_and_ungoverned_sum_id,
                StructuralTypeShape::TargetSum {
                    storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                    fields: vec![make_field(
                        erased_field_id,
                        BindingRelevance::Erased,
                        StructuralFieldType::Scalar(ScalarType::Boolean),
                    )],
                    cases: vec![StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(3).unwrap(),
                        identity: TerminalIdentityIndex(102),
                        fields: vec![make_field(
                            ungoverned_field_id,
                            BindingRelevance::Relevant,
                            StructuralFieldType::Scalar(ScalarType::Boolean),
                        )],
                    }],
                },
            ),
        ]);
        module
            .types
            .scalar_qualifications
            .primitives
            .push(ScalarPrimitiveQualification {
                structural_type: atomic_id,
                value_type: QualifiedScalarType {
                    scalar_type: ScalarType::Boolean,
                    qualifications: governed_set,
                },
            });
        for (field, qualifications) in [
            (shared_field_id, governed_set),
            (case_field_id, governed_set),
            (erased_field_id, governed_set),
            (ungoverned_field_id, ungoverned_set),
        ] {
            module
                .types
                .scalar_qualifications
                .fields
                .push(ScalarFieldQualification {
                    field,
                    value_type: QualifiedScalarType {
                        scalar_type: ScalarType::Boolean,
                        qualifications,
                    },
                });
        }

        let types =
            crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types);
        let governed = super::GovernedScalars::new(&module);
        for governed_type in [
            atomic_id,
            shared_field_sum_id,
            case_field_sum_id,
            nested_atomic_sum_id,
        ] {
            assert!(governed.contains(governed_type));
            let mut requirements = Vec::new();
            super::collect_governed_scalar_requirements(
                &module,
                &types,
                governed_type,
                &mut requirements,
            );
            assert!(requirements == [super::PolicyRequirement::Scalar(governed_domain)]);
        }

        assert!(!governed.contains(erased_and_ungoverned_sum_id));
        let mut requirements = Vec::new();
        super::collect_governed_scalar_requirements(
            &module,
            &types,
            erased_and_ungoverned_sum_id,
            &mut requirements,
        );
        assert!(requirements.is_empty());

        // A cycle with a scalar exit is governed from either entry.
        // An isolated cycle and an absent declaration supply no scalar rule.
        let record = StructuralTypeId::new(91).unwrap();
        let reference = StructuralTypeId::new(123).unwrap();
        let isolated = StructuralTypeId::new(200).unwrap();
        let borrow = |referent| StructuralTypeShape::Reference {
            referent,
            access: terminal_psi::StructuralAccess::SharedBorrow,
        };
        module.types.structural_types.extend([
            make_type(
                record,
                StructuralTypeShape::Record {
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                    fields: [reference, atomic_id]
                        .into_iter()
                        .enumerate()
                        .map(|(index, nested)| {
                            make_field(
                                StructuralFieldId::new(20 + index as u64).unwrap(),
                                BindingRelevance::Relevant,
                                StructuralFieldType::Structural(nested),
                            )
                        })
                        .collect(),
                },
            ),
            make_type(reference, borrow(record)),
            make_type(isolated, borrow(isolated)),
        ]);
        let governed = super::GovernedScalars::new(&module);
        assert!(governed.contains(reference));
        assert!(governed.contains(record));
        assert!(!governed.contains(isolated));
        assert!(!governed.contains(StructuralTypeId::new(99).unwrap()));

        module.types.scalar_qualifications.primitives.clear();
        let governed = super::GovernedScalars::new(&module);
        assert!(!governed.contains(record));
        assert!(!governed.contains(reference));
    }
}
