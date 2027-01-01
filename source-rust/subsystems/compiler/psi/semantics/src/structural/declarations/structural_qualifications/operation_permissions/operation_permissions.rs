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

// Inline-16-to-open-addressed flat map for permission answers, callers, and
// visited subjects. Storing the 64-bit hash beside each key lets misses skip
// deep `Subject` path comparisons, and the linear scan stays allocation-free
// for the small tables that dominate per-rule judgments.
struct FlatMap<K, V> {
    rows: arena::InlineProbeTable<(K, V)>,
}

impl<K, V> Default for FlatMap<K, V> {
    fn default() -> Self {
        Self {
            rows: arena::InlineProbeTable::new(),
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
        self.rows
            .get(key_hash, |(existing_key, _)| matches(existing_key))
            .map(|(_, existing_value)| existing_value)
    }

    fn insert(&mut self, key: K, value: V) {
        let key_hash = Self::key_hash(&key);
        if let Some((_, existing_value)) = self
            .rows
            .get_mut(key_hash, |(existing_key, _)| *existing_key == key)
        {
            *existing_value = value;
        } else {
            let _ = self.rows.push_unchecked(key_hash, (key, value));
        }
    }

    #[cfg(test)]
    fn clear(&mut self) {
        self.rows.clear_preserving_slots();
    }

    #[cfg(test)]
    fn is_empty(&self) -> bool {
        self.rows.is_empty()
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
            sorted.push(value);
            sorted.rotate_right(1);
            return true;
        }
        std::cmp::Ordering::Equal => return false,
        std::cmp::Ordering::Greater => {}
    }
    let last_index = sorted.len() - 1;
    if last_index <= 1 {
        sorted.push(value);
        sorted[1..].rotate_right(1);
        return true;
    }
    match sorted[1..last_index].binary_search(&value) {
        Ok(_) => false,
        Err(pos) => {
            sorted.push(value);
            sorted[1 + pos..].rotate_right(1);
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

struct OwnedActualInputs {
    native_address_arguments: Box<[crate::descriptor_results::NativeAddressActual]>,
    scalar_arguments: Box<[(ValueId, semantic_vocabulary::ScalarTerm)]>,
    arguments: Box<[Option<crate::descriptor_lifetimes::DescriptorLocation>]>,
    argument_contents: Box<[Option<crate::descriptor_results::DescriptorContentsQuery>]>,
}

impl OwnedActualInputs {
    fn from_borrowed(inputs: DescriptorActualInputs<'_>) -> Self {
        Self {
            native_address_arguments: inputs.native_address_arguments.into(),
            scalar_arguments: inputs.scalar_arguments.into(),
            arguments: inputs.arguments.into(),
            argument_contents: inputs.argument_contents.into(),
        }
    }

    fn as_borrowed(&self) -> DescriptorActualInputs<'_> {
        DescriptorActualInputs {
            native_address_arguments: &self.native_address_arguments,
            scalar_arguments: &self.scalar_arguments,
            arguments: &self.arguments,
            argument_contents: &self.argument_contents,
        }
    }
}

enum IncomingAccess {
    Direct(Judged<Option<PublicRequirement>>, Option<OwnedActualInputs>),
    Prepared(OwnedActualInputs),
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

/// Each checked machine's bare inputs. Every worker reads the same rows.
#[derive(Default)]
struct BareInputRows {
    machines: Vec<BareInputs>,
    slot_count: usize, // One `whole_states` slot per bare input.
}

/// The shared bare inputs, with the whole-input answers one worker has found.
#[derive(Default)]
struct BareParameters {
    rows: std::sync::Arc<BareInputRows>,
    whole_states: std::sync::Arc<[std::cell::Cell<u8>]>,
}

struct BareInputs {
    machine: MachineId,
    entry: BlockId,
    inputs: Vec<(PlaceId, StructuralTypeId, usize)>,
}

impl BareInputRows {
    fn extract_for_machine(
        body: &TerminalMachine,
        descriptor: &DescriptorMachine,
    ) -> (MachineId, BlockId, Vec<(PlaceId, StructuralTypeId)>) {
        let mut inputs = Vec::new();
        for formal in &body.structural_parameters {
            let root = formal.place;
            if formal.qualifications.is_empty()
                && formal.projected_qualifications.is_empty()
                && formal.additional_input_qualifications.is_empty()
                && descriptor.place_types.get(&root) == Some(&formal.structural_type)
                && descriptor.unique_place(root).is_some_and(|row| {
                    row.producer.is_none()
                        && matches!(row.definition, DescriptorDefinition::Parameter { .. })
                })
                && crate::arrival_parameter(body, root)
                    .is_some_and(|declared| std::ptr::eq(declared, formal))
            {
                inputs.push((root, formal.structural_type));
            }
        }
        (body.id, body.entry, inputs)
    }

    fn from_extracted(
        mut extracted: Vec<(MachineId, BlockId, Vec<(PlaceId, StructuralTypeId)>)>,
    ) -> Self {
        if !extracted.is_sorted_by_key(|row| row.0) {
            extracted.sort_unstable_by_key(|row| row.0);
        }
        let mut next_slot = 0usize;
        let machines = extracted
            .into_iter()
            .map(|(machine, entry, raw_inputs)| {
                let inputs = raw_inputs
                    .into_iter()
                    .map(|(root, structural_type)| {
                        let slot = next_slot;
                        next_slot += 1;
                        (root, structural_type, slot)
                    })
                    .collect();
                BareInputs {
                    machine,
                    entry,
                    inputs,
                }
            })
            .collect();
        Self {
            machines,
            slot_count: next_slot,
        }
    }

    #[cfg(test)]
    fn new(context: &PermissionsContext<'_, '_>) -> Self {
        let extracted = context
            .graph
            .iter()
            .filter_map(|descriptor| {
                let body = context.machine(descriptor.id).ok()?;
                Some(Self::extract_for_machine(body, descriptor))
            })
            .collect();
        Self::from_extracted(extracted)
    }
}

impl BareParameters {
    fn new(rows: std::sync::Arc<BareInputRows>) -> Self {
        let whole_states = (0..rows.slot_count)
            .map(|_| std::cell::Cell::new(0))
            .collect();
        Self { rows, whole_states }
    }

    #[inline]
    fn whole_state(&self, slot: usize) -> u8 {
        self.whole_states[slot].get()
    }

    #[inline]
    fn mark_whole_state(&self, slot: usize, bits: u8) {
        let cell = &self.whole_states[slot];
        cell.set(cell.get() | bits);
    }

    fn whole_slot(
        &self,
        machine: MachineId,
        root: PlaceId,
    ) -> Option<(BlockId, StructuralTypeId, usize)> {
        let machines = &self.rows.machines;
        let index = sorted_index_by_u64_id(machines, machine.get(), |row| row.machine.get())?;
        let BareInputs { entry, inputs, .. } = &machines[index];
        let &(_, carrier, slot) = inputs.iter().find(|(place, _, _)| *place == root)?;
        Some((*entry, carrier, slot))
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

/// The module facts every permission check reads. Workers share one context.
struct PermissionsContext<'m, 'g> {
    bare_inputs: std::sync::Arc<BareInputRows>,
    module: &'m TerminalModule,
    any_scalar_rules: bool,
    governed_scalars: GovernedScalars<'m>,
    graph: DescriptorRowView<'g>,
    // All checked alternatives, including those without a policy route.
    checked_boundaries: std::sync::OnceLock<Vec<semantic_vocabulary::BoundaryMachineId>>,
    // Each public requirement accounts for every selected target body.
    routed_providers: Vec<(semantic_vocabulary::BoundaryMachineId, MachineId)>,
    // Inventory roots never participate in executable boundary dispatch.
    review_members: Vec<(semantic_vocabulary::BoundaryMachineId, MachineId)>,
    // Sorted private helpers that cannot be entered directly from outside a
    // package (never public, separately callable, or provider realizations).
    private_helpers: Vec<MachineId>,
    // One borrowed lookup serves this pass. Source declarations and
    // blocks keep their original order in the module.
    declarations: Vec<(&'m TerminalMachine, Vec<&'m terminal_psi::Block>)>,
    // Owned call summaries so adapted `DescriptorMachine` rows can be evicted
    // between bounded waves without dangling references.
    incoming: Vec<(
        MachineId,
        MachineId,
        DescriptorPosition,
        terminal_psi::InvocationOwner,
        IncomingAccess,
    )>,
}

struct Permissions<'ctx, 'm, 'g> {
    ctx: &'ctx PermissionsContext<'m, 'g>,
    unrestricted: std::rc::Rc<UnrestrictedBranches>,
    analysis: DescriptorAnalysis<'g>,
    unrestricted_bindings: FlatMap<UnrestrictedBinding, ()>,
    subject_callers: FlatMap<Subject, std::sync::Arc<SubjectCallers>>,
}

impl<'m, 'g> std::ops::Deref for Permissions<'_, 'm, 'g> {
    type Target = PermissionsContext<'m, 'g>;

    fn deref(&self) -> &Self::Target {
        self.ctx
    }
}

impl<'ctx, 'm, 'g> Permissions<'ctx, 'm, 'g> {
    fn new(ctx: &'ctx PermissionsContext<'m, 'g>, analysis: DescriptorAnalysis<'g>) -> Self {
        Self {
            ctx,
            unrestricted: std::rc::Rc::new(UnrestrictedBranches::new(BareParameters::new(
                ctx.bare_inputs.clone(),
            ))),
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
impl<'m, 'g> PermissionsContext<'m, 'g> {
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
    fn machine(&self, identity: MachineId) -> Judged<&'m TerminalMachine> {
        Ok(self.declarations[self.declaration(identity)?].0)
    }
    fn block(&self, identity: MachineId, block: BlockId) -> Judged<&'m terminal_psi::Block> {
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
    ) -> Judged<terminal_psi::ModuleInvocationInputs<'m>> {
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
    fn descriptor(&self, identity: MachineId) -> Judged<&'g DescriptorMachine> {
        self.graph.find(identity).ok_or_else(|| {
            failure(
                identity,
                "the compiler cannot trace this value through its storage history",
            )
        })
    }
}
impl<'m, 'g> Permissions<'_, 'm, 'g> {
    fn callers_with_root(
        &mut self,
        subject: &Subject,
        checked_root: Option<PlaceId>,
    ) -> Judged<SubjectCallers> {
        // Completed proofs already cover repeated ungoverned paths. Hand
        // projected inputs directly to the walk instead of duplicating
        // their fan-out in the caller table. Rule routes still memoize.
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
            return self.resolve_callers(subject, checked_root);
        }
        if let Some(known) = self.subject_callers.get(subject) {
            return Ok(known.as_ref().clone());
        }

        // Substitutions depend on the full subject (including the executing
        // principal) and the frozen graph. Keep one table for this worker.
        let result = std::sync::Arc::new(self.resolve_callers(subject, checked_root)?);
        self.subject_callers.insert(subject.clone(), result.clone());
        Ok(result.as_ref().clone())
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
        let Some((entry, carrier, root_slot)) =
            self.unrestricted.parameters.whole_slot(machine, root)
        else {
            return false;
        };
        let (root_ok_bit, root_blocked_bit, _) = whole_bits(is_incoming, may_write);
        let state = self.unrestricted.parameters.whole_state(root_slot);
        if state & root_ok_bit != 0 {
            return true;
        }
        if state & root_blocked_bit != 0 {
            return false;
        }
        if self.any_scalar_rules && self.governed_scalars.contains(carrier) {
            self.unrestricted
                .parameters
                .mark_whole_state(root_slot, root_blocked_bit);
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
                self.unrestricted
                    .parameters
                    .mark_whole_state(root_slot, root_blocked_bit);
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
                    .unrestricted
                    .parameters
                    .whole_slot(current.machine, source)
            {
                let (cur_ok, cur_blocked, _) = whole_bits(current_incoming, may_write);
                let current_state = self.unrestricted.parameters.whole_state(current_slot);
                if current_state & cur_ok != 0 {
                    continue;
                }
                if current_state & cur_blocked != 0
                    || (self.any_scalar_rules && self.governed_scalars.contains(current_carrier))
                {
                    self.unrestricted
                        .parameters
                        .mark_whole_state(root_slot, root_blocked_bit);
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
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    }
                    let Ok(desc) = self.descriptor(*literal_machine) else {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    };
                    if !matches!(
                        desc.place_definition(*place),
                        Some(DescriptorDefinition::Literal)
                    ) {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    }
                    let Some(contract) = self
                        .machine(*literal_machine)
                        .ok()
                        .and_then(|body| terminal_payload_contract(body, *place))
                    else {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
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
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    }
                }
                DescriptorSourceOrigin::Provider(provider) => {
                    let Some(access) = self.borrowed_provider_access(provider.boundary) else {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    };
                    if access == terminal_psi::StructuralAccess::SharedBorrow && may_write {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    }
                    let Some(boundary) = self.module.boundary_machine(provider.boundary) else {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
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
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    }
                }
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::NativeAddress { .. }) => {
                    if may_write || !self.local_native_slice(current.machine, &current.source) {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    }
                    let Ok(checked_root) =
                        self.backing_requirements(&current, true, &mut requirements)
                    else {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    };
                    let Some(ty) = self
                        .descriptor(current.machine)
                        .ok()
                        .and_then(|descriptor| descriptor.place_types.get(&checked_root).copied())
                    else {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    };
                    if !requirements.is_empty()
                        || (self.any_scalar_rules && self.governed_scalars.contains(ty))
                    {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    }
                }
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection,
                }) => {
                    if !Self::is_inline_only_projection(projection) {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    }
                    let source = *source;
                    let Some(ty) = self
                        .descriptor(current.machine)
                        .ok()
                        .and_then(|descriptor| descriptor.place_types.get(&source).copied())
                    else {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    };
                    if self.any_scalar_rules && self.governed_scalars.contains(ty) {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    }
                    let Ok(checked_root) =
                        self.backing_requirements(&current, true, &mut requirements)
                    else {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    };
                    if !requirements.is_empty() {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    }
                    let Ok(callers) = self.callers_with_root(&current, Some(checked_root)) else {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    };
                    pending.extend(callers.subjects);
                }
                DescriptorSourceOrigin::IncomingContents { query, projection } => {
                    if !Self::is_whole_walk_contents_steps(&query.steps)
                        || !Self::is_inline_only_projection(projection)
                    {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    }
                    let source = query.root;
                    let Some(ty) = self
                        .descriptor(current.machine)
                        .ok()
                        .and_then(|descriptor| descriptor.place_types.get(&source).copied())
                    else {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    };
                    if self.any_scalar_rules && self.governed_scalars.contains(ty) {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    }
                    let Ok(checked_root) =
                        self.backing_requirements(&current, true, &mut requirements)
                    else {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    };
                    if !requirements.is_empty() {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    }
                    let Ok(callers) = self.callers_with_root(&current, Some(checked_root)) else {
                        self.unrestricted
                            .parameters
                            .mark_whole_state(root_slot, root_blocked_bit);
                        return false;
                    };
                    pending.extend(callers.subjects);
                }
                DescriptorSourceOrigin::Backing(_)
                | DescriptorSourceOrigin::IncomingSlot(_)
                | DescriptorSourceOrigin::OwnerBacking(_) => {
                    self.unrestricted
                        .parameters
                        .mark_whole_state(root_slot, root_blocked_bit);
                    return false;
                }
            }
        }
        for (slot, current_incoming) in visited_bare_slots {
            let (_, _, grant_bits) = whole_bits(current_incoming, may_write);
            self.unrestricted
                .parameters
                .mark_whole_state(slot, grant_bits);
        }
        true
    }
}

mod boundary_accesses;
#[cfg(test)]
mod caller_benchmark;
mod caller_walk;
mod installation_entries;
mod isolated_requirement;
#[cfg(test)]
pub(super) mod qualification_benchmark;
use caller_walk::{CallerWalk, Check, UnrestrictedBranches};

#[cfg(test)]
#[path = "tests.rs"]
mod flat_map_tests;
mod requirements_and_callers;
mod ungoverned_and_checks;
mod validate;

use validate::*;
pub(super) use validate::{validate, validate_all};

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
        qualification_benchmark::record_visits(types.len());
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
        }) || machine
            .structural_parameters
            .iter()
            .chain(machine.block_structural_parameters())
            .any(|parameter| {
                parameter
                    .additional_input_qualifications
                    .iter()
                    .any(|qualification| has_rules(qualification.domain))
            })
            || machine.operations().any(|operation| {
                matches!(&operation.kind, OperationKind::EstablishByteSequenceLiteral { qualifications, .. }
                    if qualifications.iter().any(|id| has_rules(*id)))
                    || operation.result.structural().is_some_and(|result| {
                        result
                            .additional_input_qualifications
                            .iter()
                            .any(|qualification| has_rules(qualification.domain))
                            || result
                                .qualification_establishments
                                .iter()
                                .any(|establishment| has_rules(establishment.domain))
                    })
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
