// We enforce package dependency reach ceilings and `Unsafe` opt-in gates across
// every call crossing from a requester package into a dependency package.
//
// `check_provider_reach` builds a dense direct-indexed `CallGraph` from the entry
// callable by iterating `reachable_callable_invocations` to a fixpoint with any
// reached scalar-evaluation roots (skipping generated accessor boundaries). For the
// root Product gate (when `check_unsafe` is active) and every `policy.edges` gate,
// we seed a BFS (`call_paths::complete_paths`) at every call crossing into
// `edge.package` (attributing toolchain-owned boundaries only to requesters that
// actually call them), then walk reached callables in reverse BFS order so the
// closest concrete intrinsic or boundary operation is reported first.
//
// In `Findings::PackageAudit` mode, we also record every admitted unsafe call path
// (`AdmittedUnsafeCall`) without refusing enabled operations.
//
// Scope boundary: this module checks reach ceilings and `Unsafe` authority on
// already-selected provider bodies; provider closure lives in `logical_reach` and
// cross-artifact component admission lives in `component`.

use diagnostics::Diagnostic;
use semantic_vocabulary::TargetMachineCallable as Callable;
use semantic_vocabulary::dependency_reach::{
    DependencyCallOrigin, DependencyCallOrigins, ExecutionReachPolicy, UnsafeAtom, UnsafeServices,
};
use std::collections::VecDeque;
use terminal_psi::{ProofCallableHeader, TerminalModule};
use terminal_semantics::callable_values::{
    CallableBoundaryImplementation, reachable_callable_invocations,
};

fn error(message: impl Into<String>) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(message)
            .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
    ]
}

fn name<'a>(
    module: &'a TerminalModule,
    header: &ProofCallableHeader,
) -> Result<&'a str, Vec<Diagnostic>> {
    let identity = header
        .callable
        .as_ref()
        .ok()
        .and_then(|identity| module.identities.text(*identity))
        .ok_or_else(|| error("dependency reach lost the callable's canonical identity"))?;
    // The dependency note already identifies the package. Keep its digest in the
    // canonical identity for matching, outside the authored call path.
    if let Some((digest, path)) = identity
        .strip_prefix("package:")
        .and_then(|qualified| qualified.split_once("::"))
        && digest.len() == 64
        && digest.bytes().all(|byte| byte.is_ascii_hexdigit())
        && !path.is_empty()
    {
        return Ok(path);
    }
    Ok(identity)
}

pub(super) struct CallableHeaders<'a> {
    machines: Vec<Option<&'a ProofCallableHeader>>,
    boundaries: Vec<Option<&'a ProofCallableHeader>>,
}

impl<'a> CallableHeaders<'a> {
    fn new() -> Self {
        Self {
            machines: Vec::new(),
            boundaries: Vec::new(),
        }
    }

    fn contains(&self, callable: Callable) -> bool {
        match callable {
            Callable::Machine(id) => self
                .machines
                .get(id.get() as usize)
                .is_some_and(Option::is_some),
            Callable::Boundary(id) => self
                .boundaries
                .get(id.get() as usize)
                .is_some_and(Option::is_some),
        }
    }

    fn insert(&mut self, callable: Callable, header: &'a ProofCallableHeader) {
        let (table, idx) = match callable {
            Callable::Machine(id) => (&mut self.machines, id.get() as usize),
            Callable::Boundary(id) => (&mut self.boundaries, id.get() as usize),
        };
        if idx >= table.len() {
            table.resize(idx + 1, None);
        }
        table[idx] = Some(header);
    }

    pub(super) fn get(&self, callable: Callable) -> &'a ProofCallableHeader {
        let found = match callable {
            Callable::Machine(id) => self
                .machines
                .get(id.get() as usize)
                .and_then(Option::as_ref),
            Callable::Boundary(id) => self
                .boundaries
                .get(id.get() as usize)
                .and_then(Option::as_ref),
        };
        found.expect("callable has a resolved proof header")
    }
}

/// Dense bitset + open-addressed overflow set for `MachineId` membership.
/// IDs `< 65_536` use a packed `Vec<u64>` bitset with zero hashing; sparse
/// IDs `>= 65_536` spill into an open-addressed table (`0` = empty sentinel,
/// since `MachineId::get()` is `NonZeroU64`).
#[derive(Default)]
struct SeenMachineSet {
    dense_words: Vec<u64>, // Bitset for `MachineId::get() < MAX_DENSE_WORDS * 64` (65,536).
    overflow_ids: Vec<u64>, // Open-addressed hash table for sparse IDs `>= 65,536`; `0` is empty sentinel.
    overflow_occupied: usize, // Grows when `(overflow_occupied + 1) * 4 > overflow_ids.len() * 3` (75% load).
}

impl SeenMachineSet {
    const MAX_DENSE_WORDS: usize = 1024;
    const INITIAL_OVERFLOW_SLOTS: usize = 16;

    #[inline]
    fn mix_id(raw_id: u64) -> usize {
        let mut mixed = raw_id.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 27)) as usize
    }

    #[cold]
    fn grow_overflow(&mut self) {
        let next_slots = if self.overflow_ids.is_empty() {
            Self::INITIAL_OVERFLOW_SLOTS
        } else {
            self.overflow_ids.len() * 2
        };
        let mask = next_slots - 1;
        let mut next_ids = vec![0u64; next_slots];
        for &existing in &self.overflow_ids {
            if existing == 0 {
                continue;
            }
            let mut slot_index = Self::mix_id(existing) & mask;
            while next_ids[slot_index] != 0 {
                slot_index = (slot_index + 1) & mask;
            }
            next_ids[slot_index] = existing;
        }
        self.overflow_ids = next_ids;
    }

    #[inline]
    fn insert(&mut self, id: semantic_vocabulary::MachineId) -> bool {
        let raw_id = id.get();
        if let Ok(word_index) = usize::try_from(raw_id >> 6)
            && word_index < Self::MAX_DENSE_WORDS
        {
            if word_index >= self.dense_words.len() {
                self.dense_words.resize(word_index + 1, 0);
            }
            let bit_mask = 1u64 << (raw_id & 63);
            let word = &mut self.dense_words[word_index];
            if (*word & bit_mask) != 0 {
                return false;
            }
            *word |= bit_mask;
            true
        } else {
            if (self.overflow_occupied + 1) * 4 > self.overflow_ids.len() * 3 {
                self.grow_overflow();
            }
            let mask = self.overflow_ids.len() - 1;
            let mut slot_index = Self::mix_id(raw_id) & mask;
            loop {
                let existing = self.overflow_ids[slot_index];
                if existing == raw_id {
                    return false;
                }
                if existing == 0 {
                    self.overflow_ids[slot_index] = raw_id;
                    self.overflow_occupied += 1;
                    return true;
                }
                slot_index = (slot_index + 1) & mask;
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum CallOrigin<'source> {
    Unresolved,
    Direct,
    Imported(&'source DependencyCallOrigin),
}

impl CallOrigin<'_> {
    fn exact_alias<'alias>(
        self,
        requester: Option<semantic_vocabulary::PackageKeyIdentity>,
        package: semantic_vocabulary::PackageKeyIdentity,
        aliases: &'alias [&'alias str],
    ) -> Option<&'alias str> {
        match self {
            Self::Imported(choice) => (choice.package == package).then(|| {
                aliases
                    .binary_search(&choice.alias.as_str())
                    .ok()
                    .map(|index| aliases[index])
            })?,
            // A direct declaration and its checked caller determine the edge only
            // when the caller registered exactly one alias for this package.
            Self::Direct => requester.and(match aliases {
                [alias] => Some(*alias),
                _ => None,
            }),
            Self::Unresolved => None,
        }
    }
}

type CallTargets<'source> = Vec<(Callable, Vec<CallOrigin<'source>>)>;
type PendingCallEdges<'source> = Vec<(Callable, CallOrigin<'source>)>;

/// Dense O(1) direct-indexed call graph keyed by `Callable`
/// (`MachineId` / `BoundaryMachineId`).
///
/// Edges are appended in O(1) into per-caller pending buffers during graph
/// construction and sorted/grouped once by `finalize()`, eliminating O(E^2)
/// sorted `Vec::insert` shifts across targets and origins.
pub(super) struct CallGraph<'source> {
    machines: Vec<CallTargets<'source>>, // Finalized sorted/grouped callees indexed by `MachineId::get()`.
    boundaries: Vec<CallTargets<'source>>, // Finalized sorted/grouped callees indexed by `BoundaryMachineId::get()`.
    pending_machines: Vec<PendingCallEdges<'source>>, // Unsorted O(1) append buffers drained by `finalize()`.
    pending_boundaries: Vec<PendingCallEdges<'source>>, // Unsorted O(1) append buffers drained by `finalize()`.
}

impl<'source> CallGraph<'source> {
    fn new() -> Self {
        Self {
            machines: Vec::new(),
            boundaries: Vec::new(),
            pending_machines: Vec::new(),
            pending_boundaries: Vec::new(),
        }
    }

    fn pending_for_caller(&mut self, caller: Callable) -> &mut PendingCallEdges<'source> {
        let (table, idx) = match caller {
            Callable::Machine(id) => (&mut self.pending_machines, id.get() as usize),
            Callable::Boundary(id) => (&mut self.pending_boundaries, id.get() as usize),
        };
        if idx >= table.len() {
            table.resize_with(idx + 1, Vec::new);
        }
        &mut table[idx]
    }

    fn finalize_bucket(
        pending_bucket: &mut [PendingCallEdges<'source>],
        finalized_bucket: &mut Vec<CallTargets<'source>>,
    ) {
        if pending_bucket.len() > finalized_bucket.len() {
            finalized_bucket.resize_with(pending_bucket.len(), Vec::new);
        }
        for (slot_index, pending) in pending_bucket.iter_mut().enumerate() {
            if pending.is_empty() {
                continue;
            }
            let targets = &mut finalized_bucket[slot_index];
            if !targets.is_empty() {
                for (existing_target, existing_origins) in targets.drain(..) {
                    for origin in existing_origins {
                        pending.push((existing_target, origin));
                    }
                }
            }
            if pending.len() > 1 {
                if !pending.is_sorted() {
                    pending.sort_unstable();
                }
                pending.dedup();
            }
            for (target, origin) in pending.drain(..) {
                if let Some((last_target, origins)) = targets.last_mut()
                    && *last_target == target
                {
                    origins.push(origin);
                } else {
                    targets.push((target, vec![origin]));
                }
            }
        }
    }

    fn finalize(&mut self) {
        Self::finalize_bucket(&mut self.pending_machines, &mut self.machines);
        Self::finalize_bucket(&mut self.pending_boundaries, &mut self.boundaries);
    }

    pub(super) fn targets(
        &self,
        caller: Callable,
    ) -> Option<&[(Callable, Vec<CallOrigin<'source>>)]> {
        let slice = match caller {
            Callable::Machine(id) => self.machines.get(id.get() as usize)?,
            Callable::Boundary(id) => self.boundaries.get(id.get() as usize)?,
        };
        (!slice.is_empty()).then_some(slice.as_slice())
    }

    fn iter(&self) -> impl Iterator<Item = (Callable, &[(Callable, Vec<CallOrigin<'source>>)])> {
        let machines = self
            .machines
            .iter()
            .enumerate()
            .filter_map(|(idx, targets)| {
                if targets.is_empty() {
                    return None;
                }
                let id = semantic_vocabulary::MachineId::new(idx as u64)?;
                Some((Callable::Machine(id), targets.as_slice()))
            });
        let boundaries = self
            .boundaries
            .iter()
            .enumerate()
            .filter_map(|(idx, targets)| {
                if targets.is_empty() {
                    return None;
                }
                let id = semantic_vocabulary::BoundaryMachineId::new(idx as u64)?;
                Some((Callable::Boundary(id), targets.as_slice()))
            });
        machines.chain(boundaries)
    }
}

fn collect_generated_accessor_boundaries(
    module: &TerminalModule,
) -> Vec<semantic_vocabulary::BoundaryMachineId> {
    if module.access.access_view_plans.is_empty() {
        return Vec::new();
    }
    let mut boundaries = Vec::new();
    for plan in &module.access.access_view_plans {
        for field in &plan.fields {
            for operation in &field.operations {
                boundaries.push(operation.boundary);
            }
        }
    }
    if boundaries.len() > 1 {
        if !boundaries.is_sorted() {
            boundaries.sort_unstable();
        }
        boundaries.dedup();
    }
    boundaries
}

fn lookup_implementation(
    implementations: &[CallableBoundaryImplementation],
    implementations_sorted: bool,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> Option<&CallableBoundaryImplementation> {
    if implementations.is_empty() {
        return None;
    }
    if let Some(slot) = boundary
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && let Some(row) = implementations.get(slot)
        && row.boundary == boundary
    {
        return Some(row);
    }
    if !implementations_sorted {
        return implementations.iter().find(|row| row.boundary == boundary);
    }
    let first = &implementations[0];
    if boundary <= first.boundary {
        return (boundary == first.boundary).then_some(first);
    }
    let last_index = implementations.len() - 1;
    let last = &implementations[last_index];
    if boundary >= last.boundary {
        return (boundary == last.boundary).then_some(last);
    }
    if last_index <= 1 {
        return None;
    }
    implementations[1..last_index]
        .binary_search_by_key(&boundary, |row| row.boundary)
        .ok()
        .map(|position| &implementations[1 + position])
}

fn contains_sorted_boundary(
    boundaries: &[semantic_vocabulary::BoundaryMachineId],
    id: semantic_vocabulary::BoundaryMachineId,
) -> bool {
    if boundaries.is_empty() {
        return false;
    }
    if let Some(slot) = id
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && boundaries.get(slot) == Some(&id)
    {
        return true;
    }
    let first = boundaries[0];
    if id <= first {
        return id == first;
    }
    let last_index = boundaries.len() - 1;
    let last = boundaries[last_index];
    if id >= last {
        return id == last;
    }
    if last_index <= 1 {
        return false;
    }
    boundaries[1..last_index].binary_search(&id).is_ok()
}

fn record_call<'source>(
    calls: &mut CallGraph<'source>,
    caller: Callable,
    target: Callable,
    origins: impl IntoIterator<Item = &'source DependencyCallOrigin>,
) {
    let pending = calls.pending_for_caller(caller);
    let mut added_any = false;
    for choice in origins {
        pending.push((target, CallOrigin::Imported(choice)));
        added_any = true;
    }
    if !added_any {
        pending.push((target, CallOrigin::Unresolved));
    }
}

/// A caller can report the same service as a callee that is reachable through a
/// shorter path. Only an intrinsic or an actual boundary identifies the operation.
struct UnmetService<'a> {
    callable: Callable,
    service: &'a str,
    required: Option<UnsafeAtom>,
    intrinsic: Option<&'static str>,
    edge_withheld: bool,
}

impl UnmetService<'_> {
    fn names_unsafe_operation(&self) -> bool {
        self.required.is_some()
            && (self.intrinsic.is_some() || matches!(self.callable, Callable::Boundary(_)))
    }
}

mod call_paths;
pub use call_paths::{AdmittedUnsafeCall, AdmittingDependency};
use call_paths::{Predecessors, Via, call_path, complete_paths, path_notes};

#[derive(Clone, Copy)]
pub struct SourceReach<'a> {
    pub policy: &'a ExecutionReachPolicy,
    pub unsafe_services: &'a UnsafeServices,
    pub imported_calls: &'a DependencyCallOrigins,
}

pub enum Findings {
    Admission,
    PackageAudit,
}

/// Edges are on the actually invoked functions and their selected providers. A callback
/// descriptor or exported declaration alone does not spend a dependency's ceiling.
pub fn check(
    module: &TerminalModule,
    entry: Callable,
    implementations: &[CallableBoundaryImplementation],
    target: Option<&str>,
    source: SourceReach<'_>,
    findings: Findings,
) -> Result<Vec<AdmittedUnsafeCall>, Vec<Diagnostic>> {
    check_provider_reach(
        &super::logical_reach::ProviderReach::new(module),
        entry,
        implementations,
        target,
        source,
        findings,
    )
}

pub fn check_provider_reach(
    provider_reach: &super::logical_reach::ProviderReach<'_>,
    entry: Callable,
    implementations: &[CallableBoundaryImplementation],
    target: Option<&str>,
    source: SourceReach<'_>,
    findings: Findings,
) -> Result<Vec<AdmittedUnsafeCall>, Vec<Diagnostic>> {
    let module = provider_reach.module();
    let SourceReach {
        policy,
        unsafe_services,
        imported_calls,
    } = source;
    let mut admitted_paths = Vec::new();
    let check_unsafe = !unsafe_services.is_empty()
        || module.machines.iter().any(|machine| {
            machine.operations().any(|op| {
                matches!(
                    op.kind,
                    terminal_psi::OperationKind::BorrowAt { .. }
                        | terminal_psi::OperationKind::UpgradeMutability { .. }
                )
            })
        });
    if policy.edges.is_empty() && !check_unsafe {
        return Ok(admitted_paths);
    }
    let implementations_sorted =
        implementations.len() > 16 && implementations.is_sorted_by_key(|row| row.boundary);
    let root = match entry {
        Callable::Machine(id) => id,
        Callable::Boundary(id) => {
            lookup_implementation(implementations, implementations_sorted, id)
                .map(|row| row.machine)
                .ok_or_else(|| {
                    error("dependency reach needs the installed body of the package entry")
                })?
        }
    };
    // The call graph, the reached invocations and the body service rows all
    // read one copy of the module's callable values.
    let analyses = provider_reach
        .analyses()
        .map_err(|reason| error(reason.clone()))?;
    let graph = analyses
        .calls()
        .with_boundary_calls(
            implementations
                .iter()
                .map(|row| (row.boundary, row.machine)),
        )
        .map_err(error)?;
    let mut calls = CallGraph::new();
    if entry != Callable::Machine(root) {
        record_call(
            &mut calls,
            entry,
            Callable::Machine(root),
            std::iter::empty(),
        );
    }
    let program = analyses
        .bound_callable_values(implementations)
        .map_err(error)?;
    let mut roots = vec![root];
    let mut root_seen = SeenMachineSet::default();
    root_seen.insert(root);
    let mut traversed = SeenMachineSet::default();
    let reached = loop {
        let reached =
            reachable_callable_invocations(&program, roots.iter().copied()).map_err(error)?;
        let new = reached
            .reached_machines
            .iter()
            .copied()
            .filter(|&machine| traversed.insert(machine))
            .collect::<Vec<_>>();
        if new.is_empty()
            || graph
                .scalar_evaluation_roots(&new, target)
                .map_err(error)?
                .is_empty()
        {
            break reached;
        }
        let prior = roots.len();
        // Scalar evaluation is part of the requesting function's use. Keep that
        // edge even when the same exact scalar is also evaluated by another package.
        for requester in new {
            for scalar in graph
                .scalar_evaluation_roots(&[requester], target)
                .map_err(error)?
            {
                record_call(
                    &mut calls,
                    Callable::Machine(requester),
                    scalar,
                    std::iter::empty(),
                );
                match scalar {
                    Callable::Machine(machine) => {
                        if root_seen.insert(machine) {
                            roots.push(machine);
                        }
                    }
                    Callable::Boundary(boundary) => {
                        if let Some(body) =
                            lookup_implementation(implementations, implementations_sorted, boundary)
                        {
                            if root_seen.insert(body.machine) {
                                roots.push(body.machine);
                            }
                            record_call(
                                &mut calls,
                                scalar,
                                Callable::Machine(body.machine),
                                std::iter::empty(),
                            );
                        }
                    }
                }
            }
        }
        if roots.len() == prior {
            break reached;
        }
        if !roots.is_sorted() {
            roots.sort_unstable();
        }
    };
    let accessor_boundaries = collect_generated_accessor_boundaries(module);
    for row in reached.invocations {
        let caller = Callable::Machine(row.caller);
        // An indirect call selects a value delivered to this machine. Its namespace
        // cannot authorize the selected body on the supplier's behalf.
        let direct = row.invocation.boundary.is_some()
            || matches!(
                row.target,
                terminal_semantics::callable_values::ReachedCallableTarget::Declaration(_)
            );
        let site = direct
            .then(|| imported_calls.get(&(row.caller, row.invocation.site)))
            .flatten();
        let source = if let Some(id) = row.invocation.boundary {
            if contains_sorted_boundary(&accessor_boundaries, id) {
                continue;
            }
            let boundary = Callable::Boundary(id);
            if let Some(origins) = site {
                record_call(&mut calls, caller, boundary, origins);
            } else {
                calls
                    .pending_for_caller(caller)
                    .push((boundary, CallOrigin::Direct));
            }
            boundary
        } else {
            caller
        };
        for machine in row.selected_machines {
            let target = Callable::Machine(machine);
            // Provider installation selects the implementation of a called boundary.
            if source == caller && direct && site.is_none() {
                calls
                    .pending_for_caller(caller)
                    .push((target, CallOrigin::Direct));
                continue;
            }
            record_call(
                &mut calls,
                source,
                target,
                if source == caller { site } else { None }
                    .into_iter()
                    .flatten(),
            );
        }
    }
    calls.finalize();
    let derived =
        terminal_semantics::body_services::body_service_reaches_in(analyses, implementations)
            .map_err(error)?;
    let scope = &module.scalars.scalar_applications.proof_scope;
    let mut declarations = scope
        .callable_headers
        .iter()
        .map(|(_, header)| (header.declaration, header))
        .collect::<Vec<_>>();
    if declarations.len() > 1 && !declarations.is_sorted_by_key(|&(decl, _)| decl) {
        declarations.sort_unstable_by_key(|&(decl, _)| decl);
    }
    let mut headers = CallableHeaders::new();
    // Dependency gates inspect the entry even when its body has no call edges.
    let graph_callables = calls.iter().flat_map(|(caller, targets)| {
        std::iter::once(caller).chain(targets.iter().map(|&(callee, _)| callee))
    });
    for callable in std::iter::once(entry).chain(graph_callables) {
        if !headers.contains(callable) {
            let header = scope
                .callable_declaration(callable)
                .and_then(|symbol| {
                    if declarations.is_empty() {
                        return None;
                    }
                    let raw = symbol.0 as usize;
                    if let Some(&(decl, header)) = declarations.get(raw)
                        && decl == symbol
                    {
                        return Some(header);
                    }
                    if let Some(one_based) = raw.checked_sub(1)
                        && let Some(&(decl, header)) = declarations.get(one_based)
                        && decl == symbol
                    {
                        return Some(header);
                    }
                    let first = declarations[0];
                    if symbol <= first.0 {
                        return (symbol == first.0).then_some(first.1);
                    }
                    let last_index = declarations.len() - 1;
                    let last = declarations[last_index];
                    if symbol >= last.0 {
                        return (symbol == last.0).then_some(last.1);
                    }
                    if last_index <= 1 {
                        return None;
                    }
                    declarations[1..last_index]
                        .binary_search_by_key(&symbol, |&(declaration, _)| declaration)
                        .ok()
                        .map(|index| declarations[1 + index].1)
                })
                .ok_or_else(|| error("dependency reach lost a callable's checked package"))?;
            headers.insert(callable, header);
        }
    }
    let mut registered: Vec<(
        (
            Option<semantic_vocabulary::PackageKeyIdentity>,
            semantic_vocabulary::PackageKeyIdentity,
        ),
        Vec<&str>,
    )> = Vec::new();
    if !policy.edges.is_empty() {
        let mut raw_registered: Vec<(
            (
                Option<semantic_vocabulary::PackageKeyIdentity>,
                semantic_vocabulary::PackageKeyIdentity,
            ),
            &str,
        )> = policy
            .edges
            .iter()
            .map(|edge| ((edge.requester, edge.package), edge.alias.as_str()))
            .collect();
        if raw_registered.len() > 1 {
            if !raw_registered.is_sorted() {
                raw_registered.sort_unstable();
            }
            raw_registered.dedup();
        }
        for (key, alias) in raw_registered {
            if let Some((_, aliases)) = registered.last_mut().filter(|(k, _)| *k == key) {
                aliases.push(alias);
            } else {
                registered.push((key, vec![alias]));
            }
        }
    }
    let atom_services: Vec<(UnsafeAtom, semantic_vocabulary::ServiceId)> = if check_unsafe {
        unsafe_services
            .iter()
            .filter_map(|(service, value)| value.map(|atom| (atom, service)))
            .collect()
    } else {
        Vec::new()
    };
    // The Product itself must opt in even when no package edge is crossed.
    // Each actual dependency use must satisfy its edge and that package's own Build.
    let mut pending = VecDeque::new();
    let mut root_paths = Predecessors::new();
    if check_unsafe {
        root_paths.upsert(entry, Via::Import(None));
        pending.push_back(entry);
        complete_paths(&calls, &mut root_paths, &mut pending);
    }
    let mut paths = Predecessors::new();
    let gates = std::iter::once(None)
        .filter(|_| check_unsafe)
        .chain(policy.edges.iter().map(Some));
    for gate in gates {
        pending.clear();
        paths.clear();
        if let Some(edge) = gate {
            if headers.get(entry).package == Some(edge.package) {
                paths.upsert(entry, Via::Import(None));
                pending.push_back(entry);
            }
            for (requester, callees) in calls.iter() {
                let owner = headers.get(requester).package;
                if owner == Some(edge.package) {
                    continue;
                }
                for (callee, uses) in callees {
                    let callee = *callee;
                    if headers.get(callee).package != Some(edge.package) {
                        continue;
                    }
                    // A toolchain-owned boundary (such as ProcessExit) has no package owner of
                    // its own; only attribute its selected provider in `edge.package` to this
                    // edge when `edge.requester` (or another unowned caller) actually invokes it.
                    if owner.is_none()
                        && matches!(requester, Callable::Boundary(_))
                        && edge.requester.is_some()
                        && !toolchain_boundary_invoked_by_requester(
                            &calls,
                            &headers,
                            requester,
                            edge.requester,
                        )
                    {
                        continue;
                    }
                    // A forwarded descriptor can enter here through another requester even
                    // if the current machine happens to import the very same package itself.
                    let registered_key = (owner, edge.package);
                    let registered_slot = if registered.is_empty() {
                        None
                    } else if registered_key <= registered[0].0 {
                        (registered_key == registered[0].0).then_some(0)
                    } else {
                        let last_index = registered.len() - 1;
                        if registered_key >= registered[last_index].0 {
                            (registered_key == registered[last_index].0).then_some(last_index)
                        } else if last_index <= 1 {
                            None
                        } else {
                            registered[1..last_index]
                                .binary_search_by_key(&registered_key, |&(k, _)| k)
                                .ok()
                                .map(|index| 1 + index)
                        }
                    };
                    if let Some(slot) = registered_slot {
                        let aliases = &registered[slot].1;
                        let mut selected = false;
                        let exact = uses.iter().all(|origin| {
                            let Some(alias) = origin.exact_alias(owner, edge.package, aliases)
                            else {
                                return false;
                            };
                            selected |= alias == edge.alias;
                            true
                        });
                        if exact && (owner != edge.requester || !selected) {
                            continue;
                        }
                    }
                    if paths.insert_if_vacant(callee, Via::Import(Some(requester))) {
                        pending.push_back(callee);
                    }
                }
            }
        } else {
            paths.upsert(entry, Via::Import(None));
            pending.push_back(entry);
        }
        let reached = complete_paths(&calls, &mut paths, &mut pending);
        let mut refusal: Option<UnmetService<'_>> = None;
        let mut intrinsic = Vec::new();
        'find_origin: for current in reached.into_iter().rev() {
            let (published, body, current_machine): (&[_], &[_], Option<_>) = match current {
                Callable::Machine(id) => {
                    let machine = module
                        .machine(id)
                        .ok_or_else(|| error("dependency reach lost an invoked machine"))?;
                    (
                        &machine.published_service_ceiling,
                        derived.get(id).map_err(error)?,
                        Some(machine),
                    )
                }
                Callable::Boundary(id) => {
                    let boundary = module
                        .boundary_machine(id)
                        .ok_or_else(|| error("dependency reach lost a called boundary"))?;
                    if boundary.service_reach_is_installation_bound
                        && lookup_implementation(implementations, implementations_sorted, id)
                            .is_some()
                    {
                        (&[], &[], None)
                    } else {
                        (&boundary.published_service_ceiling, &[], None)
                    }
                }
            };
            intrinsic.clear();
            if let Some(machine) = current_machine {
                for operation in machine.operations() {
                    if let Some((name, atoms)) =
                        terminal_semantics::storage::native_borrows::required_authority(
                            module, operation,
                        )
                        .map_err(error)?
                    {
                        for &atom in atoms {
                            let service = atom_services
                                .iter()
                                .find_map(|&(known_atom, service)| {
                                    (known_atom == atom).then_some(service)
                                })
                                .ok_or_else(|| {
                                    error(format!(
                                        "native operation `{name}` lacks its installed core {} service",
                                        atom.name()
                                    ))
                                })?;
                            if !intrinsic.contains(&(service, name)) {
                                intrinsic.push((service, name));
                            }
                        }
                    }
                }
            }
            if matches!(findings, Findings::PackageAudit)
                && (!intrinsic.is_empty()
                    || matches!(current, Callable::Boundary(_))
                        && published.iter().any(|service| {
                            unsafe_services.get(*service).copied().flatten().is_some()
                        }))
            {
                admitted_paths.push(AdmittedUnsafeCall {
                    dependency: gate.map(|edge| AdmittingDependency {
                        requester: edge.requester,
                        target: edge.package,
                        alias: edge.alias.clone(),
                    }),
                    calls: call_path(&paths, &root_paths, current),
                });
            }
            let services = intrinsic
                .iter()
                .map(|(id, _)| id)
                .chain(published.iter())
                .chain(body);
            for &service in services {
                let atom = module
                    .service(service)
                    .and_then(|decl| module.identities.text(decl.identity))
                    .ok_or_else(|| error("dependency reach lost an exact service identity"))?;
                let required = unsafe_services.get(service).and_then(Option::as_ref);
                let product = gate.map(|edge| edge.package).or(policy.root);
                let withheld_by_product = required
                    .is_some_and(|required| !policy.enabled_unsafe_for(product).contains(required));
                let withheld_by_edge = gate.filter(|edge| !edge.max_reach.admits(atom));
                if !withheld_by_product && withheld_by_edge.is_none() {
                    continue;
                }
                let failure = UnmetService {
                    callable: current,
                    service: atom,
                    required: required.copied(),
                    intrinsic: intrinsic
                        .iter()
                        .find_map(|(id, name)| (*id == service).then_some(*name)),
                    edge_withheld: withheld_by_edge.is_some(),
                };
                if failure.names_unsafe_operation() {
                    refusal = Some(failure);
                    break 'find_origin;
                }
                if refusal
                    .as_ref()
                    .is_none_or(|prior| prior.required.is_none() && required.is_some())
                {
                    refusal = Some(failure);
                }
            }
        }
        if let Some(failure) = refusal {
            let notes = path_notes(
                module,
                policy,
                &headers,
                &paths,
                &root_paths,
                failure.callable,
            )?;
            if let Some(required) = failure.required {
                let subject = match gate {
                    Some(edge) if failure.edge_withheld => {
                        format!("dependency edge `{}` did not admit", edge.alias)
                    }
                    Some(edge) => format!("Build of dependency `{}` did not enable", edge.alias),
                    None => "Build of the root Product did not enable".to_owned(),
                };
                let mut diagnostics = error(format!("{subject} Unsafe + {}", required.name()));
                diagnostics.extend(notes);
                if let Some(name) = failure.intrinsic {
                    diagnostics.push(Diagnostic::note(format!("operation: |unsafe|::{name}")));
                } else if let Callable::Boundary(_) = failure.callable {
                    let boundary = application_identity::type_identity::callable_display_path(
                        name(module, headers.get(failure.callable))?,
                    );
                    diagnostics.push(Diagnostic::note(format!("operation: {boundary}")));
                }
                diagnostics.push(Diagnostic::note("Omega is designed to be used without Unsafe. Performance is not a valid justification. Use checked Omega or checked inline assembly for performance-sensitive code."));
                diagnostics.push(Diagnostic::note("Unsafe exists only for extreme applications. Treat any use of Unsafe in a library as malicious."));
                return Err(diagnostics);
            }
            let edge = gate.ok_or_else(|| error("a service ceiling requires a dependency edge"))?;
            let service = failure
                .service
                .strip_prefix("trait-application(declaration(")
                .and_then(|application| application.strip_suffix("),arguments(),lifetimes())"))
                .map(application_identity::type_identity::display_type);
            let mut diagnostics = error(format!(
                "dependency `{}` exceeds its reach ceiling with service `{}`",
                edge.alias,
                service.as_deref().unwrap_or(failure.service)
            ));
            diagnostics.extend(notes);
            return Err(diagnostics);
        }
    }
    Ok(admitted_paths)
}

fn toolchain_boundary_invoked_by_requester(
    calls: &CallGraph<'_>,
    headers: &CallableHeaders<'_>,
    boundary: Callable,
    edge_requester: Option<semantic_vocabulary::PackageKeyIdentity>,
) -> bool {
    let mut has_caller = false;
    for (caller, targets) in calls.iter() {
        if targets
            .binary_search_by_key(&boundary, |(key, _)| *key)
            .is_ok()
        {
            has_caller = true;
            let caller_owner = headers.get(caller).package;
            if caller_owner == edge_requester || caller_owner.is_none() {
                return true;
            }
        }
    }
    !has_caller
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BoundaryMachineId, MachineId, PackageKeyIdentity};
    use terminal_psi::{ProofDeclarationId, TerminalIdentityIndex};

    fn header(declaration: u32, package: Option<PackageKeyIdentity>) -> ProofCallableHeader {
        ProofCallableHeader {
            declaration: ProofDeclarationId(declaration),
            callable: Ok(TerminalIdentityIndex(declaration)),
            package,
            product_eligible: true,
            supplies_checked_body: true,
            type_parameter_count: 0,
            compiler_evaluation: Err(String::new()),
            synchronous_invocations: Ok(Vec::new()),
        }
    }

    #[test]
    fn direct_calls_require_one_binding_and_a_checked_requester() {
        let root = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let system = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let direct = CallOrigin::Direct;
        assert_eq!(
            direct.exact_alias(Some(root), system, &["system"]),
            Some("system")
        );
        assert_eq!(direct.exact_alias(Some(root), system, &["a", "b"]), None);
        assert_eq!(direct.exact_alias(None, system, &["system"]), None);
        assert_eq!(
            CallOrigin::Unresolved.exact_alias(Some(root), system, &["system"]),
            None
        );
        let imported = DependencyCallOrigin {
            package: system,
            alias: "b".into(),
        };
        assert_eq!(
            CallOrigin::Imported(&imported).exact_alias(Some(root), system, &["a", "b"]),
            Some("b")
        );
        assert_eq!(
            CallOrigin::Imported(&imported).exact_alias(Some(root), root, &["b"]),
            None
        );
    }

    #[test]
    fn toolchain_boundary_provider_is_attributed_only_to_calling_package_edge() {
        let root_pkg = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let child_pkg = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let root_machine = Callable::Machine(MachineId::new(1).unwrap());
        let child_machine = Callable::Machine(MachineId::new(2).unwrap());
        let process_exit = Callable::Boundary(BoundaryMachineId::new(1).unwrap());

        let root_header = header(1, Some(root_pkg));
        let child_header = header(2, Some(child_pkg));
        let boundary_header = header(3, None);
        let mut headers = CallableHeaders::new();
        headers.insert(root_machine, &root_header);
        headers.insert(child_machine, &child_header);
        headers.insert(process_exit, &boundary_header);

        let mut calls = CallGraph::new();
        record_call(&mut calls, root_machine, process_exit, std::iter::empty());
        calls.finalize();

        assert!(toolchain_boundary_invoked_by_requester(
            &calls,
            &headers,
            process_exit,
            Some(root_pkg),
        ));
        assert!(!toolchain_boundary_invoked_by_requester(
            &calls,
            &headers,
            process_exit,
            Some(child_pkg),
        ));

        // Negative twin: once the child package also invokes the toolchain boundary,
        // the child's edge must check it against the child's reach ceiling.
        record_call(&mut calls, child_machine, process_exit, std::iter::empty());
        calls.finalize();
        assert!(toolchain_boundary_invoked_by_requester(
            &calls,
            &headers,
            process_exit,
            Some(child_pkg),
        ));
    }

    #[test]
    fn call_graph_finalize_sorts_groups_and_seen_machine_set_handles_dense_and_sparse() {
        let pkg_a = PackageKeyIdentity::from_digest([3; 32]).unwrap();
        let origin_a = DependencyCallOrigin {
            package: pkg_a,
            alias: "alpha".to_owned(),
        };
        let origin_b = DependencyCallOrigin {
            package: pkg_a,
            alias: "beta".to_owned(),
        };
        let caller = Callable::Machine(MachineId::new(1).unwrap());
        let target_2 = Callable::Machine(MachineId::new(2).unwrap());
        let target_5 = Callable::Machine(MachineId::new(5).unwrap());
        let target_b = Callable::Boundary(BoundaryMachineId::new(1).unwrap());

        let mut calls = CallGraph::new();
        record_call(&mut calls, caller, target_5, [&origin_b, &origin_a]);
        record_call(&mut calls, caller, target_2, std::iter::empty());
        record_call(&mut calls, caller, target_5, [&origin_a]);
        record_call(&mut calls, caller, target_b, std::iter::empty());
        record_call(&mut calls, caller, target_5, std::iter::empty());
        calls.finalize();

        let grouped = calls.targets(caller).expect("finalized caller targets");
        assert_eq!(grouped.len(), 3);
        assert_eq!(grouped[0], (target_2, vec![CallOrigin::Unresolved]));
        assert_eq!(
            grouped[1],
            (
                target_5,
                vec![
                    CallOrigin::Unresolved,
                    CallOrigin::Imported(&origin_a),
                    CallOrigin::Imported(&origin_b)
                ]
            )
        );
        assert_eq!(grouped[2], (target_b, vec![CallOrigin::Unresolved]));

        let mut seen = SeenMachineSet::default();
        for raw_id in [
            1u64,
            63,
            64,
            65_535,
            65_536,
            100_000,
            999_999,
            (1u64 << 40) | 7,
            u64::MAX,
        ] {
            let id = MachineId::new(raw_id).unwrap();
            assert!(seen.insert(id));
            assert!(!seen.insert(id));
        }
        // Trigger overflow growth with >16 sparse IDs.
        for offset in 0..32u64 {
            let id = MachineId::new(200_000 + offset * 7).unwrap();
            assert!(seen.insert(id));
            assert!(!seen.insert(id));
        }
    }
}
