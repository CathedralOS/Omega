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
        let (table, entry_index) = match callable {
            Callable::Machine(id) => (&mut self.machines, id.get() as usize),
            Callable::Boundary(id) => (&mut self.boundaries, id.get() as usize),
        };
        if entry_index >= table.len() {
            table.resize(entry_index + 1, None);
        }
        table[entry_index] = Some(header);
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
                    .binary_search(&choice.alias.as_ref())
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
        let (table, entry_index) = match caller {
            Callable::Machine(id) => (&mut self.pending_machines, id.get() as usize),
            Callable::Boundary(id) => (&mut self.pending_boundaries, id.get() as usize),
        };
        if entry_index >= table.len() {
            table.resize_with(entry_index + 1, Vec::new);
        }
        &mut table[entry_index]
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
            .filter_map(|(raw_index, targets)| {
                if targets.is_empty() {
                    return None;
                }
                let id = semantic_vocabulary::MachineId::new(raw_index as u64)?;
                Some((Callable::Machine(id), targets.as_slice()))
            });
        let boundaries = self
            .boundaries
            .iter()
            .enumerate()
            .filter_map(|(raw_index, targets)| {
                if targets.is_empty() {
                    return None;
                }
                let id = semantic_vocabulary::BoundaryMachineId::new(raw_index as u64)?;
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
use call_paths::{Predecessors, Via, call_path, complete_paths_into, path_notes};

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

/// Dense O(1) lookup from `Callable` -> `ProofDeclarationId` -> `&ProofCallableHeader`,
/// built in one linear pass over `ProofApplicationScope` to eliminate quadratic scans.
struct ScopeHeaderIndex<'a> {
    machine_decls: Vec<Option<terminal_psi::ProofDeclarationId>>,
    boundary_decls: Vec<Option<terminal_psi::ProofDeclarationId>>,
    sparse_callables: Vec<(Callable, terminal_psi::ProofDeclarationId)>,
    decl_headers: Vec<Option<&'a ProofCallableHeader>>,
    sparse_headers: Vec<(terminal_psi::ProofDeclarationId, &'a ProofCallableHeader)>,
}

impl<'a> ScopeHeaderIndex<'a> {
    const MAX_DENSE_INDEX: usize = 262_144;

    fn build(scope: &'a terminal_psi::ProofApplicationScope) -> Self {
        let mut machine_decls = Vec::new();
        let mut boundary_decls = Vec::new();
        let mut sparse_callables = Vec::new();
        for row in scope.callables.storage_slice() {
            match row {
                terminal_psi::ProofCallableAssociation::Callable {
                    declaration,
                    callable,
                } => {
                    let (table, raw_index) = match *callable {
                        Callable::Machine(id) => (&mut machine_decls, id.get() as usize),
                        Callable::Boundary(id) => (&mut boundary_decls, id.get() as usize),
                    };
                    if raw_index < Self::MAX_DENSE_INDEX {
                        if raw_index >= table.len() {
                            table.resize(raw_index + 1, None);
                        }
                        if table[raw_index].is_none() {
                            table[raw_index] = Some(*declaration);
                        }
                    } else {
                        sparse_callables.push((*callable, *declaration));
                    }
                }
                terminal_psi::ProofCallableAssociation::Missing => {}
            }
        }
        if sparse_callables.len() > 1 {
            sparse_callables.sort_by_key(|&(callable, _)| callable);
            sparse_callables.dedup_by_key(|entry| entry.0);
        }

        let mut decl_headers = Vec::new();
        let mut sparse_headers = Vec::new();
        for (_, header) in scope.callable_headers.iter() {
            let decl = header.declaration;
            let raw_index = decl.0 as usize;
            if raw_index < Self::MAX_DENSE_INDEX {
                if raw_index >= decl_headers.len() {
                    decl_headers.resize(raw_index + 1, None);
                }
                if decl_headers[raw_index].is_none() {
                    decl_headers[raw_index] = Some(header);
                }
            } else {
                sparse_headers.push((decl, header));
            }
        }
        if sparse_headers.len() > 1 {
            sparse_headers.sort_by_key(|&(decl, _)| decl);
            sparse_headers.dedup_by_key(|entry| entry.0);
        }

        Self {
            machine_decls,
            boundary_decls,
            sparse_callables,
            decl_headers,
            sparse_headers,
        }
    }

    fn header(&self, callable: Callable) -> Option<&'a ProofCallableHeader> {
        let symbol = match callable {
            Callable::Machine(id) => {
                let raw_index = id.get() as usize;
                if raw_index < Self::MAX_DENSE_INDEX {
                    self.machine_decls.get(raw_index).copied().flatten()
                } else {
                    self.sparse_callables
                        .binary_search_by_key(&callable, |&(candidate, _)| candidate)
                        .ok()
                        .map(|position| self.sparse_callables[position].1)
                }
            }
            Callable::Boundary(id) => {
                let raw_index = id.get() as usize;
                if raw_index < Self::MAX_DENSE_INDEX {
                    self.boundary_decls.get(raw_index).copied().flatten()
                } else {
                    self.sparse_callables
                        .binary_search_by_key(&callable, |&(candidate, _)| candidate)
                        .ok()
                        .map(|position| self.sparse_callables[position].1)
                }
            }
        }?;
        let raw_decl = symbol.0 as usize;
        if raw_decl < Self::MAX_DENSE_INDEX {
            self.decl_headers.get(raw_decl).copied().flatten()
        } else {
            self.sparse_headers
                .binary_search_by_key(&symbol, |&(candidate, _)| candidate)
                .ok()
                .map(|position| self.sparse_headers[position].1)
        }
    }
}

type RegisteredAliases<'a> = Vec<(
    (
        Option<semantic_vocabulary::PackageKeyIdentity>,
        semantic_vocabulary::PackageKeyIdentity,
    ),
    Vec<&'a str>,
)>;

fn lookup_registered_slot(
    registered: &RegisteredAliases<'_>,
    owner: Option<semantic_vocabulary::PackageKeyIdentity>,
    package: semantic_vocabulary::PackageKeyIdentity,
) -> Option<usize> {
    if registered.is_empty() {
        return None;
    }
    let key = (owner, package);
    if key <= registered[0].0 {
        return (key == registered[0].0).then_some(0);
    }
    let last_index = registered.len() - 1;
    if key >= registered[last_index].0 {
        return (key == registered[last_index].0).then_some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    registered[1..last_index]
        .binary_search_by_key(&key, |&(candidate, _)| candidate)
        .ok()
        .map(|index| 1 + index)
}

struct CrossPackageEdge<'graph> {
    package: semantic_vocabulary::PackageKeyIdentity,
    requester: Callable,
    owner: Option<semantic_vocabulary::PackageKeyIdentity>,
    callee: Callable,
    registered_slot: Option<usize>,
    uses: &'graph [CallOrigin<'graph>],
}

struct BoundaryCallerSummary {
    boundary: Callable,
    has_caller: bool,
    has_unowned_caller: bool,
    sorted_owners: Vec<semantic_vocabulary::PackageKeyIdentity>,
}

struct CrossPackageEdgeIndex<'graph> {
    edges: Vec<CrossPackageEdge<'graph>>,
    package_ranges: Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        std::ops::Range<usize>,
    )>,
    boundary_callers: Vec<BoundaryCallerSummary>,
}

impl<'graph> CrossPackageEdgeIndex<'graph> {
    fn build(
        calls: &'graph CallGraph<'graph>,
        headers: &CallableHeaders<'_>,
        policy_packages: &[semantic_vocabulary::PackageKeyIdentity],
        registered: &RegisteredAliases<'_>,
    ) -> Self {
        let mut edges = Vec::new();
        let mut unowned_boundary_requesters = Vec::new();
        if !policy_packages.is_empty() {
            for (requester, callees) in calls.iter() {
                let owner = headers.get(requester).package;
                let requester_is_unowned_boundary =
                    owner.is_none() && matches!(requester, Callable::Boundary(_));
                for (callee, uses) in callees {
                    let callee = *callee;
                    let Some(callee_package) = headers.get(callee).package else {
                        continue;
                    };
                    if owner == Some(callee_package) {
                        continue;
                    }
                    if policy_packages.binary_search(&callee_package).is_err() {
                        continue;
                    }
                    if requester_is_unowned_boundary {
                        unowned_boundary_requesters.push(requester);
                    }
                    edges.push(CrossPackageEdge {
                        package: callee_package,
                        requester,
                        owner,
                        callee,
                        registered_slot: lookup_registered_slot(registered, owner, callee_package),
                        uses: uses.as_slice(),
                    });
                }
            }
        }
        // Stable sort preserves exact `(requester, callee)` discovery order inside each package.
        edges.sort_by_key(|edge| edge.package);
        let mut package_ranges = Vec::new();
        let mut offset = 0usize;
        for chunk in edges.chunk_by(|left, right| left.package == right.package) {
            let end = offset + chunk.len();
            package_ranges.push((chunk[0].package, offset..end));
            offset = end;
        }

        let mut boundary_callers = Vec::new();
        if !unowned_boundary_requesters.is_empty() {
            unowned_boundary_requesters.sort_unstable();
            unowned_boundary_requesters.dedup();
            boundary_callers = unowned_boundary_requesters
                .into_iter()
                .map(|boundary| BoundaryCallerSummary {
                    boundary,
                    has_caller: false,
                    has_unowned_caller: false,
                    sorted_owners: Vec::new(),
                })
                .collect();
            for (caller, targets) in calls.iter() {
                let caller_owner = headers.get(caller).package;
                if boundary_callers.len() <= 8 {
                    for summary in &mut boundary_callers {
                        if targets
                            .binary_search_by_key(&summary.boundary, |(key, _)| *key)
                            .is_ok()
                        {
                            summary.has_caller = true;
                            match caller_owner {
                                None => summary.has_unowned_caller = true,
                                Some(package) => summary.sorted_owners.push(package),
                            }
                        }
                    }
                } else {
                    for &(target, _) in targets {
                        if let Ok(slot) = boundary_callers
                            .binary_search_by_key(&target, |summary| summary.boundary)
                        {
                            let summary = &mut boundary_callers[slot];
                            summary.has_caller = true;
                            match caller_owner {
                                None => summary.has_unowned_caller = true,
                                Some(package) => summary.sorted_owners.push(package),
                            }
                        }
                    }
                }
            }
            for summary in &mut boundary_callers {
                if summary.sorted_owners.len() > 1 {
                    summary.sorted_owners.sort_unstable();
                    summary.sorted_owners.dedup();
                }
            }
        }

        Self {
            edges,
            package_ranges,
            boundary_callers,
        }
    }

    fn range_for(
        &self,
        package: semantic_vocabulary::PackageKeyIdentity,
    ) -> Option<std::ops::Range<usize>> {
        self.package_ranges
            .binary_search_by_key(&package, |&(candidate, _)| candidate)
            .ok()
            .map(|position| self.package_ranges[position].1.clone())
    }

    fn boundary_invoked_by_requester(
        &self,
        boundary: Callable,
        edge_requester: Option<semantic_vocabulary::PackageKeyIdentity>,
    ) -> bool {
        let Some(req_package) = edge_requester else {
            return true;
        };
        let Ok(slot) = self
            .boundary_callers
            .binary_search_by_key(&boundary, |summary| summary.boundary)
        else {
            return true;
        };
        let summary = &self.boundary_callers[slot];
        !summary.has_caller
            || summary.has_unowned_caller
            || summary.sorted_owners.binary_search(&req_package).is_ok()
    }
}

/// Exact monotone divide-and-conquer filter identifying only those machines in
/// `requesters` whose `scalar_evaluation_roots` is non-empty, avoiding O(N)
/// singleton queries when few machines introduce scalar evaluation demand.
fn collect_scalar_requesters(
    graph: &terminal_semantics::synchronous_calls::SynchronousCallGraph<'_>,
    requesters: &[semantic_vocabulary::MachineId],
    known_roots: Option<Vec<Callable>>,
    target: Option<&str>,
    out: &mut Vec<(semantic_vocabulary::MachineId, Vec<Callable>)>,
) -> Result<(), Vec<Diagnostic>> {
    if requesters.is_empty() {
        return Ok(());
    }
    let found = match known_roots {
        Some(roots) => roots,
        None => graph
            .scalar_evaluation_roots(requesters, target)
            .map_err(error)?,
    };
    if found.is_empty() {
        return Ok(());
    }
    if requesters.len() == 1 {
        out.push((requesters[0], found));
        return Ok(());
    }
    let mid = requesters.len() / 2;
    collect_scalar_requesters(graph, &requesters[..mid], None, target, out)?;
    collect_scalar_requesters(graph, &requesters[mid..], None, target, out)?;
    Ok(())
}

struct DirectServiceParents<'module> {
    services: &'module [terminal_psi::ServiceDeclaration],
    offsets: Vec<usize>,
    slots: Vec<usize>,
}

impl<'module> DirectServiceParents<'module> {
    fn new(services: &'module [terminal_psi::ServiceDeclaration]) -> Option<Self> {
        let edge_count = services.iter().map(|service| service.parents.len()).sum();
        let mut graph = Self {
            services,
            offsets: Vec::new(),
            slots: Vec::with_capacity(edge_count),
        };
        if edge_count == 0 {
            return Some(graph);
        }
        graph.offsets.reserve_exact(services.len() + 1);
        graph.offsets.push(0);
        let mut parents_first = true;
        for (slot, service) in services.iter().enumerate() {
            if service.parents.windows(2).any(|pair| pair[0] >= pair[1]) {
                return None;
            }
            for &parent in &service.parents {
                let parent_slot = graph.position(parent)?;
                parents_first &= parent_slot < slot;
                graph.slots.push(parent_slot);
            }
            graph.offsets.push(graph.slots.len());
        }
        if !parents_first && !graph.check_acyclic() {
            return None;
        }
        Some(graph)
    }

    fn position(&self, service: semantic_vocabulary::ServiceId) -> Option<usize> {
        if let Some(slot) = service
            .get()
            .checked_sub(1)
            .and_then(|slot| usize::try_from(slot).ok())
            && self.services.get(slot).is_some_and(|row| row.id == service)
        {
            return Some(slot);
        }
        self.services
            .binary_search_by_key(&service, |row| row.id)
            .ok()
    }

    fn parents(&self, slot: usize) -> &[usize] {
        if self.slots.is_empty() {
            return &[];
        }
        &self.slots[self.offsets[slot]..self.offsets[slot + 1]]
    }

    fn validate_row(&self, row: &[semantic_vocabulary::ServiceId]) -> bool {
        if row.windows(2).any(|pair| pair[0] >= pair[1]) {
            return false;
        }
        for &service in row {
            let Some(slot) = self.position(service) else {
                return false;
            };
            for &parent in self.parents(slot) {
                let parent_id = self.services[parent].id;
                if row.get(parent) != Some(&parent_id) && row.binary_search(&parent_id).is_err() {
                    return false;
                }
            }
        }
        true
    }

    fn check_acyclic(&self) -> bool {
        #[derive(Clone, Copy, PartialEq)]
        enum Visit {
            Unseen,
            Active,
            Done,
        }
        let mut visits = vec![Visit::Unseen; self.services.len()];
        let mut stack = Vec::new();
        for root in 0..self.services.len() {
            if visits[root] != Visit::Unseen {
                continue;
            }
            visits[root] = Visit::Active;
            stack.push((root, 0usize));
            while let Some((slot, next_parent)) = stack.last_mut() {
                let parents = self.parents(*slot);
                if *next_parent >= parents.len() {
                    visits[*slot] = Visit::Done;
                    stack.pop();
                    continue;
                }
                let parent = parents[*next_parent];
                *next_parent += 1;
                match visits[parent] {
                    Visit::Active => return false,
                    Visit::Done => {}
                    Visit::Unseen => {
                        visits[parent] = Visit::Active;
                        stack.push((parent, 0));
                    }
                }
            }
        }
        true
    }
}

struct DirectBodyServices {
    machines: Vec<semantic_vocabulary::MachineId>,
    row_offsets: Vec<usize>,
    row_services: Vec<semantic_vocabulary::ServiceId>,
}

impl DirectBodyServices {
    fn get(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Result<&[semantic_vocabulary::ServiceId], &'static str> {
        let position = direct_machine_position(&self.machines, machine)
            .ok_or("body service summary has no such machine")?;
        if self.row_services.is_empty() {
            return Ok(&[]);
        }
        Ok(&self.row_services[self.row_offsets[position]..self.row_offsets[position + 1]])
    }
}

enum BodyServiceSource {
    Full(terminal_semantics::body_services::BodyServiceReaches),
    Direct(DirectBodyServices),
}

impl BodyServiceSource {
    fn get(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Result<&[semantic_vocabulary::ServiceId], &'static str> {
        match self {
            Self::Full(full) => full.get(machine),
            Self::Direct(direct) => direct.get(machine),
        }
    }
}

#[inline]
fn direct_machine_position(
    machines: &[semantic_vocabulary::MachineId],
    machine: semantic_vocabulary::MachineId,
) -> Option<usize> {
    if let Some(slot) = machine
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && machines.get(slot) == Some(&machine)
    {
        return Some(slot);
    }
    machines.binary_search(&machine).ok()
}

struct DirectReachedInvocation {
    caller: semantic_vocabulary::MachineId,
    site: terminal_semantics::callable_values::CallableInvocationSite,
    boundary: Option<semantic_vocabulary::BoundaryMachineId>,
    selected_machine: Option<semantic_vocabulary::MachineId>,
}

/// Fast direct-edge reachability + service-reach computation for `check_provider_reach_roots`.
///
/// Bypasses `analyses.bound_callable_values` (which builds a full `DescriptorMachine`
/// storage-flow graph across every machine in the module) whenever the reached subgraph
/// contains zero dynamic `CallMachine` invocations and zero `OwnedActivation::Step*`
/// workers, and module metadata satisfies canonical ordering + acyclicity checks.
fn try_direct_collect_reach_and_services<'a>(
    module: &TerminalModule,
    graph: &terminal_semantics::synchronous_calls::SynchronousCallGraph<'_>,
    entries: &[Callable],
    implementations: &[CallableBoundaryImplementation],
    implementations_sorted: bool,
    target: Option<&str>,
) -> Option<(
    Vec<(CallGraph<'a>, Vec<DirectReachedInvocation>)>,
    DirectBodyServices,
)> {
    if module
        .machines
        .windows(2)
        .any(|rows| rows[0].id >= rows[1].id)
        || module
            .interfaces
            .services
            .windows(2)
            .any(|rows| rows[0].id >= rows[1].id)
    {
        return None;
    }
    let mut installed: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        semantic_vocabulary::MachineId,
    )> = Vec::with_capacity(implementations.len());
    for row in implementations {
        installed.push((row.boundary, row.machine));
    }
    if installed.len() > 1 {
        if !installed.is_sorted_by_key(|(boundary_id, _)| *boundary_id) {
            installed.sort_unstable_by_key(|(boundary_id, _)| *boundary_id);
        }
        if installed.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return None;
        }
    }
    let service_parents = DirectServiceParents::new(&module.interfaces.services)?;
    for boundary in &module.interfaces.boundary_machines {
        if !service_parents.validate_row(&boundary.published_service_ceiling) {
            return None;
        }
    }
    for contract in &module.execution.callables.contracts {
        if !service_parents.validate_row(&contract.envelope.service_reach) {
            return None;
        }
    }
    let machines: Vec<semantic_vocabulary::MachineId> =
        module.machines.iter().map(|machine| machine.id).collect();
    let word_count = module.interfaces.services.len().div_ceil(64);
    let mut bitsets = vec![0u64; machines.len() * word_count];
    let mut callers = terminal_semantics::body_services::ServiceCallers::new(machines.len());
    let mut service_scanned = vec![false; machines.len()];
    let mut service_marks = vec![0u32; module.interfaces.services.len()];
    let mut service_gen = 0u32;
    let mut service_stack: Vec<usize> = Vec::new();
    let mut block_queue: Vec<usize> = Vec::new();
    let mut block_epoch: Vec<u32> = Vec::new();
    let mut epoch = 0u32;
    let mut block_index_pairs: Vec<(semantic_vocabulary::BlockId, usize)> = Vec::new();
    let mut entry_results: Vec<(CallGraph, Vec<DirectReachedInvocation>)> =
        Vec::with_capacity(entries.len());
    let mut scalar_hits: Vec<(semantic_vocabulary::MachineId, Vec<Callable>)> = Vec::new();

    let fast_boundary =
        |id: semantic_vocabulary::BoundaryMachineId| -> Option<&terminal_psi::BoundaryMachineDeclaration> {
            if let Some(slot) = (id.get() as usize).checked_sub(1)
                && let Some(candidate) = module.interfaces.boundary_machines.get(slot)
                && candidate.id == id
            {
                return Some(candidate);
            }
            module.boundary_machine(id)
        };
    let check_boundary = |id: semantic_vocabulary::BoundaryMachineId,
                          scalar_len: usize,
                          structural_len: usize|
     -> Option<&terminal_psi::BoundaryMachineDeclaration> {
        let boundary = fast_boundary(id)?;
        if matches!(
            boundary
                .declaration
                .as_ref()
                .map(|declaration| declaration.execution),
            Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::StepFixed
                    | language_core::sealed_intrinsics::ActivationOperation::StepFixedProgress
                    | language_core::sealed_intrinsics::ActivationOperation::StepSplit
                    | language_core::sealed_intrinsics::ActivationOperation::StepSplitProgress
            ))
        ) {
            return None;
        }
        if boundary.scalar_parameters.len() != scalar_len
            || boundary.structural_parameters.len() != structural_len
        {
            return None;
        }
        Some(boundary)
    };
    let expand_service = |service: semantic_vocabulary::ServiceId,
                          row_bits: &mut [u64],
                          service_marks: &mut [u32],
                          service_gen: &mut u32,
                          service_stack: &mut Vec<usize>|
     -> Option<()> {
        let start = service_parents.position(service)?;
        row_bits[start / 64] |= 1u64 << (start % 64);
        if service_parents.parents(start).is_empty() {
            return Some(());
        }
        *service_gen = service_gen.wrapping_add(1);
        if *service_gen == 0 {
            service_marks.fill(0);
            *service_gen = 1;
        }
        service_marks[start] = *service_gen;
        service_stack.push(start);
        while let Some(slot) = service_stack.pop() {
            row_bits[slot / 64] |= 1u64 << (slot % 64);
            for &parent in service_parents.parents(slot) {
                if service_marks[parent] != *service_gen {
                    service_marks[parent] = *service_gen;
                    service_stack.push(parent);
                }
            }
        }
        Some(())
    };
    let lookup_installed =
        |id: semantic_vocabulary::BoundaryMachineId| -> Option<semantic_vocabulary::MachineId> {
            installed
                .binary_search_by_key(&id, |(boundary_id, _)| *boundary_id)
                .ok()
                .map(|entry_index| installed[entry_index].1)
        };

    for &entry in entries {
        let root = match entry {
            Callable::Machine(id) => id,
            Callable::Boundary(id) => {
                lookup_implementation(implementations, implementations_sorted, id)?.machine
            }
        };
        let mut calls = CallGraph::new();
        if entry != Callable::Machine(root) {
            record_call(
                &mut calls,
                entry,
                Callable::Machine(root),
                std::iter::empty(),
            );
        }
        let mut invocations: Vec<DirectReachedInvocation> = Vec::new();
        let mut traversed = vec![false; machines.len()];
        let mut queued = vec![false; machines.len()];
        let mut root_seen = vec![false; machines.len()];
        let mut queue: Vec<semantic_vocabulary::MachineId> = Vec::new();
        let root_pos = direct_machine_position(&machines, root)?;
        root_seen[root_pos] = true;
        queued[root_pos] = true;
        queue.push(root);
        let mut cursor = 0usize;
        let mut new_batch: Vec<semantic_vocabulary::MachineId> = Vec::new();

        loop {
            new_batch.clear();
            while cursor < queue.len() {
                let machine_id = queue[cursor];
                cursor += 1;
                let machine_pos = direct_machine_position(&machines, machine_id)?;
                if traversed[machine_pos] {
                    continue;
                }
                traversed[machine_pos] = true;
                new_batch.push(machine_id);
                let machine = &module.machines[machine_pos];
                let blocks = &machine.blocks;
                let block_count = blocks.len();
                if block_count == 0 {
                    return None;
                }
                // Compute CFG-reachable blocks of this machine.
                let dense_blocks = blocks
                    .iter()
                    .enumerate()
                    .all(|(block_position, block)| block.id.get() as usize == block_position + 1);
                if block_epoch.len() < block_count {
                    block_epoch.resize(block_count, 0);
                }
                epoch = epoch.wrapping_add(1);
                if epoch == 0 {
                    block_epoch.fill(0);
                    epoch = 1;
                }
                let entry_pos = if dense_blocks {
                    let raw = machine.entry.get() as usize;
                    (raw >= 1 && raw <= block_count).then_some(raw - 1)
                } else {
                    block_index_pairs.clear();
                    block_index_pairs.extend(
                        blocks
                            .iter()
                            .enumerate()
                            .map(|(block_position, block)| (block.id, block_position)),
                    );
                    if block_index_pairs.len() > 1
                        && !block_index_pairs.is_sorted_by_key(|&(id, _)| id)
                    {
                        block_index_pairs.sort_unstable_by_key(|&(id, _)| id);
                    }
                    block_index_pairs
                        .binary_search_by_key(&machine.entry, |&(id, _)| id)
                        .ok()
                        .map(|entry_index| block_index_pairs[entry_index].1)
                }?;
                block_queue.clear();
                block_epoch[entry_pos] = epoch;
                block_queue.push(entry_pos);
                let mut block_cursor = 0usize;
                while block_cursor < block_queue.len() {
                    let block_position = block_queue[block_cursor];
                    block_cursor += 1;
                    for (_, successor) in blocks[block_position].terminator.successor_edge_iter() {
                        let succ_pos = if dense_blocks {
                            let raw = successor.get() as usize;
                            (raw >= 1 && raw <= block_count).then_some(raw - 1)
                        } else {
                            block_index_pairs
                                .binary_search_by_key(&successor, |&(id, _)| id)
                                .ok()
                                .map(|entry_index| block_index_pairs[entry_index].1)
                        };
                        if let Some(successor_position) = succ_pos
                            && block_epoch[successor_position] != epoch
                        {
                            block_epoch[successor_position] = epoch;
                            block_queue.push(successor_position);
                        }
                    }
                }
                let need_services = !service_scanned[machine_pos];
                if need_services {
                    service_scanned[machine_pos] = true;
                }
                let row_start = machine_pos * word_count;
                let row_end = row_start + word_count;
                for (block_pos, block) in blocks.iter().enumerate() {
                    let is_reachable = block_epoch[block_pos] == epoch;
                    if !is_reachable && !need_services {
                        continue;
                    }
                    for operation in &block.operations {
                        if matches!(
                            operation.kind,
                            terminal_psi::OperationKind::CallMachine { .. }
                        ) {
                            return None;
                        }
                        if need_services && word_count > 0 {
                            let required =
                                terminal_semantics::storage::native_borrows::required_services(
                                    module, operation,
                                )
                                .ok()?;
                            for service in required {
                                expand_service(
                                    service,
                                    &mut bitsets[row_start..row_end],
                                    &mut service_marks,
                                    &mut service_gen,
                                    &mut service_stack,
                                )?;
                            }
                            if let Some(terminal_psi::ExternalReach::InstructionService(Some(
                                service,
                            ))) = operation.kind.external_reach()
                            {
                                expand_service(
                                    service,
                                    &mut bitsets[row_start..row_end],
                                    &mut service_marks,
                                    &mut service_gen,
                                    &mut service_stack,
                                )?;
                            }
                        }
                        if let Some(inv) = operation.declared_invocation() {
                            match inv.callee {
                                Callable::Machine(callee) => {
                                    let callee_pos = direct_machine_position(&machines, callee)?;
                                    if need_services {
                                        callers.record(machine_pos, callee_pos);
                                    }
                                    if is_reachable {
                                        invocations.push(DirectReachedInvocation {
                                            caller: machine_id,
                                            site: terminal_semantics::callable_values::CallableInvocationSite::Invocation(
                                                semantic_vocabulary::InvocationSite::Operation(operation.id),
                                            ),
                                            boundary: None,
                                            selected_machine: Some(callee),
                                        });
                                        if !queued[callee_pos] {
                                            queued[callee_pos] = true;
                                            queue.push(callee);
                                        }
                                    }
                                }
                                Callable::Boundary(boundary_id) => {
                                    let boundary = check_boundary(
                                        boundary_id,
                                        inv.arguments.len(),
                                        inv.structural_arguments.len(),
                                    )?;
                                    let installed_machine = lookup_installed(boundary_id);
                                    if need_services {
                                        if boundary.service_reach_is_installation_bound
                                            && let Some(target_machine) = installed_machine
                                        {
                                            let callee_pos =
                                                direct_machine_position(&machines, target_machine)?;
                                            callers.record(machine_pos, callee_pos);
                                        } else if word_count > 0 {
                                            for &service in &boundary.published_service_ceiling {
                                                let slot = service_parents.position(service)?;
                                                bitsets[row_start + slot / 64] |=
                                                    1u64 << (slot % 64);
                                            }
                                        }
                                    }
                                    if is_reachable {
                                        invocations.push(DirectReachedInvocation {
                                            caller: machine_id,
                                            site: terminal_semantics::callable_values::CallableInvocationSite::Invocation(
                                                semantic_vocabulary::InvocationSite::Operation(operation.id),
                                            ),
                                            boundary: Some(boundary_id),
                                            selected_machine: installed_machine,
                                        });
                                        if let Some(target_machine) = installed_machine {
                                            let callee_pos =
                                                direct_machine_position(&machines, target_machine)?;
                                            if !queued[callee_pos] {
                                                queued[callee_pos] = true;
                                                queue.push(target_machine);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if let Some((site, inv)) = block.terminator.declared_invocation() {
                        if let Callable::Boundary(boundary_id) = inv.callee {
                            let boundary = check_boundary(
                                boundary_id,
                                inv.arguments.len(),
                                inv.structural_arguments.len(),
                            )?;
                            let installed_machine = lookup_installed(boundary_id);
                            if need_services {
                                if boundary.service_reach_is_installation_bound
                                    && let Some(target_machine) = installed_machine
                                {
                                    let callee_pos =
                                        direct_machine_position(&machines, target_machine)?;
                                    callers.record(machine_pos, callee_pos);
                                } else if word_count > 0 {
                                    for &service in &boundary.published_service_ceiling {
                                        let slot = service_parents.position(service)?;
                                        bitsets[row_start + slot / 64] |= 1u64 << (slot % 64);
                                    }
                                }
                            }
                            if is_reachable {
                                invocations.push(DirectReachedInvocation {
                                    caller: machine_id,
                                    site: terminal_semantics::callable_values::CallableInvocationSite::Invocation(site),
                                    boundary: Some(boundary_id),
                                    selected_machine: installed_machine,
                                });
                                if let Some(target_machine) = installed_machine {
                                    let callee_pos =
                                        direct_machine_position(&machines, target_machine)?;
                                    if !queued[callee_pos] {
                                        queued[callee_pos] = true;
                                        queue.push(target_machine);
                                    }
                                }
                            }
                        } else {
                            return None;
                        }
                    } else if let Some(inv) = block.terminator.module_invocation()
                        && let terminal_psi::Terminator::InvokeNoNormal { edge, .. } =
                            &block.terminator
                    {
                        let callee = inv.callee;
                        let callee_pos = direct_machine_position(&machines, callee)?;
                        if need_services {
                            callers.record(machine_pos, callee_pos);
                        }
                        if is_reachable {
                            invocations.push(DirectReachedInvocation {
                                caller: machine_id,
                                site: terminal_semantics::callable_values::CallableInvocationSite::Invocation(
                                    semantic_vocabulary::InvocationSite::InvokeNoNormal(*edge),
                                ),
                                boundary: None,
                                selected_machine: Some(callee),
                            });
                            if !queued[callee_pos] {
                                queued[callee_pos] = true;
                                queue.push(callee);
                            }
                        }
                    }
                    for (edge, actions) in block.terminator.cleanup_rosters() {
                        for (ordinal, action) in actions.iter().enumerate() {
                            if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                                action
                            {
                                let callee = cleanup.cleanup_machine;
                                let callee_pos = direct_machine_position(&machines, callee)?;
                                if need_services {
                                    callers.record(machine_pos, callee_pos);
                                }
                                if is_reachable {
                                    let ordinal = u32::try_from(ordinal).ok()?;
                                    invocations.push(DirectReachedInvocation {
                                        caller: machine_id,
                                        site: terminal_semantics::callable_values::CallableInvocationSite::CleanupAction {
                                            edge,
                                            action_ordinal: ordinal,
                                        },
                                        boundary: None,
                                        selected_machine: Some(callee),
                                    });
                                    if !queued[callee_pos] {
                                        queued[callee_pos] = true;
                                        queue.push(callee);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if new_batch.is_empty() {
                break;
            }
            let batch_scalars = graph.scalar_evaluation_roots(&new_batch, target).ok()?;
            if batch_scalars.is_empty() {
                break;
            }
            let mut added_root = false;
            scalar_hits.clear();
            collect_scalar_requesters(
                graph,
                &new_batch,
                Some(batch_scalars),
                target,
                &mut scalar_hits,
            )
            .ok()?;
            for (requester, scalars) in scalar_hits.drain(..) {
                for scalar in scalars {
                    record_call(
                        &mut calls,
                        Callable::Machine(requester),
                        scalar,
                        std::iter::empty(),
                    );
                    match scalar {
                        Callable::Machine(machine) => {
                            let machine_position = direct_machine_position(&machines, machine)?;
                            if !root_seen[machine_position] {
                                root_seen[machine_position] = true;
                                added_root = true;
                                if !queued[machine_position] {
                                    queued[machine_position] = true;
                                    queue.push(machine);
                                }
                            }
                        }
                        Callable::Boundary(boundary) => {
                            if let Some(body) = lookup_implementation(
                                implementations,
                                implementations_sorted,
                                boundary,
                            ) {
                                let machine_position =
                                    direct_machine_position(&machines, body.machine)?;
                                if !root_seen[machine_position] {
                                    root_seen[machine_position] = true;
                                    added_root = true;
                                    if !queued[machine_position] {
                                        queued[machine_position] = true;
                                        queue.push(body.machine);
                                    }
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
            if !added_root {
                break;
            }
        }
        entry_results.push((calls, invocations));
    }

    callers.propagate_bitsets(&mut bitsets, word_count);
    let mut row_offsets = Vec::new();
    let mut row_services = Vec::new();
    if word_count > 0 {
        let mut total_services = 0usize;
        for row in bitsets.chunks_exact(word_count) {
            total_services += row
                .iter()
                .map(|word| word.count_ones() as usize)
                .sum::<usize>();
        }
        if total_services > 0 {
            row_offsets.reserve_exact(machines.len() + 1);
            row_services.reserve_exact(total_services);
            row_offsets.push(0);
            for row in bitsets.chunks_exact(word_count) {
                for (word_index, mut word) in row.iter().copied().enumerate() {
                    while word != 0 {
                        let bit = word.trailing_zeros() as usize;
                        word &= word - 1;
                        row_services.push(module.interfaces.services[word_index * 64 + bit].id);
                    }
                }
                row_offsets.push(row_services.len());
            }
        }
    }
    Some((
        entry_results,
        DirectBodyServices {
            machines,
            row_offsets,
            row_services,
        },
    ))
}

pub fn check_provider_reach(
    provider_reach: &super::logical_reach::ProviderReach<'_>,
    entry: Callable,
    implementations: &[CallableBoundaryImplementation],
    target: Option<&str>,
    source: SourceReach<'_>,
    findings: Findings,
) -> Result<Vec<AdmittedUnsafeCall>, Vec<Diagnostic>> {
    check_provider_reach_roots(
        provider_reach,
        &[entry],
        implementations,
        target,
        source,
        findings,
    )
}

pub fn check_provider_reach_roots(
    provider_reach: &super::logical_reach::ProviderReach<'_>,
    entries: &[Callable],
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
    if entries.is_empty() {
        return Ok(admitted_paths);
    }
    let check_unsafe = !unsafe_services.is_empty()
        || module.machines.iter().any(|machine| {
            machine.operations().any(|operation| {
                matches!(
                    operation.kind,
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
    // The call graph, the reached invocations, and the body service rows all
    // read one copy of the module's callable values across every entry root.
    let analyses = provider_reach.analyses().map_err(error)?;
    let graph = analyses
        .calls()
        .with_boundary_calls(
            implementations
                .iter()
                .map(|row| (row.boundary, row.machine)),
        )
        .map_err(error)?;
    let accessor_boundaries = collect_generated_accessor_boundaries(module);
    let direct_fast = try_direct_collect_reach_and_services(
        module,
        &graph,
        entries,
        implementations,
        implementations_sorted,
        target,
    );
    let (program, mut direct_entries, derived) = match direct_fast {
        Some((entry_results, direct_derived)) => (
            None,
            Some(entry_results.into_iter()),
            BodyServiceSource::Direct(direct_derived),
        ),
        None => {
            let program = analyses
                .bound_callable_values(implementations)
                .map_err(error)?;
            let derived = terminal_semantics::body_services::body_service_reaches_in(
                analyses,
                implementations,
            )
            .map_err(error)?;
            (Some(program), None, BodyServiceSource::Full(derived))
        }
    };
    let scope_headers = ScopeHeaderIndex::build(&module.scalars.scalar_applications.proof_scope);
    let mut headers = CallableHeaders::new();
    let mut registered: RegisteredAliases<'_> = Vec::new();
    let mut policy_packages: Vec<semantic_vocabulary::PackageKeyIdentity> = Vec::new();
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
            .map(|edge| ((edge.requester, edge.package), edge.alias.as_ref()))
            .collect();
        if raw_registered.len() > 1 {
            if !raw_registered.is_sorted() {
                raw_registered.sort_unstable();
            }
            raw_registered.dedup();
        }
        for (key, alias) in raw_registered {
            if let Some((_, aliases)) = registered
                .last_mut()
                .filter(|(registered_key, _)| *registered_key == key)
            {
                aliases.push(alias);
            } else {
                registered.push((key, vec![alias]));
            }
        }
        policy_packages = policy.edges.iter().map(|edge| edge.package).collect();
        if policy_packages.len() > 1 {
            policy_packages.sort_unstable();
            policy_packages.dedup();
        }
    }
    struct CallableServiceInfo<'m> {
        published: &'m [semantic_vocabulary::ServiceId],
        body: &'m [semantic_vocabulary::ServiceId],
        intrinsic: Vec<(semantic_vocabulary::ServiceId, &'static str)>,
        has_any_service: bool,
        has_audit_trigger: bool,
    }
    struct CallableServiceTable<'m> {
        machines: Vec<Option<CallableServiceInfo<'m>>>,
        boundaries: Vec<Option<CallableServiceInfo<'m>>>,
    }
    impl<'m> CallableServiceTable<'m> {
        fn new() -> Self {
            Self {
                machines: Vec::new(),
                boundaries: Vec::new(),
            }
        }
        fn get_or_compute(
            &mut self,
            callable: Callable,
            module: &'m TerminalModule,
            derived: &'m BodyServiceSource,
            implementations: &[CallableBoundaryImplementation],
            implementations_sorted: bool,
            atom_services: &[(UnsafeAtom, semantic_vocabulary::ServiceId)],
            unsafe_services: &UnsafeServices,
        ) -> Result<&CallableServiceInfo<'m>, Vec<Diagnostic>> {
            let (table, index) = match callable {
                Callable::Machine(id) => (&mut self.machines, id.get() as usize),
                Callable::Boundary(id) => (&mut self.boundaries, id.get() as usize),
            };
            if index >= table.len() {
                table.resize_with(index + 1, || None);
            }
            if table[index].is_none() {
                let (published, body, current_machine): (&'m [_], &'m [_], Option<_>) =
                    match callable {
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
                                && lookup_implementation(
                                    implementations,
                                    implementations_sorted,
                                    id,
                                )
                                .is_some()
                            {
                                (&[], &[], None)
                            } else {
                                (&boundary.published_service_ceiling, &[], None)
                            }
                        }
                    };
                let mut intrinsic = Vec::new();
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
                let has_audit_trigger = !intrinsic.is_empty()
                    || matches!(callable, Callable::Boundary(_))
                        && published.iter().any(|service| {
                            unsafe_services.get(*service).copied().flatten().is_some()
                        });
                let has_any_service =
                    !intrinsic.is_empty() || !published.is_empty() || !body.is_empty();
                table[index] = Some(CallableServiceInfo {
                    published,
                    body,
                    intrinsic,
                    has_any_service,
                    has_audit_trigger,
                });
            }
            Ok(table[index].as_ref().expect("populated service info"))
        }
    }
    let mut service_meta: Vec<Option<(&str, Option<UnsafeAtom>)>> = Vec::new();
    for declaration in &module.interfaces.services {
        let index = declaration.id.get() as usize;
        if index >= service_meta.len() {
            service_meta.resize(index + 1, None);
        }
        if let Some(atom) = module.identities.text(declaration.identity) {
            let required = unsafe_services
                .get(declaration.id)
                .and_then(Option::as_ref)
                .copied();
            service_meta[index] = Some((atom, required));
        }
    }
    let mut service_table = CallableServiceTable::new();
    let atom_services: Vec<(UnsafeAtom, semantic_vocabulary::ServiceId)> = if check_unsafe {
        unsafe_services
            .iter()
            .filter_map(|(service, value)| value.map(|atom| (atom, service)))
            .collect()
    } else {
        Vec::new()
    };
    let mut pending = VecDeque::new();
    let mut root_paths = Predecessors::new();
    let mut paths = Predecessors::new();
    let mut reached_nodes = Vec::new();
    let mut scalar_hits = Vec::new();

    for &entry in entries {
        let mut calls = if let Some(iter) = direct_entries.as_mut() {
            let (calls, direct_invocations) = iter.next().expect("one direct reach row per entry");
            let mut calls = calls;
            for row in direct_invocations {
                let caller = Callable::Machine(row.caller);
                let site = imported_calls.get(&(row.caller, row.site));
                let source = if let Some(id) = row.boundary {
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
                if let Some(machine) = row.selected_machine {
                    let target = Callable::Machine(machine);
                    if source == caller && site.is_none() {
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
            calls
        } else {
            let program = program
                .as_ref()
                .expect("bound callable values prepared for fallback path");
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
            let mut calls = CallGraph::new();
            if entry != Callable::Machine(root) {
                record_call(
                    &mut calls,
                    entry,
                    Callable::Machine(root),
                    std::iter::empty(),
                );
            }
            let mut roots = vec![root];
            let mut root_seen = SeenMachineSet::default();
            root_seen.insert(root);
            let mut traversed = SeenMachineSet::default();
            let reached = loop {
                let reached = reachable_callable_invocations(program, roots.iter().copied())
                    .map_err(error)?;
                let new = reached
                    .reached_machines
                    .iter()
                    .copied()
                    .filter(|&machine| traversed.insert(machine))
                    .collect::<Vec<_>>();
                if new.is_empty() {
                    break reached;
                }
                let batch_scalars = graph.scalar_evaluation_roots(&new, target).map_err(error)?;
                if batch_scalars.is_empty() {
                    break reached;
                }
                let prior = roots.len();
                scalar_hits.clear();
                collect_scalar_requesters(
                    &graph,
                    &new,
                    Some(batch_scalars),
                    target,
                    &mut scalar_hits,
                )?;
                for (requester, scalars) in scalar_hits.drain(..) {
                    for scalar in scalars {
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
                                if let Some(body) = lookup_implementation(
                                    implementations,
                                    implementations_sorted,
                                    boundary,
                                ) {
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
            for row in reached.invocations {
                let caller = Callable::Machine(row.caller);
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
            calls
        };
        calls.finalize();
        let graph_callables = calls.iter().flat_map(|(caller, targets)| {
            std::iter::once(caller).chain(targets.iter().map(|&(callee, _)| callee))
        });
        for callable in std::iter::once(entry).chain(graph_callables) {
            if !headers.contains(callable) {
                let header = scope_headers
                    .header(callable)
                    .ok_or_else(|| error("dependency reach lost a callable's checked package"))?;
                headers.insert(callable, header);
            }
        }
        let cross_index =
            CrossPackageEdgeIndex::build(&calls, &headers, &policy_packages, &registered);
        let entry_package = headers.get(entry).package;
        root_paths.clear();
        if check_unsafe {
            pending.clear();
            root_paths.upsert(entry, Via::Import(None));
            pending.push_back(entry);
            complete_paths_into(&calls, &mut root_paths, &mut pending, &mut reached_nodes);
        }
        let gates = std::iter::once(None)
            .filter(|_| check_unsafe)
            .chain(policy.edges.iter().map(Some));
        for gate in gates {
            pending.clear();
            if let Some(edge) = gate {
                if entry_package == Some(edge.package) {
                    paths.upsert(entry, Via::Import(None));
                    pending.push_back(entry);
                }
                if let Some(range) = cross_index.range_for(edge.package) {
                    for cross in &cross_index.edges[range] {
                        if cross.owner.is_none()
                            && matches!(cross.requester, Callable::Boundary(_))
                            && edge.requester.is_some()
                            && !cross_index
                                .boundary_invoked_by_requester(cross.requester, edge.requester)
                        {
                            continue;
                        }
                        if let Some(slot) = cross.registered_slot {
                            let aliases = &registered[slot].1;
                            let mut selected = false;
                            let exact = cross.uses.iter().all(|origin| {
                                let Some(alias) =
                                    origin.exact_alias(cross.owner, edge.package, aliases)
                                else {
                                    return false;
                                };
                                selected |= alias == edge.alias.as_ref();
                                true
                            });
                            if exact && (cross.owner != edge.requester || !selected) {
                                continue;
                            }
                        }
                        if paths.insert_if_vacant(cross.callee, Via::Import(Some(cross.requester)))
                        {
                            pending.push_back(cross.callee);
                        }
                    }
                }
                if pending.is_empty() {
                    continue;
                }
            } else {
                paths.upsert(entry, Via::Import(None));
                pending.push_back(entry);
            }
            complete_paths_into(&calls, &mut paths, &mut pending, &mut reached_nodes);
            let mut refusal: Option<UnmetService<'_>> = None;
            let product = gate.map(|edge| edge.package).or(policy.root);
            let enabled_unsafe = policy.enabled_unsafe_for(product);
            let audit_mode = matches!(findings, Findings::PackageAudit);
            'find_origin: for current in reached_nodes.iter().copied().rev() {
                let info = service_table.get_or_compute(
                    current,
                    module,
                    &derived,
                    implementations,
                    implementations_sorted,
                    &atom_services,
                    unsafe_services,
                )?;
                if !info.has_any_service {
                    continue;
                }
                if audit_mode && info.has_audit_trigger {
                    admitted_paths.push(AdmittedUnsafeCall {
                        dependency: gate.map(|edge| AdmittingDependency {
                            requester: edge.requester,
                            target: edge.package,
                            alias: edge.alias.as_ref().into(),
                        }),
                        calls: call_path(&paths, &root_paths, current),
                    });
                }
                let services = info
                    .intrinsic
                    .iter()
                    .map(|(id, _)| id)
                    .chain(info.published.iter())
                    .chain(info.body.iter());
                for &service in services {
                    let (atom, required) = service_meta
                        .get(service.get() as usize)
                        .and_then(|entry| *entry)
                        .ok_or_else(|| error("dependency reach lost an exact service identity"))?;
                    let withheld_by_product =
                        required.is_some_and(|atom_req| !enabled_unsafe.contains(atom_req));
                    let withheld_by_edge = gate.filter(|edge| !edge.max_reach.admits(atom));
                    if !withheld_by_product && withheld_by_edge.is_none() {
                        continue;
                    }
                    let failure = UnmetService {
                        callable: current,
                        service: atom,
                        required,
                        intrinsic: info
                            .intrinsic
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
                        Some(edge) => {
                            format!("Build of dependency `{}` did not enable", edge.alias)
                        }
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
                let edge =
                    gate.ok_or_else(|| error("a service ceiling requires a dependency edge"))?;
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
            paths.clear_reached(&reached_nodes);
        }
    }
    Ok(admitted_paths)
}

#[cfg(test)]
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
            compiler_evaluation: Err("".into()),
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
            alias: "alpha".into(),
        };
        let origin_b = DependencyCallOrigin {
            package: pkg_a,
            alias: "beta".into(),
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
