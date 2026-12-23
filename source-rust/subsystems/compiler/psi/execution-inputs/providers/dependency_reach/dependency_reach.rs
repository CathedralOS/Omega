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
    // The call graph, the reached invocations, and the body service rows all
    // read one copy of the module's callable values across every entry root.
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
    let program = analyses
        .bound_callable_values(implementations)
        .map_err(error)?;
    let accessor_boundaries = collect_generated_accessor_boundaries(module);
    let derived =
        terminal_semantics::body_services::body_service_reaches_in(analyses, implementations)
            .map_err(error)?;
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
            derived: &'m terminal_semantics::body_services::BodyServiceReaches,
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
            let reached =
                reachable_callable_invocations(&program, roots.iter().copied()).map_err(error)?;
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
            collect_scalar_requesters(&graph, &new, Some(batch_scalars), target, &mut scalar_hits)?;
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
                                selected |= alias == edge.alias;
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
                            alias: edge.alias.clone(),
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
