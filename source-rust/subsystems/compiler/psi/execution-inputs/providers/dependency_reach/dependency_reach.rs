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
use terminal_semantics::descriptor_results::{FlatIdSet, FlatIdSlices};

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

/// Direct-indexed dense storage partitioned by `Callable` kind (`0 = Machine`, `1 = Boundary`).
struct CallableSlots<T> {
    by_kind: [Vec<T>; 2],
}

impl<T> CallableSlots<T> {
    const fn new() -> Self {
        Self {
            by_kind: [Vec::new(), Vec::new()],
        }
    }

    #[inline]
    fn key(callable: Callable) -> (usize, usize) {
        match callable {
            Callable::Machine(id) => (0, id.get() as usize),
            Callable::Boundary(id) => (1, id.get() as usize),
        }
    }

    #[inline]
    fn get(&self, callable: Callable) -> Option<&T> {
        let (kind, index) = Self::key(callable);
        self.by_kind[kind].get(index)
    }

    #[inline]
    fn get_or_grow(&mut self, callable: Callable, default: impl FnMut() -> T) -> &mut T {
        let (kind, index) = Self::key(callable);
        let table = &mut self.by_kind[kind];
        if index >= table.len() {
            table.resize_with(index + 1, default);
        }
        &mut table[index]
    }
}

pub(super) struct CallableHeaders<'a>(CallableSlots<Option<&'a ProofCallableHeader>>);

impl<'a> CallableHeaders<'a> {
    fn new() -> Self {
        Self(CallableSlots::new())
    }

    fn contains(&self, callable: Callable) -> bool {
        self.0.get(callable).is_some_and(Option::is_some)
    }

    fn insert(&mut self, callable: Callable, header: &'a ProofCallableHeader) {
        *self.0.get_or_grow(callable, || None) = Some(header);
    }

    pub(super) fn get(&self, callable: Callable) -> &'a ProofCallableHeader {
        self.0
            .get(callable)
            .and_then(Option::as_ref)
            .copied()
            .expect("callable has a resolved proof header")
    }
}

/// Dense bitset + flat sorted overflow set for `MachineId` membership.
/// IDs `< 65_536` use a packed `Vec<u64>` bitset with zero hashing; sparse
/// IDs `>= 65_536` spill into `FlatIdSet<u64>`.
#[derive(Default)]
struct SeenMachineSet {
    dense_words: Vec<u64>, // Bitset for `MachineId::get() < MAX_DENSE_WORDS * 64` (65,536).
    overflow_ids: FlatIdSet<u64>,
}

impl SeenMachineSet {
    const MAX_DENSE_WORDS: usize = 1024;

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
            self.overflow_ids.insert(raw_id)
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
    finalized: CallableSlots<CallTargets<'source>>, // Finalized sorted/grouped callees per caller.
    pending: CallableSlots<PendingCallEdges<'source>>, // Unsorted O(1) append buffers drained by `finalize()`.
}

impl<'source> CallGraph<'source> {
    #[cfg(test)]
    fn new() -> Self {
        Self::with_capacity(0, 0)
    }

    fn with_capacity(machine_count: usize, boundary_count: usize) -> Self {
        Self {
            finalized: CallableSlots {
                by_kind: [
                    Vec::with_capacity(machine_count + 1),
                    Vec::with_capacity(boundary_count + 1),
                ],
            },
            pending: CallableSlots {
                by_kind: [
                    Vec::with_capacity(machine_count + 1),
                    Vec::with_capacity(boundary_count + 1),
                ],
            },
        }
    }

    fn pending_for_caller(&mut self, caller: Callable) -> &mut PendingCallEdges<'source> {
        self.pending.get_or_grow(caller, Vec::new)
    }

    fn finalize_bucket(
        pending_bucket: &mut [PendingCallEdges<'source>],
        finalized_bucket: &mut Vec<CallTargets<'source>>,
    ) {
        if pending_bucket.len() > finalized_bucket.len() {
            finalized_bucket.resize_with(pending_bucket.len(), Vec::new);
        }
        for (pending, targets) in pending_bucket.iter_mut().zip(finalized_bucket) {
            if pending.is_empty() {
                continue;
            }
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
        for kind in 0..2 {
            Self::finalize_bucket(
                &mut self.pending.by_kind[kind],
                &mut self.finalized.by_kind[kind],
            );
        }
    }

    pub(super) fn targets(
        &self,
        caller: Callable,
    ) -> Option<&[(Callable, Vec<CallOrigin<'source>>)]> {
        let slice = self.finalized.get(caller)?;
        (!slice.is_empty()).then_some(slice.as_slice())
    }

    fn iter(&self) -> impl Iterator<Item = (Callable, &[(Callable, Vec<CallOrigin<'source>>)])> {
        let machines =
            self.finalized.by_kind[0]
                .iter()
                .enumerate()
                .filter_map(|(raw_index, targets)| {
                    if targets.is_empty() {
                        return None;
                    }
                    let id = semantic_vocabulary::MachineId::new(raw_index as u64)?;
                    Some((Callable::Machine(id), targets.as_slice()))
                });
        let boundaries =
            self.finalized.by_kind[1]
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

fn record_direct_invocations<'source>(
    mut calls: CallGraph<'source>,
    direct_invocations: Vec<DirectReachedInvocation>,
    imported_calls: &'source DependencyCallOrigins,
    accessor_boundaries: &[semantic_vocabulary::BoundaryMachineId],
) -> CallGraph<'source> {
    for row in direct_invocations {
        let caller = Callable::Machine(row.caller);
        let direct = row.boundary.is_some() || row.is_direct_declaration;
        let site = direct
            .then(|| imported_calls.get(&(row.caller, row.site)))
            .flatten();
        let source = if let Some(id) = row.boundary {
            if contains_sorted_boundary(accessor_boundaries, id) {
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

/// Dense O(1) lookup from `Callable` directly to `&ProofCallableHeader`,
/// resolving `ProofDeclarationId` once during construction to avoid retaining
/// intermediate declaration tables or performing two-stage lookups.
struct ScopeHeaderIndex<'a> {
    dense: CallableSlots<Option<&'a ProofCallableHeader>>,
    sparse: Vec<(Callable, &'a ProofCallableHeader)>,
}

impl<'a> ScopeHeaderIndex<'a> {
    const MAX_DENSE_INDEX: usize = 262_144;

    fn build(scope: &'a terminal_psi::ProofApplicationScope) -> Self {
        let mut declaration_headers: Vec<Option<&'a ProofCallableHeader>> = Vec::new();
        let mut sparse_headers: Vec<(terminal_psi::ProofDeclarationId, &'a ProofCallableHeader)> =
            Vec::new();
        for (_, header) in scope.callable_headers.iter() {
            let decl = header.declaration;
            let raw_index = decl.0 as usize;
            if raw_index < Self::MAX_DENSE_INDEX {
                if raw_index >= declaration_headers.len() {
                    declaration_headers.resize(raw_index + 1, None);
                }
                if declaration_headers[raw_index].is_none() {
                    declaration_headers[raw_index] = Some(header);
                }
            } else {
                sparse_headers.push((decl, header));
            }
        }
        if sparse_headers.len() > 1 {
            sparse_headers.sort_by_key(|&(decl, _)| decl);
            sparse_headers.dedup_by_key(|entry| entry.0);
        }
        let lookup_header =
            |decl: terminal_psi::ProofDeclarationId| -> Option<&'a ProofCallableHeader> {
                let raw_decl = decl.0 as usize;
                if raw_decl < Self::MAX_DENSE_INDEX {
                    declaration_headers.get(raw_decl).copied().flatten()
                } else {
                    sparse_headers
                        .binary_search_by_key(&decl, |&(candidate, _)| candidate)
                        .ok()
                        .map(|position| sparse_headers[position].1)
                }
            };

        let mut dense: CallableSlots<Option<&'a ProofCallableHeader>> = CallableSlots::new();
        let mut sparse_seen: Vec<(Callable, Option<&'a ProofCallableHeader>)> = Vec::new();
        for row in scope.callables.storage_slice() {
            let terminal_psi::ProofCallableAssociation::Callable {
                declaration,
                callable,
            } = *row
            else {
                continue;
            };
            let (kind, raw_index) = CallableSlots::<Option<&'a ProofCallableHeader>>::key(callable);
            if raw_index < Self::MAX_DENSE_INDEX {
                let table = &mut dense.by_kind[kind];
                if raw_index >= table.len() {
                    table.resize(raw_index + 1, None);
                }
                if table[raw_index].is_none() {
                    table[raw_index] = lookup_header(declaration);
                }
            } else {
                sparse_seen.push((callable, lookup_header(declaration)));
            }
        }
        if sparse_seen.len() > 1 {
            sparse_seen.sort_by_key(|&(callable, _)| callable);
            sparse_seen.dedup_by_key(|entry| entry.0);
        }
        let sparse = sparse_seen
            .into_iter()
            .filter_map(|(callable, header)| header.map(|resolved| (callable, resolved)))
            .collect();

        Self { dense, sparse }
    }

    fn header(&self, callable: Callable) -> Option<&'a ProofCallableHeader> {
        let (_, raw_index) = CallableSlots::<Option<&'a ProofCallableHeader>>::key(callable);
        if raw_index < Self::MAX_DENSE_INDEX {
            self.dense.get(callable).copied().flatten()
        } else {
            self.sparse
                .binary_search_by_key(&callable, |&(candidate, _)| candidate)
                .ok()
                .map(|position| self.sparse[position].1)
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

#[derive(Clone, Copy)]
struct BoundaryCallerSummary {
    boundary: Callable,
    has_caller: bool,
    has_unowned_caller: bool,
}

struct CrossPackageEdgeIndex<'graph> {
    edges: Vec<CrossPackageEdge<'graph>>, // Sorted stably by `edge.package`.
    boundary_callers: Vec<BoundaryCallerSummary>,
    boundary_owners: FlatIdSlices<Callable, semantic_vocabulary::PackageKeyIdentity>,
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

        let mut boundary_callers = Vec::new();
        let mut boundary_owners = FlatIdSlices::new();
        if !unowned_boundary_requesters.is_empty() {
            unowned_boundary_requesters.sort_unstable();
            unowned_boundary_requesters.dedup();
            boundary_callers = unowned_boundary_requesters
                .into_iter()
                .map(|boundary| BoundaryCallerSummary {
                    boundary,
                    has_caller: false,
                    has_unowned_caller: false,
                })
                .collect();
            let mut raw_owners: Vec<(Callable, semantic_vocabulary::PackageKeyIdentity)> =
                Vec::new();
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
                                Some(package) => raw_owners.push((summary.boundary, package)),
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
                                Some(package) => raw_owners.push((summary.boundary, package)),
                            }
                        }
                    }
                }
            }
            if !raw_owners.is_empty() {
                if raw_owners.len() > 1 {
                    raw_owners.sort_unstable();
                    raw_owners.dedup();
                }
                for group in raw_owners.chunk_by(|left, right| left.0 == right.0) {
                    boundary_owners.insert(group[0].0, group.iter().map(|&(_, pkg)| pkg));
                }
            }
        }

        Self {
            edges,
            boundary_callers,
            boundary_owners,
        }
    }

    fn range_for(
        &self,
        package: semantic_vocabulary::PackageKeyIdentity,
    ) -> Option<std::ops::Range<usize>> {
        let start = self.edges.partition_point(|edge| edge.package < package);
        if self.edges.get(start)?.package != package {
            return None;
        }
        let end = start + self.edges[start..].partition_point(|edge| edge.package == package);
        Some(start..end)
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
            || self
                .boundary_owners
                .get(&boundary)
                .is_some_and(|owners| owners.binary_search(&req_package).is_ok())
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

struct DirectBodyServices {
    scanned: Box<[bool]>,
    // Only modules with gaps need a translation from machine ID to scan position.
    sparse_ids: Option<Box<[semantic_vocabulary::MachineId]>>,
    has_native_authorities: bool,
    rows: FlatIdSlices<semantic_vocabulary::MachineId, semantic_vocabulary::ServiceId>,
    authorities:
        FlatIdSlices<semantic_vocabulary::MachineId, (&'static str, &'static [UnsafeAtom])>,
}

impl DirectBodyServices {
    fn was_scanned(&self, machine: semantic_vocabulary::MachineId) -> bool {
        let position = match &self.sparse_ids {
            Some(ids) => ids.binary_search(&machine).ok(),
            None => usize::try_from(machine.get())
                .ok()
                .and_then(|id| id.checked_sub(1)),
        };
        position
            .and_then(|index| self.scanned.get(index))
            .copied()
            .unwrap_or(false)
    }

    fn get(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Result<&[semantic_vocabulary::ServiceId], &'static str> {
        self.was_scanned(machine)
            .then(|| self.rows.get(&machine).unwrap_or_default())
            .ok_or("body service summary has no such machine")
    }

    fn native_authorities(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Option<&[(&'static str, &'static [UnsafeAtom])]> {
        self.was_scanned(machine)
            .then(|| self.authorities.get(&machine).unwrap_or_default())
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

    fn precomputed_native_authorities(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Option<&[(&'static str, &'static [UnsafeAtom])]> {
        match self {
            Self::Full(_) => None,
            Self::Direct(direct) => direct.native_authorities(machine),
        }
    }
}

struct DirectReachedInvocation {
    caller: semantic_vocabulary::MachineId,
    site: terminal_semantics::callable_values::CallableInvocationSite,
    boundary: Option<semantic_vocabulary::BoundaryMachineId>,
    selected_machine: Option<semantic_vocabulary::MachineId>,
    is_direct_declaration: bool,
}

struct CachedScalarRoots<'a> {
    checked_roots: &'a [semantic_vocabulary::MachineId],
    scalar_roots: &'a [Callable],
}

/// Fast direct-edge reachability + service-reach computation for
/// `check_provider_reach_roots`, backed by the shared `DirectModuleCache` on
/// `ProviderReach` (reusing machines already scanned by `logical_reach::close`
/// and precomputing per-machine native-borrow authorities during the exact same
/// scan so `CallableServiceTable::get_or_compute` never rescans machine bodies).
fn try_direct_collect_reach_and_services<'a>(
    provider_reach: &super::logical_reach::ProviderReach<'_>,
    graph: Option<&terminal_semantics::synchronous_calls::SynchronousCallGraph<'_>>,
    cached_scalars: Option<CachedScalarRoots<'_>>,
    entries: &[Callable],
    implementations: &[CallableBoundaryImplementation],
    implementations_sorted: bool,
    target: Option<&str>,
) -> Option<(
    Vec<(CallGraph<'a>, Vec<DirectReachedInvocation>)>,
    DirectBodyServices,
)> {
    let module = provider_reach.module();
    let mut installed: Vec<(semantic_vocabulary::BoundaryMachineId, usize)> =
        Vec::with_capacity(implementations.len());
    for row in implementations {
        let _ = crate::direct_reach::boundary_position_in(
            &module.interfaces.boundary_machines,
            row.boundary,
        )?;
        let machine_pos = crate::direct_reach::machine_position_in(&module.machines, row.machine)?;
        installed.push((row.boundary, machine_pos));
    }
    if installed.len() > 1 {
        if !installed.is_sorted_by_key(|(boundary_id, _)| *boundary_id) {
            installed.sort_unstable_by_key(|(boundary_id, _)| *boundary_id);
        }
        if installed.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return None;
        }
    }
    let lookup_installed_pos = |id: semantic_vocabulary::BoundaryMachineId| -> Option<usize> {
        installed
            .binary_search_by_key(&id, |(boundary_id, _)| *boundary_id)
            .ok()
            .map(|entry_index| installed[entry_index].1)
    };
    let has_scalar_apps = !module.scalars.scalar_applications.declarations().is_empty();
    if has_scalar_apps && graph.is_none() {
        return None;
    }

    provider_reach.with_direct_cache(|cache| {
        let machine_count = module.machines.len();
        let word_count = cache.service_word_count();
        let mut bitsets = vec![0u64; machine_count * word_count];
        let mut callers = terminal_semantics::body_services::ServiceCallers::new(machine_count);
        let mut service_scanned = vec![false; machine_count];
        let mut service_only_callees = Vec::new();
        let mut entry_results: Vec<(CallGraph<'a>, Vec<DirectReachedInvocation>)> =
            Vec::with_capacity(entries.len());
        let mut scalar_hits: Vec<(semantic_vocabulary::MachineId, Vec<Callable>)> = Vec::new();
        let mut propagation = crate::direct_reach::DirectCallablePropagation::default();
        let mut resolved_targets: Vec<(semantic_vocabulary::MachineId, usize)> = Vec::new();
        let mut emitted_call_machine_targets: Vec<(
            usize,
            usize,
            semantic_vocabulary::MachineId,
        )> = Vec::new();

        for &entry in entries {
            let root = match entry {
                Callable::Machine(id) => id,
                Callable::Boundary(id) => {
                    lookup_implementation(implementations, implementations_sorted, id)?.machine
                }
            };
            let mut calls = CallGraph::with_capacity(module.machines.len(), module.interfaces.boundary_machines.len());
            if entry != Callable::Machine(root) {
                record_call(
                    &mut calls,
                    entry,
                    Callable::Machine(root),
                    std::iter::empty(),
                );
            }
            let mut invocations: Vec<DirectReachedInvocation> = Vec::new();
            let mut traversed = vec![false; machine_count];
            let mut queued = vec![false; machine_count];
            let mut root_seen = vec![false; machine_count];
            let mut queue: Vec<usize> = Vec::new();
            let root_pos = crate::direct_reach::machine_position_in(&module.machines, root)?;
            root_seen[root_pos] = true;
            queued[root_pos] = true;
            queue.push(root_pos);
            let mut cursor = 0usize;
            let mut new_batch: Vec<semantic_vocabulary::MachineId> = Vec::new();
            propagation.clear(machine_count);
            emitted_call_machine_targets.clear();

            loop {
                new_batch.clear();
                loop {
                    while cursor < queue.len() {
                        let machine_pos = queue[cursor];
                        cursor += 1;
                        if traversed[machine_pos] {
                            continue;
                        }
                        traversed[machine_pos] = true;
                        let machine_id = module.machines[machine_pos].id;
                        new_batch.push(machine_id);
                        cache.ensure_machine(module, machine_pos)?;
                        let row = cache.row_if_ready(machine_pos)?;
                        let need_services = !service_scanned[machine_pos];
                        if need_services {
                            service_scanned[machine_pos] = true;
                            if word_count > 0 {
                                let row_start = machine_pos * word_count;
                                bitsets[row_start..row_start + word_count]
                                    .copy_from_slice(&row.local_service_bits);
                            }
                        }
                        for call in &row.machine_calls {
                            if need_services {
                                callers.record(machine_pos, call.callee_pos);
                                if !call.reachable {
                                    service_only_callees.push(call.callee_pos);
                                }
                            }
                            if !call.reachable {
                                continue;
                            }
                            let callee_id = module.machines[call.callee_pos].id;
                            invocations.push(DirectReachedInvocation {
                                caller: machine_id,
                                site: call.site,
                                boundary: None,
                                selected_machine: Some(callee_id),
                                is_direct_declaration: true,
                            });
                            if !queued[call.callee_pos] {
                                queued[call.callee_pos] = true;
                                queue.push(call.callee_pos);
                            }
                            if propagation.propagate_bindings(
                                machine_pos,
                                call.callee_pos,
                                &call.callable_args,
                            ) && traversed[call.callee_pos]
                            {
                                propagation.mark_dirty(call.callee_pos);
                            }
                        }
                        let row_start = machine_pos * word_count;
                        for call in &row.boundary_calls {
                            let boundary = &module.interfaces.boundary_machines[call.boundary_slot];
                            let installed_pos = lookup_installed_pos(call.boundary_id);
                            if need_services {
                                if boundary.service_reach_is_installation_bound
                                    && let Some(target_pos) = installed_pos
                                {
                                    callers.record(machine_pos, target_pos);
                                    if !call.reachable {
                                        service_only_callees.push(target_pos);
                                    }
                                } else if word_count > 0 {
                                    for &service in &boundary.published_service_ceiling {
                                        let slot = cache.service_position(service)?;
                                        bitsets[row_start + slot / 64] |= 1u64 << (slot % 64);
                                    }
                                }
                            }
                            if !call.reachable {
                                continue;
                            }
                            let installed_machine =
                                installed_pos.map(|pos| module.machines[pos].id);
                            invocations.push(DirectReachedInvocation {
                                caller: machine_id,
                                site: call.site,
                                boundary: Some(call.boundary_id),
                                selected_machine: installed_machine,
                                is_direct_declaration: true,
                            });
                            if let Some(target_pos) = installed_pos {
                                if !queued[target_pos] {
                                    queued[target_pos] = true;
                                    queue.push(target_pos);
                                }
                                if propagation.propagate_bindings(
                                    machine_pos,
                                    target_pos,
                                    &call.callable_args,
                                ) && traversed[target_pos]
                                {
                                    propagation.mark_dirty(target_pos);
                                }
                            }
                        }
                        for (site_index, site) in row.call_machines.iter().enumerate() {
                            propagation.resolve_call_machine_targets(
                                module,
                                machine_pos,
                                site,
                                &mut resolved_targets,
                            )?;
                            for &(target_id, target_pos) in &resolved_targets {
                                let key = (machine_pos, site_index, target_id);
                                if !emitted_call_machine_targets.contains(&key) {
                                    emitted_call_machine_targets.push(key);
                                    invocations.push(DirectReachedInvocation {
                                        caller: machine_id,
                                        site: terminal_semantics::callable_values::CallableInvocationSite::Invocation(
                                            semantic_vocabulary::InvocationSite::Operation(
                                                site.operation_id,
                                            ),
                                        ),
                                        boundary: None,
                                        selected_machine: Some(target_id),
                                        is_direct_declaration: false,
                                    });
                                }
                                if !queued[target_pos] {
                                    queued[target_pos] = true;
                                    queue.push(target_pos);
                                }
                                if propagation.propagate_bindings(
                                    machine_pos,
                                    target_pos,
                                    &site.callable_args,
                                ) && traversed[target_pos]
                                {
                                    propagation.mark_dirty(target_pos);
                                }
                            }
                        }
                    }
                    let Some(dirty_pos) = propagation.pop_dirty() else {
                        break;
                    };
                    let dirty_id = module.machines[dirty_pos].id;
                    let row = cache.row_if_ready(dirty_pos)?;
                    for call in &row.machine_calls {
                        if !call.reachable || call.callable_args.is_empty() {
                            continue;
                        }
                        if propagation.propagate_bindings(
                            dirty_pos,
                            call.callee_pos,
                            &call.callable_args,
                        ) && traversed[call.callee_pos]
                        {
                            propagation.mark_dirty(call.callee_pos);
                        }
                    }
                    for call in &row.boundary_calls {
                        if !call.reachable || call.callable_args.is_empty() {
                            continue;
                        }
                        if let Some(target_pos) = lookup_installed_pos(call.boundary_id)
                            && propagation.propagate_bindings(
                                dirty_pos,
                                target_pos,
                                &call.callable_args,
                            )
                            && traversed[target_pos]
                        {
                            propagation.mark_dirty(target_pos);
                        }
                    }
                    for (site_index, site) in row.call_machines.iter().enumerate() {
                        propagation.resolve_call_machine_targets(
                            module,
                            dirty_pos,
                            site,
                            &mut resolved_targets,
                        )?;
                        for &(target_id, target_pos) in &resolved_targets {
                            let key = (dirty_pos, site_index, target_id);
                            if !emitted_call_machine_targets.contains(&key) {
                                emitted_call_machine_targets.push(key);
                                invocations.push(DirectReachedInvocation {
                                    caller: dirty_id,
                                    site: terminal_semantics::callable_values::CallableInvocationSite::Invocation(
                                        semantic_vocabulary::InvocationSite::Operation(
                                            site.operation_id,
                                        ),
                                    ),
                                    boundary: None,
                                    selected_machine: Some(target_id),
                                    is_direct_declaration: false,
                                });
                            }
                            if !queued[target_pos] {
                                queued[target_pos] = true;
                                queue.push(target_pos);
                            }
                            if propagation.propagate_bindings(
                                dirty_pos,
                                target_pos,
                                &site.callable_args,
                            ) && traversed[target_pos]
                            {
                                propagation.mark_dirty(target_pos);
                            }
                        }
                    }
                }
                if new_batch.is_empty() || !has_scalar_apps {
                    break;
                }
                let graph = graph?;
                let batch_scalars = if let Some(ref cached) = cached_scalars
                    && new_batch
                        .iter()
                        .all(|id| cached.checked_roots.binary_search(id).is_ok())
                {
                    if cached.scalar_roots.is_empty() {
                        // Monotonicity: a subset of `checked_roots` cannot demand any
                        // scalar evaluation roots when `checked_roots` demanded none.
                        break;
                    }
                    if new_batch.len() == cached.checked_roots.len() {
                        cached.scalar_roots.to_vec()
                    } else {
                        graph.scalar_evaluation_roots(&new_batch, target).ok()?
                    }
                } else {
                    graph.scalar_evaluation_roots(&new_batch, target).ok()?
                };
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
                                let machine_position = crate::direct_reach::machine_position_in(
                                    &module.machines,
                                    machine,
                                )?;
                                if !root_seen[machine_position] {
                                    root_seen[machine_position] = true;
                                    added_root = true;
                                    if !queued[machine_position] {
                                        queued[machine_position] = true;
                                        queue.push(machine_position);
                                    }
                                }
                            }
                            Callable::Boundary(boundary) => {
                                if let Some(body) = lookup_implementation(
                                    implementations,
                                    implementations_sorted,
                                    boundary,
                                ) {
                                    let machine_position = crate::direct_reach::machine_position_in(
                                        &module.machines,
                                        body.machine,
                                    )?;
                                    if !root_seen[machine_position] {
                                        root_seen[machine_position] = true;
                                        added_root = true;
                                        if !queued[machine_position] {
                                            queued[machine_position] = true;
                                            queue.push(machine_position);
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

        // Body services include calls in unreachable blocks as well. Never
        // propagate an empty row for a callee outside the executable closure.
        while let Some(position) = service_only_callees.pop() {
            if std::mem::replace(&mut service_scanned[position], true) { continue; }
            cache.ensure_machine(module, position)?;
            let row = cache.row_if_ready(position)?;
            let start = position * word_count;
            bitsets[start..start + word_count].copy_from_slice(&row.local_service_bits);
            for call in &row.machine_calls {
                callers.record(position, call.callee_pos);
                service_only_callees.push(call.callee_pos);
            }
            for call in &row.boundary_calls {
                let boundary = &module.interfaces.boundary_machines[call.boundary_slot];
                if boundary.service_reach_is_installation_bound && let Some(target) = lookup_installed_pos(call.boundary_id) {
                    callers.record(position, target);
                    service_only_callees.push(target);
                } else {
                    for &service in &boundary.published_service_ceiling {
                        let slot = cache.service_position(service)?;
                        bitsets[start + slot / 64] |= 1u64 << (slot % 64);
                    }
                }
            }
        }
        callers.propagate_bitsets(&mut bitsets, word_count);
        let mut rows = FlatIdSlices::new();
        let mut authorities = FlatIdSlices::new();
        let mut has_native_authorities = false;
        let mut machine_services = Vec::new();
        let mut dense_ids = true;
        for (machine_index, machine) in module.machines.iter().enumerate() {
            dense_ids &= machine.id.get() == machine_index as u64 + 1;
            if !service_scanned[machine_index] {
                continue;
            }
            let machine_id = machine.id;
            machine_services.clear();
            if word_count > 0 {
                let row = &bitsets[machine_index * word_count..(machine_index + 1) * word_count];
                for (word_index, mut word) in row.iter().copied().enumerate() {
                    while word != 0 {
                        let bit = word.trailing_zeros() as usize;
                        word &= word - 1;
                        machine_services.push(module.interfaces.services[word_index * 64 + bit].id);
                    }
                }
            }
            if !machine_services.is_empty() {
                rows.insert(machine_id, machine_services.iter().copied());
            }
            let direct_row = cache.row_if_ready(machine_index)?;
            if !direct_row.native_authorities.is_empty() {
                has_native_authorities = true;
                authorities.insert(machine_id, direct_row.native_authorities.iter().copied());
            }
        }
        let sparse_ids = (!dense_ids).then(|| module.machines.iter().map(|machine| machine.id).collect());
        Some((entry_results, DirectBodyServices {
            scanned: service_scanned.into_boxed_slice(),
            sparse_ids,
            rows,
            authorities,
            has_native_authorities,
        }))
    })
}

fn services_allowed(effective: &[u64], allowed: &[u64]) -> bool {
    effective.len() == allowed.len()
        && effective
            .iter()
            .zip(allowed)
            .all(|(needed, permitted)| needed & !permitted == 0)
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
    check_provider_reach_with_overlay(
        None,
        provider_reach,
        entries,
        implementations,
        target,
        source,
        findings,
    )
}

pub fn check_provider_reach_with_overlay(
    overlay: Option<super::logical_reach::BoundaryOverlay<'_>>,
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
    let has_unsafe_services = unsafe_services.iter().any(|(_, atom)| atom.is_some());
    let implementations_sorted =
        implementations.len() > 16 && implementations.is_sorted_by_key(|row| row.boundary);
    // Build the synchronous call graph overlay lazily when scalar applications
    // are absent; the direct CSR path only consults `graph` for scalar roots.
    let has_scalar_apps = !module.scalars.scalar_applications.declarations().is_empty();
    let matched_overlay = overlay.filter(|overlay| {
        std::ptr::eq(module, overlay.module) && overlay.bindings.as_ref() == implementations
    });
    let overlay_scalar_cache = matched_overlay
        .as_ref()
        .filter(|overlay| target == Some(overlay.target.as_ref()))
        .map(|overlay| (overlay.checked_roots.clone(), overlay.scalar_roots.clone()));
    let mut graph_holder = matched_overlay.map(|overlay| overlay.graph);
    if has_scalar_apps && graph_holder.is_none() {
        let analyses = provider_reach.analyses().map_err(error)?;
        graph_holder = Some(
            analyses
                .calls()
                .with_boundary_calls(
                    implementations
                        .iter()
                        .map(|row| (row.boundary, row.machine)),
                )
                .map_err(error)?,
        );
    }
    let accessor_boundaries = collect_generated_accessor_boundaries(module);
    let cached_scalars = overlay_scalar_cache
        .as_ref()
        .map(|(checked_roots, scalar_roots)| CachedScalarRoots {
            checked_roots,
            scalar_roots,
        });
    let direct_fast = try_direct_collect_reach_and_services(
        provider_reach,
        graph_holder.as_ref(),
        cached_scalars,
        entries,
        implementations,
        implementations_sorted,
        target,
    );
    // Every reached direct row has already checked its native authorities.
    // A missing service forces full analysis, including the intrinsic scan.
    let check_unsafe = has_unsafe_services
        || direct_fast
            .as_ref()
            .is_some_and(|(_, rows)| rows.has_native_authorities)
        || (direct_fast.is_none()
            && module.machines.iter().any(|machine| {
                machine.operations().any(|operation| {
                    matches!(
                        operation.kind,
                        terminal_psi::OperationKind::BorrowAt { .. }
                            | terminal_psi::OperationKind::UpgradeMutability { .. }
                    )
                })
            }));
    if policy.edges.is_empty() && !check_unsafe {
        return Ok(admitted_paths);
    }
    let (program, mut direct_entries, derived) = match direct_fast {
        Some((entry_results, direct_derived)) => (
            None,
            Some(entry_results.into_iter()),
            BodyServiceSource::Direct(direct_derived),
        ),
        None => {
            let analyses = provider_reach.analyses().map_err(error)?;
            if graph_holder.is_none() {
                graph_holder = Some(
                    analyses
                        .calls()
                        .with_boundary_calls(
                            implementations
                                .iter()
                                .map(|row| (row.boundary, row.machine)),
                        )
                        .map_err(error)?,
                );
            }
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
    #[derive(Clone, Copy)]
    struct CallableServiceInfo<'m> {
        published: &'m [semantic_vocabulary::ServiceId],
        body: &'m [semantic_vocabulary::ServiceId],
        intrinsic_start: u32,
        intrinsic_len: u32,
        has_any_service: bool,
        has_audit_trigger: bool,
    }
    struct CallableServiceTable<'m> {
        entries: CallableSlots<Option<CallableServiceInfo<'m>>>,
        intrinsics: Vec<(semantic_vocabulary::ServiceId, &'static str)>,
    }
    impl<'m> CallableServiceTable<'m> {
        fn new() -> Self {
            Self {
                entries: CallableSlots::new(),
                intrinsics: Vec::new(),
            }
        }

        fn intrinsics(
            &self,
            info: CallableServiceInfo<'m>,
        ) -> &[(semantic_vocabulary::ServiceId, &'static str)] {
            let start = info.intrinsic_start as usize;
            &self.intrinsics[start..start + info.intrinsic_len as usize]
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
        ) -> Result<CallableServiceInfo<'m>, Vec<Diagnostic>> {
            if let Some(info) = self.entries.get(callable).copied().flatten() {
                return Ok(info);
            }
            let (published, body, current_machine): (&'m [_], &'m [_], Option<_>) = match callable {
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
            let intrinsic_start = self.intrinsics.len();
            if let Some(machine) = current_machine {
                if let Some(precomputed) = derived.precomputed_native_authorities(machine.id) {
                    for &(name, atoms) in precomputed {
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
                            if !self.intrinsics[intrinsic_start..].contains(&(service, name)) {
                                self.intrinsics.push((service, name));
                            }
                        }
                    }
                } else {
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
                                if !self.intrinsics[intrinsic_start..].contains(&(service, name)) {
                                    self.intrinsics.push((service, name));
                                }
                            }
                        }
                    }
                }
            }
            let intrinsic_len = self.intrinsics.len() - intrinsic_start;
            let has_intrinsic = intrinsic_len > 0;
            let has_audit_trigger = has_intrinsic
                || matches!(callable, Callable::Boundary(_))
                    && published
                        .iter()
                        .any(|service| unsafe_services.get(*service).copied().flatten().is_some());
            let has_any_service = has_intrinsic || !published.is_empty() || !body.is_empty();
            let info = CallableServiceInfo {
                published,
                body,
                intrinsic_start: u32::try_from(intrinsic_start)
                    .expect("callable service intrinsic offset fits in u32"),
                intrinsic_len: u32::try_from(intrinsic_len)
                    .expect("callable service intrinsic count fits in u32"),
                has_any_service,
                has_audit_trigger,
            };
            *self.entries.get_or_grow(callable, || None) = Some(info);
            Ok(info)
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
    // Encode each edge ceiling once for the entire target, even when many
    // entry points share a dependency. Only refusals need textual identities.
    let gates: Vec<_> = std::iter::once(None)
        .filter(|_| check_unsafe)
        .chain(policy.edges.iter().map(Some))
        .collect();
    let words = if matches!(findings, Findings::PackageAudit) {
        0
    } else {
        service_meta.len().div_ceil(64)
    };
    let mut permissions = vec![0u64; gates.len() * words];
    if words != 0 {
        for (gate, allowed) in gates.iter().zip(permissions.chunks_exact_mut(words)) {
            let enabled = policy.enabled_unsafe_for(gate.map(|edge| edge.package).or(policy.root));
            for (index, metadata) in service_meta.iter().enumerate() {
                if let Some((atom, required)) = metadata
                    && (required.is_none()
                        || required.is_some_and(|requirement| enabled.contains(requirement)))
                    && (gate.is_none() || gate.is_some_and(|edge| edge.max_reach.admits(atom)))
                {
                    allowed[index / 64] |= 1 << (index % 64);
                }
            }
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
            record_direct_invocations(
                calls,
                direct_invocations,
                imported_calls,
                &accessor_boundaries,
            )
        } else {
            let graph = graph_holder
                .as_ref()
                .expect("synchronous call graph prepared for fallback path");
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
            let mut calls = CallGraph::with_capacity(
                module.machines.len(),
                module.interfaces.boundary_machines.len(),
            );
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
                    graph,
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
        let mut positions = CallableSlots::new();
        let mut nodes = Vec::new();
        for callable in std::iter::once(entry).chain(graph_callables) {
            let position = positions.get_or_grow(callable, || usize::MAX);
            if *position == usize::MAX {
                *position = nodes.len();
                nodes.push(callable);
            }
            if !headers.contains(callable) {
                let header = scope_headers
                    .header(callable)
                    .ok_or_else(|| error("dependency reach lost a callable's checked package"))?;
                headers.insert(callable, header);
            }
        }
        // Propagate exact service requirements over reverse edges to a fixed
        // point, including mutually recursive components. Missing metadata or
        // uncomputable services require the ordered diagnostic walk.
        let mut effective = vec![0u64; nodes.len() * words];
        let mut proven = !matches!(findings, Findings::PackageAudit);
        if proven {
            let mut callers = terminal_semantics::body_services::ServiceCallers::new(nodes.len());
            for (caller, targets) in calls.iter() {
                for &(callee, _) in targets {
                    callers.record(
                        positions.get(caller).copied().unwrap(),
                        positions.get(callee).copied().unwrap(),
                    );
                }
            }
            'nodes: for (position, &node) in nodes.iter().enumerate() {
                let Ok(info) = service_table.get_or_compute(
                    node,
                    module,
                    &derived,
                    implementations,
                    implementations_sorted,
                    &atom_services,
                    unsafe_services,
                ) else {
                    proven = false;
                    break;
                };
                for service in service_table
                    .intrinsics(info)
                    .iter()
                    .map(|(id, _)| id)
                    .chain(info.published.iter())
                    .chain(info.body.iter())
                {
                    let index = service.get() as usize;
                    if !matches!(service_meta.get(index), Some(Some(_))) {
                        proven = false;
                        break 'nodes;
                    }
                    effective[position * words + index / 64] |= 1 << (index % 64);
                }
            }
            if words != 0 {
                callers.propagate_bitsets(&mut effective, words);
            }
        }

        let cross_index =
            CrossPackageEdgeIndex::build(&calls, &headers, &policy_packages, &registered);
        let entry_package = headers.get(entry).package;
        root_paths.clear();
        for (gate_index, &gate) in gates.iter().enumerate() {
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
            if proven {
                let allowed = &permissions[gate_index * words..(gate_index + 1) * words];
                if pending.iter().all(|&node| {
                    let start = positions.get(node).copied().unwrap() * words;
                    services_allowed(&effective[start..start + words], allowed)
                }) {
                    paths.clear_reached(pending.make_contiguous());
                    continue;
                }
            }
            if check_unsafe && root_paths.is_empty() {
                let mut roots = std::collections::VecDeque::from([entry]);
                root_paths.upsert(entry, Via::Import(None));
                complete_paths_into(&calls, &mut root_paths, &mut roots, &mut reached_nodes);
            }
            complete_paths_into(&calls, &mut paths, &mut pending, &mut reached_nodes);
            let enabled_unsafe =
                policy.enabled_unsafe_for(gate.map(|edge| edge.package).or(policy.root));
            let mut refusal: Option<UnmetService<'_>> = None;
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
                let intrinsic = service_table.intrinsics(info);
                let services = intrinsic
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
                        intrinsic: intrinsic
                            .iter()
                            .find_map(|(id, name)| (*id == service).then_some(*name)),
                        edge_withheld: withheld_by_edge.is_some(),
                    };
                    if failure.names_unsafe_operation() {
                        refusal = Some(failure);
                        break 'find_origin;
                    }
                    if refusal.is_none()
                        || refusal
                            .as_ref()
                            .is_some_and(|prior| prior.required.is_none() && required.is_some())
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

    #[test]
    fn shared_reach_scans_only_reached_machines_and_preserves_admission() {
        use crate::{SharedDirectModuleCache, logical_reach::ProviderReach};
        use semantic_vocabulary::{
            BlockId, ContractId, EdgeId, OperationId, dependency_reach::DependencyServiceEdge,
        };
        use terminal_psi::{
            Block, MachineContract, Operation, OperationKind, OperationResult,
            RegisterTargetApplicability, TerminalMachine, Terminator,
        };
        use worker_budget::prelude::*;

        // A sparse caller ID exercises the formerly parallel bucket size.
        let entry = MachineId::new(256).unwrap();
        let leaf = MachineId::new(1).unwrap();
        let mut module = TerminalModule::for_entry(entry);
        for id in [leaf, MachineId::new(2).unwrap(), entry] {
            let block = BlockId::new(1).unwrap();
            let mut body = Block::plain(
                block,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Default::default(),
                },
            );
            if id == entry {
                body.operations = vec![Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Unit,
                    OperationKind::CallUnit {
                        callee: leaf,
                        arguments: Default::default(),
                        erased_arguments: Default::default(),
                        erased_proof_arguments: Default::default(),
                        structural_arguments: Default::default(),
                        claim_transfers: Default::default(),
                        requirement_obligations: Default::default(),
                        crash_continuations: Default::default(),
                    },
                )]
                .into();
            }
            module.machines.push(TerminalMachine {
                id,
                entry: block,
                contract: MachineContract::empty(ContractId::new(id.get()).unwrap()),
                blocks: vec![body].into(),
                assembly_target_requirement: RegisterTargetApplicability::Any,
                assembly_verbatim: false,
                attachment: None,
                ranked_scc: None,
                structural_places: Default::default(),
                call_formations: Default::default(),
                block_entry_claims: Default::default(),
                loan_completions: Default::default(),
                content_identity_reshuffles: Default::default(),
                content_partition_compositions: Default::default(),
            });
        }
        let caller = Callable::Machine(entry);
        let check = |reach: ProviderReach<'_>, target: &str| {
            let imported_calls = DependencyCallOrigins::default();
            let (mut rows, _) = try_direct_collect_reach_and_services(
                &reach,
                None,
                None,
                &[caller],
                &[],
                false,
                Some(target),
            )
            .unwrap();
            let (calls, invocations) = rows.pop().unwrap();
            let mut graph = record_direct_invocations(calls, invocations, &imported_calls, &[]);
            graph.finalize();
            assert_eq!(graph.iter().count(), 1);
            assert_eq!(
                graph.targets(caller).unwrap(),
                &[(Callable::Machine(leaf), vec![CallOrigin::Direct])]
            );
            let admit = |policy: &ExecutionReachPolicy| {
                check_provider_reach(
                    &reach,
                    caller,
                    &[],
                    Some(target),
                    SourceReach {
                        policy,
                        unsafe_services: &UnsafeServices::default(),
                        imported_calls: &imported_calls,
                    },
                    Findings::Admission,
                )
            };
            let mut policy = ExecutionReachPolicy::default();
            assert_eq!(admit(&policy), Ok(Vec::new()));
            // Requiring package evidence must reject the missing proof headers.
            policy.edges.push(DependencyServiceEdge {
                requester: None,
                package: PackageKeyIdentity::from_digest([1; 32]).unwrap(),
                alias: "dependency".into(),
                max_reach: Default::default(),
            });
            admit(&policy).unwrap_err()
        };
        let targets = [
            "linux_x86_64",
            "linux_arm64",
            "macos_arm64",
            "macos_x86_64",
            "windows_x86_64",
            "windows_arm64",
        ];
        let expected = check(ProviderReach::new(&module), targets[0]);
        assert!(!expected.is_empty());
        for workers in [1, 4, 16] {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let cache = SharedDirectModuleCache::new(&module).unwrap();
                    assert!(cache.scanned_positions().is_empty());
                    for target in targets {
                        assert_eq!(check(ProviderReach::new(&module), target), expected);
                    }
                    targets.par_iter().for_each(|target| {
                        assert_eq!(
                            check(ProviderReach::new(&module).with_shared_scan(&cache), target),
                            expected
                        );
                    });
                    assert_eq!(cache.scanned_positions(), [0, 2]);
                });
        }
    }

    #[test]
    fn sparse_services_distinguish_empty_from_unscanned_and_missing() {
        let machine = |id| MachineId::new(id).unwrap();
        let service = semantic_vocabulary::ServiceId::new(7).unwrap();
        let mut rows = FlatIdSlices::new();
        rows.insert(machine(3), [service]);
        let services = DirectBodyServices {
            scanned: Box::new([true, false, true]),
            sparse_ids: None,
            rows,
            authorities: FlatIdSlices::new(),
            has_native_authorities: false,
        };
        assert_eq!(services.get(machine(1)), Ok([].as_slice()));
        assert_eq!(services.native_authorities(machine(1)), Some([].as_slice()));
        assert_eq!(services.get(machine(3)), Ok([service].as_slice()));
        assert!(services.get(machine(2)).is_err());
        assert!(services.get(machine(4)).is_err());
        assert!(services.native_authorities(machine(2)).is_none());
        let sparse = DirectBodyServices {
            sparse_ids: Some(Box::new([machine(1), machine(2), machine(5)])),
            ..services
        };
        assert!(sparse.get(machine(3)).is_err());
        assert_eq!(sparse.get(machine(5)), Ok([].as_slice()));
    }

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
