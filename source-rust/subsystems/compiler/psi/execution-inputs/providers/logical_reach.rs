// Computes the fixpoint closure of reached boundary requirements and their selected provider bodies (including scalar evaluation roots and checked float primitives) for one module and target.

use std::cell::OnceCell;

use diagnostics::Diagnostic;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use terminal_psi::TerminalModule;
use terminal_semantics::callable_values::{BoundCallableValues, CallableBoundaryImplementation};
use terminal_semantics::module_analyses::ModuleAnalyses;
use terminal_semantics::synchronous_calls::SynchronousCallGraph;

fn defect(detail: String) -> Diagnostic {
    Diagnostic::error(format!(
        "cannot determine executable boundary supply: {detail}"
    ))
    .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid)
}

fn lookup_implementation_boundary(
    implementations: &[CallableBoundaryImplementation],
    implementations_sorted: bool,
    boundary: BoundaryMachineId,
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

fn normalize_sorted_boundaries(
    boundaries: &[BoundaryMachineId],
) -> std::borrow::Cow<'_, [BoundaryMachineId]> {
    if boundaries.len() <= 1 || boundaries.is_sorted() {
        std::borrow::Cow::Borrowed(boundaries)
    } else {
        let mut sorted = boundaries.to_vec();
        sorted.sort_unstable();
        sorted.dedup();
        std::borrow::Cow::Owned(sorted)
    }
}

fn sorted_contains_boundary(
    sorted_boundaries: &[BoundaryMachineId],
    boundary: BoundaryMachineId,
) -> bool {
    if sorted_boundaries.is_empty() {
        return false;
    }
    if let Some(slot) = boundary
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted_boundaries.get(slot) == Some(&boundary)
    {
        return true;
    }
    let first = sorted_boundaries[0];
    if boundary <= first {
        return boundary == first;
    }
    let last_index = sorted_boundaries.len() - 1;
    let last = sorted_boundaries[last_index];
    if boundary >= last {
        return boundary == last;
    }
    if last_index <= 1 {
        return false;
    }
    sorted_boundaries[1..last_index]
        .binary_search(&boundary)
        .is_ok()
}

pub fn boundary_call_reach(
    module: &TerminalModule,
    entry: MachineId,
    implementations: &[CallableBoundaryImplementation],
    target: Option<&str>,
) -> Result<terminal_semantics::callable_values::ReachedBoundaryCalls, Diagnostic> {
    let analyses = terminal_semantics::synchronous_calls::call_analyses(module).map_err(defect)?;
    BoundaryCallReach::new(&analyses, implementations).reach(entry, target)
}

/// Boundary reach under one set of selected provider bodies.
///
/// Provider closure asks about the entry and about each selected body under
/// the same bodies. Every question used to build its own call graph and its
/// own callable values for the whole module; this builds each once per set
/// and only when a question first needs it, so refusals keep their order.
pub struct BoundaryCallReach<'a, 'm> {
    analyses: &'a ModuleAnalyses<'m>,
    implementations: &'a [CallableBoundaryImplementation],
    callbacks: Option<&'a terminal_semantics::callable_values::CallableInvocationRoots>,
    graph: OnceCell<Result<SynchronousCallGraph<'a>, std::sync::Arc<str>>>,
    values: OnceCell<Result<BoundCallableValues<'a>, std::sync::Arc<str>>>,
}

impl<'a, 'm> BoundaryCallReach<'a, 'm> {
    pub fn new(
        analyses: &'a ModuleAnalyses<'m>,
        implementations: &'a [CallableBoundaryImplementation],
    ) -> Self {
        Self {
            analyses,
            implementations,
            callbacks: None,
            graph: OnceCell::new(),
            values: OnceCell::new(),
        }
    }

    fn with_callbacks(
        analyses: &'a ModuleAnalyses<'m>,
        implementations: &'a [CallableBoundaryImplementation],
        callbacks: Option<&'a terminal_semantics::callable_values::CallableInvocationRoots>,
    ) -> Self {
        Self {
            analyses,
            implementations,
            callbacks,
            graph: OnceCell::new(),
            values: OnceCell::new(),
        }
    }

    fn reach_calls_only(
        &self,
        entry: MachineId,
    ) -> Result<terminal_semantics::callable_values::ReachedBoundaryCalls, Diagnostic> {
        let module = self.analyses.module();
        let values = self
            .values
            .get_or_init(|| {
                self.analyses
                    .bound_callable_values(self.implementations)
                    .map_err(std::sync::Arc::from)
            })
            .as_ref()
            .map_err(|error| defect(error.as_ref().to_owned()))?;
        let mut reached = match self.callbacks {
            Some(callbacks) => {
                terminal_semantics::callable_values::boundary_call_reach_in_with_callbacks(
                    module, values, entry, callbacks,
                )
            }
            None => {
                terminal_semantics::callable_values::boundary_call_reach_in(module, values, entry)
            }
        }
        .map_err(defect)?;
        if reached.boundaries.len() > 1 {
            if !reached.boundaries.is_sorted() {
                reached.boundaries.sort_unstable();
            }
            reached.boundaries.dedup();
        }
        if reached.reached_machines.len() > 1 {
            if !reached.reached_machines.is_sorted() {
                reached.reached_machines.sort_unstable();
            }
            reached.reached_machines.dedup();
        }
        Ok(reached)
    }

    fn scalar_roots_for(
        &self,
        roots: &[MachineId],
        target: Option<&str>,
    ) -> Result<Vec<semantic_vocabulary::TargetMachineCallable>, Diagnostic> {
        let implementations = self.implementations;
        let graph = self
            .graph
            .get_or_init(|| {
                self.analyses
                    .calls()
                    .with_boundary_calls(
                        implementations
                            .iter()
                            .map(|row| (row.boundary, row.machine)),
                    )
                    .map_err(std::sync::Arc::from)
            })
            .as_ref()
            .map_err(|error| defect(error.as_ref().to_owned()))?;
        graph.scalar_evaluation_roots(roots, target).map_err(defect)
    }

    pub fn reach(
        &self,
        entry: MachineId,
        target: Option<&str>,
    ) -> Result<terminal_semantics::callable_values::ReachedBoundaryCalls, Diagnostic> {
        let module = self.analyses.module();
        let implementations = self.implementations;
        let graph = self
            .graph
            .get_or_init(|| {
                self.analyses
                    .calls()
                    .with_boundary_calls(
                        implementations
                            .iter()
                            .map(|row| (row.boundary, row.machine)),
                    )
                    .map_err(std::sync::Arc::from)
            })
            .as_ref()
            .map_err(|error| defect(error.as_ref().to_owned()))?;
        let scalar_roots = graph
            .scalar_evaluation_roots(&[entry], target)
            .map_err(defect)?;
        let mut roots = vec![entry];
        let mut boundaries = Vec::new();
        let implementations_sorted =
            implementations.len() > 16 && implementations.is_sorted_by_key(|row| row.boundary);
        for root in scalar_roots {
            match root {
                semantic_vocabulary::TargetMachineCallable::Machine(machine) => roots.push(machine),
                semantic_vocabulary::TargetMachineCallable::Boundary(boundary) => {
                    boundaries.push(boundary);
                    if let Some(row) = lookup_implementation_boundary(
                        implementations,
                        implementations_sorted,
                        boundary,
                    ) {
                        roots.push(row.machine);
                    }
                }
            }
        }
        if roots.len() > 1 {
            if !roots.is_sorted() {
                roots.sort_unstable();
            }
            roots.dedup();
        }
        let values = self
            .values
            .get_or_init(|| {
                self.analyses
                    .bound_callable_values(implementations)
                    .map_err(std::sync::Arc::from)
            })
            .as_ref()
            .map_err(|error| defect(error.as_ref().to_owned()))?;
        let reach_root = |root| match self.callbacks {
            Some(callbacks) => {
                terminal_semantics::callable_values::boundary_call_reach_in_with_callbacks(
                    module, values, root, callbacks,
                )
            }
            None => {
                terminal_semantics::callable_values::boundary_call_reach_in(module, values, root)
            }
        };
        if roots.len() == 1 && boundaries.is_empty() {
            let mut reached = reach_root(roots[0]).map_err(defect)?;
            if reached.boundaries.len() > 1 {
                if !reached.boundaries.is_sorted() {
                    reached.boundaries.sort_unstable();
                }
                reached.boundaries.dedup();
            }
            if reached.reached_machines.len() > 1 {
                if !reached.reached_machines.is_sorted() {
                    reached.reached_machines.sort_unstable();
                }
                reached.reached_machines.dedup();
            }
            return Ok(reached);
        }
        let mut reached_machines = Vec::new();
        for root in roots {
            let reached = reach_root(root).map_err(defect)?;
            boundaries.extend(reached.boundaries);
            reached_machines.extend(reached.reached_machines);
        }
        if boundaries.len() > 1 {
            if !boundaries.is_sorted() {
                boundaries.sort_unstable();
            }
            boundaries.dedup();
        }
        if reached_machines.len() > 1 {
            if !reached_machines.is_sorted() {
                reached_machines.sort_unstable();
            }
            reached_machines.dedup();
        }
        Ok(terminal_semantics::callable_values::ReachedBoundaryCalls {
            boundaries,
            reached_machines,
        })
    }
}

/// All actually reached boundaries and their chosen checked implementations.
/// Retained candidates remain available code; only invocations add demand.
#[derive(Debug, Clone)]
pub struct ClosedLogicalProviderReach {
    entry: Option<MachineId>,
    selected_requirements: Vec<BoundaryMachineId>,
    selection: terminal_semantics::logical_providers::ClosedLogicalProviders,
    bindings: Vec<CallableBoundaryImplementation>,
    /// When `selected_requirements` added boundaries beyond what `entry_roots`
    /// alone reached, retains the exact least-fixpoint closure for
    /// `selected_requirements = &[]` so downstream entry-only consumers hit O(1).
    entry_only: Option<std::sync::Arc<ClosedLogicalProviderReach>>,
}

impl PartialEq for ClosedLogicalProviderReach {
    fn eq(&self, other: &Self) -> bool {
        self.entry == other.entry
            && self.selected_requirements == other.selected_requirements
            && self.selection == other.selection
            && self.bindings == other.bindings
    }
}

impl Eq for ClosedLogicalProviderReach {}

impl ClosedLogicalProviderReach {
    /// Reconstruct the sealed selection from the final demand set. The
    /// selection owner keeps its program field private.
    pub fn seal_for_module(
        mut self,
        module: &TerminalModule,
        identity: terminal_psi::TerminalPsiIdentity,
    ) -> Result<Self, Vec<Diagnostic>> {
        self.selection = terminal_semantics::logical_providers::ClosedLogicalProviders::select(
            module,
            identity,
            self.selection.target(),
            self.selection.requirements(),
        )
        .map_err(|error| vec![defect(error.diagnostic(module))])?;
        if let Some(entry_only) = self.entry_only.take() {
            let sealed_entry_only =
                std::sync::Arc::unwrap_or_clone(entry_only).seal_for_module(module, identity)?;
            self.entry_only = Some(std::sync::Arc::new(sealed_entry_only));
        }
        Ok(self)
    }

    pub fn entry_only(&self) -> Option<&ClosedLogicalProviderReach> {
        self.entry_only.as_deref()
    }

    pub fn into_entry_only(self) -> Option<ClosedLogicalProviderReach> {
        self.entry_only.map(std::sync::Arc::unwrap_or_clone)
    }

    pub fn into_parts(
        self,
    ) -> (
        terminal_semantics::logical_providers::ClosedLogicalProviders,
        Vec<CallableBoundaryImplementation>,
    ) {
        (self.selection, self.bindings)
    }

    pub fn roots(&self) -> (Option<MachineId>, &[BoundaryMachineId]) {
        (self.entry, &self.selected_requirements)
    }

    pub fn requirements(&self) -> &[BoundaryMachineId] {
        self.selection.requirements()
    }
    pub fn selection(&self) -> &terminal_semantics::logical_providers::ClosedLogicalProviders {
        &self.selection
    }
    pub fn bindings(&self) -> &[CallableBoundaryImplementation] {
        &self.bindings
    }
}

/// A provider closure and the permission checks on its roots read the same
/// immutable module. Binding overlays remain specific to each selected set.
pub struct ProviderReach<'m> {
    module: &'m TerminalModule,
    identity: Option<terminal_psi::TerminalPsiIdentity>,
    analyses: OnceCell<Result<ModuleAnalyses<'m>, std::sync::Arc<str>>>,
    shared_analyses: Option<&'m ModuleAnalyses<'m>>,
    direct_cache: std::cell::RefCell<Option<Option<crate::direct_reach::DirectModuleCache<'m>>>>,
    shared_direct_cache: Option<&'m crate::direct_reach::SharedDirectModuleCache<'m>>,
}

impl<'m> ProviderReach<'m> {
    pub fn new(module: &'m TerminalModule) -> Self {
        Self {
            module,
            identity: None,
            analyses: OnceCell::new(),
            shared_analyses: None,
            direct_cache: std::cell::RefCell::new(None),
            shared_direct_cache: None,
        }
    }

    /// Reuse the sealed identity already computed for `module` (e.g. from a
    /// `ClosedTerminalModule` or `CanonicalTerminalArtifact`) so provider
    /// closure does not re-encode and re-hash the module.
    pub fn with_identity(
        module: &'m TerminalModule,
        identity: terminal_psi::TerminalPsiIdentity,
    ) -> Self {
        Self {
            module,
            identity: Some(identity),
            analyses: OnceCell::new(),
            shared_analyses: None,
            direct_cache: std::cell::RefCell::new(None),
            shared_direct_cache: None,
        }
    }

    /// Reuse both a verified module identity and previously built
    /// `ReusableModuleAnalyses` over the exact same immutable module.
    pub fn with_identity_and_analyses(
        module: &'m TerminalModule,
        identity: terminal_psi::TerminalPsiIdentity,
        reusable: Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>,
    ) -> Self {
        let analyses = OnceCell::new();
        if let Some(bundle) = reusable
            && let Ok(rebound) = ModuleAnalyses::from_reusable(module, bundle, &[])
        {
            let _ = analyses.set(Ok(rebound));
        }
        Self {
            module,
            identity: Some(identity),
            analyses,
            shared_analyses: None,
            direct_cache: std::cell::RefCell::new(None),
            shared_direct_cache: None,
        }
    }

    /// Borrow a shared read-only `ModuleAnalyses` and pre-scanned
    /// `SharedDirectModuleCache` across concurrent per-target admissions over
    /// the exact same immutable module.
    pub fn with_shared(
        module: &'m TerminalModule,
        identity: terminal_psi::TerminalPsiIdentity,
        shared_analyses: Option<&'m ModuleAnalyses<'m>>,
        shared_direct_cache: Option<&'m crate::direct_reach::SharedDirectModuleCache<'m>>,
    ) -> Self {
        Self {
            module,
            identity: Some(identity),
            analyses: OnceCell::new(),
            shared_analyses: shared_analyses
                .filter(|provided| std::ptr::eq(provided.module(), module)),
            direct_cache: std::cell::RefCell::new(None),
            shared_direct_cache,
        }
    }

    /// Attach a scan of the same immutable module while retaining owned analyses.
    pub fn with_shared_scan(
        mut self,
        cache: &'m crate::direct_reach::SharedDirectModuleCache<'m>,
    ) -> Self {
        self.shared_direct_cache = Some(cache);
        self
    }

    pub(crate) fn with_direct_cache<R>(
        &self,
        visit: impl FnOnce(&mut crate::direct_reach::DirectCacheAccess<'_, 'm>) -> Option<R>,
    ) -> Option<R> {
        if let Some(shared) = self.shared_direct_cache {
            let mut access = crate::direct_reach::DirectCacheAccess::Shared(shared);
            return visit(&mut access);
        }
        let mut slot = self.direct_cache.borrow_mut();
        let cache = slot
            .get_or_insert_with(|| crate::direct_reach::DirectModuleCache::new(self.module))
            .as_mut()?;
        let mut access = crate::direct_reach::DirectCacheAccess::Lazy(cache);
        visit(&mut access)
    }

    pub(crate) fn module(&self) -> &'m TerminalModule {
        self.module
    }

    pub(crate) fn analyses(&self) -> Result<&ModuleAnalyses<'m>, &str> {
        if let Some(shared) = self.shared_analyses {
            return Ok(shared);
        }
        self.analyses
            .get_or_init(|| {
                terminal_semantics::synchronous_calls::call_analyses(self.module)
                    .map_err(std::sync::Arc::from)
            })
            .as_ref()
            .map_err(std::sync::Arc::as_ref)
    }

    /// Detach the populated `ModuleAnalyses` into a lifetime-free reusable
    /// bundle so downstream native stages over the same immutable artifact can
    /// rebind it without rebuilding callable values or structural type indices.
    pub fn into_reusable_analyses(
        self,
    ) -> Option<terminal_semantics::module_analyses::ReusableModuleAnalyses> {
        self.analyses
            .into_inner()
            .and_then(Result::ok)
            .map(ModuleAnalyses::into_reusable)
    }
}

/// Inputs for closing reached logical providers over one target.
pub struct ProviderClosureRequest<'a, 'm> {
    pub target: &'a str,
    pub entry_roots: &'a [MachineId],
    pub selected_requirements: &'a [BoundaryMachineId],
    pub numeric_support: Option<&'a language_core::float_operations::NumericTargetCapabilities>,
    /// Optional prebuilt [`ModuleAnalyses`] over the exact same immutable module.
    /// Ignored when its module pointer does not match the target module.
    pub analyses: Option<&'a ModuleAnalyses<'m>>,
}

impl<'a, 'm> ProviderClosureRequest<'a, 'm> {
    pub fn for_target(target: &'a str) -> Self {
        Self {
            target,
            entry_roots: &[],
            selected_requirements: &[],
            numeric_support: None,
            analyses: None,
        }
    }
}

/// Result of closing reached logical providers.
pub struct ProviderClosureOutcome {
    pub closed: ClosedLogicalProviderReach,
    /// `true` when every member of `selected_requirements` was already reached
    /// from `entry_roots` alone on every fixpoint iteration, so closing
    /// `entry_roots` with an empty `selected_requirements` slice yields the
    /// exact same closure.
    pub selected_covered_by_entries: bool,
}

pub fn close_providers(
    module: &TerminalModule,
    request: ProviderClosureRequest<'_, '_>,
) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
    Ok(ProviderReach::new(module).close(request)?.closed)
}

pub struct BoundaryOverlay<'a> {
    pub(crate) graph: terminal_semantics::synchronous_calls::SynchronousCallGraph<'a>,
    pub(crate) module: &'a TerminalModule,
    pub(crate) bindings: Box<[CallableBoundaryImplementation]>,
    pub(crate) target: Box<str>,
    /// Sorted unique set of reached machines checked by the final stabilized
    /// `scalar_evaluation_roots` query for `(target, bindings)`.
    pub(crate) checked_roots: Box<[MachineId]>,
    /// Exact scalar-evaluation roots returned by that final query so
    /// `dependency_reach` avoids repeating `scalar_evaluation_roots` on the
    /// same (or subset) batch.
    pub(crate) scalar_roots: Box<[semantic_vocabulary::TargetMachineCallable]>,
}

impl ProviderReach<'_> {
    /// Close reached logical providers under `request` and report whether every
    /// member of `selected_requirements` was already reached from `entry_roots`
    /// alone on every fixpoint iteration.
    pub fn close(
        &self,
        request: ProviderClosureRequest<'_, '_>,
    ) -> Result<ProviderClosureOutcome, Vec<Diagnostic>> {
        self.close_with_overlay(request, &mut None)
    }

    pub fn close_with_overlay<'a>(
        &'a self,
        request: ProviderClosureRequest<'_, '_>,
        overlay: &mut Option<BoundaryOverlay<'a>>,
    ) -> Result<ProviderClosureOutcome, Vec<Diagnostic>> {
        *overlay = None;
        let module = self.module;
        let program = match self.identity {
            Some(identity) => identity,
            None => terminal_codec::terminal_psi_identity(module).map_err(|error| {
                vec![
                    Diagnostic::error(format!(
                        "provider closure lost its canonical identity: {error:?}"
                    ))
                    .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
                ]
            })?,
        };
        let analyses = request
            .analyses
            .filter(|provided| std::ptr::eq(provided.module(), module));
        let (closed, selected_covered_by_entries) = close_roots_with_analyses(
            self,
            program,
            analyses,
            request.target,
            request.entry_roots,
            request.selected_requirements,
            request.numeric_support,
            overlay,
        )?;
        Ok(ProviderClosureOutcome {
            closed,
            selected_covered_by_entries,
        })
    }
}

/// Fast dense-ID incremental direct-edge provider closure backed by the shared
/// `DirectModuleCache` on `ProviderReach`.
///
/// Walks each reached machine through `DirectModuleCache::ensure_machine` **at
/// most once** across `close()` and `check_provider_reach_roots()`, handling
/// direct machine calls, `InvokeNoNormal`, boundary calls, `InvokeOwned`
/// cleanup edges, callback registrar roots, selected provider bindings,
/// numeric primitive bindings, `scalar_evaluation_roots`, and simple local or
/// parameter-forwarded `CallMachine` sites. On any unresolvable dynamic
/// `CallMachine`, `OwnedActivation::Step*`, missing machine/boundary, invalid
/// callback registrar, or selection error, it returns `None` and the caller
/// executes the exact `BoundaryCallReach` loop unchanged (100% fail-closed,
/// identical least fixpoint).
struct DirectCloseContext<'a, 'm, 'target> {
    provider_reach: &'a ProviderReach<'m>,
    program: terminal_psi::TerminalPsiIdentity,
    target: &'target str,
    machine_id_bound: usize,
}

fn try_direct_close_roots<'a>(
    context: DirectCloseContext<'a, '_, '_>,
    overlay: &mut Option<BoundaryOverlay<'a>>,
    entry_roots: &[MachineId],
    selected_requirements: &[BoundaryMachineId],
    sorted_selected_requirements: &[BoundaryMachineId],
    numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
    callbacks: Option<&[terminal_semantics::callable_values::CallableInvocationRoot]>,
) -> Option<(ClosedLogicalProviderReach, bool)> {
    let DirectCloseContext {
        provider_reach,
        program,
        target,
        machine_id_bound,
    } = context;
    let module = provider_reach.module();
    if entry_roots.is_empty() {
        return None;
    }
    let callbacks = callbacks?;
    if callbacks
        .windows(2)
        .any(|pair| (pair[0].caller, pair[0].operation) >= (pair[1].caller, pair[1].operation))
    {
        return None;
    }
    provider_reach.with_direct_cache(|cache| {
        for root in callbacks {
            if root.entries.windows(2).any(|pair| pair[0] >= pair[1]) {
                return None;
            }
            let caller_pos =
                crate::direct_reach::machine_position_in(&module.machines, root.caller)?;
            let caller = &module.machines[caller_pos];
            let mut found = 0usize;
            for block in &caller.blocks {
                for operation in &block.operations {
                    if operation.id == root.operation {
                        if !matches!(
                            operation.kind,
                            terminal_psi::OperationKind::BoundaryCall { .. }
                        ) {
                            return None;
                        }
                        found += 1;
                    }
                }
            }
            if found != 1 {
                return None;
            }
            for &entry in &root.entries {
                let entry_pos = crate::direct_reach::machine_position_in(&module.machines, entry)?;
                if cache.machine_has_callable_param(entry_pos) {
                    return None;
                }
            }
        }
        let mut entry_positions = Vec::with_capacity(entry_roots.len());
        for &root in entry_roots {
            entry_positions.push(crate::direct_reach::machine_position_in(
                &module.machines,
                root,
            )?);
        }

        let boundary_bound = module
            .interfaces
            .boundary_machines
            .len()
            .saturating_mul(4)
            .saturating_add(64);
        let mut invoked_machines = InvokedMachineSet::with_dense_bound(machine_id_bound);
        let mut reached_boundaries = InvokedMachineSet::with_dense_bound(boundary_bound);
        // A unique checked candidate for a selected provider can extend the
        // current wave immediately. This is only a batching hint. The ordinary
        // selection must confirm every such edge before we accept the closure.
        let mut choices: Vec<_> = module
            .interfaces
            .provider_selections
            .iter()
            .filter(|choice| {
                choice.target.as_ref() == target
                    && choice.composition_mode
                        != semantic_vocabulary::source_selections::CompositionMode::Independent
            })
            .map(|choice| (choice.provider_identity, choice.provider_declaration))
            .collect();
        choices.sort_unstable();
        let mut candidates = Vec::new();
        for row in &module.interfaces.provider_candidates {
            if choices
                .binary_search(&(row.provider_identity, row.provider_declaration.identity()))
                .is_ok()
            {
                candidates.push(CallableBoundaryImplementation {
                    boundary: row.boundary,
                    machine: row.candidate,
                });
            }
        }
        candidates.sort_unstable();
        candidates.dedup();
        let mut predicted = Vec::new();
        let mut machine_queue: Vec<(MachineId, usize)> = Vec::new();
        let mut machine_cursor = 0usize;
        let mut walked_roots: Vec<MachineId> = Vec::new();
        let mut bindings: Vec<CallableBoundaryImplementation> = Vec::new();
        let mut next_bindings: Vec<CallableBoundaryImplementation> = Vec::new();
        let mut reached: Vec<BoundaryMachineId> = Vec::new();
        let mut selection_reached: Vec<BoundaryMachineId> = Vec::new();
        let mut extra_scalar_boundaries: Vec<BoundaryMachineId> = Vec::new();
        let mut needed_selected = false;
        // When `selected_requirements` is non-empty, converge the entry-only
        // closure first on this warm cache, snapshot it if any selected
        // requirement was not already reached from `entry_roots`, and then
        // continue monotonically into the full closure.
        let mut in_selected_phase = sorted_selected_requirements.is_empty();
        let mut entry_only_closed: Option<ClosedLogicalProviderReach> = None;
        let mut propagation = crate::direct_reach::DirectCallablePropagation::default();
        propagation.clear(module.machines.len());
        let mut reached_boundary_callable_args: Vec<(usize, BoundaryMachineId, usize)> = Vec::new();
        let mut resolved_targets: Vec<(MachineId, usize)> = Vec::new();

        for (&root, &root_pos) in entry_roots.iter().zip(&entry_positions) {
            if invoked_machines.insert(root) {
                walked_roots.push(root);
                machine_queue.push((root, root_pos));
            }
        }

        let has_scalar_apps = !module.scalars.scalar_applications.declarations().is_empty();
        loop {
            let bindings_sorted =
                bindings.len() > 1 && bindings.is_sorted_by_key(|row| row.boundary);
            loop {
                while machine_cursor < machine_queue.len() {
                    let (machine_id, machine_pos) = machine_queue[machine_cursor];
                    machine_cursor += 1;
                    cache.ensure_machine(module, machine_pos)?;
                    let row = cache.row_if_ready(machine_pos)?;
                    for call in &row.machine_calls {
                        if !call.reachable {
                            continue;
                        }
                        let callee_id = module.machines[call.callee_pos].id;
                        if invoked_machines.insert(callee_id) {
                            machine_queue.push((callee_id, call.callee_pos));
                        }
                        if propagation.propagate_bindings(
                            machine_pos,
                            call.callee_pos,
                            &call.callable_args,
                        ) && cache.row_if_ready(call.callee_pos).is_some()
                        {
                            propagation.mark_dirty(call.callee_pos);
                        }
                    }
                    for (boundary_call_index, call) in row.boundary_calls.iter().enumerate() {
                        if !call.reachable {
                            continue;
                        }
                        if cache.is_step_activation(call.boundary_slot) {
                            return None;
                        }
                        if reached_boundaries.insert_raw(call.boundary_id.get()) {
                            reached.push(call.boundary_id);
                            if call.callable_args.is_empty() && !candidates.is_empty() {
                                let first = candidates
                                    .partition_point(|row| row.boundary < call.boundary_id);
                                if let Some(row) = candidates.get(first)
                                    && row.boundary == call.boundary_id
                                    && !candidates
                                        .get(first + 1)
                                        .is_some_and(|next| next.boundary == call.boundary_id)
                                    && invoked_machines.insert(row.machine)
                                {
                                    let position = crate::direct_reach::machine_position_in(
                                        &module.machines,
                                        row.machine,
                                    )?;
                                    machine_queue.push((row.machine, position));
                                    predicted.push(*row);
                                }
                            }
                        }
                        if !call.callable_args.is_empty() {
                            reached_boundary_callable_args.push((
                                machine_pos,
                                call.boundary_id,
                                boundary_call_index,
                            ));
                        }
                        if let Some(bound) = lookup_implementation_boundary(
                            &bindings,
                            bindings_sorted,
                            call.boundary_id,
                        ) {
                            let target_pos = crate::direct_reach::machine_position_in(
                                &module.machines,
                                bound.machine,
                            )?;
                            if invoked_machines.insert(bound.machine) {
                                machine_queue.push((bound.machine, target_pos));
                            }
                            if propagation.propagate_bindings(
                                machine_pos,
                                target_pos,
                                &call.callable_args,
                            ) && cache.row_if_ready(target_pos).is_some()
                            {
                                propagation.mark_dirty(target_pos);
                            }
                        }
                        if !callbacks.is_empty()
                            && let Some(op_id) = call.operation_id
                            && let Ok(cb_idx) = callbacks
                                .binary_search_by_key(&(machine_id, op_id), |callback| {
                                    (callback.caller, callback.operation)
                                })
                        {
                            for &entry in &callbacks[cb_idx].entries {
                                let entry_pos = crate::direct_reach::machine_position_in(
                                    &module.machines,
                                    entry,
                                )?;
                                if invoked_machines.insert(entry) {
                                    machine_queue.push((entry, entry_pos));
                                }
                            }
                        }
                    }
                    for site in &row.call_machines {
                        propagation.resolve_call_machine_targets(
                            module,
                            machine_pos,
                            site,
                            &mut resolved_targets,
                        )?;
                        for &(target_id, target_pos) in &resolved_targets {
                            if invoked_machines.insert(target_id) {
                                machine_queue.push((target_id, target_pos));
                            }
                            if propagation.propagate_bindings(
                                machine_pos,
                                target_pos,
                                &site.callable_args,
                            ) && cache.row_if_ready(target_pos).is_some()
                            {
                                propagation.mark_dirty(target_pos);
                            }
                        }
                    }
                }
                let Some(dirty_pos) = propagation.pop_dirty() else {
                    break;
                };
                let row = cache.row_if_ready(dirty_pos)?;
                for call in &row.machine_calls {
                    if !call.reachable || call.callable_args.is_empty() {
                        continue;
                    }
                    if propagation.propagate_bindings(
                        dirty_pos,
                        call.callee_pos,
                        &call.callable_args,
                    ) && cache.row_if_ready(call.callee_pos).is_some()
                    {
                        propagation.mark_dirty(call.callee_pos);
                    }
                }
                for call in &row.boundary_calls {
                    if !call.reachable || call.callable_args.is_empty() {
                        continue;
                    }
                    if let Some(bound) =
                        lookup_implementation_boundary(&bindings, bindings_sorted, call.boundary_id)
                    {
                        let target_pos = crate::direct_reach::machine_position_in(
                            &module.machines,
                            bound.machine,
                        )?;
                        if propagation.propagate_bindings(
                            dirty_pos,
                            target_pos,
                            &call.callable_args,
                        ) && cache.row_if_ready(target_pos).is_some()
                        {
                            propagation.mark_dirty(target_pos);
                        }
                    }
                }
                for site in &row.call_machines {
                    propagation.resolve_call_machine_targets(
                        module,
                        dirty_pos,
                        site,
                        &mut resolved_targets,
                    )?;
                    for &(target_id, target_pos) in &resolved_targets {
                        if invoked_machines.insert(target_id) {
                            machine_queue.push((target_id, target_pos));
                        }
                        if propagation.propagate_bindings(
                            dirty_pos,
                            target_pos,
                            &site.callable_args,
                        ) && cache.row_if_ready(target_pos).is_some()
                        {
                            propagation.mark_dirty(target_pos);
                        }
                    }
                }
            }

            if in_selected_phase
                && needed_selected
                && !sorted_selected_requirements.is_empty()
                && !bindings.is_empty()
            {
                let mut added_selected = false;
                for binding in &bindings {
                    if sorted_contains_boundary(sorted_selected_requirements, binding.boundary)
                        && invoked_machines.insert(binding.machine)
                    {
                        let target_pos = crate::direct_reach::machine_position_in(
                            &module.machines,
                            binding.machine,
                        )?;
                        walked_roots.push(binding.machine);
                        machine_queue.push((binding.machine, target_pos));
                        added_selected = true;
                    }
                }
                if added_selected {
                    continue;
                }
            }
            selection_reached.clear();
            selection_reached.extend_from_slice(&reached);
            for &boundary in &extra_scalar_boundaries {
                if !reached_boundaries.contains_raw(boundary.get()) {
                    selection_reached.push(boundary);
                }
            }
            if in_selected_phase {
                selection_reached.extend(selected_requirements.iter().copied());
            }
            if selection_reached.len() > 1 {
                if !selection_reached.is_sorted() {
                    selection_reached.sort_unstable();
                }
                selection_reached.dedup();
            }
            let selected = terminal_semantics::logical_providers::ClosedLogicalProviders::select(
                module,
                program,
                target,
                &selection_reached,
            )
            .ok()?;
            next_bindings.clear();
            for provider in selected.providers() {
                if provider.choice.composition_mode
                    == semantic_vocabulary::source_selections::CompositionMode::Independent
                {
                    continue;
                }
                for row in &provider.rows {
                    let terminal_semantics::logical_providers::LogicalRealization::Checked(
                        positions,
                    ) = &row.realization
                    else {
                        continue;
                    };
                    for &position in positions {
                        let candidate = &module.interfaces.provider_candidates[position];
                        next_bindings.push(CallableBoundaryImplementation {
                            boundary: candidate.boundary,
                            machine: candidate.candidate,
                        });
                    }
                }
            }
            if let Some(support) = numeric_support
                && support.target == target
            {
                for &boundary in &selection_reached {
                    let Some(boundary_slot) = crate::direct_reach::boundary_position_in(
                        &module.interfaces.boundary_machines,
                        boundary,
                    ) else {
                        continue;
                    };
                    let declaration = &module.interfaces.boundary_machines[boundary_slot];
                    if !declaration.declaration.as_ref().is_some_and(|callable| {
                        callable.execution
                            == terminal_psi::CheckedBoundaryExecution::NumericPrimitive
                    }) {
                        continue;
                    }
                    let Some(
                        language_core::float_operations::NumericOperationSupport::CheckedMachine(
                            expected,
                        ),
                    ) = declaration
                        .numeric_intrinsic
                        .and_then(|meaning| {
                            terminal_semantics::numeric_primitives::float_declaration(meaning).ok()
                        })
                        .and_then(|operation| support.support_for_operation(operation.id))
                    else {
                        continue;
                    };
                    let (_, candidate) =
                        terminal_semantics::numeric_primitives::checked_float_machine_candidate(
                            module, boundary, expected,
                        )
                        .ok()?;
                    next_bindings.push(CallableBoundaryImplementation {
                        boundary: candidate.boundary,
                        machine: candidate.candidate,
                    });
                }
            }
            if next_bindings.len() > 1 {
                if !next_bindings.is_sorted() {
                    next_bindings.sort_unstable();
                }
                next_bindings.dedup();
            }
            if next_bindings
                .windows(2)
                .any(|pair| pair[0].boundary == pair[1].boundary)
            {
                return None;
            }
            if predicted
                .drain(..)
                .any(|row| next_bindings.binary_search(&row).is_err())
            {
                return None;
            }
            if next_bindings == bindings {
                let mut converged_overlay = None;
                if has_scalar_apps && !walked_roots.is_empty() {
                    let graph = provider_reach
                        .analyses()
                        .ok()?
                        .calls()
                        .with_boundary_calls(bindings.iter().map(|row| (row.boundary, row.machine)))
                        .ok()?;
                    let scalar_roots = graph
                        .scalar_evaluation_roots(&walked_roots, Some(target))
                        .ok()?;
                    let bindings_sorted =
                        bindings.len() > 16 && bindings.is_sorted_by_key(|row| row.boundary);
                    let mut discovered_scalar = false;
                    for &root in &scalar_roots {
                        match root {
                            semantic_vocabulary::TargetMachineCallable::Machine(machine) => {
                                if invoked_machines.insert(machine) {
                                    let machine_pos = crate::direct_reach::machine_position_in(
                                        &module.machines,
                                        machine,
                                    )?;
                                    walked_roots.push(machine);
                                    machine_queue.push((machine, machine_pos));
                                    discovered_scalar = true;
                                }
                            }
                            semantic_vocabulary::TargetMachineCallable::Boundary(boundary) => {
                                if !reached_boundaries.contains_raw(boundary.get()) {
                                    extra_scalar_boundaries.push(boundary);
                                    reached_boundaries.insert_raw(boundary.get());
                                    reached.push(boundary);
                                    discovered_scalar = true;
                                }
                                if let Some(row) = lookup_implementation_boundary(
                                    &bindings,
                                    bindings_sorted,
                                    boundary,
                                ) && invoked_machines.insert(row.machine)
                                {
                                    let machine_pos = crate::direct_reach::machine_position_in(
                                        &module.machines,
                                        row.machine,
                                    )?;
                                    walked_roots.push(row.machine);
                                    machine_queue.push((row.machine, machine_pos));
                                    discovered_scalar = true;
                                }
                            }
                        }
                    }
                    if discovered_scalar {
                        continue;
                    }
                    let mut checked_roots = walked_roots.clone();
                    if checked_roots.len() > 1 {
                        if !checked_roots.is_sorted() {
                            checked_roots.sort_unstable();
                        }
                        checked_roots.dedup();
                    }
                    converged_overlay = Some(BoundaryOverlay {
                        graph,
                        module,
                        bindings: bindings.clone().into_boxed_slice(),
                        target: Box::from(target),
                        checked_roots: checked_roots.into_boxed_slice(),
                        scalar_roots: scalar_roots.into_boxed_slice(),
                    });
                }
                if !in_selected_phase {
                    let all_selected_reached = sorted_selected_requirements
                        .iter()
                        .all(|boundary| reached_boundaries.contains_raw(boundary.get()));
                    if !all_selected_reached {
                        entry_only_closed = Some(ClosedLogicalProviderReach {
                            entry: entry_roots.first().copied(),
                            selected_requirements: Vec::new(),
                            selection: selected,
                            bindings: bindings.clone(),
                            entry_only: None,
                        });
                        in_selected_phase = true;
                        needed_selected = true;
                        continue;
                    }
                }
                if let Some(boundary_overlay) = converged_overlay {
                    *overlay = Some(boundary_overlay);
                }
                return Some((
                    ClosedLogicalProviderReach {
                        entry: entry_roots.first().copied(),
                        selected_requirements: selected_requirements.to_vec(),
                        selection: selected,
                        bindings,
                        entry_only: entry_only_closed.map(std::sync::Arc::new),
                    },
                    !needed_selected,
                ));
            }
            if !sorted_subset_of(&bindings, &next_bindings) {
                return None;
            }
            // Enqueue only the target machines of newly bound boundaries that were
            // already reached in earlier waves (already-walked machines never need
            // re-traversal!). Also propagate any callable arguments passed to newly
            // bound boundaries.
            for row in &next_bindings {
                if lookup_implementation_boundary(&bindings, bindings_sorted, row.boundary)
                    .is_none()
                    && reached_boundaries.contains_raw(row.boundary.get())
                {
                    let target_pos =
                        crate::direct_reach::machine_position_in(&module.machines, row.machine)?;
                    if invoked_machines.insert(row.machine) {
                        machine_queue.push((row.machine, target_pos));
                    }
                    if !reached_boundary_callable_args.is_empty() {
                        for &(caller_pos, boundary_id, call_index) in
                            &reached_boundary_callable_args
                        {
                            if boundary_id != row.boundary {
                                continue;
                            }
                            let caller_row = cache.row_if_ready(caller_pos)?;
                            if propagation.propagate_bindings(
                                caller_pos,
                                target_pos,
                                &caller_row.boundary_calls[call_index].callable_args,
                            ) && cache.row_if_ready(target_pos).is_some()
                            {
                                propagation.mark_dirty(target_pos);
                            }
                        }
                    }
                }
            }
            bindings.clear();
            bindings.extend_from_slice(&next_bindings);
        }
    })
}

fn close_roots_with_analyses<'a>(
    provider_reach: &'a ProviderReach<'_>,
    program: terminal_psi::TerminalPsiIdentity,
    analyses: Option<&ModuleAnalyses<'_>>,
    target: &str,
    entry_roots: &[MachineId],
    selected_requirements: &[BoundaryMachineId],
    numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
    overlay: &mut Option<BoundaryOverlay<'a>>,
) -> Result<(ClosedLogicalProviderReach, bool), Vec<Diagnostic>> {
    let module = provider_reach.module();
    let sorted_selected_requirements = normalize_sorted_boundaries(selected_requirements);
    let mut bindings = Vec::new();
    let mut reached = Vec::new();
    let machine_id_bound = module
        .machines
        .iter()
        .map(|machine| machine.id.get() as usize)
        .max()
        .map_or(0, |max_id| max_id.saturating_add(1))
        .min(module.machines.len().saturating_mul(4).saturating_add(64));
    let mut invoked_machines = InvokedMachineSet::with_dense_bound(machine_id_bound);
    let callbacks = if module
        .interfaces
        .callback_applications
        .iter()
        .any(|row| row.entry_admitted && row.boundary.is_some())
    {
        terminal_semantics::callable_values::callback_roots(module).ok()
    } else {
        Some(Default::default())
    };
    if let Some(outcome) = try_direct_close_roots(
        DirectCloseContext {
            provider_reach,
            program,

            target,
            machine_id_bound,
        },
        overlay,
        entry_roots,
        selected_requirements,
        &sorted_selected_requirements,
        numeric_support,
        callbacks.as_deref(),
    ) {
        return Ok(outcome);
    }
    // Defer whole-module `scalar_evaluation_roots` until the callable/provider
    // binding fixpoint stabilizes. Both operators are monotone over the same
    // finite `(bindings, reached)` lattice, so chaotic iteration converges to
    // the exact same least fixpoint while avoiding redundant `StorageTypeGraph`
    // and callable-closure scans on every intermediate provider wave.
    let mut extra_scalar_roots: Vec<MachineId> = Vec::new();
    let mut extra_scalar_boundaries: Vec<BoundaryMachineId> = Vec::new();
    let mut walked_roots: Vec<MachineId> = Vec::new();
    let mut needed_selected = false;
    loop {
        let analyses = analyses.map_or_else(|| provider_reach.analyses(), Ok);
        let reach = analyses
            .map(|analyses| {
                BoundaryCallReach::with_callbacks(analyses, &bindings, callbacks.as_ref())
            })
            .map_err(|error| vec![defect(error.to_owned())]);
        let reach_calls = |entry| {
            reach
                .as_ref()
                .map_err(Clone::clone)?
                .reach_calls_only(entry)
                .map_err(|error| vec![error])
        };
        reached.clear();
        invoked_machines.clear();
        walked_roots.clear();
        for &root in entry_roots {
            if !invoked_machines.contains(root) {
                walked_roots.push(root);
                let sub = reach_calls(root)?;
                reached.extend(sub.boundaries);
                if !sub.reached_machines.is_empty() {
                    invoked_machines.mark_all(&sub.reached_machines);
                }
            }
        }
        // Walk callback-free selected provider roots before those with
        // callable formals and accumulate reached machines, so a selected
        // provider called by another selected root (such as a physical
        // entry adapter calling a scoped callback helper) receives its
        // concrete caller actuals instead of being analyzed as an uncalled
        // root with unresolved callback arrivals.
        if !sorted_selected_requirements.is_empty() && !bindings.is_empty() {
            let mut selected_bindings: Vec<(bool, &CallableBoundaryImplementation)> = bindings
                .iter()
                .filter(|binding| {
                    sorted_contains_boundary(&sorted_selected_requirements, binding.boundary)
                })
                .map(|binding| {
                    let has_callable_formal =
                        module.machine(binding.machine).is_some_and(|machine| {
                            machine.parameters.iter().any(|parameter| {
                                matches!(
                                    parameter.scalar_type,
                                    semantic_vocabulary::ScalarType::Callable(_)
                                )
                            })
                        });
                    (has_callable_formal, binding)
                })
                .collect();
            if selected_bindings.len() > 1
                && !selected_bindings.is_sorted_by_key(|&(has_callable_formal, binding)| {
                    (has_callable_formal, binding.boundary, binding.machine)
                })
            {
                selected_bindings.sort_unstable_by_key(|&(has_callable_formal, binding)| {
                    (has_callable_formal, binding.boundary, binding.machine)
                });
            }
            for (_, binding) in selected_bindings {
                if !invoked_machines.contains(binding.machine) {
                    needed_selected = true;
                    walked_roots.push(binding.machine);
                    let sub = reach_calls(binding.machine)?;
                    reached.extend(sub.boundaries);
                    if !sub.reached_machines.is_empty() {
                        invoked_machines.mark_all(&sub.reached_machines);
                    }
                }
            }
        }
        for &root in &extra_scalar_roots {
            if !invoked_machines.contains(root) {
                walked_roots.push(root);
                let sub = reach_calls(root)?;
                reached.extend(sub.boundaries);
                if !sub.reached_machines.is_empty() {
                    invoked_machines.mark_all(&sub.reached_machines);
                }
            }
        }
        reached.extend(extra_scalar_boundaries.iter().copied());
        if !needed_selected && !sorted_selected_requirements.is_empty() {
            if reached.len() > 1 && !reached.is_sorted() {
                reached.sort_unstable();
            }
            if !sorted_selected_requirements
                .iter()
                .all(|boundary| sorted_contains_boundary(&reached, *boundary))
            {
                needed_selected = true;
            }
        }
        reached.extend(selected_requirements.iter().copied());
        if reached.len() > 1 {
            if !reached.is_sorted() {
                reached.sort_unstable();
            }
            reached.dedup();
        }
        let selected = terminal_semantics::logical_providers::ClosedLogicalProviders::select(
            module, program, target, &reached,
        )
        .map_err(|error| {
            vec![
                Diagnostic::error(error.diagnostic(module))
                    .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]
        })?;
        let mut next = Vec::new();
        for provider in selected.providers() {
            // A receiving compilation reaches the independent requirement. Its supplier
            // closes the implementation in the supplier's own artifact.
            if provider.choice.composition_mode
                == semantic_vocabulary::source_selections::CompositionMode::Independent
            {
                continue;
            }
            for row in &provider.rows {
                let terminal_semantics::logical_providers::LogicalRealization::Checked(positions) =
                    &row.realization
                else {
                    // Sealed physical operations have no Omega body to traverse.
                    continue;
                };
                for &position in positions {
                    let candidate = &module.interfaces.provider_candidates[position];
                    next.push(CallableBoundaryImplementation {
                        boundary: candidate.boundary,
                        machine: candidate.candidate,
                    });
                }
            }
        }
        if let Some(support) = numeric_support
            && support.target == target
        {
            for &boundary in &reached {
                let Some(declaration) = module.boundary_machine(boundary) else {
                    continue;
                };
                if !declaration.declaration.as_ref().is_some_and(|callable| {
                    callable.execution == terminal_psi::CheckedBoundaryExecution::NumericPrimitive
                }) {
                    continue;
                }
                let Some(requirement) = module.identities.text(declaration.identity) else {
                    continue;
                };
                if let Some(
                    language_core::float_operations::NumericOperationSupport::CheckedMachine(
                        expected,
                    ),
                ) = declaration
                    .numeric_intrinsic
                    .and_then(|meaning| {
                        terminal_semantics::numeric_primitives::float_declaration(meaning).ok()
                    })
                    .and_then(|operation| support.support_for_operation(operation.id))
                {
                    let (_, candidate) =
                            terminal_semantics::numeric_primitives::checked_float_machine_candidate(
                                module, boundary, expected,
                            )
                            .map_err(|reason| {
                                vec![Diagnostic::error(format!(
                                    "canonical float operation `{requirement}` on target `{target}` requires checked machine `{}`: {reason}",
                                    expected.machine
                                )).with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid)]
                            })?;
                    next.push(CallableBoundaryImplementation {
                        boundary: candidate.boundary,
                        machine: candidate.candidate,
                    });
                }
            }
        }
        if next.len() > 1 {
            if !next.is_sorted() {
                next.sort_unstable();
            }
            next.dedup();
        }
        if next
            .windows(2)
            .any(|pair| pair[0].boundary == pair[1].boundary)
        {
            return Err(vec![
                Diagnostic::error(
                    "chosen provider has competing exact bodies for one boundary application",
                )
                .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]);
        }
        if next == bindings {
            if !walked_roots.is_empty() {
                let scalar_roots = reach
                    .as_ref()
                    .map_err(Clone::clone)?
                    .scalar_roots_for(&walked_roots, Some(target))
                    .map_err(|error| vec![error])?;
                let bindings_sorted =
                    bindings.len() > 16 && bindings.is_sorted_by_key(|row| row.boundary);
                let mut discovered_scalar = false;
                for root in scalar_roots {
                    match root {
                        semantic_vocabulary::TargetMachineCallable::Machine(machine) => {
                            if !invoked_machines.contains(machine)
                                && !extra_scalar_roots.contains(&machine)
                            {
                                extra_scalar_roots.push(machine);
                                discovered_scalar = true;
                            }
                        }
                        semantic_vocabulary::TargetMachineCallable::Boundary(boundary) => {
                            if !sorted_contains_boundary(&reached, boundary) {
                                extra_scalar_boundaries.push(boundary);
                                discovered_scalar = true;
                            }
                            if let Some(row) =
                                lookup_implementation_boundary(&bindings, bindings_sorted, boundary)
                                && !invoked_machines.contains(row.machine)
                                && !extra_scalar_roots.contains(&row.machine)
                            {
                                extra_scalar_roots.push(row.machine);
                                discovered_scalar = true;
                            }
                        }
                    }
                }
                if discovered_scalar {
                    if extra_scalar_boundaries.len() > 1 {
                        extra_scalar_boundaries.sort_unstable();
                        extra_scalar_boundaries.dedup();
                    }
                    if extra_scalar_roots.len() > 1 {
                        extra_scalar_roots.sort_unstable();
                        extra_scalar_roots.dedup();
                    }
                    continue;
                }
            }
            let entry_only = if needed_selected
                && !entry_roots.is_empty()
                && !selected_requirements.is_empty()
            {
                let mut ignored_overlay = None;
                close_roots_with_analyses(
                    provider_reach,
                    program,
                    analyses.ok(),
                    target,
                    entry_roots,
                    &[],
                    numeric_support,
                    &mut ignored_overlay,
                )
                .ok()
                .map(|(entry_closed, _)| std::sync::Arc::new(entry_closed))
            } else {
                None
            };
            return Ok((
                ClosedLogicalProviderReach {
                    entry: entry_roots.first().copied(),
                    selected_requirements: selected_requirements.to_vec(),
                    selection: selected,
                    bindings,
                    entry_only,
                },
                !needed_selected,
            ));
        }
        if !sorted_subset_of(&bindings, &next) {
            return Err(vec![
                Diagnostic::error(
                    "provider demand changed an already selected exact boundary body",
                )
                .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]);
        }
        bindings = next;
    }
}

fn sorted_subset_of<T: Ord>(previous: &[T], next: &[T]) -> bool {
    if previous.is_empty() {
        return true;
    }
    if previous.len() > next.len() {
        return false;
    }
    if previous.len() == next.len() {
        return previous == next;
    }
    if previous[0] < next[0] || previous[previous.len() - 1] > next[next.len() - 1] {
        return false;
    }
    let mut next_index = 0usize;
    for (previous_index, item) in previous.iter().enumerate() {
        if previous.len() - previous_index > next.len() - next_index {
            return false;
        }
        while next_index < next.len() && &next[next_index] < item {
            next_index += 1;
        }
        if next.get(next_index) != Some(item) {
            return false;
        }
        next_index += 1;
    }
    true
}

/// Install the checked bodies the source chose for this interpreter invocation.
/// Physical backings and independently produced components require their own admission.
pub fn admit_interpreted_providers(
    artifact: terminal_codec::TerminalExecutionView<'_>,
    target: Option<&str>,
) -> Result<crate::AdmittedProviderSelections, Vec<Diagnostic>> {
    use semantic_vocabulary::source_selections::CompositionMode;
    use terminal_semantics::logical_providers::LogicalRealization;
    let module = artifact.module();
    let mut selections = Vec::new();
    if let Some(target) = target
        && module
            .interfaces
            .provider_selections
            .iter()
            .any(|row| row.target.as_ref() == target)
    {
        let Some(semantic_vocabulary::TargetMachineCallable::Machine(entry)) = module.entry else {
            return Err(vec![
                Diagnostic::error("an interpreted Build requires a checked machine entry")
                    .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]);
        };
        let closure = ProviderReach::with_identity(module, artifact.identity())
            .close(ProviderClosureRequest {
                entry_roots: &[entry],
                ..ProviderClosureRequest::for_target(target)
            })?
            .closed;
        for provider in closure.selection().providers() {
            let name = module
                .identities
                .text(provider.choice.provider_declaration)
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error("interpreter provider lost its declaration")
                            .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
                    ]
                })?;
            if provider.choice.composition_mode == CompositionMode::Independent {
                return Err(vec![
                    Diagnostic::error(format!(
                        "interpreter provider `{name}` requires an admitted independent component"
                    ))
                    .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
                ]);
            }
            for row in &provider.rows {
                let LogicalRealization::Checked(positions) = &row.realization else {
                    return Err(
                        vec![Diagnostic::error(format!(
                        "interpreter provider `{name}` has no admitted external backing for `{}`",
                        row.requirement
                    )).with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid)],
                    );
                };
                for &position in positions {
                    let candidate = &module.interfaces.provider_candidates[position];
                    let identity =
                        module
                            .identities
                            .text(candidate.provider_identity)
                            .ok_or_else(|| {
                                vec![Diagnostic::error(
                                "interpreter provider lost its checked implementation identity",
                            ).with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid)]
                            })?;
                    selections.push(crate::ProviderInstallationSelection {
                        boundary: candidate.boundary,
                        candidate: candidate.candidate,
                        provider_declaration: name.into(),
                        provider_identity: identity.into(),
                    });
                }
            }
        }
        if selections.len() > 1 {
            if !selections.is_sorted() {
                selections.sort_unstable();
            }
            selections.dedup();
        }
    }
    crate::admit_provider_execution_installation(artifact, &selections).map_err(|error| {
        vec![
            Diagnostic::error(format!("interpreter provider installation: {error:?}"))
                .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
        ]
    })
}

struct InvokedMachineSet {
    dense_bound: usize, // Exclusive upper bound for direct bitset indexing; capped at `4 * machines + 64`.
    dense_words: Vec<u64>, // Bitset for `MachineId::get() < dense_bound`.
    overflow_slots: Option<std::sync::Arc<[u64]>>, // Open-addressed table for sparse IDs `>= dense_bound`; `0` is empty sentinel.
    overflow_count: usize,
}

impl InvokedMachineSet {
    fn with_dense_bound(dense_bound: usize) -> Self {
        Self {
            dense_bound,
            dense_words: vec![0u64; dense_bound.div_ceil(64)],
            overflow_slots: None,
            overflow_count: 0,
        }
    }

    #[inline]
    fn insert(&mut self, machine: MachineId) -> bool {
        self.insert_raw(machine.get())
    }

    #[inline]
    fn contains_raw(&self, raw: u64) -> bool {
        if let Ok(index) = usize::try_from(raw)
            && index < self.dense_bound
        {
            return (self.dense_words[index >> 6] & (1u64 << (index & 63))) != 0;
        }
        let Some(slots) = &self.overflow_slots else {
            return false;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_machine_id_raw(raw) as usize) & slot_mask;
        loop {
            let existing = slots[slot_position];
            if existing == 0 {
                return false;
            }
            if existing == raw {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    #[inline]
    fn insert_raw(&mut self, raw: u64) -> bool {
        if let Ok(index) = usize::try_from(raw)
            && index < self.dense_bound
        {
            let word = &mut self.dense_words[index >> 6];
            let bit = 1u64 << (index & 63);
            if (*word & bit) != 0 {
                return false;
            }
            *word |= bit;
            return true;
        }
        if self.contains_raw(raw) {
            return false;
        }
        self.insert_overflow(raw);
        true
    }

    fn clear(&mut self) {
        self.dense_words.fill(0);
        if self.overflow_count > 0 {
            if let Some(slots) = self
                .overflow_slots
                .as_mut()
                .and_then(std::sync::Arc::get_mut)
            {
                slots.fill(0);
            }
            self.overflow_count = 0;
        }
    }

    #[inline]
    fn contains(&self, id: semantic_vocabulary::MachineId) -> bool {
        let raw = id.get();
        if let Ok(index) = usize::try_from(raw)
            && index < self.dense_bound
        {
            return (self.dense_words[index >> 6] & (1u64 << (index & 63))) != 0;
        }
        let Some(slots) = &self.overflow_slots else {
            return false;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_machine_id_raw(raw) as usize) & slot_mask;
        loop {
            let existing = slots[slot_position];
            if existing == 0 {
                return false;
            }
            if existing == raw {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn mark_all(&mut self, ids: &[semantic_vocabulary::MachineId]) {
        for &id in ids {
            let raw = id.get();
            if let Ok(index) = usize::try_from(raw)
                && index < self.dense_bound
            {
                self.dense_words[index >> 6] |= 1u64 << (index & 63);
            } else {
                self.insert_overflow(raw);
            }
        }
    }

    fn insert_overflow(&mut self, raw: u64) {
        debug_assert!(raw != 0);
        let capacity = self.overflow_slots.as_ref().map_or(0, |slots| slots.len());
        if capacity == 0 {
            self.grow_overflow(32);
        } else if (self.overflow_count + 1) * 4 >= capacity * 3 {
            self.grow_overflow(capacity * 2);
        }
        let slots = self
            .overflow_slots
            .as_mut()
            .and_then(std::sync::Arc::get_mut)
            .expect("overflow invoked machine table initialized");
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_machine_id_raw(raw) as usize) & slot_mask;
        loop {
            let existing = slots[slot_position];
            if existing == 0 {
                slots[slot_position] = raw;
                self.overflow_count += 1;
                return;
            }
            if existing == raw {
                return;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn grow_overflow(&mut self, next_capacity: usize) {
        let mut next_slots = vec![0u64; next_capacity];
        let slot_mask = next_capacity - 1;
        if let Some(previous_slots) = self.overflow_slots.take() {
            for existing in previous_slots.iter().copied().filter(|&raw| raw != 0) {
                let mut slot_position = (mix_machine_id_raw(existing) as usize) & slot_mask;
                while next_slots[slot_position] != 0 {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                next_slots[slot_position] = existing;
            }
        }
        self.overflow_slots = Some(std::sync::Arc::from(next_slots));
    }
}

#[inline]
fn mix_machine_id_raw(mut value: u64) -> u64 {
    value ^= value >> 30;
    value = value.wrapping_mul(0xbf58476d1ce4e5b9);
    value ^= value >> 27;
    value = value.wrapping_mul(0x94d049bb133111eb);
    value ^ (value >> 31)
}

#[cfg(test)]
mod invoked_machine_set_tests {
    use super::InvokedMachineSet;
    use semantic_vocabulary::MachineId;

    #[test]
    fn invoked_machine_set_tracks_dense_bits_overflow_and_clear() {
        let mut set = InvokedMachineSet::with_dense_bound(130);
        let dense_ids: Vec<MachineId> = [1u64, 63, 64, 129]
            .into_iter()
            .map(|raw| MachineId::new(raw).unwrap())
            .collect();
        set.mark_all(&dense_ids);
        assert!(set.overflow_slots.is_none());
        for &id in &dense_ids {
            assert!(set.contains(id));
        }
        assert!(!set.contains(MachineId::new(65).unwrap()));

        let sparse_ids: Vec<MachineId> = (0..40u64)
            .rev()
            .map(|step| MachineId::new(5_000 + step * 13).unwrap())
            .collect();
        set.mark_all(&sparse_ids);
        assert!(set.overflow_slots.as_ref().is_some_and(|s| s.len() >= 64));
        for &id in &sparse_ids {
            assert!(set.contains(id));
        }
        assert!(!set.contains(MachineId::new(9_999).unwrap()));

        set.clear();
        assert_eq!(set.overflow_count, 0);
        assert!(!set.contains(MachineId::new(64).unwrap()));
        assert!(!set.contains(MachineId::new(5_000).unwrap()));
    }

    #[test]
    fn normalize_sorted_boundaries_allows_unsorted_selected_requirements_lookup() {
        use super::{normalize_sorted_boundaries, sorted_contains_boundary};
        use semantic_vocabulary::BoundaryMachineId;

        let boundary_machine_1 = BoundaryMachineId::new(1).unwrap();
        let boundary_machine_2 = BoundaryMachineId::new(2).unwrap();
        let boundary_machine_5 = BoundaryMachineId::new(5).unwrap();
        let boundary_machine_9 = BoundaryMachineId::new(9).unwrap();

        let unsorted = [
            boundary_machine_5,
            boundary_machine_1,
            boundary_machine_9,
            boundary_machine_1,
        ];
        assert!(!sorted_contains_boundary(&unsorted, boundary_machine_1));
        let normalized = normalize_sorted_boundaries(&unsorted);
        assert_eq!(
            normalized.as_ref(),
            &[boundary_machine_1, boundary_machine_5, boundary_machine_9]
        );
        assert!(sorted_contains_boundary(&normalized, boundary_machine_1));
        assert!(sorted_contains_boundary(&normalized, boundary_machine_5));
        assert!(sorted_contains_boundary(&normalized, boundary_machine_9));
        assert!(!sorted_contains_boundary(&normalized, boundary_machine_2));
    }

    #[test]
    fn direct_close_retains_entry_only_closure_when_selected_requirements_extend_reach() {
        use super::{ProviderClosureRequest, ProviderReach};
        use semantic_vocabulary::{
            BlockId, BoundaryMachineId, ContractId, EdgeId, MachineId, OperationId,
        };
        use terminal_psi::{
            Block, BoundaryCompletion, BoundaryDeclarationRole, BoundaryMachineDeclaration,
            BoundaryMachineResult, BoundaryRequirementKind, MachineContract,
            NominalDeclarationIdentity, Operation, OperationKind, OperationResult,
            RegisterTargetApplicability, TerminalIdentityTableBuilder, TerminalMachine,
            TerminalModule, Terminator,
        };

        let mut identities = TerminalIdentityTableBuilder::default();
        let owner_name = identities.intern("Demo");
        let reached_name = identities.intern("Demo::reached");
        let extra_name = identities.intern("Demo::unreached_selected");
        let entry = MachineId::new(1).unwrap();
        let reached_boundary = BoundaryMachineId::new(1).unwrap();
        let extra_boundary = BoundaryMachineId::new(2).unwrap();
        let block = BlockId::new(1).unwrap();
        let mut entry_block = Block::plain(
            block,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        );
        entry_block.operations = vec![Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: reached_boundary,
                arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                completion_receipts: Vec::new().into(),
            },
        )]
        .into();

        let nominal_owner = NominalDeclarationIdentity::new(owner_name);
        let make_boundary = |id, identity| BoundaryMachineDeclaration {
            id,
            identity,
            owner: nominal_owner.clone(),
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Trait,
            declaration: None,
            numeric_intrinsic: None,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            attachment: None,
            scalar_parameters: Vec::new(),
            structural_parameters: Vec::new(),
            parameter_order: Vec::new(),
            crash_routes: Vec::new(),
            result: BoundaryMachineResult::Unit,
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        };

        let mut module = TerminalModule::for_entry(entry);
        module.identities = identities.build();
        module.machines = vec![TerminalMachine {
            id: entry,
            entry: block,
            contract: MachineContract::empty(ContractId::new(1).unwrap()),
            blocks: vec![entry_block].into(),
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
        }];
        module.interfaces.boundary_machines = vec![
            make_boundary(reached_boundary, reached_name),
            make_boundary(extra_boundary, extra_name),
        ];

        let reach = ProviderReach::new(&module);
        let entry_only_direct = reach
            .close(ProviderClosureRequest {
                target: "linux_x86_64",
                entry_roots: &[entry],
                selected_requirements: &[],
                numeric_support: None,
                analyses: None,
            })
            .expect("entry-only close succeeds");
        assert!(entry_only_direct.selected_covered_by_entries);
        assert_eq!(entry_only_direct.closed.requirements(), &[reached_boundary]);
        assert!(entry_only_direct.closed.entry_only().is_none());

        // Selected requirement already reached from entry: covered without extra delta.
        let covered = reach
            .close(ProviderClosureRequest {
                target: "linux_x86_64",
                entry_roots: &[entry],
                selected_requirements: &[reached_boundary],
                numeric_support: None,
                analyses: None,
            })
            .expect("covered close succeeds");
        assert!(covered.selected_covered_by_entries);
        assert_eq!(covered.closed.requirements(), &[reached_boundary]);
        assert!(covered.closed.entry_only().is_none());

        // Selected requirement outside entry reach: full closure adds `extra_boundary`,
        // while `entry_only()` preserves the exact entry-only least fixpoint.
        let extended = reach
            .close(ProviderClosureRequest {
                target: "linux_x86_64",
                entry_roots: &[entry],
                selected_requirements: &[extra_boundary],
                numeric_support: None,
                analyses: None,
            })
            .expect("extended close succeeds");
        assert!(!extended.selected_covered_by_entries);
        assert_eq!(
            extended.closed.requirements(),
            &[reached_boundary, extra_boundary]
        );
        let retained_entry_only = extended
            .closed
            .entry_only()
            .expect("entry-only closure retained for downstream O(1) reuse");
        assert_eq!(retained_entry_only, &entry_only_direct.closed);
        assert_eq!(retained_entry_only.requirements(), &[reached_boundary]);
    }
}
