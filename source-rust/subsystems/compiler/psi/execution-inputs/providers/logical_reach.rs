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
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedLogicalProviderReach {
    entry: Option<MachineId>,
    selected_requirements: Vec<BoundaryMachineId>,
    selection: terminal_semantics::logical_providers::ClosedLogicalProviders,
    bindings: Vec<CallableBoundaryImplementation>,
}

impl ClosedLogicalProviderReach {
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
}

impl<'m> ProviderReach<'m> {
    pub fn new(module: &'m TerminalModule) -> Self {
        Self {
            module,
            identity: None,
            analyses: OnceCell::new(),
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
        }
    }

    pub(crate) fn module(&self) -> &'m TerminalModule {
        self.module
    }

    pub(crate) fn analyses(&self) -> Result<&ModuleAnalyses<'m>, &str> {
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

pub fn close_providers(
    module: &TerminalModule,
    target: &str,
    entry: Option<MachineId>,
    selected_requirements: &[BoundaryMachineId],
) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
    ProviderReach::new(module).close(target, entry, selected_requirements)
}

/// Close reached logical providers using an already-verified module identity
/// and shared [`ModuleAnalyses`], avoiding redundant module hashing and
/// whole-module callable-value projection.
pub fn close_providers_with_analyses(
    module: &TerminalModule,
    identity: terminal_psi::TerminalPsiIdentity,
    analyses: &ModuleAnalyses<'_>,
    target: &str,
    entry: Option<MachineId>,
    selected_requirements: &[BoundaryMachineId],
) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
    if !std::ptr::eq(analyses.module(), module) {
        return ProviderReach::with_identity(module, identity).close(
            target,
            entry,
            selected_requirements,
        );
    }
    let roots = entry.as_slice();
    let (closed, _) = close_roots_with_analyses(
        module,
        identity,
        Ok(analyses),
        target,
        roots,
        selected_requirements,
        None,
    )?;
    Ok(closed)
}

impl ProviderReach<'_> {
    pub fn close(
        &self,
        target: &str,
        entry: Option<MachineId>,
        selected_requirements: &[BoundaryMachineId],
    ) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
        self.close_with_numeric_support(target, entry, selected_requirements, None)
    }

    pub fn close_with_numeric_support(
        &self,
        target: &str,
        entry: Option<MachineId>,
        selected_requirements: &[BoundaryMachineId],
        numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
    ) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
        self.close_roots_with_numeric_support(
            target,
            entry.as_slice(),
            selected_requirements,
            numeric_support,
        )
    }

    pub fn close_roots_with_numeric_support(
        &self,
        target: &str,
        entry_roots: &[MachineId],
        selected_requirements: &[BoundaryMachineId],
        numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
    ) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
        let (closed, _) = self.close_roots_with_numeric_support_and_coverage(
            target,
            entry_roots,
            selected_requirements,
            numeric_support,
        )?;
        Ok(closed)
    }

    /// Close reached logical providers and also report whether every member of
    /// `selected_requirements` was already reached from `entry_roots` alone on
    /// every fixpoint iteration. When `true`, closing `entry_roots` with an empty
    /// `selected_requirements` slice yields the exact same closure.
    pub fn close_roots_with_numeric_support_and_coverage(
        &self,
        target: &str,
        entry_roots: &[MachineId],
        selected_requirements: &[BoundaryMachineId],
        numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
    ) -> Result<(ClosedLogicalProviderReach, bool), Vec<Diagnostic>> {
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
        // A module that repeats a machine is refused only when a question needs
        // the call graph, as before.
        close_roots_with_analyses(
            module,
            program,
            self.analyses(),
            target,
            entry_roots,
            selected_requirements,
            numeric_support,
        )
    }
}

/// Fast dense-ID incremental direct-edge provider closure.
///
/// Most programs (including `omega` / `tools/xtask` itself) contain zero dynamic
/// `CallMachine` invocations and zero `OwnedActivation` step workers, yet the
/// generic `callable_values()` fallback constructs a full `DescriptorMachine`
/// storage-flow graph for every machine in the module (~450-580 ms per call).
///
/// This pass walks CFG-reachable blocks of each reached machine **at most once**
/// using a recycled `InvokedMachineSet`, a dense `boundary_seen` bitset, and a
/// `u32` epoch-stamped block table. When new provider bindings arrive on later
/// waves, only the newly bound target machines are enqueued onto the existing
/// worklist. It handles direct machine calls, `InvokeNoNormal`, boundary calls,
/// `InvokeOwned` cleanup edges, callback registrar roots, selected provider
/// bindings, numeric primitive bindings, and `scalar_evaluation_roots`. On any
/// dynamic `CallMachine`, `OwnedActivation`, missing machine/boundary, invalid
/// callback registrar, or selection error, it returns `None` and the caller
/// executes the exact `BoundaryCallReach` loop unchanged (100% fail-closed,
/// identical least fixpoint).
#[allow(clippy::too_many_arguments)]
fn try_direct_close_roots(
    module: &TerminalModule,
    program: terminal_psi::TerminalPsiIdentity,
    analyses: &ModuleAnalyses<'_>,
    target: &str,
    entry_roots: &[MachineId],
    selected_requirements: &[BoundaryMachineId],
    sorted_selected_requirements: &[BoundaryMachineId],
    numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
    callbacks: Option<&[terminal_semantics::callable_values::CallableInvocationRoot]>,
    machine_id_bound: usize,
) -> Option<(ClosedLogicalProviderReach, bool)> {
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
    let fast_machine = |id: MachineId| -> Option<&terminal_psi::TerminalMachine> {
        if let Some(slot) = (id.get() as usize).checked_sub(1)
            && let Some(candidate) = module.machines.get(slot)
            && candidate.id == id
        {
            return Some(candidate);
        }
        module.machine(id)
    };
    let fast_boundary =
        |id: BoundaryMachineId| -> Option<&terminal_psi::BoundaryMachineDeclaration> {
            if let Some(slot) = (id.get() as usize).checked_sub(1)
                && let Some(candidate) = module.interfaces.boundary_machines.get(slot)
                && candidate.id == id
            {
                return Some(candidate);
            }
            module.boundary_machine(id)
        };
    for root in callbacks {
        if root.entries.windows(2).any(|pair| pair[0] >= pair[1]) {
            return None;
        }
        let caller = fast_machine(root.caller)?;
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
            fast_machine(entry)?;
        }
    }
    for &root in entry_roots {
        fast_machine(root)?;
    }

    let boundary_bound = module
        .interfaces
        .boundary_machines
        .len()
        .saturating_mul(4)
        .saturating_add(64);
    let mut invoked_machines = InvokedMachineSet::with_dense_bound(machine_id_bound);
    let mut reached_boundaries = InvokedMachineSet::with_dense_bound(boundary_bound);
    let mut machine_queue: Vec<MachineId> = Vec::new();
    let mut machine_cursor = 0usize;
    let mut walked_roots: Vec<MachineId> = Vec::new();
    let mut bindings: Vec<CallableBoundaryImplementation> = Vec::new();
    let mut next_bindings: Vec<CallableBoundaryImplementation> = Vec::new();
    let mut reached: Vec<BoundaryMachineId> = Vec::new();
    let mut selection_reached: Vec<BoundaryMachineId> = Vec::new();
    let mut extra_scalar_boundaries: Vec<BoundaryMachineId> = Vec::new();
    let mut block_queue: Vec<usize> = Vec::new();
    let mut block_epoch: Vec<u32> = Vec::new();
    let mut epoch = 0u32;
    let mut block_index_pairs: Vec<(semantic_vocabulary::BlockId, usize)> = Vec::new();
    let mut needed_selected = false;

    let check_boundary = |boundary: BoundaryMachineId| -> bool {
        let Some(decl) = fast_boundary(boundary) else {
            return false;
        };
        !matches!(
            decl.declaration
                .as_ref()
                .map(|declaration| declaration.execution),
            Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::StepFixed
                    | language_core::sealed_intrinsics::ActivationOperation::StepFixedProgress
                    | language_core::sealed_intrinsics::ActivationOperation::StepSplit
                    | language_core::sealed_intrinsics::ActivationOperation::StepSplitProgress
            ))
        )
    };

    let record_boundary = |boundary: BoundaryMachineId,
                           reached_boundaries: &mut InvokedMachineSet,
                           reached: &mut Vec<BoundaryMachineId>,
                           invoked_machines: &mut InvokedMachineSet,
                           machine_queue: &mut Vec<MachineId>,
                           bindings: &[CallableBoundaryImplementation],
                           bindings_sorted: bool|
     -> bool {
        if !check_boundary(boundary) {
            return false;
        }
        if reached_boundaries.insert_raw(boundary.get()) {
            reached.push(boundary);
        }
        if let Some(row) = lookup_implementation_boundary(bindings, bindings_sorted, boundary)
            && invoked_machines.insert(row.machine)
        {
            machine_queue.push(row.machine);
        }
        true
    };

    let drain_direct = |machine_queue: &mut Vec<MachineId>,
                        machine_cursor: &mut usize,
                        invoked_machines: &mut InvokedMachineSet,
                        reached_boundaries: &mut InvokedMachineSet,
                        reached: &mut Vec<BoundaryMachineId>,
                        bindings: &[CallableBoundaryImplementation],
                        bindings_sorted: bool,
                        block_queue: &mut Vec<usize>,
                        block_epoch: &mut Vec<u32>,
                        epoch: &mut u32,
                        block_index_pairs: &mut Vec<(semantic_vocabulary::BlockId, usize)>|
     -> bool {
        while *machine_cursor < machine_queue.len() {
            let machine_id = machine_queue[*machine_cursor];
            *machine_cursor += 1;
            let Some(machine) = fast_machine(machine_id) else {
                return false;
            };
            let blocks = &machine.blocks;
            let block_count = blocks.len();
            if block_count == 0 {
                return false;
            }
            let dense_blocks = blocks
                .iter()
                .enumerate()
                .all(|(block_position, block)| block.id.get() as usize == block_position + 1);
            if block_epoch.len() < block_count {
                block_epoch.resize(block_count, 0);
            }
            *epoch = epoch.wrapping_add(1);
            if *epoch == 0 {
                block_epoch.fill(0);
                *epoch = 1;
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
                if block_index_pairs.len() > 1 && !block_index_pairs.is_sorted_by_key(|&(id, _)| id)
                {
                    block_index_pairs.sort_unstable_by_key(|&(id, _)| id);
                }
                block_index_pairs
                    .binary_search_by_key(&machine.entry, |&(id, _)| id)
                    .ok()
                    .map(|entry_index| block_index_pairs[entry_index].1)
            };
            let Some(entry_pos) = entry_pos else {
                return false;
            };
            block_queue.clear();
            block_epoch[entry_pos] = *epoch;
            block_queue.push(entry_pos);
            let mut block_cursor = 0usize;
            while block_cursor < block_queue.len() {
                let block = &blocks[block_queue[block_cursor]];
                block_cursor += 1;
                for operation in &block.operations {
                    if matches!(
                        operation.kind,
                        terminal_psi::OperationKind::CallMachine { .. }
                    ) {
                        return false;
                    }
                    if let Some(invocation) = operation.declared_invocation() {
                        match invocation.callee {
                            semantic_vocabulary::TargetMachineCallable::Machine(callee) => {
                                if invoked_machines.insert(callee) {
                                    machine_queue.push(callee);
                                }
                            }
                            semantic_vocabulary::TargetMachineCallable::Boundary(boundary) => {
                                if !record_boundary(
                                    boundary,
                                    reached_boundaries,
                                    reached,
                                    invoked_machines,
                                    machine_queue,
                                    bindings,
                                    bindings_sorted,
                                ) {
                                    return false;
                                }
                                if !callbacks.is_empty()
                                    && let Ok(cb_idx) = callbacks.binary_search_by_key(
                                        &(machine_id, operation.id),
                                        |callback| (callback.caller, callback.operation),
                                    )
                                {
                                    for &entry in &callbacks[cb_idx].entries {
                                        if invoked_machines.insert(entry) {
                                            machine_queue.push(entry);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some((_, invocation)) = block.terminator.declared_invocation() {
                    match invocation.callee {
                        semantic_vocabulary::TargetMachineCallable::Machine(callee) => {
                            if invoked_machines.insert(callee) {
                                machine_queue.push(callee);
                            }
                        }
                        semantic_vocabulary::TargetMachineCallable::Boundary(boundary) => {
                            if !record_boundary(
                                boundary,
                                reached_boundaries,
                                reached,
                                invoked_machines,
                                machine_queue,
                                bindings,
                                bindings_sorted,
                            ) {
                                return false;
                            }
                        }
                    }
                } else if let Some(invocation) = block.terminator.module_invocation()
                    && invoked_machines.insert(invocation.callee)
                {
                    machine_queue.push(invocation.callee);
                }
                for (_, actions) in block.terminator.cleanup_rosters() {
                    for action in actions {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                            action
                            && invoked_machines.insert(cleanup.cleanup_machine)
                        {
                            machine_queue.push(cleanup.cleanup_machine);
                        }
                    }
                }
                for (_, successor) in block.terminator.successor_edge_iter() {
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
                        && block_epoch[successor_position] != *epoch
                    {
                        block_epoch[successor_position] = *epoch;
                        block_queue.push(successor_position);
                    }
                }
            }
        }
        true
    };

    for &root in entry_roots {
        if invoked_machines.insert(root) {
            walked_roots.push(root);
            machine_queue.push(root);
        }
    }

    let has_scalar_apps = !module.scalars.scalar_applications.declarations().is_empty();
    loop {
        let bindings_sorted = bindings.len() > 1 && bindings.is_sorted_by_key(|row| row.boundary);
        if !drain_direct(
            &mut machine_queue,
            &mut machine_cursor,
            &mut invoked_machines,
            &mut reached_boundaries,
            &mut reached,
            &bindings,
            bindings_sorted,
            &mut block_queue,
            &mut block_epoch,
            &mut epoch,
            &mut block_index_pairs,
        ) {
            return None;
        }
        if !needed_selected
            && !sorted_selected_requirements.is_empty()
            && !sorted_selected_requirements
                .iter()
                .all(|boundary| reached_boundaries.contains_raw(boundary.get()))
        {
            needed_selected = true;
        }
        if needed_selected && !sorted_selected_requirements.is_empty() && !bindings.is_empty() {
            for binding in &bindings {
                if sorted_contains_boundary(sorted_selected_requirements, binding.boundary)
                    && invoked_machines.insert(binding.machine)
                {
                    walked_roots.push(binding.machine);
                    machine_queue.push(binding.machine);
                }
            }
            if !drain_direct(
                &mut machine_queue,
                &mut machine_cursor,
                &mut invoked_machines,
                &mut reached_boundaries,
                &mut reached,
                &bindings,
                bindings_sorted,
                &mut block_queue,
                &mut block_epoch,
                &mut epoch,
                &mut block_index_pairs,
            ) {
                return None;
            }
        }
        selection_reached.clear();
        selection_reached.extend_from_slice(&reached);
        for &boundary in &extra_scalar_boundaries {
            if !reached_boundaries.contains_raw(boundary.get()) {
                selection_reached.push(boundary);
            }
        }
        selection_reached.extend(selected_requirements.iter().copied());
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
                let terminal_semantics::logical_providers::LogicalRealization::Checked(positions) =
                    &row.realization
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
                let Some(declaration) = fast_boundary(boundary) else {
                    continue;
                };
                if !declaration.declaration.as_ref().is_some_and(|callable| {
                    callable.execution == terminal_psi::CheckedBoundaryExecution::NumericPrimitive
                }) {
                    continue;
                }
                let Some(language_core::float_operations::NumericOperationSupport::CheckedMachine(
                    expected,
                )) = declaration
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
        if next_bindings == bindings {
            if has_scalar_apps && !walked_roots.is_empty() {
                let graph = analyses
                    .calls()
                    .with_boundary_calls(bindings.iter().map(|row| (row.boundary, row.machine)))
                    .ok()?;
                let scalar_roots = graph
                    .scalar_evaluation_roots(&walked_roots, Some(target))
                    .ok()?;
                let bindings_sorted =
                    bindings.len() > 16 && bindings.is_sorted_by_key(|row| row.boundary);
                let mut discovered_scalar = false;
                for root in scalar_roots {
                    match root {
                        semantic_vocabulary::TargetMachineCallable::Machine(machine) => {
                            if invoked_machines.insert(machine) {
                                walked_roots.push(machine);
                                machine_queue.push(machine);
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
                            if let Some(row) =
                                lookup_implementation_boundary(&bindings, bindings_sorted, boundary)
                                && invoked_machines.insert(row.machine)
                            {
                                walked_roots.push(row.machine);
                                machine_queue.push(row.machine);
                                discovered_scalar = true;
                            }
                        }
                    }
                }
                if discovered_scalar {
                    continue;
                }
            }
            return Some((
                ClosedLogicalProviderReach {
                    entry: entry_roots.first().copied(),
                    selected_requirements: selected_requirements.to_vec(),
                    selection: selected,
                    bindings,
                },
                !needed_selected,
            ));
        }
        if !sorted_subset_of(&bindings, &next_bindings) {
            return None;
        }
        // Enqueue only the target machines of newly bound boundaries that were
        // already reached in earlier waves (already-walked machines never need
        // re-traversal!).
        for row in &next_bindings {
            if lookup_implementation_boundary(&bindings, bindings_sorted, row.boundary).is_none()
                && reached_boundaries.contains_raw(row.boundary.get())
                && invoked_machines.insert(row.machine)
            {
                machine_queue.push(row.machine);
            }
        }
        bindings.clear();
        bindings.extend_from_slice(&next_bindings);
    }
}

fn close_roots_with_analyses(
    module: &TerminalModule,
    program: terminal_psi::TerminalPsiIdentity,
    analyses: Result<&ModuleAnalyses<'_>, &str>,
    target: &str,
    entry_roots: &[MachineId],
    selected_requirements: &[BoundaryMachineId],
    numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
) -> Result<(ClosedLogicalProviderReach, bool), Vec<Diagnostic>> {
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
    let callbacks = analyses
        .ok()
        .and_then(|_| terminal_semantics::callable_values::callback_roots(module).ok());
    if let Ok(analyses_ref) = analyses
        && let Some(outcome) = try_direct_close_roots(
            module,
            program,
            analyses_ref,
            target,
            entry_roots,
            selected_requirements,
            &sorted_selected_requirements,
            numeric_support,
            callbacks.as_deref(),
            machine_id_bound,
        )
    {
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
            return Ok((
                ClosedLogicalProviderReach {
                    entry: entry_roots.first().copied(),
                    selected_requirements: selected_requirements.to_vec(),
                    selection: selected,
                    bindings,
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
    let mut next_idx = 0usize;
    for (prev_idx, item) in previous.iter().enumerate() {
        if previous.len() - prev_idx > next.len() - next_idx {
            return false;
        }
        while next_idx < next.len() && &next[next_idx] < item {
            next_idx += 1;
        }
        if next.get(next_idx) != Some(item) {
            return false;
        }
        next_idx += 1;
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
        let closure = ProviderReach::with_identity(module, artifact.identity()).close(
            target,
            Some(entry),
            &[],
        )?;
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
                        provider_declaration: name.to_owned(),
                        provider_identity: identity.to_owned(),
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
    overflow_slots: Option<Box<[u64]>>, // Open-addressed table for sparse IDs `>= dense_bound`; `0` is empty sentinel.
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
            if let Some(slots) = &mut self.overflow_slots {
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
        let mut next_slots = vec![0u64; next_capacity].into_boxed_slice();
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
        self.overflow_slots = Some(next_slots);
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

        let b1 = BoundaryMachineId::new(1).unwrap();
        let b2 = BoundaryMachineId::new(2).unwrap();
        let b5 = BoundaryMachineId::new(5).unwrap();
        let b9 = BoundaryMachineId::new(9).unwrap();

        let unsorted = [b5, b1, b9, b1];
        assert!(!sorted_contains_boundary(&unsorted, b1));
        let normalized = normalize_sorted_boundaries(&unsorted);
        assert_eq!(normalized.as_ref(), &[b1, b5, b9]);
        assert!(sorted_contains_boundary(&normalized, b1));
        assert!(sorted_contains_boundary(&normalized, b5));
        assert!(sorted_contains_boundary(&normalized, b9));
        assert!(!sorted_contains_boundary(&normalized, b2));
    }
}
