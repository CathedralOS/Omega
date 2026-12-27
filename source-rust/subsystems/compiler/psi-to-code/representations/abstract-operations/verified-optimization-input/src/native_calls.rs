//! Seal checked implementations and inline backing on the admitted abstract program.
use super::{
    AdmittedLoweringFacts, VerifiedPsiOptimizationInput, checked_call,
    inline_views::has_inline_views,
};
use abstract_operations::{
    AbstractBoundaryResult, AbstractOperation, AbstractStructuralCallResult,
};
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId, PlaceId};
use std::borrow::Cow;
use terminal_semantics::{
    callable_values::CallableBoundaryImplementation,
    descriptor_results::{DescriptorAnalysis, DescriptorCallOrigin},
};

#[derive(Clone)]
struct SharedReusableGraph(
    std::sync::Arc<optimization_unit_semantics::descriptor_results::ReusableReferenceGraph>,
);

impl std::fmt::Debug for SharedReusableGraph {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_tuple("SharedReusableGraph")
            .field(&self.0.machines.len())
            .finish()
    }
}

#[derive(Debug, Default, Clone)]
pub(super) struct NativeCalls {
    reference_slots: crate::reference_slots::StoredEffectCatalog,
    reusable_reference_graph: Option<SharedReusableGraph>,
    private_entries: terminal_semantics::callable_values::CallableInvocationRoots,
    bindings: Vec<CheckedBinding>,
    bodies: Vec<CallableBoundaryImplementation>,
    results: Vec<CallResult>,
}

impl PartialEq for NativeCalls {
    fn eq(&self, other: &Self) -> bool {
        self.reference_slots == other.reference_slots
            && self.private_entries == other.private_entries
            && self.bindings == other.bindings
            && self.bodies == other.bodies
            && self.results == other.results
    }
}

impl Eq for NativeCalls {}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CheckedBinding {
    key: (MachineId, OperationId, BoundaryMachineId),
    machine: MachineId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CallResult {
    key: (MachineId, OperationId, PlaceId),
    origins: Vec<DescriptorCallOrigin>,
}

impl VerifiedPsiOptimizationInput {
    /// Called after provider admission, before handing the body to target lowering.
    pub fn seal_native_calls<Workers: optimization_unit::function_ranges::FunctionRanges>(
        &mut self,
        installation: Option<&provider_admission::AdmittedProviderInstallation>,
    ) -> Result<(), String> {
        let plan = &self.plan;
        if installation.is_some_and(|selected| selected.psi() != plan.psi) {
            return Err("provider installation belongs to another program".into());
        }
        let mut installed = installation
            .map(|selected| selected.installed_provider_calls())
            .unwrap_or_default();
        if installed.len() > 1
            && !installed
                .is_sorted_by_key(|call| (call.caller, call.invocation_site, call.boundary))
        {
            installed
                .sort_unstable_by_key(|call| (call.caller, call.invocation_site, call.boundary));
        }
        let mut calls = NativeCalls {
            private_entries: self.collect_private_entries()?,
            ..NativeCalls::default()
        };
        let mut owned_activation_boundaries: Vec<BoundaryMachineId> = plan
            .boundary_machines
            .iter()
            .filter(|boundary| {
                boundary.declaration.as_ref().is_some_and(|decl| {
                    matches!(
                        decl.execution,
                        terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
                    )
                })
            })
            .map(|boundary| boundary.id)
            .collect();
        if owned_activation_boundaries.len() > 1 {
            owned_activation_boundaries.sort_unstable();
            owned_activation_boundaries.dedup();
        }
        let scanned = optimization_unit::function_ranges::map_ranges::<Workers, _>(
            plan.functions.len(),
            |range| {
                let mut inline_views_by_type =
                    terminal_semantics::descriptor_results::FlatIdMap::new();
                let mut local_bindings = Vec::new();
                let mut local_bodies = Vec::new();
                let mut local_results = Vec::new();
                let mut local_pending = Vec::new();
                let mut local_has_borrow_at = false;
                let mut local_call_edges: Vec<MachineId> = Vec::new();
                let mut local_function_edges: Vec<(usize, bool)> = Vec::with_capacity(range.len());
                for function in &plan.functions[range] {
                    let mut reaches_opaque = false;
                    for operation in function.operations() {
                        if matches!(operation, AbstractOperation::BorrowAt { .. }) {
                            local_has_borrow_at = true;
                            continue;
                        }
                        if matches!(
                            operation,
                            AbstractOperation::Jump { .. }
                                | AbstractOperation::Conditional { .. }
                                | AbstractOperation::StructuralCase { .. }
                                | AbstractOperation::Return { .. }
                                | AbstractOperation::ReturnUnit { .. }
                                | AbstractOperation::ReturnStructural { .. }
                        ) {
                            for (_, actions) in operation.cleanup_rosters() {
                                for action in actions {
                                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(
                                        cleanup,
                                    ) = action
                                    {
                                        local_call_edges.push(cleanup.cleanup_machine);
                                    }
                                }
                            }
                            continue;
                        }
                        let (site, result) = if let AbstractOperation::BoundaryCall {
                            psi_operation,
                            boundary,
                            result,
                            ..
                        } = operation
                        {
                            if !owned_activation_boundaries.is_empty()
                                && owned_activation_boundaries.binary_search(boundary).is_ok()
                            {
                                reaches_opaque = true;
                            }
                            let key = (function.machine, (*psi_operation).into(), *boundary);
                            let provider = installed
                                .binary_search_by_key(&key, |call| {
                                    (call.caller, call.invocation_site, call.boundary)
                                })
                                .ok()
                                .map(|index| installed[index].provider.candidate);
                            let Some(machine) = provider else {
                                continue;
                            };
                            plan.function(machine)
                                .ok_or("missing checked boundary implementation")?;
                            local_call_edges.push(machine);
                            local_bindings.push(CheckedBinding {
                                key: (function.machine, *psi_operation, *boundary),
                                machine,
                            });
                            local_bodies.push(CallableBoundaryImplementation {
                                boundary: *boundary,
                                machine,
                            });
                            let AbstractBoundaryResult::Structural(result) = result else {
                                continue;
                            };
                            (*psi_operation, result)
                        } else if let AbstractOperation::CallStructural {
                            psi_operation,
                            callee,
                            result,
                            ..
                        } = operation
                        {
                            match callee.machine() {
                                Some(callee_machine) => local_call_edges.push(callee_machine),
                                None => reaches_opaque = true,
                            }
                            let AbstractStructuralCallResult::Structural { result, .. } = result
                            else {
                                continue;
                            };
                            (*psi_operation, result)
                        } else {
                            continue;
                        };
                        if matches!(
                            result.multiplicity,
                            terminal_psi::nonlinear_multiplicity_pair_pattern!()
                        ) {
                            let has_views = match inline_views_by_type.get(&result.structural_type)
                            {
                                Some(&existing) => existing,
                                None => {
                                    let computed = has_inline_views(&plan.structural_types, result);
                                    inline_views_by_type.insert(result.structural_type, computed);
                                    computed
                                }
                            }
                            .ok_or("call result has unresolved descriptor slots")?;
                            if has_views {
                                local_pending.push(local_results.len());
                            }
                        }
                        local_results.push(CallResult {
                            key: (function.machine, site, result.place),
                            origins: Vec::new(),
                        });
                    }
                    local_function_edges.push((local_call_edges.len(), reaches_opaque));
                }
                Ok::<_, String>((
                    local_bindings,
                    local_bodies,
                    local_results,
                    local_pending,
                    local_has_borrow_at,
                    local_call_edges,
                    local_function_edges,
                ))
            },
        );
        let mut pending = Vec::new();
        let mut has_borrow_at = false;
        let mut call_graph_offsets = Vec::with_capacity(plan.functions.len() + 1);
        call_graph_offsets.push(0usize);
        let mut call_graph_edges: Vec<MachineId> = Vec::new();
        let mut call_graph_opaque: Vec<bool> = Vec::with_capacity(plan.functions.len());
        for part in scanned {
            let (
                local_bindings,
                local_bodies,
                local_results,
                local_pending,
                local_has_borrow_at,
                local_call_edges,
                local_function_edges,
            ) = part?;
            has_borrow_at |= local_has_borrow_at;
            calls.bindings.extend(local_bindings);
            calls.bodies.extend(local_bodies);
            let result_base = calls.results.len();
            pending.extend(local_pending.into_iter().map(|offset| result_base + offset));
            calls.results.extend(local_results);
            let edge_base = call_graph_edges.len();
            call_graph_edges.extend(local_call_edges);
            for (local_end, opaque) in local_function_edges {
                call_graph_offsets.push(edge_base + local_end);
                call_graph_opaque.push(opaque);
            }
        }
        let call_graph = DescriptorCallGraph {
            offsets: call_graph_offsets,
            edges: call_graph_edges,
            opaque: call_graph_opaque,
        };
        if calls.bindings.len() > 1 && !calls.bindings.is_sorted_by_key(|row| row.key) {
            calls.bindings.sort_unstable_by_key(|row| row.key);
        }
        if calls
            .bindings
            .windows(2)
            .any(|pair| pair[0].key == pair[1].key)
        {
            return Err("duplicate checked boundary occurrence".into());
        }
        if calls.bodies.len() > 1 {
            if !calls.bodies.is_sorted() {
                calls.bodies.sort_unstable();
            }
            calls.bodies.dedup();
        }
        let seed = self
            .reconstruct_unit_with_context_taking::<Workers>(
                terminal_work::WorkSchedule::CURRENT.identity(),
            )
            .map_err(str::to_owned)?;
        let plan = &self.plan;
        let compute_views = || -> Result<Vec<(usize, Vec<DescriptorCallOrigin>)>, String> {
            if pending.is_empty() {
                return Ok(Vec::new());
            }
            let scoped = if has_borrow_at {
                None
            } else {
                call_graph.reachable_functions(
                    &seed,
                    pending.iter().map(|&index| calls.results[index].key.0),
                )
            };
            let graph = match scoped.as_deref() {
                Some(subset) => {
                    optimization_unit_semantics::descriptor_results::optimized_catalog_graph::<
                        Workers,
                    >(
                        subset.iter().copied(),
                        &plan.boundary_machines,
                        &plan.structural_types,
                        &plan.callables,
                        |function, node| {
                            if let AbstractOperation::BoundaryCall {
                                psi_operation,
                                boundary,
                                ..
                            } = &node.operation
                                && let Ok(index) = calls.bindings.binary_search_by_key(
                                    &(function.machine, *psi_operation, *boundary),
                                    |row| row.key,
                                )
                            {
                                return checked_call(
                                    &node.operation,
                                    plan.function(calls.bindings[index].machine)?,
                                )
                                .map(Cow::Owned);
                            }
                            Some(Cow::Borrowed(&node.operation))
                        },
                        // `reachable_descriptor_functions` only returns `Some`
                        // when zero functions contain `BorrowAt`.
                        Some(false),
                    )
                }
                None => optimization_unit_semantics::descriptor_results::optimized_catalog_graph::<
                    Workers,
                >(
                    seed.functions.iter(),
                    &plan.boundary_machines,
                    &plan.structural_types,
                    &plan.callables,
                    |function, node| {
                        if let AbstractOperation::BoundaryCall {
                            psi_operation,
                            boundary,
                            ..
                        } = &node.operation
                            && let Ok(index) = calls.bindings.binary_search_by_key(
                                &(function.machine, *psi_operation, *boundary),
                                |row| row.key,
                            )
                        {
                            return checked_call(
                                &node.operation,
                                plan.function(calls.bindings[index].machine)?,
                            )
                            .map(Cow::Owned);
                        }
                        Some(Cow::Borrowed(&node.operation))
                    },
                    None,
                ),
            }
            .ok_or("descriptor backing graph is unresolved")?;
            let mut by_machine: Vec<(MachineId, usize)> = pending
                .iter()
                .map(|&index| (calls.results[index].key.0, index))
                .collect();
            by_machine.sort_unstable_by_key(|&(machine, index)| (machine, index));
            let worker_count = Workers::workers();
            let resolved = if worker_count <= 1 || by_machine.len() <= 1 {
                let mut analysis =
                    DescriptorAnalysis::for_native_returned_views(&plan.structural_types, &graph);
                let mut rows = Vec::with_capacity(by_machine.len());
                for &(_, index) in &by_machine {
                    let row = &calls.results[index];
                    let origins = analysis.try_call_origins(row.key.0, row.key.2)?;
                    rows.push((index, origins));
                }
                rows
            } else {
                // Group queries by machine so every query on a machine shares its
                // worker-local prepared dataflow snapshots. Weight each machine by
                // its single dataflow-preparation cost plus linear query cost, then
                // schedule each lane bottom-up (post-order callees before callers)
                // so workers warm shared `OnceLock` summaries before heavy roots
                // query them instead of racing on the same shared callees.
                let postorder_ranks = call_graph.postorder_ranks(&seed);
                let mut groups: Vec<(usize, usize, usize, u32)> = Vec::new();
                let mut start = 0usize;
                while start < by_machine.len() {
                    let machine = by_machine[start].0;
                    let mut end = start + 1;
                    while end < by_machine.len() && by_machine[end].0 == machine {
                        end += 1;
                    }
                    let flow_weight = graph
                        .binary_search_by_key(&machine, |row| row.id)
                        .ok()
                        .map_or(1, |position| graph[position].flow.len().max(1));
                    let rank = lookup_function_slot(&seed.functions, machine)
                        .and_then(|slot| postorder_ranks.get(slot).copied())
                        .unwrap_or(u32::MAX);
                    let weight = flow_weight.saturating_add((end - start).saturating_mul(4));
                    groups.push((start, end, weight, rank));
                    start = end;
                }
                if groups.len() <= 1 {
                    let mut analysis = DescriptorAnalysis::for_native_returned_views(
                        &plan.structural_types,
                        &graph,
                    );
                    let mut rows = Vec::with_capacity(by_machine.len());
                    for &(_, index) in &by_machine {
                        let row = &calls.results[index];
                        let origins = analysis.try_call_origins(row.key.0, row.key.2)?;
                        rows.push((index, origins));
                    }
                    rows
                } else {
                    groups.sort_unstable_by_key(|group| std::cmp::Reverse(group.2));
                    let lane_count = worker_count.min(groups.len());
                    let mut lanes: Vec<Vec<(usize, usize, usize, u32)>> =
                        vec![Vec::new(); lane_count];
                    let mut lane_loads: Vec<usize> = vec![0; lane_count];
                    for group in groups {
                        let mut lightest_lane = 0usize;
                        for candidate in 1..lane_count {
                            if lane_loads[candidate] < lane_loads[lightest_lane] {
                                lightest_lane = candidate;
                            }
                        }
                        lanes[lightest_lane].push(group);
                        lane_loads[lightest_lane] =
                            lane_loads[lightest_lane].saturating_add(group.2);
                    }
                    for lane in &mut lanes {
                        lane.sort_unstable_by_key(|&(_, _, weight, rank)| (rank, weight));
                    }
                    let shared_table =
                        DescriptorAnalysis::new_returned_view_table(&plan.structural_types, &graph);
                    let lane_results = Workers::map(lanes, |lane| {
                        let mut analysis = DescriptorAnalysis::for_native_returned_views_shared(
                            &shared_table,
                            &graph,
                        );
                        let mut local_rows = Vec::new();
                        for (group_start, group_end, _, _) in lane {
                            for &(_, index) in &by_machine[group_start..group_end] {
                                let row = &calls.results[index];
                                let origins = analysis.try_call_origins(row.key.0, row.key.2)?;
                                local_rows.push((index, origins));
                            }
                        }
                        Ok::<_, &'static str>(local_rows)
                    });
                    let mut rows = Vec::with_capacity(by_machine.len());
                    for lane in lane_results {
                        rows.extend(lane?);
                    }
                    rows
                }
            };
            optimization_unit_semantics::descriptor_results::release_reference_graph::<Workers>(
                graph,
            );
            Ok(resolved)
        };
        let view_origins = compute_views();
        let (reference_slots, reusable_reference_graph) =
            crate::reference_slots::catalog::<Workers>(self, &seed, &calls, &call_graph);
        for (index, origins) in view_origins? {
            calls.results[index].origins = origins;
        }
        if calls.results.len() > 1 && !calls.results.is_sorted_by_key(|row| row.key) {
            calls.results.sort_unstable_by_key(|row| row.key);
        }
        if calls
            .results
            .windows(2)
            .any(|pair| pair[0].key == pair[1].key)
        {
            return Err("duplicate structural call occurrence".into());
        }
        calls.reference_slots = reference_slots;
        calls.reusable_reference_graph =
            reusable_reference_graph.map(|graph| SharedReusableGraph(std::sync::Arc::new(graph)));
        self.native_calls = calls;
        self.native_seed = Some(std::sync::Arc::new(seed));
        Ok(())
    }

    pub fn take_native_seed(&mut self) -> Option<optimization_unit::PsiOptimizationUnit> {
        self.native_seed.take().map(std::sync::Arc::unwrap_or_clone)
    }
}

impl NativeCalls {
    pub(super) fn checked_body(
        &self,
        caller: MachineId,
        operation: OperationId,
        boundary: BoundaryMachineId,
    ) -> Option<MachineId> {
        self.bindings
            .binary_search_by_key(&(caller, operation, boundary), |row| row.key)
            .ok()
            .map(|index| self.bindings[index].machine)
    }
}

#[inline]
fn lookup_function_slot(
    functions: &[optimization_unit::PsiOptimizationFunction],
    machine: MachineId,
) -> Option<usize> {
    if let Some(slot) = usize::try_from(machine.get())
        .ok()
        .and_then(|raw| raw.checked_sub(1))
        && functions
            .get(slot)
            .is_some_and(|function| function.machine == machine)
    {
        return Some(slot);
    }
    functions
        .binary_search_by_key(&machine, |function| function.machine)
        .ok()
}

/// Compact CSR descriptor-call adjacency graph built during the parallel
/// `seal_native_calls` scan so reachability closures and bottom-up worker
/// scheduling never rescan full `OptimizationNode` bodies on one thread.
pub(super) struct DescriptorCallGraph {
    offsets: Vec<usize>,
    edges: Vec<MachineId>,
    opaque: Vec<bool>,
}

impl DescriptorCallGraph {
    /// Fail-closed reachable function closure for descriptor graph construction.
    /// Returns `None` (falling back to the full unit) if any reached function
    /// contains a dynamic `Callable` target or an `OwnedActivation` boundary.
    pub(super) fn reachable_functions<'a>(
        &self,
        seed: &'a optimization_unit::PsiOptimizationUnit,
        roots: impl IntoIterator<Item = MachineId>,
    ) -> Option<Vec<&'a optimization_unit::PsiOptimizationFunction>> {
        let functions = &seed.functions[..];
        if functions.is_empty() {
            return Some(Vec::new());
        }
        if functions.len() != self.opaque.len()
            || !functions
                .windows(2)
                .all(|pair| pair[0].machine < pair[1].machine)
        {
            return None;
        }
        let mut visited = vec![false; functions.len()];
        let mut worklist = Vec::new();
        for root in roots {
            let slot = lookup_function_slot(functions, root)?;
            if !visited[slot] {
                visited[slot] = true;
                worklist.push(slot);
            }
        }
        while let Some(slot) = worklist.pop() {
            if self.opaque[slot] {
                return None;
            }
            let start = self.offsets[slot];
            let end = self.offsets[slot + 1];
            for &callee_id in &self.edges[start..end] {
                if let Some(callee_slot) = lookup_function_slot(functions, callee_id)
                    && !visited[callee_slot]
                {
                    visited[callee_slot] = true;
                    worklist.push(callee_slot);
                }
            }
        }
        let subset: Vec<&optimization_unit::PsiOptimizationFunction> = visited
            .iter()
            .enumerate()
            .filter_map(|(slot, &reached)| reached.then_some(&functions[slot]))
            .collect();
        Some(subset)
    }

    /// Iterative post-order completion ranks (leaves first, callers after callees)
    /// used to order `try_call_origins` worker lanes bottom-up.
    fn postorder_ranks(&self, seed: &optimization_unit::PsiOptimizationUnit) -> Vec<u32> {
        let functions = &seed.functions[..];
        let count = functions.len();
        if count != self.opaque.len() {
            return Vec::new();
        }
        let mut state = vec![0u8; count];
        let mut ranks = vec![0u32; count];
        let mut stack: Vec<(usize, bool)> = Vec::with_capacity(count.min(256));
        let mut next_rank = 0u32;
        for start_slot in 0..count {
            if state[start_slot] != 0 {
                continue;
            }
            stack.push((start_slot, false));
            while let Some((slot, exiting)) = stack.pop() {
                if exiting {
                    ranks[slot] = next_rank;
                    next_rank = next_rank.saturating_add(1);
                    state[slot] = 2;
                    continue;
                }
                if state[slot] != 0 {
                    continue;
                }
                state[slot] = 1;
                stack.push((slot, true));
                let edge_start = self.offsets[slot];
                let edge_end = self.offsets[slot + 1];
                for &callee_id in &self.edges[edge_start..edge_end] {
                    if let Some(callee_slot) = lookup_function_slot(functions, callee_id)
                        && state[callee_slot] == 0
                    {
                        stack.push((callee_slot, false));
                    }
                }
            }
        }
        ranks
    }
}

impl AdmittedLoweringFacts {
    pub fn reference_slots(&self) -> &crate::reference_slots::StoredEffectCatalog {
        &self.native_calls.reference_slots
    }

    pub fn take_reusable_reference_graph(
        &mut self,
    ) -> Option<optimization_unit_semantics::descriptor_results::ReusableReferenceGraph> {
        self.native_calls
            .reusable_reference_graph
            .take()
            .and_then(|shared| std::sync::Arc::into_inner(shared.0))
    }
    pub fn checked_body(
        &self,
        caller: MachineId,
        operation: OperationId,
        boundary: BoundaryMachineId,
    ) -> Option<MachineId> {
        self.native_calls.checked_body(caller, operation, boundary)
    }

    pub fn private_entry_roots(
        &self,
    ) -> &terminal_semantics::callable_values::CallableInvocationRoots {
        &self.native_calls.private_entries
    }

    pub fn checked_bodies(&self) -> &[CallableBoundaryImplementation] {
        &self.native_calls.bodies
    }
    pub fn call_origins(
        &self,
        machine: MachineId,
        operation: OperationId,
        place: PlaceId,
    ) -> Option<&[DescriptorCallOrigin]> {
        let rows = &self.native_calls.results;
        let index = rows
            .binary_search_by_key(&(machine, operation, place), |row| row.key)
            .ok()?;
        Some(&rows[index].origins)
    }

    pub fn call_origins_by_operation(
        &self,
        machine: MachineId,
        operation: OperationId,
    ) -> Option<&[DescriptorCallOrigin]> {
        let rows = &self.native_calls.results;
        let start = rows.partition_point(|row| (row.key.0, row.key.1) < (machine, operation));
        let row = rows.get(start)?;
        if row.key.0 != machine || row.key.1 != operation {
            return None;
        }
        if rows
            .get(start + 1)
            .is_some_and(|next| next.key.0 == machine && next.key.1 == operation)
        {
            return None;
        }
        Some(&row.origins)
    }
}
