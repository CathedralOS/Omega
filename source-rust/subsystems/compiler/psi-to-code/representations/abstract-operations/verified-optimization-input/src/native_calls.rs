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
    pub fn seal_native_calls(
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
        let scan_function =
            |function: &abstract_operations::AbstractFunction,
             inline_views_by_type: &mut terminal_semantics::descriptor_results::FlatIdMap<
                semantic_vocabulary::StructuralTypeId,
                Option<bool>,
            >|
             -> Result<
                (
                    Vec<CheckedBinding>,
                    Vec<CallableBoundaryImplementation>,
                    Vec<CallResult>,
                    Vec<usize>,
                    bool,
                ),
                String,
            > {
                let mut local_bindings = Vec::new();
                let mut local_bodies = Vec::new();
                let mut local_results = Vec::new();
                let mut local_pending = Vec::new();
                let mut local_has_borrow_at = false;
                for operation in function.operations() {
                    if matches!(operation, AbstractOperation::BorrowAt { .. }) {
                        local_has_borrow_at = true;
                        continue;
                    }
                    let (site, result) = if let AbstractOperation::BoundaryCall {
                        psi_operation,
                        boundary,
                        result,
                        ..
                    } = operation
                    {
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
                        result: AbstractStructuralCallResult::Structural { result, .. },
                        ..
                    } = operation
                    {
                        (*psi_operation, result)
                    } else {
                        continue;
                    };
                    if matches!(
                        result.multiplicity,
                        terminal_psi::nonlinear_multiplicity_pair_pattern!()
                    ) {
                        let has_views = match inline_views_by_type.get(&result.structural_type) {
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
                Ok((
                    local_bindings,
                    local_bodies,
                    local_results,
                    local_pending,
                    local_has_borrow_at,
                ))
            };
        let mut pending = Vec::new();
        let mut has_borrow_at = false;
        let scanned = if worker_budget::current_workers() > 1 && plan.functions.len() >= 2 {
            use worker_budget::prelude::*;
            plan.functions
                .par_iter()
                .map_init(
                    terminal_semantics::descriptor_results::FlatIdMap::new,
                    |inline_views_by_type, function| scan_function(function, inline_views_by_type),
                )
                .collect::<Result<Vec<_>, String>>()?
        } else {
            let mut inline_views_by_type = terminal_semantics::descriptor_results::FlatIdMap::new();
            plan.functions
                .iter()
                .map(|function| scan_function(function, &mut inline_views_by_type))
                .collect::<Result<Vec<_>, String>>()?
        };
        for (local_bindings, local_bodies, local_results, local_pending, local_has_borrow_at) in
            scanned
        {
            has_borrow_at |= local_has_borrow_at;
            calls.bindings.extend(local_bindings);
            calls.bodies.extend(local_bodies);
            let result_base = calls.results.len();
            pending.extend(local_pending.into_iter().map(|offset| result_base + offset));
            calls.results.extend(local_results);
        }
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
            .reconstruct_unit_with_context_taking(terminal_work::WorkSchedule::CURRENT.identity())
            .map_err(str::to_owned)?;
        let plan = &self.plan;
        let compute_views = || -> Result<Vec<(usize, Vec<DescriptorCallOrigin>)>, String> {
            if pending.is_empty() {
                return Ok(Vec::new());
            }
            let scoped = reachable_descriptor_functions(
                &seed,
                plan,
                &calls,
                pending.iter().map(|&index| calls.results[index].key.0),
                Some(has_borrow_at),
            );
            let graph = match scoped.as_deref() {
                Some(subset) => {
                    optimization_unit_semantics::descriptor_results::optimized_catalog_graph_with_address_effects(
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
                None => optimization_unit_semantics::descriptor_results::optimized_catalog_graph(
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
                ),
            }
            .ok_or("descriptor backing graph is unresolved")?;
            let mut by_machine: Vec<(MachineId, usize)> = pending
                .iter()
                .map(|&index| (calls.results[index].key.0, index))
                .collect();
            by_machine.sort_unstable_by_key(|&(machine, index)| (machine, index));
            let mut groups: Vec<(usize, usize)> = Vec::new();
            let mut start = 0usize;
            while start < by_machine.len() {
                let machine = by_machine[start].0;
                let mut end = start + 1;
                while end < by_machine.len() && by_machine[end].0 == machine {
                    end += 1;
                }
                groups.push((start, end));
                start = end;
            }
            let workers = worker_budget::current_workers();
            let resolved: Vec<(usize, Vec<DescriptorCallOrigin>)> = if workers > 1
                && groups.len() >= 4
            {
                use worker_budget::prelude::*;
                let view_table =
                    DescriptorAnalysis::new_returned_view_table(&plan.structural_types, &graph);
                // LPT-schedule groups by `pending_count * machine_size` so
                // heavy machines run first on P-cores while each worker reuses
                // one `DescriptorAnalysis` across every group it pulls.
                let mut weighted_groups: Vec<(usize, usize, usize)> = groups
                    .iter()
                    .map(|&(group_start, group_end)| {
                        let machine = by_machine[group_start].0;
                        let count = group_end - group_start;
                        let size = seed
                            .functions
                            .binary_search_by_key(&machine, |function| function.machine)
                            .ok()
                            .map_or(1, |idx| {
                                let func = &seed.functions[idx];
                                let nodes: usize =
                                    func.blocks.iter().map(|block| block.nodes.len()).sum();
                                func.blocks
                                    .len()
                                    .saturating_mul(16)
                                    .saturating_add(nodes)
                                    .max(1)
                            });
                        (count.saturating_mul(size), group_start, group_end)
                    })
                    .collect();
                weighted_groups.sort_unstable_by(|left, right| {
                    right.0.cmp(&left.0).then_with(|| left.1.cmp(&right.1))
                });
                let group_results: Result<Vec<Vec<(usize, Vec<DescriptorCallOrigin>)>>, String> =
                    weighted_groups
                        .par_iter()
                        .map_init(
                            || {
                                DescriptorAnalysis::for_native_returned_views_shared(
                                    &view_table,
                                    &graph,
                                )
                            },
                            |analysis, &(_, group_start, group_end)| {
                                let mut local = Vec::with_capacity(group_end - group_start);
                                for &(_, index) in &by_machine[group_start..group_end] {
                                    let row = &calls.results[index];
                                    let origins =
                                        analysis.try_call_origins(row.key.0, row.key.2)?;
                                    local.push((index, origins));
                                }
                                Ok(local)
                            },
                        )
                        .collect();
                drop(view_table);
                group_results?.into_iter().flatten().collect()
            } else {
                let mut analysis =
                    DescriptorAnalysis::for_native_returned_views(&plan.structural_types, &graph);
                let mut resolved = Vec::with_capacity(pending.len());
                for &index in &pending {
                    let row = &calls.results[index];
                    let origins = analysis.try_call_origins(row.key.0, row.key.2)?;
                    resolved.push((index, origins));
                }
                resolved
            };
            optimization_unit_semantics::descriptor_results::release_reference_graph(graph);
            Ok(resolved)
        };
        let (view_origins, (reference_slots, reusable_reference_graph)) =
            if !pending.is_empty() && worker_budget::current_workers() > 1 {
                worker_budget::join(compute_views, || {
                    crate::reference_slots::catalog(self, &seed, &calls)
                })
            } else {
                let views = compute_views();
                let slots = crate::reference_slots::catalog(self, &seed, &calls);
                (views, slots)
            };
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
        self.native_seed = Some(Box::new(seed));
        Ok(())
    }

    pub fn take_native_seed(&mut self) -> Option<optimization_unit::PsiOptimizationUnit> {
        self.native_seed.take().map(|unit| *unit)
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

/// Fail-closed reachable function closure for descriptor graph construction.
/// Returns `None` (falling back to the full unit) if any function carries
/// `BorrowAt` (which enables module-wide native address tracking) or reaches
/// an `OwnedActivation` boundary.
pub(super) fn reachable_descriptor_functions<'a>(
    seed: &'a optimization_unit::PsiOptimizationUnit,
    plan: &abstract_operations::AbstractOperationPlan,
    calls: &NativeCalls,
    roots: impl IntoIterator<Item = MachineId>,
    known_has_borrow_at: Option<bool>,
) -> Option<Vec<&'a optimization_unit::PsiOptimizationFunction>> {
    let functions = &seed.functions[..];
    if functions.is_empty() {
        return Some(Vec::new());
    }
    let has_borrow_at = match known_has_borrow_at {
        Some(known) => known,
        None if worker_budget::current_workers() > 1 && functions.len() >= 2 => {
            use worker_budget::prelude::*;
            functions.par_iter().any(|function| {
                function
                    .block_nodes()
                    .any(|node| matches!(node.operation, AbstractOperation::BorrowAt { .. }))
            })
        }
        None => functions.iter().any(|function| {
            function
                .block_nodes()
                .any(|node| matches!(node.operation, AbstractOperation::BorrowAt { .. }))
        }),
    };
    if has_borrow_at {
        return None;
    }
    if !functions
        .windows(2)
        .all(|pair| pair[0].machine < pair[1].machine)
    {
        return None;
    }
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
    let lookup = |machine: MachineId| {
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
    };
    let mut visited = vec![false; functions.len()];
    let mut worklist = Vec::new();
    for root in roots {
        let slot = lookup(root)?;
        if !visited[slot] {
            visited[slot] = true;
            worklist.push(slot);
        }
    }
    while let Some(slot) = worklist.pop() {
        let function = &functions[slot];
        for block in &function.blocks {
            for node in &block.nodes {
                let target_machine = if let AbstractOperation::Call { callee, .. } = &node.operation
                {
                    Some(*callee)
                } else if let AbstractOperation::CallStructural { callee, .. } = &node.operation {
                    callee.machine()
                } else if let AbstractOperation::BoundaryCall {
                    psi_operation,
                    boundary,
                    ..
                } = &node.operation
                {
                    if owned_activation_boundaries.binary_search(boundary).is_ok() {
                        return None;
                    }
                    calls.checked_body(function.machine, *psi_operation, *boundary)
                } else {
                    None
                };
                if let Some(callee_id) = target_machine
                    && let Some(callee_slot) = lookup(callee_id)
                    && !visited[callee_slot]
                {
                    visited[callee_slot] = true;
                    worklist.push(callee_slot);
                }
                for edge in &node.successors {
                    for action in &edge.cleanup_actions {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                            action
                            && let Some(callee_slot) = lookup(cleanup.cleanup_machine)
                            && !visited[callee_slot]
                        {
                            visited[callee_slot] = true;
                            worklist.push(callee_slot);
                        }
                    }
                }
                for (_, actions) in node.operation.cleanup_rosters() {
                    for action in actions {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                            action
                            && let Some(callee_slot) = lookup(cleanup.cleanup_machine)
                            && !visited[callee_slot]
                        {
                            visited[callee_slot] = true;
                            worklist.push(callee_slot);
                        }
                    }
                }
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
