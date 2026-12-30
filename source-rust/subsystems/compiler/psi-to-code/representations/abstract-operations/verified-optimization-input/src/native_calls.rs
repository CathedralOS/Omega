//! Seal checked implementations and inline backing on the admitted abstract program.
use super::{
    AdmittedLoweringFacts, VerifiedPsiOptimizationInput, checked_call,
    inline_views::has_inline_views,
    reference_slots::{FunctionDemand, ReferenceDemand},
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
        let mut installed = Cow::Borrowed(
            installation
                .map(|selected| selected.installed_provider_call_evidence())
                .unwrap_or_default(),
        );
        if installed.len() > 1
            && !installed
                .is_sorted_by_key(|call| (call.caller, call.invocation_site, call.boundary))
        {
            installed
                .to_mut()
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
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &plan.structural_types,
        );
        let scanned = optimization_unit::function_ranges::map_ranges::<Workers, _>(
            plan.functions.len(),
            |range| {
                let mut inline_views_by_type =
                    terminal_semantics::descriptor_results::FlatIdMap::new();
                let mut local_bindings = Vec::new();
                let mut local_bodies = Vec::new();
                let mut local_results = Vec::new();
                let mut local_pending = Vec::new();
                let mut local_call_edges: Vec<MachineId> = Vec::new();
                let mut local_function_edges = Vec::with_capacity(range.len());
                for function in &plan.functions[range] {
                    let mut reaches_opaque = false;
                    let mut demand = FunctionDemand::new(function, &type_index);
                    for operation in function.operations() {
                        demand.observe(operation, &type_index);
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
                            // BorrowAt addresses can flow through scalar calls with no views.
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
                                    let computed = has_inline_views(
                                        &plan.structural_types,
                                        &type_index,
                                        result,
                                    );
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
                    local_function_edges.push((local_call_edges.len(), reaches_opaque, demand));
                }
                Ok::<_, String>((
                    local_bindings,
                    local_bodies,
                    local_results,
                    local_pending,
                    local_call_edges,
                    local_function_edges,
                ))
            },
        );
        drop(type_index);
        let mut pending = Vec::new();
        let mut demand = ReferenceDemand::default();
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
                local_call_edges,
                local_function_edges,
            ) = part?;
            calls.bindings.extend(local_bindings);
            calls.bodies.extend(local_bodies);
            let result_base = calls.results.len();
            pending.extend(local_pending.into_iter().map(|offset| result_base + offset));
            calls.results.extend(local_results);
            let edge_base = call_graph_edges.len();
            call_graph_edges.extend(local_call_edges);
            for (local_end, opaque, function_demand) in local_function_edges {
                demand.record(function_demand);
                call_graph_offsets.push(edge_base + local_end);
                call_graph_opaque.push(opaque);
            }
        }
        let has_borrow_at = demand.has_borrow_at();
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
        let shared_self: &Self = self;
        let plan = &shared_self.plan;
        let compute_views = || -> Result<_, String> {
            if pending.is_empty() {
                return Ok(Vec::new());
            }
            // Returned views need borrowed-storage slots and compact flow.
            // Reference writes need reference slots and scalar reachability.
            // Share the call edges, but adapt only each analysis's own closure.
            let mut ranks = vec![0; seed.functions.len()];
            let scoped = call_graph.reachable_functions(
                &seed.functions,
                pending.iter().map(|&index| calls.results[index].key.0),
                Some(&mut ranks),
            );
            let functions = scoped.unwrap_or_else(|| seed.functions.iter().collect());
            let graph = optimization_unit_semantics::descriptor_results::optimized_catalog_graph::<
                Workers,
            >(
                functions,
                &plan.boundary_machines,
                &plan.structural_types,
                &plan.callables,
                |function, node| {
                    if let AbstractOperation::BoundaryCall {
                        psi_operation,
                        boundary,
                        ..
                    } = node.operation
                        && let Some(callee) =
                            calls.checked_body(function.machine, *psi_operation, *boundary)
                    {
                        return checked_call(node.operation, plan.function(callee)?)
                            .map(Cow::Owned);
                    }
                    Some(Cow::Borrowed(node.operation))
                },
                Some(has_borrow_at),
            )
            .ok_or("descriptor backing graph is unresolved")?;
            // Each machine prepares its storage states once for all requested
            // results. Keep contiguous postorder groups together so a caller
            // can also reuse its callees' prepared states while computing
            // summaries. Count flow positions and result queries, never
            // split a machine across workers.
            // The ordered function scan appended each caller's indices together.
            let machine = |index: &usize| calls.results[*index].key.0;
            let mut groups = Vec::new();
            for indices in pending.chunk_by(|left, right| machine(left) == machine(right)) {
                let caller = machine(&indices[0]);
                let slot = lookup_function_slot(&seed.functions, caller)
                    .ok_or("missing descriptor caller")?;
                let rank = *ranks.get(slot).ok_or("missing descriptor caller rank")?;
                let position = graph
                    .binary_search_by_key(&caller, |row| row.id)
                    .map_err(|_| "caller descriptor graph is absent")?;
                let weight = graph[position].flow.len().saturating_add(indices.len());
                groups.push((rank, indices, weight));
            }
            groups.sort_unstable_by_key(|group| group.0);
            let ranges = optimization_unit::function_ranges::instruction_ranges(
                groups.iter().map(|group| group.2),
                Workers::workers(),
            );
            let shared =
                DescriptorAnalysis::new_returned_view_table(&plan.structural_types, &graph);
            let results = optimization_unit::function_ranges::ordered::<Workers, _, _>(
                ranges.into_iter(),
                |(range, _)| {
                    let mut analysis =
                        DescriptorAnalysis::for_native_returned_views_shared(&shared, &graph);
                    let batch = &groups[range];
                    let mut resolved =
                        Vec::with_capacity(batch.iter().map(|group| group.1.len()).sum());
                    for &(_, indices, _) in batch {
                        for &index in indices {
                            let row = &calls.results[index];
                            let origins = analysis.try_call_origins(row.key.0, row.key.2)?;
                            resolved.push((index, origins));
                        }
                    }
                    Ok::<_, &'static str>(resolved)
                },
            );
            drop(shared);
            optimization_unit_semantics::descriptor_results::release_reference_graph::<Workers>(
                graph,
            );
            results
                .into_iter()
                .collect::<Result<Vec<_>, _>>()
                .map_err(str::to_owned)
        };
        let (view_origins, (reference_slots, reusable_reference_graph)) =
            Workers::join(compute_views, || {
                crate::reference_slots::catalog::<Workers>(
                    shared_self,
                    &seed,
                    &calls,
                    &call_graph,
                    demand,
                )
            });
        let view_origins = view_origins?;
        for (index, origins) in view_origins.into_iter().flatten() {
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
    /// Traverse only demanded callers and their callees. Returned-view queries
    /// also need bottom-up scheduling, so assign their ranks on the same walk.
    /// A dynamic call, owned activation or missing edge requires the full unit.
    pub(super) fn reachable_functions<'a>(
        &self,
        functions: &'a [optimization_unit::PsiOptimizationFunction],
        roots: impl IntoIterator<Item = MachineId>,
        mut ranks: Option<&mut [usize]>,
    ) -> Option<Vec<&'a optimization_unit::PsiOptimizationFunction>> {
        // Unit reconstruction rejects unordered or duplicate machine IDs.
        if functions.len() != self.opaque.len() {
            return None;
        }
        let mut visited = vec![false; functions.len()];
        let mut stack = Vec::new();
        let mut next_rank = 0;
        let mut opaque = false;
        for root in roots {
            let start = lookup_function_slot(functions, root)?;
            if visited[start] {
                continue;
            }
            visited[start] = true;
            stack.push((start, self.offsets[start]));
            while let Some((slot, edge)) = stack.last_mut() {
                if *edge == self.offsets[*slot + 1] {
                    opaque |= self.opaque[*slot];
                    if let Some(order) = ranks.as_deref_mut() {
                        order[*slot] = next_rank;
                        next_rank += 1;
                    }
                    stack.pop();
                    continue;
                }
                let callee = lookup_function_slot(functions, self.edges[*edge])?;
                *edge += 1;
                if !visited[callee] {
                    visited[callee] = true;
                    stack.push((callee, self.offsets[callee]));
                }
            }
        }
        if opaque {
            return None;
        }
        Some(
            functions
                .iter()
                .zip(visited)
                .filter_map(|(function, reached)| reached.then_some(function))
                .collect(),
        )
    }
}

#[test]
fn borrow_at_scope_preserves_full_graph_origins_and_fails_closed_on_opaque_calls() {
    use abstract_operations::{
        AbstractBlock, AbstractFunction, AbstractFunctionResult, AbstractParameter, AbstractResult,
    };
    use optimization_unit::function_ranges::SingleRange;
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerType, ScalarType, StructuralTypeId, ValueId,
    };
    use terminal_psi::{
        StructuralMultiplicity, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };
    use terminal_semantics::descriptor_lifetimes::{DescriptorLocation, StructuralTypeIndex};

    let machine = |id| MachineId::new(id).unwrap();
    let value = |id| ValueId::new(id).unwrap();
    let block = BlockId::new(1).unwrap();
    let place = PlaceId::new(1).unwrap();
    let address = ScalarType::Integer(IntegerType::address(64).unwrap());
    let declaration = |id, shape| StructuralTypeDeclaration {
        id: StructuralTypeId::new(id).unwrap(),
        identity: TerminalIdentityIndex(id as u32),
        declaration_identity: TerminalIdentityIndex(id as u32),
        shape,
        multiplicity: StructuralMultiplicity::Unrestricted,
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
    };
    let types = [
        declaration(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        ),
        declaration(
            2,
            StructuralTypeShape::Reference {
                referent: StructuralTypeId::new(1).unwrap(),
                access: terminal_psi::StructuralAccess::SharedBorrow,
            },
        ),
    ];
    let index = StructuralTypeIndex::new(&types);
    let mut demand = ReferenceDemand::default();
    let mut function = |id, result, operations| {
        let mut body = AbstractFunction {
            machine: machine(id),
            attachment: None,
            entry: block,
            parameters: [AbstractParameter {
                value: value(1),
                scalar_type: address,
            }]
            .into(),
            structural_parameters: Default::default(),
            result,
            entry_claims: Default::default(),
            block_entry_claims: Default::default(),
            published_service_ceiling: Default::default(),
            blocks: vec![AbstractBlock {
                block,
                structural_parameters: Vec::new(),
                parameters: Vec::new(),
                operations,
            }],
            place_facts: Default::default(),
            inlined_origins: Default::default(),
        };
        body.place_facts = abstract_operations::compute_function_place_facts(&body, &types);
        let mut local = FunctionDemand::new(&body, &index);
        for operation in body.operations() {
            local.observe(operation, &index);
        }
        demand.record(local);
        optimization_unit::reconstruct_psi_optimization_function_seed(&body).unwrap()
    };
    let edge = EdgeId::new(1).unwrap();
    let unit_return = || AbstractOperation::ReturnUnit {
        psi_edge: edge,
        cleanup_actions: Vec::new(),
    };
    let functions = [
        function(
            1,
            AbstractFunctionResult::Unit,
            vec![
                AbstractOperation::CallStructural {
                    psi_operation: OperationId::new(1).unwrap(),
                    suspension_crossing: None,
                    result: AbstractStructuralCallResult::Scalar(AbstractResult {
                        value: value(2),
                        scalar_type: address,
                    }),
                    callee: machine(2).into(),
                    opening: None,
                    structural_arguments: Vec::new(),
                    claim_transfers: Vec::new(),
                    arguments: vec![value(1)],
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
                AbstractOperation::BorrowAt {
                    psi_operation: OperationId::new(2).unwrap(),
                    result: terminal_psi::StructuralOperationResult {
                        place,
                        structural_type: types[1].id,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Default::default(),
                        projected_qualifications: Default::default(),
                        additional_input_qualifications: Default::default(),
                        qualification_establishments: Default::default(),
                        claims: Default::default(),
                    },
                    address: value(2),
                    element_count: None,
                },
                unit_return(),
            ],
        ),
        function(
            2,
            AbstractFunctionResult::Scalar(AbstractResult {
                value: value(2),
                scalar_type: address,
            }),
            vec![AbstractOperation::Return {
                psi_edge: edge,
                result: value(2),
                value: value(1),
                scalar_type: address,
                cleanup_actions: Vec::new(),
            }],
        ),
        function(3, AbstractFunctionResult::Unit, vec![unit_return()]),
    ];
    assert!(demand.has_borrow_at());
    let mut calls = DescriptorCallGraph {
        offsets: vec![0, 1, 1, 1],
        edges: vec![machine(2)],
        opaque: vec![false, false, true],
    };
    let mut ranks = [0; 3];
    let views = calls
        .reachable_functions(&functions, [machine(1)], Some(&mut ranks))
        .unwrap();
    assert!(ranks[1] < ranks[0]);
    let scoped = demand
        .scoped_functions(&calls, &functions, &[], false)
        .unwrap();
    assert_eq!(scoped, [&functions[0], &functions[1]]);
    assert_eq!(views, scoped);
    let origins = |roster: Vec<&optimization_unit::PsiOptimizationFunction>| {
        let graph = optimization_unit_semantics::descriptor_results::optimized_reference_catalog_graph_tracked::<SingleRange>(
            roster, &[], &types, &Default::default(),
            |_, node| Some(Cow::Borrowed(node.operation)), |_, _| false, Some(true),
        ).unwrap();
        let mut analysis =
            DescriptorAnalysis::with_reference_slots(&types, graph.machines.as_ref());
        analysis
            .symbolic_source_origins(machine(1), (block, 2), &DescriptorLocation::whole(place))
            .unwrap()
    };
    let full = origins(functions.iter().collect());
    assert!(!full.is_empty());
    assert_eq!(origins(scoped), full);
    assert!(
        demand
            .scoped_functions(&calls, &functions, &[], true)
            .is_none()
    );
    calls.opaque[1] = true;
    assert!(
        demand
            .scoped_functions(&calls, &functions, &[], false)
            .is_none()
    );
    calls.edges[0] = machine(4);
    assert!(
        demand
            .scoped_functions(&calls, &functions, &[], false)
            .is_none()
    );
}

#[test]
fn parallel_native_calls_and_reference_slots_match_serial_bit_for_bit() {
    use abstract_operations::{
        AbstractBlock, AbstractFunction, AbstractFunctionResult, AbstractOperationPlan,
        AbstractParameter, AbstractResult, StructuralTypeCatalog,
    };
    use optimization_unit::function_ranges::{FunctionRanges, SingleRange};
    use semantic_vocabulary::{
        BlockId, ContractId, EdgeId, IntegerType, ScalarType, StructuralTypeId, ValueId,
    };
    use terminal_psi::{
        Block, BoundaryParameterKind, MachineContract, RegisterTargetApplicability,
        StructuralMultiplicity, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityTableBuilder, TerminalMachine, TerminalModule, Terminator,
        ValueDeclaration,
    };

    struct FourWorkers;
    impl FunctionRanges for FourWorkers {
        fn workers() -> usize {
            4
        }
        fn join<Left: Send, Right: Send>(
            left: impl FnOnce() -> Left + Send,
            right: impl FnOnce() -> Right + Send,
        ) -> (Left, Right) {
            std::thread::scope(|scope| {
                let handle = scope.spawn(right);
                let left_result = left();
                let right_result = handle.join().expect("right join branch panicked");
                (left_result, right_result)
            })
        }
        fn map<T: Send, R: Send>(jobs: Vec<T>, run: impl Fn(T) -> R + Sync + Send) -> Vec<R> {
            std::thread::scope(|scope| {
                let run = &run;
                let handles: Vec<_> = jobs
                    .into_iter()
                    .map(|job| scope.spawn(move || run(job)))
                    .collect();
                handles
                    .into_iter()
                    .map(|handle| handle.join().expect("worker panicked"))
                    .collect()
            })
        }
    }

    let machine = |raw| MachineId::new(raw).unwrap();
    let value = |raw| ValueId::new(raw).unwrap();
    let block = BlockId::new(1).unwrap();
    let edge = EdgeId::new(1).unwrap();
    let address = ScalarType::Integer(IntegerType::address(64).unwrap());
    let mut names = TerminalIdentityTableBuilder::default();
    let scalar_name = names.intern("Flag");
    let ref_name = names.intern("FlagRef");
    let identities = names.build();

    let make_decl = |raw, identity, shape| StructuralTypeDeclaration {
        id: StructuralTypeId::new(raw).unwrap(),
        identity,
        declaration_identity: identity,
        shape,
        multiplicity: StructuralMultiplicity::Unrestricted,
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
    };
    let structural_types = vec![
        make_decl(
            1,
            scalar_name,
            StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        ),
        make_decl(
            2,
            ref_name,
            StructuralTypeShape::Reference {
                referent: StructuralTypeId::new(1).unwrap(),
                access: terminal_psi::StructuralAccess::SharedBorrow,
            },
        ),
    ];

    let mut terminal_machines = Vec::new();
    let mut abstract_functions = Vec::new();
    for index in 1u64..=8u64 {
        let mut contract = MachineContract::empty(ContractId::new(index).unwrap());
        contract.parameters.push(ValueDeclaration {
            id: value(1),
            scalar_type: address,
            qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
        });
        contract.parameter_order.push(BoundaryParameterKind::Scalar);
        let structural_places = if index == 8 {
            Default::default()
        } else {
            vec![terminal_psi::StructuralPlaceDeclaration {
                id: PlaceId::new(1).unwrap(),
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(2).unwrap(),
                    structural_type: StructuralTypeId::new(2).unwrap(),
                },
            }]
            .into()
        };
        terminal_machines.push(TerminalMachine {
            id: machine(index),
            entry: block,
            contract,
            blocks: vec![Block::plain(
                block,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge,
                    cleanup_actions: Vec::new().into(),
                },
            )]
            .into(),
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            attachment: None,
            ranked_scc: None,
            structural_places,
            call_formations: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
        });

        let operations = if index == 8 {
            vec![AbstractOperation::Return {
                psi_edge: edge,
                result: value(2),
                value: value(1),
                scalar_type: address,
                cleanup_actions: Vec::new(),
            }]
        } else {
            vec![
                AbstractOperation::CallStructural {
                    psi_operation: OperationId::new(1).unwrap(),
                    suspension_crossing: None,
                    result: AbstractStructuralCallResult::Scalar(AbstractResult {
                        value: value(2),
                        scalar_type: address,
                    }),
                    callee: machine(8).into(),
                    opening: None,
                    structural_arguments: Vec::new(),
                    claim_transfers: Vec::new(),
                    arguments: vec![value(1)],
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
                AbstractOperation::BorrowAt {
                    psi_operation: OperationId::new(2).unwrap(),
                    result: terminal_psi::StructuralOperationResult {
                        place: PlaceId::new(1).unwrap(),
                        structural_type: StructuralTypeId::new(2).unwrap(),
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Default::default(),
                        projected_qualifications: Default::default(),
                        additional_input_qualifications: Default::default(),
                        qualification_establishments: Default::default(),
                        claims: Default::default(),
                    },
                    address: value(2),
                    element_count: None,
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: edge,
                    cleanup_actions: Vec::new(),
                },
            ]
        };
        let result = if index == 8 {
            AbstractFunctionResult::Scalar(AbstractResult {
                value: value(2),
                scalar_type: address,
            })
        } else {
            AbstractFunctionResult::Unit
        };
        let mut func = AbstractFunction {
            machine: machine(index),
            attachment: None,
            entry: block,
            parameters: [AbstractParameter {
                value: value(1),
                scalar_type: address,
            }]
            .into(),
            structural_parameters: Default::default(),
            result,
            entry_claims: Default::default(),
            block_entry_claims: Default::default(),
            published_service_ceiling: Default::default(),
            blocks: vec![AbstractBlock {
                block,
                structural_parameters: Vec::new(),
                parameters: Vec::new(),
                operations,
            }],
            place_facts: Default::default(),
            inlined_origins: Default::default(),
        };
        func.place_facts =
            abstract_operations::compute_function_place_facts(&func, &structural_types);
        abstract_functions.push(func);
    }

    let mut module = TerminalModule::for_entry(machine(1));
    module.identities = identities.clone();
    module.types.structural_types = structural_types.clone();
    module.machines = terminal_machines;
    let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();
    let psi = closed.identity();
    let record =
        terminal_codec::PsiOptimizationExecutionRecord::new(Default::default(), psi, psi).unwrap();
    let artifact = std::sync::Arc::new(
        terminal_codec::CanonicalTerminalArtifact::from_closed_parts(closed, record, None).unwrap(),
    );
    let trust = psi_authorization::HostProducerTrust::accept("unit-test");
    let authorization = psi_authorization::AdmittedTerminalArtifact::from(
        psi_authorization::authorize_terminal_artifact(artifact, Some(&trust)).unwrap(),
    );
    let plan = AbstractOperationPlan {
        psi,
        entry: machine(1),
        structural_types: StructuralTypeCatalog::new(structural_types, Vec::new()),
        boundary_machines: Vec::new(),
        provider_candidates: Vec::new(),
        callables: Default::default(),
        identities,
        functions: abstract_functions,
        proved_value_ranges: Default::default(),
    };
    let mut serial =
        VerifiedPsiOptimizationInput::lowered::<SingleRange>(plan, authorization, None).unwrap();
    let mut parallel = serial.clone();
    serial.seal_native_calls::<SingleRange>(None).unwrap();
    parallel.seal_native_calls::<FourWorkers>(None).unwrap();
    assert_eq!(serial.native_calls, parallel.native_calls);
    assert_eq!(serial.native_calls.reference_slots.native_roots.len(), 7);
    assert_eq!(serial.native_calls.reference_slots.observations.len(), 7);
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
