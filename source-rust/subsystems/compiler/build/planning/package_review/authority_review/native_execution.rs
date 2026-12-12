//! Report operations that load native images or enter foreign code distinctly,
//! retaining package ownership and call paths for each operation.
use super::super::input::PolicySource;
use diagnostics::Diagnostic;
use language_core::core_vocabulary::{CoreVocabulary, UnsafeAtom};
use review_evidence::record::PackageReviewNominalIdentity;
use semantic_vocabulary::{
    BoundaryMachineId, MachineId, ServiceId, TargetMachineCallable as Callable,
};
use std::collections::VecDeque;
use terminal_semantics::callable_values::{
    CallableBoundaryImplementation, reachable_callable_invocations,
};

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ReviewedNativeExecution {
    pub operations: Vec<ReviewedNativeExecutionOperation>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedNativeExecutionOperation {
    pub callable: PackageReviewNominalIdentity,
    pub loads_native_image: bool,
    pub executes_foreign_code: bool,
    pub call_paths: Vec<Vec<PackageReviewNominalIdentity>>,
}

pub(in crate::planning::package_review) struct NativeExecutionInventory {
    pub report: ReviewedNativeExecution,
    pub services: Vec<ServiceId>,
}

impl PolicySource<'_> {
    pub(in crate::planning::package_review) fn native_execution(
        &self,
        inputs: &package_compilation::PackageCompilationInputs,
        selected: &compiler::SelectedProviderResult,
    ) -> Result<NativeExecutionInventory, Vec<Diagnostic>> {
        let package = inputs.root();
        let accepted = self.accepted();
        let typed = accepted.source();
        let module = accepted.module();
        let elaboration = accepted.closure().elaboration();

        let mut load_identities: Vec<String> = Vec::new();
        let mut foreign_identities: Vec<String> = Vec::new();
        for (id, row) in typed.service_reaches.all_definitions() {
            match typed.core_vocabulary(row.symbol) {
                Some(CoreVocabulary::NativeImageLoadService) => {
                    if let Some(identity) = typed.service_reach_application_identity(id) {
                        load_identities.push(identity);
                    }
                }
                Some(CoreVocabulary::UnsafeAtom(UnsafeAtom::ForeignCodeExecution)) => {
                    if let Some(identity) = typed.service_reach_application_identity(id) {
                        foreign_identities.push(identity);
                    } else if let Some(service) = module
                        .retained_core_unsafe_service(UnsafeAtom::ForeignCodeExecution)
                        .map_err(|reason| {
                            vec![Diagnostic::error(reason).with_refusal_kind(
                                diagnostics::BuildRefusalKind::PackageReviewInvalid,
                            )]
                        })?
                        && let Some(identity) = module.identities.text(service.identity)
                    {
                        foreign_identities.push(identity.to_owned());
                    }
                }
                _ => {}
            }
        }
        if load_identities.len() > 1 {
            load_identities.sort_unstable();
            load_identities.dedup();
        }
        if foreign_identities.len() > 1 {
            foreign_identities.sort_unstable();
            foreign_identities.dedup();
        }

        let mut load_services: Vec<ServiceId> = Vec::new();
        let mut foreign_services: Vec<ServiceId> = Vec::new();
        if !load_identities.is_empty() || !foreign_identities.is_empty() {
            for row in &module.interfaces.services {
                let Some(identity) = module.identities.text(row.identity) else {
                    continue;
                };
                if contains_sorted_str(&load_identities, identity) {
                    load_services.push(row.id);
                }
                if contains_sorted_str(&foreign_identities, identity) {
                    foreign_services.push(row.id);
                }
            }
        }
        if load_services.len() > 1 {
            load_services.sort_unstable();
        }
        if foreign_services.len() > 1 {
            foreign_services.sort_unstable();
        }

        if load_services.is_empty() && foreign_services.is_empty() {
            return Ok(NativeExecutionInventory {
                report: ReviewedNativeExecution::default(),
                services: Vec::new(),
            });
        }

        let mut matched: Vec<(BoundaryMachineId, symbols::SymbolHandle, bool, bool)> = Vec::new();
        let mut cited_services = Vec::new();
        for (boundary, symbol) in elaboration.boundaries.iter() {
            let declaration = module.boundary_machine(boundary).ok_or_else(|| {
                vec![
                    Diagnostic::error("package review lost a checked boundary")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
                ]
            })?;
            let mut loads = false;
            let mut foreign = false;
            for &service in &declaration.published_service_ceiling {
                if contains_sorted(&load_services, &service) {
                    loads = true;
                    cited_services.push(service);
                }
                if contains_sorted(&foreign_services, &service) {
                    foreign = true;
                    cited_services.push(service);
                }
            }
            if loads || foreign {
                matched.push((boundary, *symbol, loads, foreign));
            }
        }
        if matched.is_empty() {
            return Ok(NativeExecutionInventory {
                report: ReviewedNativeExecution::default(),
                services: Vec::new(),
            });
        }

        let call_paths_by_boundary =
            collect_boundary_call_paths(self, selected, package, &matched)?;
        let mut operations = Vec::with_capacity(matched.len());
        for ((_, symbol, loads_native_image, executes_foreign_code), call_paths) in
            matched.into_iter().zip(call_paths_by_boundary)
        {
            if !call_paths.is_empty() || self.owns(symbol, package)? {
                operations.push(ReviewedNativeExecutionOperation {
                    callable: self.nominal(symbol)?,
                    loads_native_image,
                    executes_foreign_code,
                    call_paths,
                });
            }
        }
        if operations.len() > 1 {
            operations.sort_by(|left, right| left.callable.cmp(&right.callable));
        }
        if cited_services.len() > 1 {
            cited_services.sort_unstable();
            cited_services.dedup();
        }
        Ok(NativeExecutionInventory {
            report: ReviewedNativeExecution { operations },
            services: cited_services,
        })
    }
}

fn contains_sorted_str(sorted: &[String], target: &str) -> bool {
    let Some(first) = sorted.first() else {
        return false;
    };
    match first.as_str().cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = sorted.len() - 1;
    if last_index == 0 {
        return false;
    }
    match sorted[last_index].as_str().cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return false;
    }
    sorted[1..last_index]
        .binary_search_by(|entry| entry.as_str().cmp(target))
        .is_ok()
}

fn contains_sorted<T: Ord>(sorted: &[T], target: &T) -> bool {
    let Some(first) = sorted.first() else {
        return false;
    };
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = sorted.len() - 1;
    if last_index == 0 {
        return false;
    }
    match sorted[last_index].cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return false;
    }
    sorted[1..last_index].binary_search(target).is_ok()
}

fn collect_boundary_call_paths(
    input: &PolicySource<'_>,
    selected: &compiler::SelectedProviderResult,
    package: semantic_vocabulary::PackageKeyIdentity,
    targets: &[(BoundaryMachineId, symbols::SymbolHandle, bool, bool)],
) -> Result<Vec<Vec<Vec<PackageReviewNominalIdentity>>>, Vec<Diagnostic>> {
    let accepted = input.accepted();
    let module = accepted.module();
    let elaboration = accepted.closure().elaboration();

    let mut implementations = Vec::new();
    let mut provider_edges: Vec<(BoundaryMachineId, MachineId)> = Vec::new();
    if let Some(review) = selected.package_review() {
        for reviewed in review.provider_candidates.as_ref().map_err(Clone::clone)? {
            for &(boundary, machine) in &reviewed.candidates {
                implementations.push(CallableBoundaryImplementation { boundary, machine });
                provider_edges.push((boundary, machine));
            }
        }
    }
    if implementations.len() > 1 {
        implementations.sort_by_key(|row| (row.boundary, row.machine));
        implementations.dedup_by_key(|row| (row.boundary, row.machine));
    }

    let mut public_machine_symbols: Vec<(u32, u32)> = input
        .typed()
        .machines()
        .iter()
        .filter(|machine| machine.is_public)
        .map(|machine| (machine.symbol.arena_index(), machine.symbol.generation()))
        .collect();
    if public_machine_symbols.len() > 1 {
        public_machine_symbols.sort_unstable();
        public_machine_symbols.dedup();
    }

    let mut roots: Vec<MachineId> = Vec::new();
    if let Some(Callable::Machine(entry)) = module.entry {
        roots.push(entry);
    }
    if !public_machine_symbols.is_empty() {
        for (machine, symbol) in elaboration.machines.iter() {
            let key = (symbol.arena_index(), symbol.generation());
            if contains_sorted(&public_machine_symbols, &key) && input.owns(*symbol, package)? {
                roots.push(machine);
            }
        }
    }
    if roots.len() > 1 {
        roots.sort_unstable();
        roots.dedup();
    }
    if roots.is_empty() {
        return Ok(vec![Vec::new(); targets.len()]);
    }

    let analyses = terminal_semantics::ModuleAnalyses::new(module).map_err(|reason| {
        vec![
            Diagnostic::error(reason.to_string())
                .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
        ]
    })?;
    let program = analyses
        .bound_callable_values(&implementations)
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
            ]
        })?;
    let reached =
        reachable_callable_invocations(&program, roots.iter().copied()).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
            ]
        })?;

    let mut edges: Vec<(Callable, Callable)> = Vec::new();
    for row in &reached.invocations {
        let caller = Callable::Machine(row.caller);
        let source = if let Some(id) = row.invocation.boundary {
            let boundary = Callable::Boundary(id);
            edges.push((caller, boundary));
            boundary
        } else {
            caller
        };
        for &machine in &row.selected_machines {
            edges.push((source, Callable::Machine(machine)));
        }
    }
    for (boundary, machine) in provider_edges {
        edges.push((Callable::Boundary(boundary), Callable::Machine(machine)));
    }
    if edges.len() > 1 {
        edges.sort_unstable();
        edges.dedup();
    }

    let target_ids: Vec<BoundaryMachineId> = targets.iter().map(|&(id, _, _, _)| id).collect();
    let raw_traces = collect_raw_boundary_call_paths(&roots, &target_ids, &edges);
    if raw_traces.spans.is_empty() {
        return Ok(vec![Vec::new(); targets.len()]);
    }

    let mut result: Vec<Vec<Vec<PackageReviewNominalIdentity>>> = vec![Vec::new(); targets.len()];
    for &span in &raw_traces.spans {
        let trace_steps = raw_traces.trace_steps(span);
        let mut named_steps = Vec::with_capacity(trace_steps.len());
        for &step in trace_steps {
            let symbol = match step {
                Callable::Machine(id) => elaboration.machines.get(id),
                Callable::Boundary(id) => elaboration.boundaries.get(id),
            }
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("package review lost a callable on a native execution path")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
                ]
            })?;
            named_steps.push(input.nominal(*symbol)?);
        }
        result[span.target_slot as usize].push(named_steps);
    }
    for named_paths in &mut result {
        if named_paths.len() > 1 {
            named_paths.sort();
            named_paths.dedup();
        }
    }
    Ok(result)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DiscoveredBoundaryCallSpan {
    target_slot: u32,
    step_start: u32,
    step_end: u32,
}

#[derive(Debug, Default)]
struct FlatBoundaryCallTraces {
    steps: Vec<Callable>,
    spans: Vec<DiscoveredBoundaryCallSpan>,
}

impl FlatBoundaryCallTraces {
    fn trace_steps(&self, span: DiscoveredBoundaryCallSpan) -> &[Callable] {
        &self.steps[span.step_start as usize..span.step_end as usize]
    }
}

/// Runs multi-root BFS over a flat CSR call graph with dense O(1) target slot
/// lookup, recording shortest traces into a single flat step slab and span
/// table (mirroring `authority_review.omg::bfs_collect_boundary_paths`).
fn collect_raw_boundary_call_paths(
    roots: &[MachineId],
    targets: &[BoundaryMachineId],
    edges: &[(Callable, Callable)],
) -> FlatBoundaryCallTraces {
    if roots.is_empty() || targets.is_empty() {
        return FlatBoundaryCallTraces::default();
    }

    let mut max_machine: usize = 0;
    let mut max_boundary: usize = 0;
    let mut track = |callable: Callable| match callable {
        Callable::Machine(id) => max_machine = max_machine.max(id.get() as usize + 1),
        Callable::Boundary(id) => max_boundary = max_boundary.max(id.get() as usize + 1),
    };
    for &root in roots {
        track(Callable::Machine(root));
    }
    for &boundary in targets {
        track(Callable::Boundary(boundary));
    }
    for &(from, to) in edges {
        track(from);
        track(to);
    }
    let total_nodes = max_machine + max_boundary;
    let node_index = |callable: Callable| -> usize {
        match callable {
            Callable::Machine(id) => id.get() as usize,
            Callable::Boundary(id) => max_machine + id.get() as usize,
        }
    };

    // Build flat CSR adjacency list in O(V + E) so BFS visits neighbors in O(1)
    // without binary-searching `edges` on every popped node.
    let mut edge_offsets = vec![0usize; total_nodes + 1];
    for &(from, _) in edges {
        edge_offsets[node_index(from) + 1] += 1;
    }
    for node_slot in 0..total_nodes {
        edge_offsets[node_slot + 1] += edge_offsets[node_slot];
    }
    let mut write_cursor = edge_offsets[..total_nodes].to_vec();
    let mut edge_targets = match edges.first() {
        Some(&(_, seed)) => vec![seed; edges.len()],
        None => Vec::new(),
    };
    for &(from, to) in edges {
        let from_slot = node_index(from);
        edge_targets[write_cursor[from_slot]] = to;
        write_cursor[from_slot] += 1;
    }

    // Dense O(1) boundary-id -> target-slot table.
    let mut boundary_target_slot = vec![u32::MAX; max_boundary];
    for (target_slot, &boundary) in targets.iter().enumerate() {
        let boundary_index = boundary.get() as usize;
        if boundary_target_slot[boundary_index] == u32::MAX {
            boundary_target_slot[boundary_index] = target_slot as u32;
        }
    }

    let mut steps: Vec<Callable> = Vec::new();
    let mut spans: Vec<DiscoveredBoundaryCallSpan> = Vec::new();
    let mut reversed_steps: Vec<Callable> = Vec::new();
    let mut visited_gen: Vec<u32> = vec![0; total_nodes];
    let mut parent: Vec<Option<Callable>> = vec![None; total_nodes];
    let mut queue = VecDeque::new();
    let mut generation: u32 = 0;

    for &root in roots {
        generation = generation.wrapping_add(1);
        if generation == 0 {
            visited_gen.fill(0);
            generation = 1;
        }
        queue.clear();
        let start = Callable::Machine(root);
        let start_node_index = node_index(start);
        visited_gen[start_node_index] = generation;
        parent[start_node_index] = None;
        queue.push_back(start);
        while let Some(node) = queue.pop_front() {
            if let Callable::Boundary(boundary) = node {
                let target_slot = boundary_target_slot[boundary.get() as usize];
                if target_slot != u32::MAX {
                    reversed_steps.clear();
                    let mut cursor = Some(node);
                    while let Some(step) = cursor {
                        reversed_steps.push(step);
                        cursor = parent[node_index(step)];
                    }
                    let step_start = steps.len() as u32;
                    steps.extend(reversed_steps.iter().rev().copied());
                    let step_end = steps.len() as u32;
                    spans.push(DiscoveredBoundaryCallSpan {
                        target_slot,
                        step_start,
                        step_end,
                    });
                }
            }
            let current_node_index = node_index(node);
            for &next in &edge_targets
                [edge_offsets[current_node_index]..edge_offsets[current_node_index + 1]]
            {
                let next_node_index = node_index(next);
                if visited_gen[next_node_index] != generation {
                    visited_gen[next_node_index] = generation;
                    parent[next_node_index] = Some(node);
                    queue.push_back(next);
                }
            }
        }
    }
    FlatBoundaryCallTraces { steps, spans }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn csr_bfs_collects_shortest_boundary_paths_across_multiple_roots_and_cycles() {
        let m0 = MachineId::new(1).unwrap();
        let m1 = MachineId::new(2).unwrap();
        let m2 = MachineId::new(3).unwrap();
        let b0 = BoundaryMachineId::new(1).unwrap();
        let b1 = BoundaryMachineId::new(2).unwrap();
        let b2 = BoundaryMachineId::new(3).unwrap();

        let mut edges = vec![
            (Callable::Machine(m0), Callable::Machine(m1)),
            (Callable::Machine(m1), Callable::Machine(m0)), // cycle
            (Callable::Machine(m1), Callable::Boundary(b0)),
            (Callable::Boundary(b0), Callable::Machine(m2)),
            (Callable::Machine(m2), Callable::Boundary(b1)),
            (Callable::Machine(m2), Callable::Boundary(b0)),
        ];
        edges.sort_unstable();
        edges.dedup();

        let traces = collect_raw_boundary_call_paths(&[m0, m2], &[b0, b1, b2], &edges);
        assert_eq!(traces.spans.len(), 4);
        let traces_for_target = |target_slot: u32| -> Vec<Vec<Callable>> {
            traces
                .spans
                .iter()
                .filter(|span| span.target_slot == target_slot)
                .map(|&span| traces.trace_steps(span).to_vec())
                .collect()
        };
        assert_eq!(
            traces_for_target(0),
            vec![
                vec![
                    Callable::Machine(m0),
                    Callable::Machine(m1),
                    Callable::Boundary(b0),
                ],
                vec![Callable::Machine(m2), Callable::Boundary(b0)],
            ]
        );
        assert_eq!(
            traces_for_target(1),
            vec![
                vec![
                    Callable::Machine(m0),
                    Callable::Machine(m1),
                    Callable::Boundary(b0),
                    Callable::Machine(m2),
                    Callable::Boundary(b1),
                ],
                vec![Callable::Machine(m2), Callable::Boundary(b1)],
            ]
        );
        assert!(traces_for_target(2).is_empty());

        // Empty-roots and empty-targets fast paths produce zero traces.
        let empty_roots = collect_raw_boundary_call_paths(&[], &[b0, b1], &edges);
        assert!(empty_roots.spans.is_empty());
        assert!(empty_roots.steps.is_empty());
        let empty_targets = collect_raw_boundary_call_paths(&[m0, m2], &[], &edges);
        assert!(empty_targets.spans.is_empty());
        assert!(empty_targets.steps.is_empty());
    }
}
