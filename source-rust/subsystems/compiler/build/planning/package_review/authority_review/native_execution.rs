//! Report operations that load native images or enter foreign code distinctly,
//! retaining package ownership and call paths for each operation.
#[cfg(feature = "legacy-typed-trees")]
use super::super::input::PolicySource;
#[cfg(feature = "legacy-typed-trees")]
use diagnostics::Diagnostic;
#[cfg(feature = "legacy-typed-trees")]
use language_core::core_vocabulary::{CoreVocabulary, UnsafeAtom};
use review_evidence::record::PackageReviewNominalIdentity;
use semantic_vocabulary::{
    BoundaryMachineId, MachineId, ServiceId, TargetMachineCallable as Callable,
};
#[cfg(feature = "legacy-typed-trees")]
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

#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
pub(in crate::planning::package_review) struct NativeExecutionInventory {
    pub report: ReviewedNativeExecution,
    pub services: Vec<ServiceId>,
}

/// Classify published `TerminalModule` services into native-image-load and
/// foreign-code-execution sets from sorted identity lists without `TypedTrees`.
pub(in crate::planning::package_review) fn classify_native_execution_services(
    module: &terminal_psi::TerminalModule,
    load_identities: &[String],
    foreign_identities: &[String],
) -> (Vec<ServiceId>, Vec<ServiceId>) {
    let mut load_services: Vec<ServiceId> = Vec::new();
    let mut foreign_services: Vec<ServiceId> = Vec::new();
    if !load_identities.is_empty() || !foreign_identities.is_empty() {
        for row in &module.interfaces.services {
            let Some(identity) = module.identities.text(row.identity) else {
                continue;
            };
            if contains_sorted_str(load_identities, identity) {
                load_services.push(row.id);
            }
            if contains_sorted_str(foreign_identities, identity) {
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
    (load_services, foreign_services)
}

#[cfg(feature = "legacy-typed-trees")]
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

        let (load_services, foreign_services) =
            classify_native_execution_services(module, &load_identities, &foreign_identities);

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

#[cfg(feature = "legacy-typed-trees")]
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

#[cfg(feature = "legacy-typed-trees")]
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
    if let Some(review) = selected.package_review() {
        for reviewed in review.provider_candidates.as_ref().map_err(Clone::clone)? {
            for &(boundary, machine) in &reviewed.candidates {
                implementations.push(CallableBoundaryImplementation { boundary, machine });
            }
        }
    }
    if implementations.len() > 1 {
        implementations.sort_unstable_by_key(|row| (row.boundary, row.machine));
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
    for implementation in implementations {
        edges.push((
            Callable::Boundary(implementation.boundary),
            Callable::Machine(implementation.machine),
        ));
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
        result[span.target_slot].push(named_steps);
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
#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
struct DiscoveredBoundaryCallSpan {
    target_slot: usize,
    step_start: usize,
    step_end: usize,
}

#[derive(Debug, Default)]
#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
struct FlatBoundaryCallTraces {
    steps: Vec<Callable>,
    spans: Vec<DiscoveredBoundaryCallSpan>,
}

#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
impl FlatBoundaryCallTraces {
    fn trace_steps(&self, span: DiscoveredBoundaryCallSpan) -> &[Callable] {
        &self.steps[span.step_start..span.step_end]
    }
}

// Raw IDs are nonzero u64 identities, not array indices. The usual dense
// namespace needs no lookup table. Bound its size by the input, and compact
// sparse identities once before traversing from any root.
#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
enum CallableSlots {
    Dense { machines: usize, boundaries: usize },
    Sparse(Box<[Callable]>),
}

#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
impl CallableSlots {
    fn new(
        roots: &[MachineId],
        targets: &[BoundaryMachineId],
        edges: &[(Callable, Callable)],
    ) -> Self {
        let callables = roots
            .iter()
            .copied()
            .map(Callable::Machine)
            .chain(targets.iter().copied().map(Callable::Boundary))
            .chain(
                edges
                    .iter()
                    .flat_map(|&(source, destination)| [source, destination]),
            );
        let mut machines = 0;
        let mut boundaries = 0;
        for node in callables.clone() {
            match node {
                Callable::Machine(id) => machines = machines.max(id.get()),
                Callable::Boundary(id) => boundaries = boundaries.max(id.get()),
            }
        }
        let occurrences = roots.len() + targets.len() + 2 * edges.len();
        if machines
            .checked_add(boundaries)
            .is_some_and(|total| total <= occurrences as u64)
        {
            return Self::Dense {
                machines: machines as usize,
                boundaries: boundaries as usize,
            };
        }
        let mut nodes = Vec::with_capacity(occurrences);
        nodes.extend(callables);
        nodes.sort_unstable();
        nodes.dedup();
        Self::Sparse(nodes.into_boxed_slice())
    }

    fn len(&self) -> usize {
        match self {
            Self::Dense {
                machines,
                boundaries,
            } => machines + boundaries,
            Self::Sparse(nodes) => nodes.len(),
        }
    }

    fn index(&self, node: Callable) -> usize {
        match self {
            Self::Dense { machines, .. } => match node {
                Callable::Machine(id) => id.get() as usize - 1,
                Callable::Boundary(id) => machines + (id.get() as usize - 1),
            },
            Self::Sparse(nodes) => nodes.binary_search(&node).expect("indexed graph input"),
        }
    }

    fn callable(&self, index: usize) -> Callable {
        match self {
            Self::Dense { machines, .. } if index < *machines => {
                Callable::Machine(MachineId::new(index as u64 + 1).unwrap())
            }
            Self::Dense { machines, .. } => {
                Callable::Boundary(BoundaryMachineId::new((index - machines) as u64 + 1).unwrap())
            }
            Self::Sparse(nodes) => nodes[index],
        }
    }
}

#[derive(Clone, Copy, Default)]
#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
struct CallVertex {
    edge_start: usize,
    edge_end: usize,
    generation: usize,
    // One-based handles leave zero for roots and non-targets.
    parent_handle: usize,
    target_handle: usize,
}

/// Keep CSR neighbors, the queue and parent links in slot space. Resolve
/// identities only when emitting a path into the shared step slab.
#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
fn collect_raw_boundary_call_paths(
    roots: &[MachineId],
    targets: &[BoundaryMachineId],
    edges: &[(Callable, Callable)],
) -> FlatBoundaryCallTraces {
    if roots.is_empty() || targets.is_empty() || edges.is_empty() {
        return FlatBoundaryCallTraces::default();
    }

    let slots = CallableSlots::new(roots, targets, edges);
    let mut vertices = vec![CallVertex::default(); slots.len()];
    for &(source, _) in edges {
        vertices[slots.index(source)].edge_end += 1;
    }
    // Use the end as the write cursor so no separate cursor array is needed.
    let mut offset = 0;
    for vertex in &mut vertices {
        let degree = vertex.edge_end;
        vertex.edge_start = offset;
        vertex.edge_end = offset;
        offset += degree;
    }
    let mut neighbors = vec![0; edges.len()];
    for &(source, destination) in edges {
        let vertex = &mut vertices[slots.index(source)];
        neighbors[vertex.edge_end] = slots.index(destination);
        vertex.edge_end += 1;
    }
    for (index, &target) in targets.iter().enumerate() {
        let vertex = &mut vertices[slots.index(Callable::Boundary(target))];
        if vertex.target_handle == 0 {
            vertex.target_handle = index + 1;
        }
    }

    let mut traces = FlatBoundaryCallTraces::default();
    let mut queue = Vec::with_capacity(vertices.len());
    for (root_index, &root) in roots.iter().enumerate() {
        let generation = root_index + 1;
        let start = slots.index(Callable::Machine(root));
        vertices[start].generation = generation;
        vertices[start].parent_handle = 0;
        queue.clear();
        queue.push(start);
        let mut head = 0;
        while head < queue.len() {
            let current = queue[head];
            head += 1;
            let vertex = vertices[current];
            if vertex.target_handle != 0 {
                let step_start = traces.steps.len();
                let mut handle = current + 1;
                while handle != 0 {
                    traces.steps.push(slots.callable(handle - 1));
                    handle = vertices[handle - 1].parent_handle;
                }
                traces.steps[step_start..].reverse();
                traces.spans.push(DiscoveredBoundaryCallSpan {
                    target_slot: vertex.target_handle - 1,
                    step_start,
                    step_end: traces.steps.len(),
                });
            }
            for &next in &neighbors[vertex.edge_start..vertex.edge_end] {
                if vertices[next].generation != generation {
                    vertices[next].generation = generation;
                    vertices[next].parent_handle = current + 1;
                    queue.push(next);
                }
            }
        }
    }
    traces
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sparse_call_paths_preserve_full_ids_and_first_duplicate_target() {
        assert!(MachineId::new(0).is_none());
        assert!(BoundaryMachineId::new(0).is_none());
        let root = MachineId::new(u64::MAX).unwrap();
        let helper = MachineId::new(u32::MAX as u64).unwrap();
        let target = BoundaryMachineId::new(u64::MAX).unwrap();
        let edges = [
            (Callable::Machine(root), Callable::Machine(helper)),
            (Callable::Machine(helper), Callable::Boundary(target)),
            (Callable::Boundary(target), Callable::Machine(root)),
        ];
        let traces = collect_raw_boundary_call_paths(&[root, helper], &[target, target], &edges);
        assert_eq!(traces.spans.len(), 2);
        assert!(traces.spans.iter().all(|span| span.target_slot == 0));
        assert_eq!(
            traces.trace_steps(traces.spans[0]),
            &[
                Callable::Machine(root),
                Callable::Machine(helper),
                Callable::Boundary(target)
            ]
        );
        assert_eq!(
            traces.trace_steps(traces.spans[1]),
            &[Callable::Machine(helper), Callable::Boundary(target)]
        );
    }

    #[test]
    fn shortest_call_paths_replace_parents_between_roots() {
        let [first, detour, shortcut, join, second] =
            [1, 2, 3, 4, 5].map(|id| MachineId::new(id).unwrap());
        let target = BoundaryMachineId::new(1).unwrap();
        use Callable::{Boundary, Machine};
        let edges = [
            (Machine(first), Machine(detour)),
            (Machine(first), Machine(shortcut)),
            (Machine(detour), Machine(join)),
            (Machine(shortcut), Boundary(target)),
            (Machine(join), Boundary(target)),
            (Machine(second), Machine(join)),
        ];
        let traces = collect_raw_boundary_call_paths(&[first, second], &[target], &edges);
        assert_eq!(traces.spans.len(), 2);
        assert_eq!(traces.steps.len(), 6);
        assert_eq!(
            traces.trace_steps(traces.spans[0]),
            &[Machine(first), Machine(shortcut), Boundary(target)]
        );
        assert_eq!(
            traces.trace_steps(traces.spans[1]),
            &[Machine(second), Machine(join), Boundary(target)]
        );
    }

    #[test]
    fn dense_call_paths_reuse_slots_across_many_roots() {
        let roots = (1..=70)
            .map(|id| MachineId::new(id).unwrap())
            .collect::<Vec<_>>();
        let target = BoundaryMachineId::new(1).unwrap();
        let mut edges = roots
            .windows(2)
            .map(|pair| (Callable::Machine(pair[0]), Callable::Machine(pair[1])))
            .collect::<Vec<_>>();
        edges.push((Callable::Machine(roots[69]), Callable::Boundary(target)));
        let traces = collect_raw_boundary_call_paths(&roots, &[target], &edges);
        assert_eq!(traces.spans.len(), 70);
        assert_eq!(traces.steps.len(), 2555);
        for (index, &span) in traces.spans.iter().enumerate() {
            let path = traces.trace_steps(span);
            assert_eq!(path.len(), 71 - index);
            assert_eq!(path[0], Callable::Machine(roots[index]));
            assert_eq!(path.last(), Some(&Callable::Boundary(target)));
        }
    }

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
        let traces_for_target = |target_slot: usize| -> Vec<Vec<Callable>> {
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
