// We classify published services that load native images or enter foreign code
// and represent their reviewed operations and call paths without `TypedTrees`.
use review_evidence::record::PackageReviewNominalIdentity;
use semantic_vocabulary::ServiceId;
#[cfg(test)]
use semantic_vocabulary::{BoundaryMachineId, MachineId, TargetMachineCallable as Callable};

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ReviewedNativeExecution {
    pub operations: Vec<ReviewedNativeExecutionOperation>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedNativeExecutionOperation {
    pub callable: PackageReviewNominalIdentity,
    pub loads_native_image: bool,
    pub executes_foreign_code: bool,
    pub call_paths: Vec<Vec<PackageReviewNominalIdentity>>, // Shortest root-to-boundary paths establishing reachability.
}

/// Use the checked service roster and its published ancestor closure. The
/// module owns these IDs, so reject facts referring to an absent service.
pub(in crate::planning::package_review) fn classify_native_execution_services(
    module: &terminal_psi::TerminalModule,
    mut load_roots: Vec<ServiceId>,
    unsafe_services: &[(ServiceId, language_core::core_vocabulary::UnsafeAtom)],
) -> Result<(Vec<ServiceId>, Vec<ServiceId>), Vec<diagnostics::Diagnostic>> {
    use language_core::core_vocabulary::UnsafeAtom;
    if load_roots
        .iter()
        .copied()
        .chain(unsafe_services.iter().map(|row| row.0))
        .any(|id| module.service(id).is_none())
    {
        return Err(super::super::declarations::unavailable(
            "a published native execution service",
        ));
    }
    load_roots.sort_unstable();
    let loads = |id: &ServiceId| load_roots.binary_search(id).is_ok();
    let load_services = module
        .interfaces
        .services
        .iter()
        .filter(|service| loads(&service.id) || service.parents.iter().any(loads))
        .map(|service| service.id)
        .collect();
    let mut foreign_services: Vec<_> = unsafe_services
        .iter()
        .filter_map(|&(id, atom)| (atom == UnsafeAtom::ForeignCodeExecution).then_some(id))
        .collect();
    foreign_services.sort_unstable();
    foreign_services.dedup();
    Ok((load_services, foreign_services))
}

#[cfg(test)]
#[test]
fn native_execution_uses_service_ids_and_checked_ancestors() {
    use language_core::core_vocabulary::UnsafeAtom;
    use terminal_psi::{ServiceDeclaration, TerminalIdentityIndex, TerminalModule};
    let root = ServiceId::new(7).unwrap();
    let child = ServiceId::new(2).unwrap();
    let mut module = TerminalModule::declarations();
    module.interfaces.services = vec![
        ServiceDeclaration {
            id: child,
            identity: TerminalIdentityIndex(1),
            parents: vec![root],
        },
        ServiceDeclaration {
            id: root,
            identity: TerminalIdentityIndex(2),
            parents: Vec::new(),
        },
    ];
    let (loads, foreign) = classify_native_execution_services(
        &module,
        vec![root],
        &[(child, UnsafeAtom::ForeignCodeExecution)],
    )
    .unwrap();
    assert_eq!(loads, [child, root]);
    assert_eq!(foreign, [child]);
    let absent = ServiceId::new(9).unwrap();
    assert!(classify_native_execution_services(&module, vec![absent], &[]).is_err());
}

#[cfg(test)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DiscoveredBoundaryCallSpan {
    target_slot: usize,
    step_start: usize,
    step_end: usize,
}

#[cfg(test)]
#[derive(Debug, Default)]
struct FlatBoundaryCallTraces {
    steps: Vec<Callable>,
    spans: Vec<DiscoveredBoundaryCallSpan>,
}

#[cfg(test)]
impl FlatBoundaryCallTraces {
    fn trace_steps(&self, span: DiscoveredBoundaryCallSpan) -> &[Callable] {
        &self.steps[span.step_start..span.step_end]
    }
}

// Raw IDs are nonzero u64 identities, not array indices. The usual dense
// namespace needs no lookup table. Bound its size by the input, and compact
// sparse identities once before traversing from any root.
#[cfg(test)]
enum CallableSlots {
    Dense { machines: usize, boundaries: usize },
    Sparse(std::sync::Arc<[Callable]>),
}

#[cfg(test)]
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
        Self::Sparse(std::sync::Arc::from(nodes))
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

#[cfg(test)]
#[derive(Clone, Copy, Default)]
struct CallVertex {
    edge_start: usize,    // Start offset into the CSR `neighbors` slice.
    edge_end: usize,      // End offset (also used as write cursor during CSR fill).
    generation: usize,    // BFS root generation; avoids clearing visited state between roots.
    parent_handle: usize, // One-based parent slot index; 0 marks the current BFS root.
    target_handle: usize, // One-based target slot index; 0 marks non-target vertices.
}

/// Keep CSR neighbors, the queue and parent links in slot space. Resolve
/// identities only when emitting a path into the shared step slab.
#[cfg(test)]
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
        let entry_machine = MachineId::new(1).unwrap();
        let cycle_machine = MachineId::new(2).unwrap();
        let callback_machine = MachineId::new(3).unwrap();
        let callback_boundary = BoundaryMachineId::new(1).unwrap();
        let leaf_boundary = BoundaryMachineId::new(2).unwrap();
        let unreachable_boundary = BoundaryMachineId::new(3).unwrap();

        let mut edges = vec![
            (
                Callable::Machine(entry_machine),
                Callable::Machine(cycle_machine),
            ),
            (
                Callable::Machine(cycle_machine),
                Callable::Machine(entry_machine),
            ), // cycle
            (
                Callable::Machine(cycle_machine),
                Callable::Boundary(callback_boundary),
            ),
            (
                Callable::Boundary(callback_boundary),
                Callable::Machine(callback_machine),
            ),
            (
                Callable::Machine(callback_machine),
                Callable::Boundary(leaf_boundary),
            ),
            (
                Callable::Machine(callback_machine),
                Callable::Boundary(callback_boundary),
            ),
        ];
        edges.sort_unstable();
        edges.dedup();

        let traces = collect_raw_boundary_call_paths(
            &[entry_machine, callback_machine],
            &[callback_boundary, leaf_boundary, unreachable_boundary],
            &edges,
        );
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
                    Callable::Machine(entry_machine),
                    Callable::Machine(cycle_machine),
                    Callable::Boundary(callback_boundary),
                ],
                vec![
                    Callable::Machine(callback_machine),
                    Callable::Boundary(callback_boundary)
                ],
            ]
        );
        assert_eq!(
            traces_for_target(1),
            vec![
                vec![
                    Callable::Machine(entry_machine),
                    Callable::Machine(cycle_machine),
                    Callable::Boundary(callback_boundary),
                    Callable::Machine(callback_machine),
                    Callable::Boundary(leaf_boundary),
                ],
                vec![
                    Callable::Machine(callback_machine),
                    Callable::Boundary(leaf_boundary)
                ],
            ]
        );
        assert!(traces_for_target(2).is_empty());

        // Empty-roots and empty-targets fast paths produce zero traces.
        let empty_roots =
            collect_raw_boundary_call_paths(&[], &[callback_boundary, leaf_boundary], &edges);
        assert!(empty_roots.spans.is_empty());
        assert!(empty_roots.steps.is_empty());
        let empty_targets =
            collect_raw_boundary_call_paths(&[entry_machine, callback_machine], &[], &edges);
        assert!(empty_targets.spans.is_empty());
        assert!(empty_targets.steps.is_empty());
    }
}
