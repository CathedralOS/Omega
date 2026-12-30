// Builds a pruned, acyclic value-identity flow graph over the predecessor cut of
// an observation point by resolving definitions, invalidations, and identity transfers.

use super::*;

pub(crate) fn adapt(
    module: &TerminalModule,
    machine: &DescriptorMachine,
    operations: &HashIndexMap<DescriptorPosition, &Operation>,
    analysis: &mut DescriptorAnalysis<'_>,
    relevant: &payload_reachability::Reachability,
    observation: DescriptorPosition,
) -> Result<FlatIdMap<DescriptorPosition, DescriptorFlowStep>, &'static str> {
    let identity = machine.id;
    let mut flow = FlatIdMap::new();
    for (&position, original) in &machine.flow {
        if !relevant.contains(position) {
            continue;
        }
        if position == observation {
            flow.insert(position, DescriptorFlowStep::default());
            continue;
        }
        if machine.unresolved_contents_writes.contains(&position) {
            return Err("value identity crosses an unresolved write");
        }
        let mut step = DescriptorFlowStep::default();
        for definition in &original.definitions {
            step.definitions.push(
                analysis
                    .location(identity, position, definition)
                    .ok_or("value identity write has unresolved backing")?,
            );
        }
        for query in machine
            .payload_invalidations
            .get(&position)
            .into_iter()
            .flatten()
        {
            let query = query
                .as_ref()
                .ok_or("value identity crosses an unknown payload write")?;
            let targets = analysis
                .payload_targets(identity, position, query)
                .ok_or("value identity payload write has unresolved backing")?;
            if targets.is_empty() {
                return Err("value identity payload write has no complete targets");
            }
            for target in targets {
                let DescriptorPayloadTarget::Storage {
                    location: target,
                    completed: None,
                } = target
                else {
                    return Err("value identity payload write may reach unknown incoming storage");
                };
                step.definitions.push(target);
            }
        }
        if operations
            .get(&position)
            .is_some_and(|operation| identity_operation(&operation.kind))
        {
            for (source, destination) in &original.derivations {
                let source = analysis
                    .location(identity, position, source)
                    .ok_or("value identity source has unresolved backing")?;
                let destination = analysis
                    .location(identity, position, destination)
                    .ok_or("value identity destination has unresolved backing")?;
                if location_type(module, machine, &source)?
                    != location_type(module, machine, &destination)?
                {
                    return Err("value identity transfer changes the retained type");
                }
                step.derivations.push((source.clone(), destination.clone()));
                step.authority_derivations.push((source, destination));
            }
        }
        step.inputs = original.inputs.clone();
        step.may_escape = original.may_escape;
        match original.flow_successors() {
            crate::descriptor_lifetimes::FlowSuccessors::Fallthrough(target) => {
                if relevant.includes_edge(position, 0) {
                    step.fallthrough = Some(target);
                }
            }
            crate::descriptor_lifetimes::FlowSuccessors::Edges(edges) => {
                for (ordinal, edge) in edges.iter().enumerate() {
                    if !relevant.includes_edge(position, ordinal) {
                        continue;
                    }
                    let mut edge = edge.clone();
                    for binding in &mut edge.bindings {
                        let source = match &binding.source {
                            DescriptorFlowSource::Location(source) => {
                                analysis.location(identity, position, source)
                            }
                            DescriptorFlowSource::Contents(query) => {
                                let targets = analysis
                                    .arrival_payload_targets(identity, position, query)
                                    .ok_or("value identity arrival has unavailable contents")?;
                                match targets.as_slice() {
                                    [
                                        DescriptorPayloadTarget::Storage {
                                            location,
                                            completed: None,
                                        },
                                    ] => Some(location.clone()),
                                    _ => None,
                                }
                            }
                            DescriptorFlowSource::Unavailable(_) => None,
                        }
                        .ok_or("value identity arrival does not name one exact value")?;
                        if location_type(module, machine, &source)?
                            != location_type(module, machine, &binding.parameter)?
                        {
                            return Err("value identity arrival changes the retained type");
                        }
                        binding.source = DescriptorFlowSource::Location(source);
                    }
                    step.successors.push(edge);
                }
            }
        }
        flow.insert(position, step);
    }
    require_acyclic(&flow, machine.entry)?;
    Ok(flow)
}
pub(crate) fn location_type(
    module: &TerminalModule,
    machine: &DescriptorMachine,
    location: &DescriptorLocation,
) -> Result<StructuralTypeId, &'static str> {
    descriptor_location_type(
        &module.types.structural_types,
        *machine
            .place_types
            .get(&location.root)
            .ok_or("value identity location has no retained type")?,
        &location.path,
    )
    .ok_or("value identity location has an unresolved retained type")
}

pub(crate) fn identity_operation(operation: &OperationKind) -> bool {
    matches!(
        operation,
        OperationKind::MoveStructuralValue { .. }
            | OperationKind::MoveStructuralField { .. }
            | OperationKind::StructuralLeafCopy { .. }
            | OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::StoreStructuralField { .. }
    )
}

// Kahn's topological sort seeded solely from `entry`: requires `entry` to have
// zero in-degree and every position in the cut to be visited, rejecting both
// cycles and nodes unreachable from `entry`.
fn check_csr_acyclic(
    positions: &[DescriptorPosition],
    incoming: &mut [usize],
    edge_offsets: &[usize],
    edge_targets: &[usize],
    entry: DescriptorPosition,
) -> Result<(), &'static str> {
    let entry_index = positions
        .binary_search(&entry)
        .map_err(|_| "value identity entry is cyclic or absent")?;
    if incoming[entry_index] != 0 {
        return Err("value identity entry is cyclic or absent");
    }
    let mut pending = Vec::with_capacity(positions.len());
    pending.push(entry_index);
    let mut count = 0usize;
    while let Some(pos_idx) = pending.pop() {
        count += 1;
        let start = edge_offsets[pos_idx];
        let end = edge_offsets[pos_idx + 1];
        for &target_idx in &edge_targets[start..end] {
            incoming[target_idx] -= 1;
            if incoming[target_idx] == 0 {
                pending.push(target_idx);
            }
        }
    }
    if count != positions.len() {
        return Err("value identity crosses cyclic or unavailable incoming flow");
    }
    Ok(())
}

pub(crate) fn require_acyclic_relevant(
    flow: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    relevant: &payload_reachability::Reachability,
    entry: DescriptorPosition,
) -> Result<(), &'static str> {
    let mut positions = Vec::new();
    let mut steps: Vec<&DescriptorFlowStep> = Vec::new();
    for (&position, step) in flow {
        if relevant.contains(position) {
            positions.push(position);
            steps.push(step);
        }
    }
    let node_count = positions.len();
    let mut incoming = vec![0usize; node_count];
    let mut edge_offsets = Vec::with_capacity(node_count + 1);
    let mut edge_targets = Vec::new();
    edge_offsets.push(0);
    for (pos_idx, &position) in positions.iter().enumerate() {
        let mut ordinal = 0usize;
        let mut missing_target = false;
        steps[pos_idx].for_each_successor_target(|target| {
            let current_ordinal = ordinal;
            ordinal += 1;
            if missing_target || !relevant.includes_edge(position, current_ordinal) {
                return;
            }
            if let Ok(target_index) = positions.binary_search(&target) {
                incoming[target_index] += 1;
                edge_targets.push(target_index);
            } else {
                missing_target = true;
            }
        });
        if missing_target {
            return Err("value identity edge has no target");
        }
        edge_offsets.push(edge_targets.len());
    }
    check_csr_acyclic(
        &positions,
        &mut incoming,
        &edge_offsets,
        &edge_targets,
        entry,
    )
}

pub(crate) fn require_acyclic(
    flow: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    entry: DescriptorPosition,
) -> Result<(), &'static str> {
    let node_count = flow.len();
    let mut positions = Vec::with_capacity(node_count);
    let mut steps: Vec<&DescriptorFlowStep> = Vec::with_capacity(node_count);
    let mut edge_cap = 0usize;
    for (&position, step) in flow {
        positions.push(position);
        steps.push(step);
        edge_cap += step.successor_count();
    }
    let mut incoming = vec![0usize; node_count];
    let mut edge_offsets = Vec::with_capacity(node_count + 1);
    let mut edge_targets = Vec::with_capacity(edge_cap);
    edge_offsets.push(0);
    for step in steps {
        let mut missing_target = false;
        step.for_each_successor_target(|target| {
            if missing_target {
                return;
            }
            if let Ok(target_idx) = positions.binary_search(&target) {
                incoming[target_idx] += 1;
                edge_targets.push(target_idx);
            } else {
                missing_target = true;
            }
        });
        if missing_target {
            return Err("value identity edge has no target");
        }
        edge_offsets.push(edge_targets.len());
    }
    check_csr_acyclic(
        &positions,
        &mut incoming,
        &edge_offsets,
        &edge_targets,
        entry,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptors::descriptor_lifetimes::DescriptorFlowEdge;
    use semantic_vocabulary::BlockId;

    fn pos(block: u64, ord: u32) -> DescriptorPosition {
        (BlockId::new(block).expect("nonzero block id"), ord)
    }

    fn step_to(targets: &[DescriptorPosition]) -> DescriptorFlowStep {
        let mut step = DescriptorFlowStep::default();
        for &target in targets {
            step.successors.push(DescriptorFlowEdge {
                edge: None,
                target,
                parameters: Vec::new(),
                bindings: Vec::new(),
                definitions: Vec::new(),
                effects: Vec::new(),
                borrowed_header_ends: std::sync::Arc::from([]),
            });
        }
        step
    }

    #[test]
    fn csr_require_acyclic_accepts_diamond_and_rejects_cycles_and_missing_targets() {
        let p0 = pos(1, 0);
        let p1 = pos(1, 1);
        let p2 = pos(2, 0);
        let p3 = pos(3, 0);

        let mut diamond = FlatIdMap::new();
        diamond.insert(p0, step_to(&[p1, p2]));
        diamond.insert(p1, step_to(&[p3]));
        diamond.insert(p2, step_to(&[p3]));
        diamond.insert(p3, step_to(&[]));
        assert_eq!(require_acyclic(&diamond, p0), Ok(()));

        // Add backedge p3 -> p1: cycle detected.
        let mut cyclic = diamond.clone();
        cyclic.insert(p3, step_to(&[p1]));
        assert_eq!(
            require_acyclic(&cyclic, p0),
            Err("value identity crosses cyclic or unavailable incoming flow")
        );

        // Edge back to entry: entry has nonzero indegree.
        let mut entry_loop = diamond.clone();
        entry_loop.insert(p3, step_to(&[p0]));
        assert_eq!(
            require_acyclic(&entry_loop, p0),
            Err("value identity entry is cyclic or absent")
        );

        // Missing edge target: refused cleanly.
        let mut missing_target = FlatIdMap::new();
        missing_target.insert(p0, step_to(&[pos(9, 0)]));
        assert_eq!(
            require_acyclic(&missing_target, p0),
            Err("value identity edge has no target")
        );
    }
}
