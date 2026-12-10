use super::*;

pub(crate) fn adapt(
    module: &TerminalModule,
    machine: &DescriptorMachine,
    operations: &HashIndexMap<DescriptorPosition, &Operation>,
    analysis: &mut DescriptorAnalysis<'_>,
    relevant: &payload_reachability::Reachability,
    observation: DescriptorPosition,
) -> Result<BTreeMap<DescriptorPosition, DescriptorFlowStep>, &'static str> {
    let identity = machine.id;
    let mut flow = BTreeMap::new();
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
        for (ordinal, edge) in original.successors.iter().enumerate() {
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

pub(crate) fn require_acyclic_relevant(
    flow: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    relevant: &payload_reachability::Reachability,
    entry: DescriptorPosition,
) -> Result<(), &'static str> {
    let mut incoming = HashIndexMap::with_hasher(arena::BuildIndexHasher);
    for &position in flow.keys() {
        if relevant.contains(position) {
            incoming.insert(position, 0usize);
        }
    }
    for (&position, step) in flow {
        if !relevant.contains(position) {
            continue;
        }
        for (ordinal, edge) in step.successors.iter().enumerate() {
            if !relevant.includes_edge(position, ordinal) {
                continue;
            }
            *incoming
                .get_mut(&edge.target)
                .ok_or("value identity edge has no target")? += 1;
        }
    }
    if incoming.get(&entry) != Some(&0) {
        return Err("value identity entry is cyclic or absent");
    }
    let mut pending = vec![entry];
    let mut count = 0usize;
    while let Some(position) = pending.pop() {
        count += 1;
        for (ordinal, edge) in flow[&position].successors.iter().enumerate() {
            if !relevant.includes_edge(position, ordinal) {
                continue;
            }
            let remaining = incoming
                .get_mut(&edge.target)
                .ok_or("value identity edge has no target")?;
            *remaining -= 1;
            if *remaining == 0 {
                pending.push(edge.target);
            }
        }
    }
    if count != incoming.len() {
        return Err("value identity crosses cyclic or unavailable incoming flow");
    }
    Ok(())
}

pub(crate) fn require_acyclic(
    flow: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    entry: DescriptorPosition,
) -> Result<(), &'static str> {
    let mut incoming = HashIndexMap::with_capacity_and_hasher(flow.len(), arena::BuildIndexHasher);
    for &position in flow.keys() {
        incoming.insert(position, 0usize);
    }
    for step in flow.values() {
        for edge in &step.successors {
            *incoming
                .get_mut(&edge.target)
                .ok_or("value identity edge has no target")? += 1;
        }
    }
    if incoming.get(&entry) != Some(&0) {
        return Err("value identity entry is cyclic or absent");
    }
    let mut pending = vec![entry];
    let mut count = 0;
    while let Some(position) = pending.pop() {
        count += 1;
        for edge in &flow[&position].successors {
            let remaining = incoming
                .get_mut(&edge.target)
                .ok_or("value identity edge has no target")?;
            *remaining -= 1;
            if *remaining == 0 {
                pending.push(edge.target);
            }
        }
    }
    if count != flow.len() {
        return Err("value identity crosses cyclic or unavailable incoming flow");
    }
    Ok(())
}
