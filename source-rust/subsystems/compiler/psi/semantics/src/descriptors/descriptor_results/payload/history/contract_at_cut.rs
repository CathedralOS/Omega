// Support for descriptor_results::payload::history: runs the forward worklist dataflow up to a requested operation cut, retiring overwritten facts and restoring mutable call contracts.

use super::*;

pub(super) fn payload_contract_at_cut(
    types: &[StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    descriptor: Option<&DescriptorMachine>,
    incoming: Option<&payload_reachability::IncomingFlow>,
    analysis: &mut DescriptorAnalysis<'_>,
    position: DescriptorPosition,
    root: PlaceId,
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
    entry_snapshots: &[(PlaceId, Vec<PayloadScalarObservation>)],
    dataflow: &mut PayloadDataflow,
    cut: PayloadMembershipCut,
) -> Result<PayloadMembershipContract, &'static str> {
    let content_independent = dataflow.content_independent.get_or_insert_with(|| {
        terminal_psi::StructuralDomainDeclaration::content_independent_memberships(domains)
    });
    let mut failure = "descriptor machine is absent";
    let result = (|| {
        let machine = descriptor?;
        let identity = machine.id;
        failure = "payload query reachability is invalid or exceeds its finite budget";
        let mut relevant = match incoming {
            Some(incoming) => {
                payload_reachability::predecessors_with_incoming(machine, incoming, position)?
            }
            None => payload_reachability::predecessors(machine, position)?,
        };
        let premises = &mut dataflow.premises;
        let previous = dataflow.prior_cut.take();
        // When a later cut extends the previous cut's backward reachability
        // slice without invalidating already-converged predecessors, resume
        // from the compatible frontier instead of re-running from entry.
        let frontier = previous
            .as_ref()
            .and_then(|previous| relevant.compatible_frontier(&previous.relevant, &machine.flow));
        let (mut snapshots, mut pending, previous_relevant) = if let Some(frontier) = frontier {
            let previous = previous.expect("frontier owns the preceding immutable history");
            (previous.snapshots, frontier, Some(previous.relevant))
        } else {
            drop(previous);
            let mut initial = State::default();
            if let Some((_, requirements)) = &machine.payload_entry_predicates {
                initial.scalar_requirements = Arc::new(
                    super::scalar_contracts::scalar_conjuncts(requirements)
                        .into_iter()
                        .map(|premise| premises.intern(premise))
                        .collect(),
                );
            }
            canonicalize_snapshot(&mut initial.scalar_requirements);
            for place in &machine.places {
                if matches!(place.definition, DescriptorDefinition::Parameter { .. }) {
                    failure = "entry payload contract is absent";
                    let mut contract = source(place.place)?;
                    if let Some((_, snapshots)) = entry_snapshots
                        .iter()
                        .find(|(root, _)| *root == place.place)
                    {
                        contract
                            .scalar_observations
                            .extend(snapshots.iter().cloned());
                    }
                    super::payload_entry::close(
                        types,
                        domains,
                        machine,
                        place.place,
                        &mut contract,
                    );
                    if contract.scalar_requirements.len() > 1
                        && !contract
                            .scalar_requirements
                            .windows(2)
                            .all(|pair| pair[0] < pair[1])
                    {
                        if !contract.scalar_requirements.is_sorted() {
                            contract.scalar_requirements.sort_unstable();
                        }
                        contract.scalar_requirements.dedup();
                    }
                    initial.values.insert(place.place, contract);
                }
            }
            (
                FlatIdMap::from([(machine.entry, initial)]),
                VecDeque::from([machine.entry]),
                None,
            )
        };
        let mut completed = None;
        let mut stores = Vec::new();
        let mut headers = Vec::new();
        let mut bindings = Vec::new();
        let mut remaining = 65_536usize;
        while let Some(current) = pending.pop_front() {
            failure = "payload history worklist exceeded its finite budget";
            remaining = remaining.checked_sub(1)?;
            if !relevant.contains(current) {
                continue;
            }
            failure = "payload history flow position is absent";
            let mut before = snapshots.get(&current)?.clone();
            if let Some(definitions) = machine.payload_scalar_definitions.get(&current) {
                retire_scalar_instances(&mut before, definitions);
            }
            let step = machine.flow.get(&current)?;
            let mut source_values = FlatIdMap::new();
            for (actual, destination) in &step.derivations {
                if !machine.storage_derivations.is_empty()
                    && machine.storage_derivations.contains(&(
                        current,
                        actual.clone(),
                        destination.clone(),
                    ))
                {
                    continue;
                }
                if !source_values.contains_key(&actual.root)
                    && let Some(contract) = before.values.get(&actual.root)
                {
                    let mut contract = contract.clone();
                    extend_canonical_premises(
                        &mut contract.scalar_requirements,
                        &before.shared_requirements,
                    );
                    source_values.insert(actual.root, contract);
                }
            }
            let mut after = before;
            if machine.known_invocation(&current).is_some() {
                let writes = match analysis.storage_writes(identity, current) {
                    Ok(writes) => writes,
                    Err(reason) => {
                        failure = reason;
                        return None;
                    }
                };
                match writes {
                    Some(writes) => {
                        let restorations = machine.private_storage.call_restorations_at(current);
                        let pre_call_contracts = restorations.map(|rows| {
                            let mut saved: Vec<(PlaceId, PayloadMembershipContract)> = Vec::new();
                            for row in rows {
                                if !saved.iter().any(|(root, _)| *root == row.root)
                                    && let Some(contract) = after.values.get(&row.root)
                                {
                                    saved.push((row.root, contract.clone()));
                                }
                            }
                            saved
                        });
                        let mut written_paths = Vec::new();
                        for location in writes {
                            if let Some(contract) = after.values.get_mut(&location.root) {
                                failure = "call payload write has no typed coordinate";
                                let path =
                                    descriptor_path(types, contract.carrier, &location.path)?;
                                retire(content_independent, contract, &path, &location.path);
                                if restorations.is_some() {
                                    written_paths.push((location.root, path));
                                }
                            }
                        }
                        if let (Some(restorations), Some(pre_call)) =
                            (restorations, pre_call_contracts)
                        {
                            restore_mutable_call_contracts(
                                domains,
                                restorations,
                                &written_paths,
                                &pre_call,
                                &mut after.values,
                            );
                        }
                    }
                    None if machine.private_storage.typed_memory
                        && machine.direct_call(current).is_some_and(|call| {
                            matches!(call.target, DescriptorInvocationTarget::Machine(_))
                        }) =>
                    {
                        let exposed_at_call = if machine.private_storage.no_native_write_reach {
                            analysis.direct_call_exposed_roots(identity, current)
                        } else {
                            None
                        };
                        retirement::filter_private_grants(
                            types,
                            machine,
                            content_independent,
                            &mut after.values,
                            |root| {
                                machine
                                    .private_storage
                                    .unexposed_locals
                                    .binary_search(&root)
                                    .is_ok()
                                    || exposed_at_call.as_ref().is_some_and(|exposed| {
                                        exposed.binary_search(&root).is_err()
                                    })
                            },
                            retirement::GrantSource::UnknownCall,
                        );
                    }
                    None if machine
                        .private_storage
                        .read_only_boundary_calls
                        .binary_search(&current)
                        .is_ok()
                        && machine.calls_at(current).iter().all(|call| {
                            matches!(
                                &call.target,
                                DescriptorInvocationTarget::Provider {
                                    effects,
                                    invalidates_contents: false,
                                    ..
                                } if effects.is_empty()
                            )
                        }) =>
                    {
                        retirement::filter_private_grants(
                            types,
                            machine,
                            content_independent,
                            &mut after.values,
                            |_| true,
                            retirement::GrantSource::UnknownCall,
                        );
                    }
                    None => {
                        let private = machine.private_storage.at(current);
                        if private.is_empty() {
                            retirement::filter_private_grants(
                                types,
                                machine,
                                &[],
                                &mut after.values,
                                |_| false,
                                retirement::GrantSource::UnknownCall,
                            );
                        } else {
                            clear_except(&mut after.values, |place| {
                                private.binary_search(place).is_ok()
                            });
                        }
                    }
                }
            } else if let Some(writes) = machine.payload_invalidations.get(&current) {
                for query in writes {
                    let targets = query
                        .as_ref()
                        .and_then(|query| analysis.payload_targets(identity, current, query));
                    match targets {
                        Some(targets) => {
                            for target in targets {
                                match target {
                                    DescriptorPayloadTarget::Storage {
                                        location,
                                        completed: None,
                                    } => {
                                        if let Some(contract) = after.values.get_mut(&location.root)
                                        {
                                            failure = "payload write path has no typed coordinate";
                                            let path = descriptor_path(
                                                types,
                                                contract.carrier,
                                                &location.path,
                                            )?;
                                            retire(
                                                content_independent,
                                                contract,
                                                &path,
                                                &location.path,
                                            );
                                        }
                                    }
                                    DescriptorPayloadTarget::Incoming(input) => {
                                        retire_incoming_write(
                                            types,
                                            machine,
                                            &input,
                                            content_independent,
                                            &mut after.values,
                                        );
                                    }
                                    DescriptorPayloadTarget::Storage {
                                        completed: Some(_), ..
                                    } => clear(&mut after.values),
                                }
                            }
                        }
                        None if query.as_ref().is_some_and(|query| {
                            retirement::writes_provider_access_view(
                                machine, analysis, current, query,
                            )
                        }) =>
                        {
                            retirement::filter_private_grants(
                                types,
                                machine,
                                content_independent,
                                &mut after.values,
                                |_| true,
                                retirement::GrantSource::ProviderAccessViewStore,
                            );
                        }
                        None if step.byte_write.as_ref().is_some_and(|destination| {
                            writes_incoming_bytes(types, machine, analysis, current, destination)
                        }) || query.as_ref().is_some_and(|query| {
                            writes_provider_referent(machine, analysis, current, query)
                        }) =>
                        {
                            retain_private_grants(
                                types,
                                machine,
                                content_independent,
                                &mut after.values,
                                |_| true,
                            );
                        }
                        None => clear(&mut after.values),
                    }
                }
            }
            stores.clear();
            for (actual, destination) in &step.derivations {
                if machine.payload_producers.get(&current) == Some(&destination.root)
                    || (!machine.storage_derivations.is_empty()
                        && machine.storage_derivations.contains(&(
                            current,
                            actual.clone(),
                            destination.clone(),
                        )))
                {
                    continue;
                }
                let mut incoming = source_values.get(&actual.root).and_then(|contract| {
                    select_payload_memberships(types, domains, contract, &actual.path)
                });
                failure = "structural store backing is unresolved";
                let Some(destinations) = analysis.storage_origins(identity, current, destination)
                else {
                    // An authenticated access view points outside local storage.
                    // The write invalidates borrowed facts above, but it cannot
                    // install the new payload on the local holding the view.
                    let origins = analysis
                        .captured_storage_family(identity, current, destination)
                        .ok()?;
                    if origins.is_empty()
                        || !origins.iter().all(|origin| {
                            matches!(origin, DescriptorCallOrigin::AccessFormation { .. })
                        })
                    {
                        return None;
                    }
                    headers.push((destination.clone(), None));
                    continue;
                };
                // A borrowed header such as one slice element has its own
                // contract beside the storage it reaches. The store replaces
                // the value behind the header whichever member it selected.
                if destinations
                    .iter()
                    .all(|origin| origin.root != destination.root)
                {
                    headers.push((destination.clone(), incoming.clone()));
                }
                let strong = destinations.len() == 1;
                let mut destinations = destinations.into_iter().peekable();
                while let Some(destination) = destinations.next() {
                    let selected = if destinations.peek().is_some() {
                        incoming.clone()
                    } else {
                        incoming.take()
                    };
                    stores.push((destination, selected, strong));
                }
            }
            // If two derivations in the same step write overlapping destinations
            // on the same root, neither can perform a strong replacement, so
            // downgrade both to weak retirement only.
            for index in 0..stores.len() {
                let destination = &stores[index].0;
                if stores.iter().enumerate().any(|(other, (candidate, _, _))| {
                    index != other
                        && candidate.root == destination.root
                        && (candidate.path.starts_with(&destination.path)
                            || destination.path.starts_with(&candidate.path))
                }) {
                    stores[index].2 = false;
                }
            }
            for (destination, incoming, strong) in stores.drain(..) {
                let Some(contract) = after.values.get_mut(&destination.root) else {
                    continue;
                };
                failure = "structural store path has no typed coordinate";
                let path = descriptor_path(types, contract.carrier, &destination.path)?;
                retire(content_independent, contract, &path, &destination.path);
                if !strong {
                    continue;
                }
                let Some(incoming) = incoming else {
                    continue;
                };
                failure = "structural store carrier does not match its actual source";
                let destination_carrier =
                    qualification_path_carrier(types.iter(), contract.carrier, &path)?;
                let incoming = incoming.presented(types, domains, destination_carrier)?;
                replace_payload(contract, incoming, &path, &destination.path);
            }
            for (header, incoming) in headers.drain(..) {
                let Some(contract) = after.values.get_mut(&header.root) else {
                    continue;
                };
                let carrier = contract.carrier;
                // Facts about the replaced value must not outlive it. A
                // header whose path cannot be typed keeps no facts at all.
                let Some(path) = descriptor_path(types, carrier, &header.path) else {
                    after.values.remove(&header.root);
                    continue;
                };
                retire(content_independent, contract, &path, &header.path);
                if let Some(incoming) = incoming.and_then(|incoming| {
                    incoming.presented(
                        types,
                        domains,
                        qualification_path_carrier(types.iter(), carrier, &path)?,
                    )
                }) {
                    replace_payload(contract, incoming, &path, &header.path);
                }
            }
            if let Some(producer) = machine.payload_producers.get(&current) {
                failure = "established payload contract is absent";
                let mut produced = source(*producer)?;
                failure = "established payload contract has a different carrier";
                if machine.place_types.get(producer) != Some(&produced.carrier) {
                    return None;
                }
                if produced.scalar_requirements.len() > 1
                    && !produced
                        .scalar_requirements
                        .windows(2)
                        .all(|pair| pair[0] < pair[1])
                {
                    if !produced.scalar_requirements.is_sorted() {
                        produced.scalar_requirements.sort_unstable();
                    }
                    produced.scalar_requirements.dedup();
                }
                let completion = (identity, (current.0, current.1.checked_add(1)?));
                let mut added_qualifications = false;
                let mut added_projected = false;
                for (actual, destination) in &step.derivations {
                    if destination.root != *producer
                        || machine.storage_derivations.contains(&(
                            current,
                            actual.clone(),
                            destination.clone(),
                        ))
                    {
                        continue;
                    }
                    if let Some(incoming) = source_values.get(&actual.root).and_then(|contract| {
                        select_payload_memberships(types, domains, contract, &actual.path)
                    }) {
                        // A sequence constructor authenticates the exact ordinal of
                        // each operand. Plain type paths lack that storage context.
                        failure = "payload producer destination has no typed coordinate";
                        let (path, destination_carrier) =
                            machine.resolve_location(types, destination, Some(completion))?;
                        let Some(incoming) =
                            incoming.presented(types, domains, destination_carrier?)
                        else {
                            continue;
                        };
                        append_scalar_observations(&mut produced, &incoming, &destination.path);
                        if path.is_empty() {
                            if !incoming.qualifications.is_empty() {
                                produced.qualifications.extend(&incoming.qualifications);
                                added_qualifications = true;
                            }
                            if !incoming.projected_qualifications.is_empty() {
                                produced
                                    .projected_qualifications
                                    .extend(incoming.projected_qualifications.clone());
                                added_projected = true;
                            }
                        } else if !incoming.qualifications.is_empty()
                            || !incoming.projected_qualifications.is_empty()
                        {
                            terminal_psi::StructuralPathQualification::append_under(
                                &incoming.qualifications,
                                &incoming.projected_qualifications,
                                &path,
                                &mut produced.projected_qualifications,
                            );
                            added_projected = true;
                        }
                    }
                }
                if added_qualifications
                    && produced.qualifications.len() > 1
                    && !produced
                        .qualifications
                        .windows(2)
                        .all(|pair| pair[0] < pair[1])
                {
                    if !produced.qualifications.is_sorted() {
                        produced.qualifications.sort_unstable();
                    }
                    produced.qualifications.dedup();
                }
                if added_projected
                    && produced.projected_qualifications.len() > 1
                    && !produced
                        .projected_qualifications
                        .windows(2)
                        .all(|pair| pair[0] < pair[1])
                {
                    if !produced.projected_qualifications.is_sorted() {
                        produced.projected_qualifications.sort_unstable();
                    }
                    produced.projected_qualifications.dedup();
                }
                after.values.insert(*producer, produced);
            }
            drop(source_values);
            if let Some(writes) = machine.scalar_payload_writes.get(&current) {
                for (destination, value) in writes {
                    let resolved;
                    let destination =
                        if machine.payload_producers.get(&current) == Some(&destination.root) {
                            destination
                        } else {
                            let Some(destinations) =
                                analysis.storage_origins(identity, current, destination)
                            else {
                                continue;
                            };
                            if destinations.len() != 1 {
                                continue;
                            }
                            resolved = destinations.into_iter().next()?;
                            &resolved
                        };
                    let Some(contract) = after.values.get_mut(&destination.root) else {
                        continue;
                    };
                    if observation_type(types, contract.carrier, &destination.path)
                        != Some(value.scalar_type())
                    {
                        continue;
                    }
                    contract.scalar_observations.retain(|observation| {
                        !observation.path.starts_with(&destination.path)
                            && !destination.path.starts_with(&observation.path)
                    });
                    contract.scalar_observations.push(PayloadScalarObservation {
                        path: destination.path.clone(),
                        value: Some(value.clone()),
                        entry: None,
                    });
                }
            }
            if let Some(reads) = machine.scalar_payload_reads.get(&current) {
                for (location, value) in reads {
                    if let Some(contract) = after.values.get_mut(&location.root)
                        && let Some(equality) = observe_scalar(contract, &location.path, value)
                    {
                        Arc::make_mut(&mut after.scalar_requirements)
                            .push(premises.intern(equality));
                    }
                }
            }
            if let Some(requirements) = machine.payload_scalar_postconditions.get(&current)
                && !requirements.is_empty()
            {
                Arc::make_mut(&mut after.scalar_requirements).extend(
                    requirements
                        .iter()
                        .map(|premise| premises.intern_ref(premise)),
                );
            }
            canonicalize_snapshot(&mut after.scalar_requirements);
            after.publish_requirements();
            for contract in after.values.values_mut() {
                if !payload_predicates::closure_may_change(types, domains, contract) {
                    continue;
                }
                payload_predicates::close_with_shared_requirements(
                    types,
                    domains,
                    Arc::make_mut(contract),
                    &after.shared_requirements,
                    None,
                );
            }
            if cut == PayloadMembershipCut::NormalCompletion && current == position {
                completed = Some(after.clone());
            }
            let mut successors = step
                .successors
                .iter()
                .enumerate()
                .filter(|(ordinal, edge)| {
                    relevant.includes_edge(current, *ordinal)
                        && !previous_relevant
                            .as_ref()
                            .is_some_and(|previous| previous.contains(edge.target))
                })
                .peekable();
            while let Some((ordinal, edge)) = successors.next() {
                let mut arrival = if successors.peek().is_some() {
                    after.clone()
                } else {
                    std::mem::take(&mut after)
                };
                let edge_predicate = machine
                    .payload_edge_predicates
                    .get(&current)
                    .and_then(|rows| rows.get(ordinal))
                    .and_then(Option::as_ref);
                if let Some(predicate) = edge_predicate {
                    Arc::make_mut(&mut arrival.scalar_requirements).extend(
                        super::scalar_contracts::scalar_conjuncts(std::slice::from_ref(predicate))
                            .into_iter()
                            .map(|premise| premises.intern(premise)),
                    );
                    canonicalize_snapshot(&mut arrival.scalar_requirements);
                    for contract in arrival.values.values_mut() {
                        if !payload_predicates::closure_may_change(types, domains, contract) {
                            continue;
                        }
                        payload_predicates::close_with_shared_requirements(
                            types,
                            domains,
                            Arc::make_mut(contract),
                            &arrival.shared_requirements,
                            Some(predicate),
                        );
                    }
                }
                bindings.clear();
                for (actual, parameter) in edge.derivations() {
                    failure = "edge formal is not a whole payload root";
                    if !parameter.path.is_empty() {
                        return None;
                    }
                    if let Some(contract) =
                        arrival
                            .contract(actual.root, edge_predicate)
                            .and_then(|contract| {
                                select_payload_memberships(types, domains, &contract, &actual.path)
                            })
                    {
                        let Some(contract) = contract.presented(
                            types,
                            domains,
                            *machine.place_types.get(&parameter.root)?,
                        ) else {
                            continue;
                        };
                        bindings.push((parameter.root, contract));
                    }
                }
                for binding in &edge.bindings {
                    let crate::descriptors::descriptor_lifetimes::DescriptorFlowSource::Contents(
                        query,
                    ) = &binding.source
                    else {
                        continue;
                    };
                    let contract = analysis
                        .arrival_payload_targets(identity, current, query)
                        .and_then(|targets| {
                            payload_memberships(types, domains, targets, |root| {
                                arrival.contract(root, edge_predicate)
                            })
                        });
                    if let Some(contract) = contract {
                        failure = "selected edge actual and formal payload carriers differ";
                        let contract = contract.presented(
                            types,
                            domains,
                            *machine.place_types.get(&binding.parameter.root)?,
                        )?;
                        bindings.push((binding.parameter.root, contract));
                    }
                }
                if let Some(predicate) = edge_predicate {
                    for contract in arrival.values.values_mut() {
                        if !contract.scalar_requirements.contains(predicate)
                            && !arrival
                                .shared_requirements
                                .iter()
                                .any(|premise| premise.as_ref() == predicate)
                        {
                            Arc::make_mut(contract)
                                .scalar_requirements
                                .push(predicate.clone());
                        }
                    }
                }
                for parameter in &edge.parameters {
                    arrival.values.remove(&parameter.root);
                }
                for (parameter, contract) in bindings.drain(..) {
                    arrival.values.insert(parameter, contract);
                }
                if edge.target.1 == 0
                    && let Some(parameters) = machine.payload_scalar_parameters.get(&edge.target.0)
                {
                    let incoming_requirements = arrival.scalar_requirements.clone();
                    retire_scalar_instances(&mut arrival, parameters);
                    if let Some(bindings) = machine.payload_scalar_bindings.get(&(current, ordinal))
                    {
                        let rebound = premises
                            .arrival_requirements(&incoming_requirements, bindings, parameters)
                            .map_err(|detail| {
                                failure = detail;
                            })
                            .ok()?;
                        if !contains_rebound_premises(&arrival.scalar_requirements, &rebound) {
                            Arc::make_mut(&mut arrival.scalar_requirements).extend(rebound);
                        }
                        canonicalize_snapshot(&mut arrival.scalar_requirements);
                    }
                }
                for contract in arrival.values.values_mut() {
                    if edge_predicate.is_some()
                        && contract
                            .scalar_requirements
                            .windows(2)
                            .any(|pair| pair[0] >= pair[1])
                    {
                        let contract = Arc::make_mut(contract);
                        if !contract.scalar_requirements.is_sorted() {
                            contract.scalar_requirements.sort_unstable();
                        }
                        contract.scalar_requirements.dedup();
                    }
                }
                arrival.publish_requirements();
                for contract in arrival.values.values_mut() {
                    if !payload_predicates::closure_may_change(types, domains, contract) {
                        continue;
                    }
                    payload_predicates::close_with_shared_requirements(
                        types,
                        domains,
                        Arc::make_mut(contract),
                        &arrival.shared_requirements,
                        None,
                    );
                }
                let changed = if let Some(snapshot) = snapshots.get_mut(&edge.target) {
                    snapshot.meet(arrival)
                } else {
                    snapshots.insert(edge.target, arrival);
                    true
                };
                if changed && !pending.contains(&edge.target) {
                    pending.push_back(edge.target);
                }
            }
        }
        if let Some(previous) = previous_relevant {
            relevant.merge(previous);
        }
        dataflow.prior_cut = Some(HistorySnapshots {
            relevant,
            snapshots,
        });
        failure = "requested payload root has no reached incoming membership history";
        let mut current = match cut {
            PayloadMembershipCut::BeforeOperation
            | PayloadMembershipCut::BeforeOperationWithDeclaredBytes => dataflow
                .prior_cut
                .as_ref()?
                .snapshots
                .get(&position)?
                .contract(root, None)?,
            PayloadMembershipCut::NormalCompletion => completed.as_ref()?.contract(root, None)?,
        };
        if cut != PayloadMembershipCut::BeforeOperationWithDeclaredBytes {
            return Some(current);
        }
        failure = "requested source has no declared payload contract";
        let declared = source(root)?;
        failure = "current and declared source payload carriers differ";
        if current.carrier != declared.carrier {
            return None;
        }
        let byte_domain = |carrier, domain| {
            crate::byte_predicate_carrier(types.iter(), carrier)
                && crate::byte_qualification_predicates_in(domains.iter(), carrier, &[domain])
                    .is_some()
        };
        current.qualifications.extend(
            declared
                .qualifications
                .into_iter()
                .filter(|domain| byte_domain(declared.carrier, *domain)),
        );
        current.projected_qualifications.extend(
            declared.projected_qualifications.into_iter().filter(|row| {
                qualification_path_carrier(types.iter(), declared.carrier, &row.path)
                    .is_some_and(|carrier| byte_domain(carrier, row.domain))
            }),
        );
        if current.qualifications.len() > 1
            && !current
                .qualifications
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        {
            if !current.qualifications.is_sorted() {
                current.qualifications.sort_unstable();
            }
            current.qualifications.dedup();
        }
        if current.projected_qualifications.len() > 1
            && !current
                .projected_qualifications
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        {
            if !current.projected_qualifications.is_sorted() {
                current.projected_qualifications.sort_unstable();
            }
            current.projected_qualifications.dedup();
        }
        Some(current)
    })();
    result.ok_or(failure)
}

fn restore_mutable_call_contracts(
    domains: &[terminal_psi::StructuralDomainDeclaration],
    restorations: &[super::super::private_parameters::RestoredMutableArgument],
    written_paths: &[(PlaceId, Vec<StructuralPathSegment>)],
    pre_call: &[(PlaceId, PayloadMembershipContract)],
    values: &mut PayloadContracts,
) {
    let all_overlapping_writes_within = |root: PlaceId, prefix: &[StructuralPathSegment]| {
        written_paths
            .iter()
            .filter(|(written_root, path)| {
                *written_root == root && crate::structural_paths_may_overlap(path, prefix)
            })
            .all(|(_, path)| path.starts_with(prefix))
    };
    for restored in restorations {
        let Some(contract) = values.get_mut(&restored.root) else {
            continue;
        };
        let mut changed = false;
        if let Some(prefix) = &restored.fixed_array_prefix
            && all_overlapping_writes_within(restored.root, prefix)
            && let Some((_, before_contract)) =
                pre_call.iter().find(|(root, _)| *root == restored.root)
        {
            for row in &before_contract.projected_qualifications {
                let Some(after_prefix) = row.path.strip_prefix(prefix.as_slice()) else {
                    continue;
                };
                let Some((StructuralPathSegment::AllElements, suffix)) = after_prefix.split_first()
                else {
                    continue;
                };
                let (supplied, _) = terminal_psi::StructuralPathQualification::select(
                    &restored.qualifications,
                    &restored.projected_qualifications,
                    suffix,
                );
                let satisfied = domains
                    .iter()
                    .find(|declaration| declaration.id == row.domain)
                    .and_then(|declaration| {
                        declaration.missing_membership_requirements(domains, &supplied)
                    })
                    .is_some_and(|missing| missing.is_empty());
                if satisfied && !contract.projected_qualifications.contains(row) {
                    contract.projected_qualifications.push(row.clone());
                    changed = true;
                }
            }
        }
        if let Some(exact_path) = &restored.exact_path
            && all_overlapping_writes_within(restored.root, exact_path)
        {
            if exact_path.is_empty() {
                contract
                    .qualifications
                    .extend(restored.qualifications.iter().copied());
                contract
                    .projected_qualifications
                    .extend(restored.projected_qualifications.iter().cloned());
            } else {
                terminal_psi::StructuralPathQualification::append_under(
                    &restored.qualifications,
                    &restored.projected_qualifications,
                    exact_path,
                    &mut contract.projected_qualifications,
                );
            }
            changed = true;
        }
        if changed {
            if contract.qualifications.len() > 1
                && !contract
                    .qualifications
                    .windows(2)
                    .all(|pair| pair[0] < pair[1])
            {
                if !contract.qualifications.is_sorted() {
                    contract.qualifications.sort_unstable();
                }
                contract.qualifications.dedup();
            }
            if contract.projected_qualifications.len() > 1
                && !contract
                    .projected_qualifications
                    .windows(2)
                    .all(|pair| pair[0] < pair[1])
            {
                if !contract.projected_qualifications.is_sorted() {
                    contract.projected_qualifications.sort_unstable();
                }
                contract.projected_qualifications.dedup();
            }
        }
    }
}
