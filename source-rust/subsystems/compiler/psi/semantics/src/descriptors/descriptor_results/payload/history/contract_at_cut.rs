// Support for descriptor_results::payload::history: runs the forward worklist dataflow up to a requested operation cut, retiring overwritten facts and restoring mutable call contracts.

use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn payload_contract_at_cut(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[terminal_psi::StructuralDomainDeclaration],
    domain_index: Option<&crate::module_analyses::StructuralDomainIndex<'_>>,
    closable_domains: &[(semantic_vocabulary::StructuralTypeId, usize)],
    descriptor: Option<&DescriptorMachine>,
    incoming: Option<&payload_reachability::IncomingFlow>,
    analysis: &mut DescriptorAnalysis<'_>,
    query: PayloadCutQuery,
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
    entry_snapshots: &[(PlaceId, Vec<PayloadScalarObservation>)],
    dataflow: &mut PayloadDataflow,
) -> Result<PayloadMembershipContract, &'static str> {
    let PayloadCutQuery {
        position,
        root,
        cut,
    } = query;
    let mut failure = "descriptor machine is absent";
    let result = (|| {
        let machine = descriptor?;
        let identity = machine.id;
        let can_use_whole_machine = cut != PayloadMembershipCut::NormalCompletion;
        if can_use_whole_machine
            && (dataflow.query_positions.is_empty() || dataflow.query_positions.contains(&position))
            && let Some(snapshots) = &dataflow.whole_machine_snapshots
        {
            if !machine.flow.contains_key(&position) {
                failure = "payload query reachability is invalid or exceeds its finite budget";
                return None;
            }
            failure = "requested payload root has no reached incoming membership history";
            let current = snapshots.get(incoming, position)?.contract(root, None)?;
            return finalize_cut_contract(
                type_index,
                domains,
                domain_index,
                root,
                cut,
                current,
                &mut dataflow.source_contracts,
                source,
                &mut failure,
            );
        }
        let whole_machine_run = can_use_whole_machine
            && (dataflow.prefer_whole_machine || dataflow.prior_cut.is_some())
            && !dataflow.whole_machine_attempted
            && incoming.is_some();
        let (mut relevant, is_whole_machine_attempt) = if whole_machine_run {
            dataflow.whole_machine_attempted = true;
            let whole_reach = if let Some(inc) = incoming
                && !dataflow.query_positions.is_empty()
                && dataflow.query_positions.contains(&position)
            {
                payload_reachability::predecessors_union_with_incoming(
                    machine,
                    inc,
                    &dataflow.query_positions,
                )
                .or_else(|| {
                    payload_reachability::Reachability::from_entry(machine.entry, &machine.flow)
                })
            } else {
                payload_reachability::Reachability::from_entry(machine.entry, &machine.flow)
            };
            match whole_reach {
                Some(full) => (full, true),
                None => {
                    failure = "payload query reachability is invalid or exceeds its finite budget";
                    let sliced = match incoming {
                        Some(incoming) => payload_reachability::predecessors_with_incoming(
                            machine, incoming, position,
                        )?,
                        None => payload_reachability::predecessors(machine, position)?,
                    };
                    (sliced, false)
                }
            }
        } else {
            failure = "payload query reachability is invalid or exceeds its finite budget";
            let sliced = match incoming {
                Some(incoming) => {
                    payload_reachability::predecessors_with_incoming(machine, incoming, position)?
                }
                None => payload_reachability::predecessors(machine, position)?,
            };
            (sliced, false)
        };
        let solved = (|| {
            let content_independent: &[semantic_vocabulary::StructuralDomainId] = match domain_index
            {
                Some(index) => index.content_independent(),
                None => dataflow
                    .content_independent
                    .get_or_insert_with(|| {
                        terminal_psi::StructuralDomainDeclaration::content_independent_memberships(
                            domains,
                        )
                    })
                    .as_slice(),
            };
            let premises = &mut dataflow.premises;
            let source_contracts = &mut dataflow.source_contracts;
            let previous = if is_whole_machine_attempt {
                None
            } else {
                dataflow.prior_cut.take()
            };
            // When a later cut extends the previous cut's backward reachability
            // slice without invalidating already-converged predecessors, resume
            // from the compatible frontier instead of re-running from entry.
            let frontier = previous.as_ref().and_then(|previous| {
                relevant.compatible_frontier(&previous.relevant, &machine.flow)
            });
            let (mut snapshots, initial_pending, previous_relevant) = if let Some(frontier) =
                frontier
            {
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
                        let mut contract =
                            cached_source_contract(source_contracts, source, place.place)?;
                        if let Some((_, snapshots)) = entry_snapshots
                            .iter()
                            .find(|(root, _)| *root == place.place)
                        {
                            contract
                                .scalar_observations
                                .extend(snapshots.iter().cloned());
                        }
                        super::payload_entry::close_with_domain_index(
                            type_index,
                            domains,
                            domain_index,
                            closable_domains,
                            machine,
                            place.place,
                            &mut contract,
                        );
                        if contract.qualifications.len() > 1
                            && contract
                                .qualifications
                                .windows(2)
                                .any(|pair| pair[0] >= pair[1])
                        {
                            if !contract.qualifications.is_sorted() {
                                contract.qualifications.sort_unstable();
                            }
                            contract.qualifications.dedup();
                        }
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
                        initial.values_mut().insert_with_closable(
                            place.place,
                            contract,
                            closable_domains,
                        );
                    }
                }
                let initial_map =
                    match incoming.and_then(|inc| Some((inc, inc.index(machine.entry)?))) {
                        Some((inc, entry_idx)) => {
                            let mut entries = vec![None; inc.len()].into_boxed_slice();
                            entries[entry_idx] = Some(initial);
                            SnapshotMap::Dense(entries)
                        }
                        None => SnapshotMap::Sparse(FlatIdMap::from([(machine.entry, initial)])),
                    };
                (initial_map, VecDeque::from([machine.entry]), None)
            };
            enum Worklist<'a> {
                Rpo {
                    incoming: &'a payload_reachability::IncomingFlow,
                    node_to_rank: &'a [u32],
                    rank_to_node: &'a [u32],
                    words: Box<[u64]>,
                    top_word: usize,
                },
                Queue(VecDeque<DescriptorPosition>),
            }
            impl Worklist<'_> {
                fn pop(&mut self) -> Option<DescriptorPosition> {
                    match self {
                        Self::Rpo {
                            incoming,
                            rank_to_node,
                            words,
                            top_word,
                            ..
                        } => loop {
                            let word = words[*top_word];
                            if word != 0 {
                                let bit_in_word = 63 - word.leading_zeros() as usize;
                                words[*top_word] = word & !(1u64 << bit_in_word);
                                let rank = *top_word * 64 + bit_in_word;
                                return Some(incoming.position(rank_to_node[rank] as usize));
                            }
                            if *top_word == 0 {
                                return None;
                            }
                            *top_word -= 1;
                        },
                        Self::Queue(queue) => queue.pop_front(),
                    }
                }
                fn push(&mut self, position: DescriptorPosition) {
                    match self {
                        Self::Rpo {
                            incoming,
                            node_to_rank,
                            words,
                            top_word,
                            ..
                        } => {
                            if let Some(node_idx) = incoming.index(position) {
                                let rank = node_to_rank[node_idx];
                                if rank != u32::MAX {
                                    let bit = rank as usize;
                                    let word_idx = bit / 64;
                                    words[word_idx] |= 1u64 << (bit % 64);
                                    if word_idx > *top_word {
                                        *top_word = word_idx;
                                    }
                                }
                            }
                        }
                        Self::Queue(queue) => {
                            if !queue.contains(&position) {
                                queue.push_back(position);
                            }
                        }
                    }
                }
            }
            let mut pending = match incoming
                .and_then(|inc| Some((inc, inc.rpo_order(machine.entry)?)))
            {
                Some((inc, (node_to_rank, rank_to_node)))
                    if initial_pending.iter().all(|&pos| {
                        inc.index(pos)
                            .is_some_and(|node_idx| node_to_rank[node_idx] != u32::MAX)
                    }) =>
                {
                    let mut words = vec![0u64; rank_to_node.len().div_ceil(64)].into_boxed_slice();
                    let mut top_word = 0usize;
                    for pos in initial_pending {
                        let node_idx = inc.index(pos).expect("checked initial position");
                        let bit = node_to_rank[node_idx] as usize;
                        let word_idx = bit / 64;
                        words[word_idx] |= 1u64 << (bit % 64);
                        if word_idx > top_word {
                            top_word = word_idx;
                        }
                    }
                    Worklist::Rpo {
                        incoming: inc,
                        node_to_rank,
                        rank_to_node,
                        words,
                        top_word,
                    }
                }
                _ => Worklist::Queue(initial_pending),
            };
            let cached_storage_writes = &mut dataflow.storage_writes;
            let mut completed = None;
            let mut stores = Vec::new();
            let mut headers = Vec::new();
            let mut bindings = Vec::new();
            let mut remaining = 65_536usize;
            while let Some(current) = pending.pop() {
                failure = "payload history worklist exceeded its finite budget";
                remaining = remaining.checked_sub(1)?;
                if !relevant.contains(current) {
                    continue;
                }
                failure = "payload history flow position is absent";
                let step = machine.flow.get(&current)?;
                let is_pure_step = step.derivations.is_empty()
                    && machine.known_invocation(&current).is_none()
                    && !machine.payload_invalidations.contains_key(&current)
                    && !machine.payload_producers.contains_key(&current)
                    && !machine.scalar_payload_writes.contains_key(&current)
                    && !machine.scalar_payload_reads.contains_key(&current)
                    && !machine
                        .payload_scalar_postconditions
                        .get(&current)
                        .is_some_and(|requirements| !requirements.is_empty())
                    && !machine.payload_scalar_definitions.contains_key(&current);
                if is_pure_step {
                    let current_snapshot = snapshots.get(incoming, current)?;
                    let shared_matches = Arc::ptr_eq(
                        &current_snapshot.shared_requirements,
                        &current_snapshot.scalar_requirements,
                    ) || (current_snapshot.shared_requirements.is_empty()
                        && current_snapshot.scalar_requirements.is_empty());
                    if shared_matches
                        && (current_snapshot.scalar_requirements.is_empty()
                            || (current_snapshot
                                .scalar_requirements
                                .windows(2)
                                .all(|pair| pair[0] < pair[1])
                                && (!current_snapshot.values.has_contract_scalar_requirements
                                    || current_snapshot
                                        .values
                                        .entries
                                        .values()
                                        .all(|contract| contract.scalar_requirements.is_empty()))))
                        && (closable_domains.is_empty() || current != machine.entry)
                        && !(cut == PayloadMembershipCut::NormalCompletion && current == position)
                    {
                        let mut single_target = None;
                        let mut multiple_or_complex = false;
                        match step.flow_successors() {
                            crate::descriptor_lifetimes::FlowSuccessors::Fallthrough(target) => {
                                if relevant.includes_edge(current, 0)
                                    && !previous_relevant
                                        .as_ref()
                                        .is_some_and(|previous| previous.contains(target))
                                {
                                    let edge_predicate = machine
                                        .payload_edge_predicates
                                        .get(&current)
                                        .and_then(|rows| rows.first())
                                        .and_then(Option::as_ref);
                                    let is_plain_edge = edge_predicate.is_none()
                                        && !(target.1 == 0
                                            && machine
                                                .payload_scalar_parameters
                                                .contains_key(&target.0));
                                    if !is_plain_edge {
                                        multiple_or_complex = true;
                                    } else {
                                        single_target = Some(target);
                                    }
                                }
                            }
                            crate::descriptor_lifetimes::FlowSuccessors::Edges(edges) => {
                                for (ordinal, edge) in edges.iter().enumerate() {
                                    if !relevant.includes_edge(current, ordinal)
                                        || previous_relevant
                                            .as_ref()
                                            .is_some_and(|previous| previous.contains(edge.target))
                                    {
                                        continue;
                                    }
                                    let edge_predicate = machine
                                        .payload_edge_predicates
                                        .get(&current)
                                        .and_then(|rows| rows.get(ordinal))
                                        .and_then(Option::as_ref);
                                    let is_plain_edge = edge_predicate.is_none()
                                        && edge.parameters.is_empty()
                                        && edge.bindings.is_empty()
                                        && edge.derivations().next().is_none()
                                        && !(edge.target.1 == 0
                                            && machine
                                                .payload_scalar_parameters
                                                .contains_key(&edge.target.0));
                                    if !is_plain_edge || single_target.is_some() {
                                        multiple_or_complex = true;
                                        break;
                                    }
                                    single_target = Some(edge.target);
                                }
                            }
                        }
                        if !multiple_or_complex {
                            if let Some(target) = single_target {
                                let arrival = snapshots.get(incoming, current)?.clone();
                                if snapshots.insert_or_meet(incoming, target, arrival) {
                                    pending.push(target);
                                }
                            }
                            continue;
                        }
                    }
                }
                let mut before = snapshots.get(incoming, current)?.clone();
                if let Some(definitions) = machine.payload_scalar_definitions.get(&current) {
                    retire_scalar_instances(&mut before, definitions);
                }
                let mut source_values = FlatIdMap::new();
                for (actual, destination) in &step.derivations {
                    if machine.has_storage_derivation(current, actual, destination) {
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
                    let writes = if let Some(cached) = cached_storage_writes.get(&current) {
                        cached.as_deref()
                    } else {
                        let res = analysis.storage_writes(identity, current);
                        match res {
                            Ok(writes) => {
                                cached_storage_writes
                                    .insert(current, writes.map(Vec::into_boxed_slice));
                                cached_storage_writes
                                    .get(&current)
                                    .and_then(Option::as_deref)
                            }
                            Err(reason) => {
                                failure = reason;
                                return None;
                            }
                        }
                    };
                    match writes {
                        Some(writes) => {
                            let restorations =
                                machine.private_storage.call_restorations_at(current);
                            let pre_call_contracts = restorations.map(|rows| {
                                let mut saved: Vec<(PlaceId, PayloadMembershipContract)> =
                                    Vec::new();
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
                                if after.values.get(&location.root).is_some() {
                                    let contract = after
                                        .values_mut()
                                        .modify(&location.root, false, false, false)
                                        .expect("checked present");
                                    failure = "call payload write has no typed coordinate";
                                    let path = type_index
                                        .descriptor_path(contract.carrier, &location.path)?;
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
                                    domain_index,
                                    restorations,
                                    &written_paths,
                                    &pre_call,
                                    after.values_mut(),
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
                            retirement::filter_private_grants_indexed(
                                type_index,
                                machine,
                                content_independent,
                                after.values_mut(),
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
                            retirement::filter_private_grants_indexed(
                                type_index,
                                machine,
                                content_independent,
                                after.values_mut(),
                                |_| true,
                                retirement::GrantSource::UnknownCall,
                            );
                        }
                        None => {
                            let private = machine.private_storage.at(current);
                            if private.is_empty() {
                                retirement::filter_private_grants_indexed(
                                    type_index,
                                    machine,
                                    &[],
                                    after.values_mut(),
                                    |_| false,
                                    retirement::GrantSource::UnknownCall,
                                );
                            } else {
                                clear_except(after.values_mut(), |place| {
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
                                            if after.values.get(&location.root).is_some() {
                                                let contract = after
                                                    .values_mut()
                                                    .modify(&location.root, false, false, false)
                                                    .expect("checked present");
                                                failure =
                                                    "payload write path has no typed coordinate";
                                                let path = type_index.descriptor_path(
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
                                            retire_incoming_write_indexed(
                                                type_index,
                                                machine,
                                                &input,
                                                content_independent,
                                                after.values_mut(),
                                            );
                                        }
                                        DescriptorPayloadTarget::Storage {
                                            completed: Some(_),
                                            ..
                                        } => clear(after.values_mut()),
                                    }
                                }
                            }
                            None if query.as_ref().is_some_and(|query| {
                                retirement::writes_provider_access_view(
                                    machine, analysis, current, query,
                                )
                            }) || step.byte_write.as_ref().is_some_and(|destination| {
                                writes_incoming_bytes_indexed(
                                    type_index,
                                    machine,
                                    analysis,
                                    current,
                                    destination,
                                )
                            }) =>
                            {
                                retirement::retire_external_write_indexed(
                                    type_index,
                                    machine,
                                    content_independent,
                                    after.values_mut(),
                                );
                            }
                            None if query.as_ref().is_some_and(|query| {
                                writes_provider_referent(machine, analysis, current, query)
                            }) =>
                            {
                                retain_private_grants_indexed(
                                    type_index,
                                    machine,
                                    content_independent,
                                    after.values_mut(),
                                    |_| true,
                                );
                            }
                            None => clear(after.values_mut()),
                        }
                    }
                }
                stores.clear();
                for (actual, destination) in &step.derivations {
                    if machine.payload_producers.get(&current) == Some(&destination.root)
                        || machine.has_storage_derivation(current, actual, destination)
                    {
                        continue;
                    }
                    let mut incoming = source_values.get(&actual.root).and_then(|contract| {
                        super::contents::select_payload_memberships_with_domain_index(
                            type_index,
                            domains,
                            domain_index,
                            closable_domains,
                            contract,
                            &actual.path,
                            true,
                        )
                    });
                    failure = "structural store backing is unresolved";
                    let Some(destinations) =
                        analysis.storage_origins(identity, current, destination)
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
                    let Some(existing) = after.values.get(&destination.root) else {
                        continue;
                    };
                    let carrier = existing.carrier;
                    failure = "structural store path has no typed coordinate";
                    let path = type_index.descriptor_path(carrier, &destination.path)?;
                    let contract = after
                        .values_mut()
                        .modify(&destination.root, false, false, false)
                        .expect("checked present");
                    retire(content_independent, contract, &path, &destination.path);
                    if !strong {
                        continue;
                    }
                    let Some(incoming) = incoming else {
                        continue;
                    };
                    failure = "structural store carrier does not match its actual source";
                    let destination_carrier =
                        qualification_path_carrier(type_index, contract.carrier, &path)?;
                    let incoming =
                        incoming.presented_indexed(type_index, domains, destination_carrier)?;
                    let sets_observations = !incoming.scalar_observations.is_empty();
                    let may_unsort =
                        path.is_empty() && contract_has_unsorted_qualifications(&incoming);
                    let sets_reqs = !incoming.scalar_requirements.is_empty();
                    let contract = after
                        .values_mut()
                        .modify(&destination.root, sets_observations, may_unsort, sets_reqs)
                        .expect("checked present");
                    replace_payload(contract, incoming, &path, &destination.path);
                }
                for (header, incoming) in headers.drain(..) {
                    let Some(existing) = after.values.get(&header.root) else {
                        continue;
                    };
                    let carrier = existing.carrier;
                    // Facts about the replaced value must not outlive it. A
                    // header whose path cannot be typed keeps no facts at all.
                    let Some(path) = type_index.descriptor_path(carrier, &header.path) else {
                        after.values_mut().remove(&header.root);
                        continue;
                    };
                    let contract = after
                        .values_mut()
                        .modify(&header.root, false, false, false)
                        .expect("checked present");
                    retire(content_independent, contract, &path, &header.path);
                    if let Some(incoming) = incoming.and_then(|incoming| {
                        incoming.presented_indexed(
                            type_index,
                            domains,
                            qualification_path_carrier(type_index, carrier, &path)?,
                        )
                    }) {
                        let sets_observations = !incoming.scalar_observations.is_empty();
                        let may_unsort =
                            path.is_empty() && contract_has_unsorted_qualifications(&incoming);
                        let sets_reqs = !incoming.scalar_requirements.is_empty();
                        let contract = after
                            .values_mut()
                            .modify(&header.root, sets_observations, may_unsort, sets_reqs)
                            .expect("checked present");
                        replace_payload(contract, incoming, &path, &header.path);
                    }
                }
                if let Some(producer) = machine.payload_producers.get(&current) {
                    failure = "established payload contract is absent";
                    let mut produced = cached_source_contract(source_contracts, source, *producer)?;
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
                    let mut added_projected = false;
                    for (actual, destination) in &step.derivations {
                        if destination.root != *producer
                            || machine.has_storage_derivation(current, actual, destination)
                        {
                            continue;
                        }
                        if let Some(incoming) =
                            source_values.get(&actual.root).and_then(|contract| {
                                super::contents::select_payload_memberships_with_domain_index(
                                    type_index,
                                    domains,
                                    domain_index,
                                    closable_domains,
                                    contract,
                                    &actual.path,
                                    true,
                                )
                            })
                        {
                            // A sequence constructor authenticates the exact ordinal of
                            // each operand. Plain type paths lack that storage context.
                            failure = "payload producer destination has no typed coordinate";
                            let (path, destination_carrier) = machine.resolve_location_indexed(
                                type_index,
                                destination,
                                Some(completion),
                            )?;
                            let Some(incoming) = incoming.presented_indexed(
                                type_index,
                                domains,
                                destination_carrier?,
                            ) else {
                                continue;
                            };
                            append_scalar_observations(&mut produced, &incoming, &destination.path);
                            if path.is_empty() {
                                if !incoming.qualifications.is_empty() {
                                    produced.qualifications.extend(&incoming.qualifications);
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
                    if produced.qualifications.len() > 1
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
                    after
                        .values_mut()
                        .insert_with_closable(*producer, produced, closable_domains);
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
                        let Some(existing) = after.values.get(&destination.root) else {
                            continue;
                        };
                        if observation_type_indexed(type_index, existing.carrier, &destination.path)
                            != Some(value.scalar_type())
                        {
                            continue;
                        }
                        let contract = after
                            .values_mut()
                            .modify(&destination.root, true, false, false)
                            .expect("checked present");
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
                        if after.values.get(&location.root).is_some()
                            && let Some(equality) = observe_scalar(
                                after
                                    .values_mut()
                                    .modify(&location.root, true, false, false)
                                    .expect("checked present"),
                                &location.path,
                                value,
                            )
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
                if !closable_domains.is_empty()
                    && (after.values.has_closable_carrier
                        || after.values.has_unsorted_qualifications)
                    && after.values.entries.values().any(|contract| {
                        payload_predicates::closure_may_change_with_domain_index(
                            type_index,
                            domains,
                            domain_index,
                            closable_domains,
                            contract,
                        )
                    })
                {
                    let shared_requirements = after.shared_requirements.clone();
                    for contract in after.values_mut().entries_mut() {
                        if !payload_predicates::closure_may_change_with_domain_index(
                            type_index,
                            domains,
                            domain_index,
                            closable_domains,
                            contract,
                        ) {
                            continue;
                        }
                        payload_predicates::close_with_shared_requirements_with_domain_index(
                            type_index,
                            domains,
                            domain_index,
                            closable_domains,
                            Arc::make_mut(contract),
                            &shared_requirements,
                            None,
                        );
                    }
                }
                if cut == PayloadMembershipCut::NormalCompletion && current == position {
                    completed = Some(after.clone());
                }
                if let crate::descriptor_lifetimes::FlowSuccessors::Fallthrough(target) =
                    step.flow_successors()
                {
                    if relevant.includes_edge(current, 0)
                        && !previous_relevant
                            .as_ref()
                            .is_some_and(|previous| previous.contains(target))
                    {
                        let mut arrival = std::mem::take(&mut after);
                        let edge_predicate = machine
                            .payload_edge_predicates
                            .get(&current)
                            .and_then(|rows| rows.first())
                            .and_then(Option::as_ref);
                        let edge_is_identity = edge_predicate.is_none()
                            && !(target.1 == 0
                                && machine.payload_scalar_parameters.contains_key(&target.0));
                        if let Some(predicate) = edge_predicate {
                            Arc::make_mut(&mut arrival.scalar_requirements).extend(
                                super::scalar_contracts::scalar_conjuncts(std::slice::from_ref(
                                    predicate,
                                ))
                                .into_iter()
                                .map(|premise| premises.intern(premise)),
                            );
                            canonicalize_snapshot(&mut arrival.scalar_requirements);
                            if !closable_domains.is_empty()
                                && (arrival.values.has_closable_carrier
                                    || arrival.values.has_unsorted_qualifications)
                                && arrival.values.entries.values().any(|contract| {
                                    payload_predicates::closure_may_change_with_domain_index(
                                        type_index,
                                        domains,
                                        domain_index,
                                        closable_domains,
                                        contract,
                                    )
                                })
                            {
                                let shared_requirements = arrival.shared_requirements.clone();
                                for contract in arrival.values_mut().entries_mut() {
                                    if !payload_predicates::closure_may_change_with_domain_index(
                                        type_index,
                                        domains,
                                        domain_index,
                                        closable_domains,
                                        contract,
                                    ) {
                                        continue;
                                    }
                                    payload_predicates::close_with_shared_requirements_with_domain_index(
                                        type_index,
                                        domains,
                                        domain_index,
                                        closable_domains,
                                        Arc::make_mut(contract),
                                        &shared_requirements,
                                        Some(predicate),
                                    );
                                }
                            }
                            if arrival.values.entries.values().any(|contract| {
                                !contract.scalar_requirements.contains(predicate)
                                    && !arrival
                                        .shared_requirements
                                        .iter()
                                        .any(|premise| premise.as_ref() == predicate)
                            }) {
                                let shared_requirements = arrival.shared_requirements.clone();
                                for contract in arrival.values_mut().values_mut_for_requirements() {
                                    if !contract.scalar_requirements.contains(predicate)
                                        && !shared_requirements
                                            .iter()
                                            .any(|premise| premise.as_ref() == predicate)
                                    {
                                        Arc::make_mut(contract)
                                            .scalar_requirements
                                            .push(predicate.clone());
                                    }
                                }
                            }
                        }
                        if target.1 == 0
                            && let Some(parameters) =
                                machine.payload_scalar_parameters.get(&target.0)
                        {
                            let incoming_requirements = arrival.scalar_requirements.clone();
                            retire_scalar_instances(&mut arrival, parameters);
                            if let Some(bindings) =
                                machine.payload_scalar_bindings.get(&(current, 0))
                            {
                                let rebound = premises
                                    .arrival_requirements(
                                        &incoming_requirements,
                                        bindings,
                                        parameters,
                                    )
                                    .map_err(|detail| {
                                        failure = detail;
                                    })
                                    .ok()?;
                                if !contains_rebound_premises(
                                    &arrival.scalar_requirements,
                                    &rebound,
                                ) {
                                    Arc::make_mut(&mut arrival.scalar_requirements).extend(rebound);
                                }
                                canonicalize_snapshot(&mut arrival.scalar_requirements);
                            }
                        }
                        if !edge_is_identity {
                            if edge_predicate.is_some()
                                && arrival.values.has_contract_scalar_requirements
                                && arrival.values.entries.values().any(|contract| {
                                    contract
                                        .scalar_requirements
                                        .windows(2)
                                        .any(|pair| pair[0] >= pair[1])
                                })
                            {
                                for contract in arrival.values_mut().entries_mut() {
                                    if contract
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
                            }
                            arrival.publish_requirements();
                            if !closable_domains.is_empty()
                                && (arrival.values.has_closable_carrier
                                    || arrival.values.has_unsorted_qualifications)
                                && arrival.values.entries.values().any(|contract| {
                                    payload_predicates::closure_may_change_with_domain_index(
                                        type_index,
                                        domains,
                                        domain_index,
                                        closable_domains,
                                        contract,
                                    )
                                })
                            {
                                let shared_requirements = arrival.shared_requirements.clone();
                                for contract in arrival.values_mut().entries_mut() {
                                    if !payload_predicates::closure_may_change_with_domain_index(
                                        type_index,
                                        domains,
                                        domain_index,
                                        closable_domains,
                                        contract,
                                    ) {
                                        continue;
                                    }
                                    payload_predicates::close_with_shared_requirements_with_domain_index(
                                        type_index,
                                        domains,
                                        domain_index,
                                        closable_domains,
                                        Arc::make_mut(contract),
                                        &shared_requirements,
                                        None,
                                    );
                                }
                            }
                        }
                        if snapshots.insert_or_meet(incoming, target, arrival) {
                            pending.push(target);
                        }
                    }
                    continue;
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
                    let edge_is_identity = edge_predicate.is_none()
                        && edge.parameters.is_empty()
                        && edge.bindings.is_empty()
                        && edge.derivations().next().is_none()
                        && !(edge.target.1 == 0
                            && machine
                                .payload_scalar_parameters
                                .contains_key(&edge.target.0));
                    if let Some(predicate) = edge_predicate {
                        Arc::make_mut(&mut arrival.scalar_requirements).extend(
                            super::scalar_contracts::scalar_conjuncts(std::slice::from_ref(
                                predicate,
                            ))
                            .into_iter()
                            .map(|premise| premises.intern(premise)),
                        );
                        canonicalize_snapshot(&mut arrival.scalar_requirements);
                        if !closable_domains.is_empty()
                            && (arrival.values.has_closable_carrier
                                || arrival.values.has_unsorted_qualifications)
                            && arrival.values.entries.values().any(|contract| {
                                payload_predicates::closure_may_change_with_domain_index(
                                    type_index,
                                    domains,
                                    domain_index,
                                    closable_domains,
                                    contract,
                                )
                            })
                        {
                            let shared_requirements = arrival.shared_requirements.clone();
                            for contract in arrival.values_mut().entries_mut() {
                                if !payload_predicates::closure_may_change_with_domain_index(
                                    type_index,
                                    domains,
                                    domain_index,
                                    closable_domains,
                                    contract,
                                ) {
                                    continue;
                                }
                                payload_predicates::close_with_shared_requirements_with_domain_index(
                                type_index,
                                domains,
                                domain_index,
                                closable_domains,
                                Arc::make_mut(contract),
                                &shared_requirements,
                                Some(predicate),
                            );
                            }
                        }
                    }
                    bindings.clear();
                    for (actual, parameter) in edge.derivations() {
                        failure = "edge formal is not a whole payload root";
                        if !parameter.path.is_empty() {
                            return None;
                        }
                        if let Some(contract) = arrival
                            .contract(actual.root, edge_predicate)
                            .and_then(|contract| {
                                super::contents::select_payload_memberships_with_domain_index(
                                    type_index,
                                    domains,
                                    domain_index,
                                    closable_domains,
                                    &contract,
                                    &actual.path,
                                    true,
                                )
                            })
                        {
                            let Some(contract) = contract.presented_indexed(
                                type_index,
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
                                super::contents::payload_memberships_with_domain_index(
                                    type_index,
                                    domains,
                                    domain_index,
                                    closable_domains,
                                    targets,
                                    |root| arrival.contract(root, edge_predicate),
                                )
                            });
                        if let Some(contract) = contract {
                            failure = "selected edge actual and formal payload carriers differ";
                            let contract = contract.presented_indexed(
                                type_index,
                                domains,
                                *machine.place_types.get(&binding.parameter.root)?,
                            )?;
                            bindings.push((binding.parameter.root, contract));
                        }
                    }
                    if let Some(predicate) = edge_predicate
                        && arrival.values.entries.values().any(|contract| {
                            !contract.scalar_requirements.contains(predicate)
                                && !arrival
                                    .shared_requirements
                                    .iter()
                                    .any(|premise| premise.as_ref() == predicate)
                        })
                    {
                        let shared_requirements = arrival.shared_requirements.clone();
                        for contract in arrival.values_mut().values_mut_for_requirements() {
                            if !contract.scalar_requirements.contains(predicate)
                                && !shared_requirements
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
                        if arrival.values.entries.contains_key(&parameter.root) {
                            arrival.values_mut().remove(&parameter.root);
                        }
                    }
                    if !bindings.is_empty() {
                        let values = arrival.values_mut();
                        for (parameter, contract) in bindings.drain(..) {
                            values.insert_with_closable(parameter, contract, closable_domains);
                        }
                    }
                    if edge.target.1 == 0
                        && let Some(parameters) =
                            machine.payload_scalar_parameters.get(&edge.target.0)
                    {
                        let incoming_requirements = arrival.scalar_requirements.clone();
                        retire_scalar_instances(&mut arrival, parameters);
                        if let Some(bindings) =
                            machine.payload_scalar_bindings.get(&(current, ordinal))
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
                    if !edge_is_identity {
                        if edge_predicate.is_some()
                            && arrival.values.has_contract_scalar_requirements
                            && arrival.values.entries.values().any(|contract| {
                                contract
                                    .scalar_requirements
                                    .windows(2)
                                    .any(|pair| pair[0] >= pair[1])
                            })
                        {
                            for contract in arrival.values_mut().entries_mut() {
                                if contract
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
                        }
                        arrival.publish_requirements();
                        if !closable_domains.is_empty()
                            && (arrival.values.has_closable_carrier
                                || arrival.values.has_unsorted_qualifications)
                            && arrival.values.entries.values().any(|contract| {
                                payload_predicates::closure_may_change_with_domain_index(
                                    type_index,
                                    domains,
                                    domain_index,
                                    closable_domains,
                                    contract,
                                )
                            })
                        {
                            let shared_requirements = arrival.shared_requirements.clone();
                            for contract in arrival.values_mut().entries_mut() {
                                if !payload_predicates::closure_may_change_with_domain_index(
                                    type_index,
                                    domains,
                                    domain_index,
                                    closable_domains,
                                    contract,
                                ) {
                                    continue;
                                }
                                payload_predicates::close_with_shared_requirements_with_domain_index(
                                type_index,
                                domains,
                                domain_index,
                                closable_domains,
                                Arc::make_mut(contract),
                                &shared_requirements,
                                None,
                            );
                            }
                        }
                    }
                    if snapshots.insert_or_meet(incoming, edge.target, arrival) {
                        pending.push(edge.target);
                    }
                }
            }
            if let Some(previous) = previous_relevant {
                relevant.merge(previous);
            }
            Some((relevant, snapshots, completed))
        })();
        let Some((relevant, snapshots, completed)) = solved else {
            if is_whole_machine_attempt {
                return payload_contract_at_cut(
                    type_index,
                    domains,
                    domain_index,
                    closable_domains,
                    descriptor,
                    incoming,
                    analysis,
                    PayloadCutQuery {
                        position,
                        root,
                        cut,
                    },
                    source,
                    entry_snapshots,
                    dataflow,
                )
                .map_err(|reason| failure = reason)
                .ok();
            }
            return None;
        };
        let current = if is_whole_machine_attempt {
            dataflow.prior_cut = None;
            dataflow.whole_machine_snapshots = Some(snapshots);
            failure = "requested payload root has no reached incoming membership history";
            dataflow
                .whole_machine_snapshots
                .as_ref()?
                .get(incoming, position)?
                .contract(root, None)?
        } else {
            dataflow.prior_cut = Some(HistorySnapshots {
                relevant,
                snapshots,
            });
            failure = "requested payload root has no reached incoming membership history";
            match cut {
                PayloadMembershipCut::BeforeOperation
                | PayloadMembershipCut::BeforeOperationWithDeclaredBytes => dataflow
                    .prior_cut
                    .as_ref()?
                    .snapshots
                    .get(incoming, position)?
                    .contract(root, None)?,
                PayloadMembershipCut::NormalCompletion => {
                    completed.as_ref()?.contract(root, None)?
                }
            }
        };
        finalize_cut_contract(
            type_index,
            domains,
            domain_index,
            root,
            cut,
            current,
            &mut dataflow.source_contracts,
            source,
            &mut failure,
        )
    })();
    result.ok_or(failure)
}

#[inline]
fn cached_source_contract(
    source_contracts: &mut FlatIdMap<PlaceId, Option<PayloadMembershipContract>>,
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
    place: PlaceId,
) -> Option<PayloadMembershipContract> {
    if let Some(existing) = source_contracts.get(&place) {
        return existing.clone();
    }
    let computed = source(place);
    source_contracts.insert(place, computed.clone());
    computed
}

#[inline]
fn cached_source_contract_ref<'a>(
    source_contracts: &'a mut FlatIdMap<PlaceId, Option<PayloadMembershipContract>>,
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
    place: PlaceId,
) -> Option<&'a PayloadMembershipContract> {
    if !source_contracts.contains_key(&place) {
        let computed = source(place);
        source_contracts.insert(place, computed);
    }
    source_contracts.get(&place).and_then(Option::as_ref)
}

#[allow(clippy::too_many_arguments)]
fn finalize_cut_contract(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[terminal_psi::StructuralDomainDeclaration],
    domain_index: Option<&crate::module_analyses::StructuralDomainIndex<'_>>,
    root: PlaceId,
    cut: PayloadMembershipCut,
    mut current: PayloadMembershipContract,
    source_contracts: &mut FlatIdMap<PlaceId, Option<PayloadMembershipContract>>,
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
    failure: &mut &'static str,
) -> Option<PayloadMembershipContract> {
    if cut != PayloadMembershipCut::BeforeOperationWithDeclaredBytes {
        return Some(current);
    }
    *failure = "requested source has no declared payload contract";
    let declared = cached_source_contract_ref(source_contracts, source, root)?;
    *failure = "current and declared source payload carriers differ";
    if current.carrier != declared.carrier {
        return None;
    }
    if declared.qualifications.is_empty() && declared.projected_qualifications.is_empty() {
        return Some(current);
    }
    let byte_domain = |carrier, domain| {
        if !crate::byte_predicate_carrier(type_index, carrier) {
            return false;
        }
        match domain_index {
            Some(index) => index.is_primitive_byte_domain(carrier, domain),
            None => crate::byte_qualification_predicates_in(domains.iter(), carrier, &[domain])
                .is_some(),
        }
    };
    current.qualifications.extend(
        declared
            .qualifications
            .iter()
            .copied()
            .filter(|domain| byte_domain(declared.carrier, *domain)),
    );
    current.projected_qualifications.extend(
        declared
            .projected_qualifications
            .iter()
            .filter(|row| {
                qualification_path_carrier(type_index, declared.carrier, &row.path)
                    .is_some_and(|carrier| byte_domain(carrier, row.domain))
            })
            .cloned(),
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
}

fn restore_mutable_call_contracts(
    domains: &[terminal_psi::StructuralDomainDeclaration],
    domain_index: Option<&crate::module_analyses::StructuralDomainIndex<'_>>,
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
    let mut missing = Vec::new();
    for restored in restorations {
        let Some(contract) = values.modify(&restored.root, false, false, false) else {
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
                let satisfied = match domain_index {
                    Some(index) => index.unique(row.domain).is_some_and(|(_, declaration)| {
                        index
                            .missing_membership_requirements_indexed(
                                declaration,
                                &supplied,
                                &mut missing,
                            )
                            .is_some()
                            && missing.is_empty()
                    }),
                    None => domains
                        .iter()
                        .find(|declaration| declaration.id == row.domain)
                        .and_then(|declaration| {
                            declaration.missing_membership_requirements(domains, &supplied)
                        })
                        .is_some_and(|missing| missing.is_empty()),
                };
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
