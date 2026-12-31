// Support for descriptor_results::payload::history: implements sorted premise merging and intersection, scalar observation updates, and payload qualification retirement on writes and calls.

use super::*;

pub(super) fn contains_rebound_premises(
    retained: &[SharedPremise],
    rebound: &[SharedPremise],
) -> bool {
    if rebound.windows(2).any(|pair| pair[0] > pair[1]) {
        return rebound
            .iter()
            .all(|premise| retained.binary_search(premise).is_ok());
    }
    let mut remaining = retained.iter().peekable();
    rebound
        .iter()
        .all(|premise| next_premise_is(&mut remaining, premise))
}

// Advance a sorted `Peekable` cursor in linear time so meet and retirement
// avoid O(N log M) binary searches when both slices are already canonical.
pub(super) fn next_premise_is<'a, Premise: PartialOrd + 'a>(
    remaining: &mut std::iter::Peekable<impl Iterator<Item = &'a Premise>>,
    premise: &Premise,
) -> bool {
    while matches!(remaining.peek(), Some(candidate) if *candidate < premise) {
        remaining.next();
    }
    matches!(remaining.peek(), Some(candidate) if *candidate == premise)
}

pub(crate) fn extend_canonical_premises<Additional: Borrow<semantic_vocabulary::Proposition>>(
    retained: &mut Vec<semantic_vocabulary::Proposition>,
    additional: &[Additional],
) {
    if additional.is_empty() {
        return;
    }
    let mut existing = retained.iter().peekable();
    let introduces_premise = additional
        .iter()
        .map(Borrow::<semantic_vocabulary::Proposition>::borrow)
        .any(|premise| !next_premise_is(&mut existing, premise));
    if !introduces_premise {
        return;
    }
    let mut combined = Vec::with_capacity(retained.len() + additional.len());
    let mut existing = std::mem::take(retained).into_iter().peekable();
    let mut additional = additional
        .iter()
        .map(Borrow::<semantic_vocabulary::Proposition>::borrow)
        .peekable();
    while let (Some(left), Some(right)) = (existing.peek(), additional.peek()) {
        match left.cmp(right) {
            std::cmp::Ordering::Less => combined.extend(existing.next()),
            std::cmp::Ordering::Greater => combined.extend(additional.next().cloned()),
            std::cmp::Ordering::Equal => {
                combined.extend(existing.next());
                additional.next();
            }
        }
    }
    combined.extend(existing);
    combined.extend(additional.cloned());
    *retained = combined;
}

pub(super) fn retain_common_snapshot(
    retained: &mut Arc<Vec<SharedPremise>>,
    incoming: &[SharedPremise],
) -> bool {
    if retained.is_empty() {
        return false;
    }
    if incoming.is_empty() {
        Arc::make_mut(retained).clear();
        return true;
    }
    let mut remaining = incoming.iter().peekable();
    let unchanged = retained
        .iter()
        .all(|premise| next_premise_is(&mut remaining, premise));
    if unchanged {
        return false;
    }
    let mut remaining = incoming.iter().peekable();
    Arc::make_mut(retained).retain(|premise| next_premise_is(&mut remaining, premise));
    true
}

pub(super) fn canonicalize_snapshot(premises: &mut Arc<Vec<SharedPremise>>) {
    if premises.windows(2).any(|pair| pair[0] >= pair[1]) {
        let premises = Arc::make_mut(premises);
        if !premises.is_sorted() {
            premises.sort_unstable();
        }
        premises.dedup();
    }
}

pub(super) fn retain_common_premises<
    Retained: Borrow<semantic_vocabulary::Proposition>,
    Incoming: Borrow<semantic_vocabulary::Proposition>,
>(
    retained: &mut Vec<Retained>,
    incoming: &[Incoming],
) -> bool {
    if retained.is_empty() {
        return false;
    }
    if incoming.is_empty() {
        retained.clear();
        return true;
    }
    let previous = retained.len();
    let mut remaining = incoming
        .iter()
        .map(Borrow::<semantic_vocabulary::Proposition>::borrow)
        .peekable();
    retained.retain(|premise| {
        let premise: &semantic_vocabulary::Proposition = premise.borrow();
        next_premise_is(&mut remaining, premise)
    });
    retained.len() != previous
}

pub(super) fn retain_captured_premises<
    Local: Borrow<semantic_vocabulary::Proposition>,
    Common: Borrow<semantic_vocabulary::Proposition>,
>(
    incoming: &mut Vec<semantic_vocabulary::Proposition>,
    local: &[Local],
    common: &[Common],
) {
    if incoming.is_empty() {
        return;
    }
    if local.is_empty() && common.is_empty() {
        incoming.clear();
        return;
    }
    let mut local = local
        .iter()
        .map(Borrow::<semantic_vocabulary::Proposition>::borrow)
        .peekable();
    let mut common = common
        .iter()
        .map(Borrow::<semantic_vocabulary::Proposition>::borrow)
        .peekable();
    incoming.retain(|premise| {
        while local.peek().is_some_and(|candidate| *candidate < premise) {
            local.next();
        }
        while common.peek().is_some_and(|candidate| *candidate < premise) {
            common.next();
        }
        local.peek().is_some_and(|candidate| *candidate == premise)
            || common.peek().is_some_and(|candidate| *candidate == premise)
    });
}

pub(super) fn retain_common_memberships<Membership: Ord>(
    retained: &mut Vec<Membership>,
    incoming: &[Membership],
) {
    if retained.is_empty() {
        return;
    }
    if incoming.is_empty() {
        retained.clear();
        return;
    }
    if retained.as_slice() == incoming {
        return;
    }
    if incoming.is_sorted() {
        if retained.is_sorted() {
            let mut remaining = incoming.iter().peekable();
            retained.retain(|membership| next_premise_is(&mut remaining, membership));
        } else {
            retained.retain(|membership| incoming.binary_search(membership).is_ok());
        }
        return;
    }
    let mut incoming_memberships: Vec<_> = incoming.iter().collect();
    incoming_memberships.sort_unstable();
    if retained.is_sorted() {
        let mut remaining = incoming_memberships.iter().copied().peekable();
        retained.retain(|membership| next_premise_is(&mut remaining, membership));
    } else {
        retained.retain(|membership| incoming_memberships.binary_search(&membership).is_ok());
    }
}

pub(super) fn retire(
    content_independent: &[semantic_vocabulary::StructuralDomainId],
    contract: &mut PayloadMembershipContract,
    path: &[StructuralPathSegment],
    scalar_path: &[crate::descriptors::descriptor_lifetimes::DescriptorPathSegment],
) {
    if path.is_empty() {
        contract.scalar_observations.clear();
        contract.qualifications.clear();
        contract.projected_qualifications.clear();
        return;
    }
    contract.scalar_observations.retain(|observation| {
        !observation.path.starts_with(scalar_path) && !scalar_path.starts_with(&observation.path)
    });
    let survives = |domain| content_independent.binary_search(&domain).is_ok();
    // A write beneath an already installed restriction does not issue
    // a new membership. Exact/ancestor replacement still retires it;
    // only the incoming value's checked transfer can supply it again.
    if content_independent.is_empty() {
        contract.qualifications.clear();
    } else if contract.qualifications.is_sorted() {
        let mut remaining = content_independent.iter().peekable();
        contract
            .qualifications
            .retain(|domain| next_premise_is(&mut remaining, domain));
    } else {
        contract.qualifications.retain(|domain| survives(*domain));
    }
    contract.projected_qualifications.retain(|row| {
        !crate::structural_paths_may_overlap(&row.path, path)
            || (path.len() > row.path.len()
                && survives(row.domain)
                && terminal_psi::StructuralPathQualification::selected_suffix(
                    &row.path,
                    &path[..row.path.len()],
                )
                .is_some())
    });
}

/// Install the value a strong store placed at `path`. The caller has
/// already retired what the old value established there.
pub(super) fn replace_payload(
    contract: &mut PayloadMembershipContract,
    incoming: PayloadMembershipContract,
    path: &[StructuralPathSegment],
    scalar_path: &[crate::descriptors::descriptor_lifetimes::DescriptorPathSegment],
) {
    if path.is_empty() {
        *contract = incoming;
    } else {
        append_scalar_observations(contract, &incoming, scalar_path);
        terminal_psi::StructuralPathQualification::append_under(
            &incoming.qualifications,
            &incoming.projected_qualifications,
            path,
            &mut contract.projected_qualifications,
        );
    }
}

pub(super) fn observe_scalar(
    contract: &mut PayloadMembershipContract,
    path: &[crate::descriptors::descriptor_lifetimes::DescriptorPathSegment],
    value: &semantic_vocabulary::ScalarTerm,
) -> Option<semantic_vocabulary::Proposition> {
    let comparable = matches!(
        value.scalar_type(),
        semantic_vocabulary::ScalarType::Integer(_)
            | semantic_vocabulary::ScalarType::UnsizedBoolean
            | semantic_vocabulary::ScalarType::BooleanBits(_)
    );
    if comparable
        && let Some(previous) = contract
            .scalar_observations
            .iter_mut()
            .find(|observation| observation.path == path)
    {
        if let Some(observed) = &previous.value {
            if observed.scalar_type() == value.scalar_type() {
                return (observed != value).then(|| {
                    semantic_vocabulary::Proposition::Equal(value.clone(), observed.clone())
                });
            }
        } else if previous
            .entry
            .as_ref()
            .is_some_and(|entry| entry.scalar_type == value.scalar_type())
        {
            previous.value = Some(value.clone());
            return None;
        }
    }
    contract
        .scalar_observations
        .retain(|observation| observation.path != path);
    contract.scalar_observations.push(PayloadScalarObservation {
        path: path.to_vec(),
        value: Some(value.clone()),
        entry: None,
    });
    None
}

// A write through a reference supplied at entry cannot replace an owned
// value in this invocation. Its referent may still alias other incoming
// storage, so only grants independent of contents survive on inline values.
pub(super) fn retire_incoming_write_indexed(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &DescriptorMachine,
    input: &DescriptorContentsQuery,
    content_independent: &[semantic_vocabulary::StructuralDomainId],
    state: &mut PayloadContracts,
) {
    let Some(DescriptorDefinition::Parameter {
        access,
        structural_type,
        ..
    }) = machine.place_definition(input.root)
    else {
        return clear(state);
    };
    if *access == StructuralAccess::Owned
        && !input
            .inline_layout_indexed(type_index, *structural_type)
            .is_some_and(|layout| !layout.is_inline())
    {
        return clear(state);
    }
    retire_external_write_indexed(type_index, machine, content_independent, state);
}

pub(super) fn retire_external_write_indexed(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &DescriptorMachine,
    content_independent: &[semantic_vocabulary::StructuralDomainId],
    state: &mut PayloadContracts,
) {
    filter_private_grants_indexed(
        type_index,
        machine,
        content_independent,
        state,
        |_| true,
        GrantSource::ExternalStore,
    );
}

pub(super) fn writes_incoming_bytes_indexed(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &DescriptorMachine,
    analysis: &mut DescriptorAnalysis<'_>,
    position: DescriptorPosition,
    query: &DescriptorContentsQuery,
) -> bool {
    let Some(&ty) = machine.place_types.get(&query.root) else {
        return false;
    };
    if !query
        .access_byte_carrier_indexed(type_index, ty)
        .flatten()
        .is_some_and(|bytes| bytes.is_borrowed())
    {
        return false;
    }
    let Some(origins) = analysis.symbolic_contents_origins(machine.id, position, query) else {
        return false;
    };
    !origins.is_empty()
        && origins.iter().all(|origin| {
            let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                source,
                projection,
            }) = origin
            else {
                return false;
            };
            let Some(DescriptorDefinition::Parameter {
                access,
                structural_type,
                ..
            }) = machine.place_definition(*source)
            else {
                return false;
            };
            if *access == StructuralAccess::Owned {
                return false;
            }
            let Ok(path) = projection.captured_address_path() else {
                return false;
            };
            crate::runtime_structural_path_tip(type_index, *structural_type, &path).is_some_and(
                |selected| match &selected.shape {
                    StructuralTypeShape::ByteSequence(bytes) => bytes.is_borrowed(),
                    _ => false,
                },
            )
        })
}

fn provider_write_origins(
    machine: &DescriptorMachine,
    analysis: &mut DescriptorAnalysis<'_>,
    position: DescriptorPosition,
    query: &DescriptorContentsQuery,
) -> Option<Vec<DescriptorSourceOrigin>> {
    let prefix = if let Some(crossing) = query.steps.iter().rposition(|step| {
        matches!(
            step,
            DescriptorContentsStep::Address(DescriptorPathSegment::Referent)
                | DescriptorContentsStep::Element { .. }
        )
    }) {
        DescriptorContentsQuery {
            root: query.root,
            steps: query.steps[..crossing].to_vec(),
        }
    } else if matches!(
        machine.place_definition(query.root),
        Some(DescriptorDefinition::Arrival { access }) if *access != StructuralAccess::Owned
    ) {
        DescriptorContentsQuery {
            root: query.root,
            steps: Vec::new(),
        }
    } else {
        return None;
    };
    let origins = analysis.symbolic_contents_origins(machine.id, position, &prefix)?;
    (!origins.is_empty()).then_some(origins)
}

pub(super) fn writes_provider_referent(
    machine: &DescriptorMachine,
    analysis: &mut DescriptorAnalysis<'_>,
    position: DescriptorPosition,
    query: &DescriptorContentsQuery,
) -> bool {
    provider_write_origins(machine, analysis, position, query).is_some_and(|origins| {
        origins
            .iter()
            .all(|origin| matches!(origin, DescriptorSourceOrigin::Provider(_)))
    })
}

pub(super) fn writes_provider_access_view(
    machine: &DescriptorMachine,
    analysis: &mut DescriptorAnalysis<'_>,
    position: DescriptorPosition,
    query: &DescriptorContentsQuery,
) -> bool {
    provider_write_origins(machine, analysis, position, query).is_some_and(|origins| {
        origins.iter().all(|origin| {
            matches!(
                origin,
                DescriptorSourceOrigin::Provider(provider) if provider.is_access_view
            )
        })
    })
}

#[cfg(test)]
pub(super) fn retire_incoming_write(
    types: &[StructuralTypeDeclaration],
    machine: &DescriptorMachine,
    input: &DescriptorContentsQuery,
    content_independent: &[semantic_vocabulary::StructuralDomainId],
    state: &mut PayloadContracts,
) {
    let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
    retire_incoming_write_indexed(&type_index, machine, input, content_independent, state);
}

#[cfg(test)]
pub(super) fn retain_private_grants(
    types: &[StructuralTypeDeclaration],
    machine: &DescriptorMachine,
    content_independent: &[semantic_vocabulary::StructuralDomainId],
    state: &mut PayloadContracts,
    unexposed: impl Fn(PlaceId) -> bool,
) {
    let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
    retain_private_grants_indexed(&type_index, machine, content_independent, state, unexposed);
}

pub(super) fn retain_private_grants_indexed(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &DescriptorMachine,
    content_independent: &[semantic_vocabulary::StructuralDomainId],
    state: &mut PayloadContracts,
    unexposed: impl Fn(PlaceId) -> bool,
) {
    filter_private_grants_indexed(
        type_index,
        machine,
        content_independent,
        state,
        unexposed,
        GrantSource::Store,
    );
}

pub(super) enum GrantSource {
    Store,
    ExternalStore,
    UnknownCall,
}

#[cfg(test)]
pub(super) fn filter_private_grants(
    types: &[StructuralTypeDeclaration],
    machine: &DescriptorMachine,
    content_independent: &[semantic_vocabulary::StructuralDomainId],
    state: &mut PayloadContracts,
    unexposed: impl Fn(PlaceId) -> bool,
    source: GrantSource,
) {
    let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
    filter_private_grants_indexed(
        &type_index,
        machine,
        content_independent,
        state,
        unexposed,
        source,
    );
}

pub(super) fn filter_private_grants_indexed(
    index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &DescriptorMachine,
    content_independent: &[semantic_vocabulary::StructuralDomainId],
    state: &mut PayloadContracts,
    unexposed: impl Fn(PlaceId) -> bool,
    source: GrantSource,
) {
    for (root, contract) in &mut state.entries {
        if contract.scalar_observations.is_empty()
            && contract.qualifications.is_empty()
            && contract.projected_qualifications.is_empty()
        {
            continue;
        }
        let independent = machine
            .place_definition(*root)
            .is_some_and(DescriptorDefinition::has_independent_storage);
        // Unknown calls require an unexposed value. A store proven to
        // target incoming storage or a provider access view cannot change
        // an independent local's inline fields in typed memory. Borrows
        // may still alias the destination, so whole-owner content-dependent
        // memberships require the entire owner to be plain-owned, while a
        // projected membership on an inline subfield survives when that
        // subfield's own type is plain-owned.
        let storage = &machine.private_storage;
        let private_storage = match source {
            GrantSource::UnknownCall => {
                independent
                    && storage.typed_memory
                    && storage.no_native_write_reach
                    && (storage.unexposed_locals.binary_search(root).is_ok() || unexposed(*root))
            }
            GrantSource::ExternalStore => {
                independent && storage.typed_memory && storage.no_native_write_reach
            }
            GrantSource::Store => false,
        };
        let owned = private_storage
            && crate::descriptor_results::plain_owned_shape_indexed(index, contract.carrier);
        let can_keep_content_independent =
            independent && !content_independent.is_empty() && unexposed(*root);
        let private = owned
            || (private_storage && !contract.projected_qualifications.is_empty())
            || can_keep_content_independent;
        if !private {
            let contract = Arc::make_mut(contract);
            contract.scalar_observations.clear();
            contract.qualifications.clear();
            contract.projected_qualifications.clear();
            continue;
        }
        let keep = |domain: &semantic_vocabulary::StructuralDomainId| {
            owned
                || (can_keep_content_independent
                    && content_independent.binary_search(domain).is_ok())
        };
        let carrier = contract.carrier;
        if contract.projected_qualifications.is_empty() {
            if contract.scalar_observations.is_empty() && contract.qualifications.iter().all(keep) {
                continue;
            }
            let contract = Arc::make_mut(contract);
            contract.scalar_observations.clear();
            contract.qualifications.retain(keep);
            continue;
        }
        let keep_projection = |row: &terminal_psi::StructuralPathQualification| {
            let runtime_path = if crate::canonical_inline_region(index, carrier, &row.path)
                .is_some()
            {
                Some(&row.path[..])
            } else {
                crate::descriptors::descriptor_results::invocation::erased_argument_runtime_prefix(
                    index, carrier, &row.path,
                )
                .filter(|prefix| {
                    prefix.is_empty()
                        || crate::canonical_inline_region(index, carrier, prefix).is_some()
                })
            };
            let Some(runtime_path) = runtime_path else {
                return false;
            };
            keep(&row.domain)
                || (private_storage
                    && !runtime_path.is_empty()
                    && crate::runtime_structural_path_tip(index, carrier, runtime_path)
                        .is_some_and(|tip| {
                            crate::descriptor_results::plain_owned_shape_indexed(index, tip.id)
                        }))
        };
        if contract.scalar_observations.is_empty()
            && contract.qualifications.iter().all(keep)
            && contract
                .projected_qualifications
                .iter()
                .all(keep_projection)
        {
            continue;
        }
        let contract = Arc::make_mut(contract);
        contract.scalar_observations.clear();
        contract.qualifications.retain(keep);
        contract.projected_qualifications.retain(keep_projection);
    }
}

pub(super) fn clear(state: &mut PayloadContracts) {
    clear_except(state, |_| false)
}

pub(super) fn clear_except(state: &mut PayloadContracts, preserves: impl Fn(&PlaceId) -> bool) {
    for (place, contract) in &mut state.entries {
        if preserves(place) {
            continue;
        }
        if contract.qualifications.is_empty()
            && contract.projected_qualifications.is_empty()
            && contract.scalar_observations.is_empty()
        {
            continue;
        }
        let contract = Arc::make_mut(contract);
        contract.qualifications.clear();
        contract.projected_qualifications.clear();
        contract.scalar_observations.clear();
    }
}

pub(super) fn append_scalar_observations(
    destination: &mut PayloadMembershipContract,
    source: &PayloadMembershipContract,
    prefix: &[crate::descriptors::descriptor_lifetimes::DescriptorPathSegment],
) {
    extend_canonical_premises(
        &mut destination.scalar_requirements,
        &source.scalar_requirements,
    );
    for observation in &source.scalar_observations {
        let mut path = Vec::with_capacity(prefix.len() + observation.path.len());
        path.extend_from_slice(prefix);
        path.extend_from_slice(&observation.path);
        destination
            .scalar_observations
            .retain(|previous| previous.path != path);
        destination
            .scalar_observations
            .push(PayloadScalarObservation {
                path,
                value: observation.value.clone(),
                entry: observation.entry.clone(),
            });
    }
}

pub(super) fn retire_scalar_instances(
    state: &mut State,
    definitions: &[semantic_vocabulary::ValueId],
) {
    if definitions.is_empty() {
        return;
    }
    let has_value_data =
        state.values.has_observations || state.values.has_contract_scalar_requirements;
    if state.scalar_requirements.is_empty()
        && state.shared_requirements.is_empty()
        && (!has_value_data
            || state.values.entries.values().all(|contract| {
                contract.scalar_requirements.is_empty() && contract.scalar_observations.is_empty()
            }))
    {
        return;
    }
    if state
        .scalar_requirements
        .iter()
        .any(|premise| premise.mentions_any(definitions))
    {
        Arc::make_mut(&mut state.scalar_requirements)
            .retain(|premise| !premise.mentions_any(definitions));
    }
    if state
        .shared_requirements
        .iter()
        .any(|premise| !premise.survives_payload_retirement(definitions))
    {
        Arc::make_mut(&mut state.shared_requirements)
            .retain(|premise| premise.survives_payload_retirement(definitions));
    }
    let contract_needs_retire = |contract: &PayloadMembershipContract| {
        contract.scalar_observations.iter().any(|observation| {
            (observation.value.is_none() && observation.entry.is_none())
                || observation
                    .value
                    .as_ref()
                    .is_some_and(|value| value.any_value_id(|value| definitions.contains(&value)))
        }) || contract
            .scalar_requirements
            .iter()
            .any(|premise| !survives_payload_retirement(premise, definitions))
    };
    if !has_value_data
        || !state
            .values
            .entries
            .values()
            .any(|contract| contract_needs_retire(contract))
    {
        return;
    }
    for contract in state.values_mut().entries_mut() {
        if !contract_needs_retire(contract) {
            continue;
        }
        let contract = Arc::make_mut(contract);
        contract.scalar_observations.retain_mut(|observation| {
            if observation
                .value
                .as_ref()
                .is_some_and(|value| value.any_value_id(|value| definitions.contains(&value)))
            {
                observation.value = None;
            }
            observation.value.is_some() || observation.entry.is_some()
        });
        retire_payload_premises(&mut contract.scalar_requirements, definitions);
    }
}

pub(super) fn retire_payload_premises<Premise: Borrow<semantic_vocabulary::Proposition>>(
    premises: &mut Vec<Premise>,
    definitions: &[semantic_vocabulary::ValueId],
) {
    if premises.is_empty() || definitions.is_empty() {
        return;
    }
    premises.retain(|premise| survives_payload_retirement(premise.borrow(), definitions));
}

pub(super) fn survives_payload_retirement(
    premise: &semantic_vocabulary::Proposition,
    definitions: &[semantic_vocabulary::ValueId],
) -> bool {
    let mut changed = false;
    let closed = premise.visit_value_ids(|value| {
        changed |= definitions.contains(&value);
    });
    closed && !changed
}
