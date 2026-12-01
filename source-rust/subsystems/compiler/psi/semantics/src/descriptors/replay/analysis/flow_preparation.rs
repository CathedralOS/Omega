use super::*;
use crate::descriptors::descriptor_lifetimes::descriptor_location;

impl<'a> DescriptorAnalysis<'a> {
    pub fn invocation_flow_at(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
    ) -> Result<DescriptorFlowStep, DescriptorGraphError> {
        self.replay.prepare_states_checked(identity)?;
        let machine = self
            .replay
            .machine(identity)
            .ok_or(DescriptorGraphError::MissingOrAmbiguousMachine(identity))?;
        let call =
            machine
                .invocation(position, owner)
                .ok_or(DescriptorGraphError::IncompleteMachine {
                    machine: identity,
                    position: Some(position),
                    successor: None,
                    detail: None,
                })?;
        let package_homes = self.opened_call_homes(identity, position, Some(owner));
        let before = self
            .replay
            .invocation_state(identity, position, owner)
            .ok_or(DescriptorGraphError::IncompleteMachine {
                machine: identity,
                position: Some(position),
                successor: None,
                detail: None,
            })?;
        let mut step = DescriptorFlowStep::default();
        self.append_invocation_flow(
            machine,
            position,
            call,
            before,
            &mut step,
            &package_homes,
            None,
        )?;
        Ok(step)
    }

    pub fn flow_arc(
        &mut self,
        identity: MachineId,
    ) -> Result<
        std::sync::Arc<BTreeMap<DescriptorPosition, DescriptorFlowStep>>,
        DescriptorGraphError,
    > {
        if let Ok(index) = self.flows.binary_search_by_key(&identity, |(id, _)| *id) {
            return Ok(std::sync::Arc::clone(&self.flows[index].1));
        }
        let prepared = std::sync::Arc::new(self.prepare_flow(identity, None)?);
        let index = self
            .flows
            .binary_search_by_key(&identity, |(id, _)| *id)
            .unwrap_or_else(|index| index);
        self.flows
            .insert(index, (identity, std::sync::Arc::clone(&prepared)));
        Ok(prepared)
    }

    pub fn flow(
        &mut self,
        identity: MachineId,
    ) -> Result<BTreeMap<DescriptorPosition, DescriptorFlowStep>, DescriptorGraphError> {
        self.flow_arc(identity).map(|arc| (*arc).clone())
    }

    pub(crate) fn residence_flow(
        &mut self,
        identity: MachineId,
        rules: &mut crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules,
    ) -> Result<BTreeMap<DescriptorPosition, DescriptorFlowStep>, DescriptorGraphError> {
        let mut formations = std::mem::take(&mut rules.observations);
        formations.extend(
            std::mem::take(&mut rules.captures)
                .into_iter()
                .map(|(at, source, destination)| (at, at, source, destination)),
        );
        let mut flow = self.prepare_flow(identity, Some(rules))?;
        for (position, observed_at, source, destination) in formations {
            let failed = |detail| DescriptorGraphError::IncompleteMachine {
                machine: identity,
                position: Some(position),
                successor: None,
                detail: Some(detail),
            };
            let destination = self
                .location(identity, position, &destination)
                .ok_or_else(|| failed("captured reference has no local destination"))?;
            if let Some(source) = self.location(identity, observed_at, &source) {
                let edge = (source.clone(), destination.clone());
                let step = flow
                    .get_mut(&position)
                    .ok_or_else(|| failed("captured residence has no flow step"))?;
                if !step.derivations.contains(&edge) {
                    step.derivations.push(edge);
                }
                rules.captures.insert((position, source, destination));
                continue;
            }
            // A block input can borrow an indexed element without a local
            // storage home. Keep each possible backing residence live through
            // the new reference. Reborrowing a provider-returned or
            // region-bounded view pins its symbolic keepalive lenders without
            // fabricating an inline address. Unknown addresses remain refused.
            let residences = match self.captured_storage_family(identity, observed_at, &source) {
                Ok(origins) => match self.captured_origin_residences(identity, &origins) {
                    Ok(locations) => locations,
                    Err(error) => self
                        .symbolic_reborrow_residences(identity, observed_at, &source)
                        .ok_or_else(|| failed(error))?,
                },
                Err(error) => self
                    .symbolic_reborrow_residences(identity, observed_at, &source)
                    .ok_or_else(|| failed(error))?,
            };
            let step = flow
                .get_mut(&position)
                .ok_or_else(|| failed("captured residence has no flow step"))?;
            for location in residences {
                let edge = (location, destination.clone());
                if !step.derivations.contains(&edge) {
                    step.derivations.push(edge.clone());
                }
                rules.captures.insert((position, edge.0, edge.1));
            }
        }
        Ok(flow)
    }

    fn captured_origin_residences(
        &self,
        identity: MachineId,
        origins: &[DescriptorCallOrigin],
    ) -> Result<Vec<DescriptorLocation>, &'static str> {
        let machine = self
            .replay
            .machine(identity)
            .ok_or("captured residence machine is absent")?;
        let mut residences = Vec::with_capacity(origins.len());
        for origin in origins {
            // An independently admitted native address or placed access formation
            // has no local home to retain beyond its establishing operation.
            if matches!(
                origin,
                DescriptorCallOrigin::NativeAddress { .. }
                    | DescriptorCallOrigin::AccessFormation { .. }
            ) {
                continue;
            }
            let DescriptorCallOrigin::Argument { source, projection } = origin else {
                return Err("captured residence has no input-relative storage");
            };
            if projection.is_within_region_enclosing_storage() {
                let prefix = projection
                    .original_descriptor_path()
                    .ok_or("captured residence has no enclosing region path")?;
                let static_len = prefix
                    .iter()
                    .position(|segment| segment.runtime_index().is_some())
                    .unwrap_or(prefix.len());
                let location = descriptor_location(
                    self.replay.types,
                    *source,
                    *machine
                        .place_types
                        .get(source)
                        .ok_or("captured residence has no local storage type")?,
                    &prefix[..static_len],
                    None,
                )
                .ok_or("captured residence does not name storage in its input")?;
                residences.push(location);
                continue;
            }
            if projection.has_captured_reference_crossing()? {
                return Err(
                    "captured residence requires the storage on the far side of a reference",
                );
            }
            let root_type = *machine
                .place_types
                .get(source)
                .ok_or("captured residence has no local storage type")?;
            let fixed =
                machine.export_input_projection(projection, Some((self.replay.types, root_type)));
            let path = fixed
                .captured_storage_path()
                .ok_or("captured residence has no fixed inline address")?;
            let location = descriptor_location(self.replay.types, *source, root_type, &path, None)
                .ok_or("captured residence does not name storage in its input")?;
            residences.push(location);
        }
        Ok(residences)
    }

    /// Reborrowing a provider-returned, owner-backed, or region-bounded view
    /// has no single inline referent address in this frame, yet every local
    /// lender that keeps the view alive must remain pinned for the reborrow.
    fn symbolic_reborrow_residences(
        &mut self,
        identity: MachineId,
        observed_at: DescriptorPosition,
        source: &DescriptorLocation,
    ) -> Option<Vec<DescriptorLocation>> {
        let carrier = {
            let machine = self.replay.machine(identity)?;
            if let Some(referent_index) = source
                .path
                .iter()
                .rposition(|segment| matches!(segment, DescriptorPathSegment::Referent))
            {
                DescriptorLocation {
                    root: source.root,
                    path: source.path[..referent_index].to_vec(),
                }
            } else if matches!(
                machine.place_definition(source.root),
                Some(DescriptorDefinition::Arrival { access })
                    if *access != StructuralAccess::Owned
            ) {
                DescriptorLocation::whole(source.root)
            } else {
                return None;
            }
        };
        let mut pending = self.symbolic_source_origins(identity, observed_at, &carrier)?;
        if pending.is_empty() {
            return None;
        }
        let machine = self.replay.machine(identity)?;
        let mut residences = Vec::new();
        while let Some(origin) = pending.pop() {
            match origin {
                DescriptorSourceOrigin::Provider(provider) => {
                    pending.extend(
                        provider
                            .lifetime_dependencies
                            .into_iter()
                            .map(|debt| debt.origin),
                    );
                }
                DescriptorSourceOrigin::OwnerBacking(held) => pending.push(*held.owner),
                DescriptorSourceOrigin::IncomingSlot(_)
                | DescriptorSourceOrigin::IncomingContents { .. } => {}
                DescriptorSourceOrigin::Backing(
                    DescriptorCallOrigin::Empty
                    | DescriptorCallOrigin::Literal { .. }
                    | DescriptorCallOrigin::NativeAddress { .. }
                    | DescriptorCallOrigin::AccessFormation { .. },
                ) => {}
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Invocation { .. }) => {
                    return None;
                }
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection,
                }) => {
                    let fixed = machine.export_input_projection(
                        &projection,
                        machine
                            .place_types
                            .get(&source)
                            .map(|ty| (self.replay.types, *ty)),
                    );
                    let path = match fixed.validate_captured_storage_address(|_| true) {
                        Ok(Some(path)) => {
                            if path.contains(&StructuralPathSegment::Referent) {
                                continue;
                            }
                            let static_len = path
                                .iter()
                                .position(|segment| segment.runtime_index().is_some())
                                .unwrap_or(path.len());
                            path[..static_len].to_vec()
                        }
                        Ok(None) => {
                            if let Some((carrier_path, window_depth)) =
                                fixed.captured_window_carrier_path()
                            {
                                let prefix = &carrier_path[..window_depth];
                                let static_len = prefix
                                    .iter()
                                    .position(|segment| segment.runtime_index().is_some())
                                    .unwrap_or(prefix.len());
                                prefix[..static_len].to_vec()
                            } else if fixed.has_captured_reference_crossing().ok() == Some(true) {
                                continue;
                            } else {
                                return None;
                            }
                        }
                        Err(_) if fixed.is_within_region_enclosing_storage() => {
                            let prefix = fixed.original_descriptor_path()?;
                            let static_len = prefix
                                .iter()
                                .position(|segment| segment.runtime_index().is_some())
                                .unwrap_or(prefix.len());
                            prefix[..static_len].to_vec()
                        }
                        Err(_) => return None,
                    };
                    let root_type = *machine.place_types.get(&source)?;
                    let location =
                        descriptor_location(self.replay.types, source, root_type, &path, None)?;
                    residences.push(location);
                }
            }
        }
        residences.sort();
        residences.dedup();
        Some(residences)
    }

    fn prepare_flow(
        &mut self,
        identity: MachineId,
        mut residence_rules: Option<
            &mut crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules,
        >,
    ) -> Result<BTreeMap<DescriptorPosition, DescriptorFlowStep>, DescriptorGraphError> {
        let incomplete = |position| DescriptorGraphError::IncompleteMachine {
            machine: identity,
            position,
            successor: None,
            detail: None,
        };
        self.replay.prepare_states_checked(identity)?;
        let machine = self
            .replay
            .machine(identity)
            .ok_or_else(|| incomplete(None))?;
        let (states, pruned_states) = self
            .replay
            .snapshots
            .get(&identity)
            .and_then(|entry| entry.ready())
            .map(|prepared| (prepared.before.clone(), prepared.pruned_before.clone()))
            .ok_or_else(|| incomplete(None))?;
        let mut flow = machine.flow.clone();
        let normal_exits = machine
            .normal_exits
            .iter()
            .copied()
            .collect::<BTreeSet<_>>();
        for (position, step) in &mut flow {
            let Some(before) = states.get(position).or_else(|| pruned_states.get(position)) else {
                continue;
            };
            self.resolve_copied_fields(machine, *position, before, step);
            let incomplete_step = || incomplete(Some(*position));
            let call = machine.direct_call(*position);
            // A projected address need not have a static descriptor location.
            // Its checked callee still has a body summary. When there is no
            // borrowed result, stored effect, or invalidation, the address is
            // observed at the invocation and need not survive its return.
            if let Some(call) = call
                && step.may_escape
                && matches!(call.owner, DescriptorInvocationOwner::Operation(_))
                && matches!(call.target, DescriptorInvocationTarget::Machine(_))
                && call.arguments.iter().any(Option::is_none)
                && call.result.is_none()
                && let Some(summary) = self.replay.invocation_summary(call, 0)
                && !summary.result.is_unobserved()
                && !summary.invalidates_contents
                && summary.effects.observed().is_some_and(Vec::is_empty)
            {
                step.may_escape = false;
            }
            let package_homes =
                self.opened_call_homes(identity, *position, call.map(|call| call.owner));
            let replay = &self.replay;
            let mut canonical = |location: &DescriptorLocation| {
                let resolution = Self::resolved_storage(replay, machine, before, location);
                replay
                    .flow_location(
                        machine,
                        before,
                        location,
                        resolution.or_else(|| Self::local_input_home(location, &package_homes)),
                    )
                    .map_err(|detail| DescriptorGraphError::IncompleteMachine {
                        machine: identity,
                        position: Some(*position),
                        successor: None,
                        detail: Some(detail),
                    })
            };
            step.definitions = step
                .definitions
                .iter()
                .map(&mut canonical)
                .collect::<Result<_, _>>()?;
            if !step.definitions.is_empty() {
                let aliases = before
                    .slots
                    .aliases(&step.definitions, |location| canonical(location).ok());
                step.definitions.extend(aliases);
            }
            step.definitions.sort();
            step.definitions.dedup();
            // This is a derived loan-liveness account. Canonical alias
            // observations do not become additional memory operations.
            let mut observations = step
                .observed_inputs()
                .map(&mut canonical)
                .collect::<Result<Vec<_>, _>>()?;
            for input in step.observed_inputs() {
                if input.path.is_empty()
                    && let Some(Some(origins)) = before.slots.get(input)
                {
                    observations.extend(origins.iter().filter_map(|origin| match origin {
                        Origin::Storage(location) => Some(location.clone()),
                        Origin::CapturedStorage(account) => account.local_coordinate().cloned(),
                        _ => None,
                    }));
                }
            }
            let mut inputs: Vec<_> = step.observed_inputs().cloned().collect();
            inputs.extend(observations);
            inputs.sort();
            inputs.dedup();
            step.inputs = inputs
                .into_iter()
                .map(|input| (Some(input), None))
                .collect();
            step.derivations = step
                .derivations
                .iter()
                .map(|(source, destination)| Ok((canonical(source)?, canonical(destination)?)))
                .collect::<Result<_, DescriptorGraphError>>()?;
            step.value_transfers = step
                .value_transfers
                .iter()
                .map(|(source, destination)| Ok((canonical(source)?, canonical(destination)?)))
                .collect::<Result<_, DescriptorGraphError>>()?;
            step.scalar_value_stores = step
                .scalar_value_stores
                .iter()
                .map(|(destination, source)| Ok((canonical(destination)?, *source)))
                .collect::<Result<_, DescriptorGraphError>>()?;
            step.authority_derivations = step
                .authority_derivations
                .iter()
                .map(|(source, destination)| Ok((canonical(source)?, canonical(destination)?)))
                .collect::<Result<_, DescriptorGraphError>>()?;
            for edge in &mut step.successors {
                edge.definitions = edge
                    .definitions
                    .iter()
                    .map(&mut canonical)
                    .collect::<Result<_, DescriptorGraphError>>()?;
            }
            if residence_rules.is_some() {
                for edge in &mut step.successors {
                    for binding in &mut edge.bindings {
                        if let crate::descriptors::descriptor_lifetimes::DescriptorFlowSource::Location(source) =
                            &mut binding.source
                        {
                            *source = canonical(source)?;
                        }
                    }
                }
            }
            if let Some(call) =
                call.filter(|call| call.argument_contents.iter().all(Option::is_some))
            {
                self.append_invocation_flow(
                    machine,
                    *position,
                    call,
                    before,
                    step,
                    &package_homes,
                    residence_rules.as_deref_mut(),
                )?;
            }
            for edge in &mut step.successors {
                edge.effects.clear();
            }
            let edge_positions = step
                .successors
                .iter()
                .enumerate()
                .filter_map(|(index, edge)| edge.edge.map(|edge| (edge, index)))
                .collect::<BTreeMap<_, _>>();
            for call in machine.calls_at(*position) {
                let DescriptorInvocationOwner::Cleanup {
                    edge: owner_edge, ..
                } = call.owner
                else {
                    continue;
                };
                let Some(before) = self
                    .replay
                    .invocation_state(identity, *position, call.owner)
                else {
                    continue;
                };
                let mut effect = DescriptorFlowStep::default();
                self.append_invocation_flow(
                    machine,
                    *position,
                    call,
                    before,
                    &mut effect,
                    &[],
                    residence_rules.as_deref_mut(),
                )?;
                step.inputs.extend(effect.inputs.iter().cloned());
                step.inputs.extend(
                    effect
                        .derivations
                        .iter()
                        .map(|(source, _)| (Some(source.clone()), None)),
                );
                step.may_escape |= effect.may_escape;
                if let Some(index) = edge_positions.get(&owner_edge) {
                    step.successors[*index].effects.push((call.owner, effect));
                } else if !normal_exits.contains(position) {
                    return Err(incomplete_step());
                }
            }
            let mut inputs: Vec<_> = step.observed_inputs().cloned().collect();
            inputs.sort_unstable();
            inputs.dedup();
            step.replace_value_inputs(inputs);
        }
        Ok(flow)
    }

    /// A copy through a slice preserves the loan stored in each selected
    /// field. The slice itself borrows the array containing those fields.
    fn resolve_copied_fields(
        &self,
        machine: &DescriptorMachine,
        position: DescriptorPosition,
        before: &State,
        step: &mut DescriptorFlowStep,
    ) {
        if !step.may_escape || step.derivations.is_empty() || machine.contents_queries.is_empty() {
            return;
        }
        let mut copied = Vec::new();
        let mut authority = Vec::new();
        for (source, destination) in &step.derivations {
            let key = (position, source.clone(), destination.clone());
            let Some(query) = machine.contents_queries.get(&key) else {
                return;
            };
            // A subslice or fixed-array reference applies a projection to the
            // observed value. Neither copies the descriptor unchanged.
            if machine.storage_derivations.contains(&key)
                || machine.projections.contains_key(&key)
                || destination
                    .path
                    .contains(&DescriptorPathSegment::UnknownContents)
            {
                return;
            }
            let Some(targets) = self.replay.contents_targets(machine, before, query) else {
                return;
            };
            if targets.is_empty() {
                return;
            }
            let transports_authority = step
                .authority_derivations
                .contains(&(source.clone(), destination.clone()));
            for target in targets {
                let DescriptorPayloadTarget::Storage {
                    location,
                    completed: None,
                } = target
                else {
                    // Historical values and unlocated input contents keep their
                    // conservative escape account.
                    return;
                };
                let transfer = (location, destination.clone());
                if transports_authority {
                    authority.push(transfer.clone());
                }
                copied.push(transfer);
            }
        }
        // Every copied field now transports from all its possible current
        // slots. Only later uses of those copies need their original loans.
        step.may_escape = false;
        step.derivations = copied;
        step.authority_derivations = authority;
    }
}
