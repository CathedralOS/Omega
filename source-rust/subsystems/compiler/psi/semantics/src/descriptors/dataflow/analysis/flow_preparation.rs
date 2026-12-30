// Prepares canonicalized per-machine `DescriptorFlowStep` graphs, residence capture edges, and copied-field derivations from dataflow snapshots.

use super::*;

impl<'a> DescriptorAnalysis<'a> {
    pub fn invocation_flow_at(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
    ) -> Result<DescriptorFlowStep, DescriptorGraphError> {
        self.dataflow.prepare_states_checked(identity)?;
        let machine = self
            .dataflow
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
            .dataflow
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

    /// Returns the prepared flow graph while preserving compact inline
    /// `fallthrough` targets for internal consumers that read
    /// `DescriptorFlowStep::flow_successors()`.
    pub fn compact_flow_arc(
        &mut self,
        identity: MachineId,
    ) -> Result<std::sync::Arc<PreparedFlow>, DescriptorGraphError> {
        if let Some(existing) = self.flows.get(identity) {
            return Ok(std::sync::Arc::clone(existing));
        }
        let prepared = std::sync::Arc::new(self.prepare_flow(identity, None)?);
        self.flows
            .install(identity, std::sync::Arc::clone(&prepared));
        Ok(prepared)
    }

    /// Returns the prepared flow graph with inline `fallthrough` edges
    /// materialized into `step.successors` for external callers that iterate
    /// `step.successors` directly.
    pub fn flow_arc(
        &mut self,
        identity: MachineId,
    ) -> Result<std::sync::Arc<PreparedFlow>, DescriptorGraphError> {
        if let Some(existing) = self.hydrated_flows.get(identity) {
            return Ok(std::sync::Arc::clone(existing));
        }
        let compact = self.compact_flow_arc(identity)?;
        let hydrated = if compact.has_fallthroughs() {
            let mut materialized = (*compact).clone();
            materialized.materialize_fallthroughs();
            std::sync::Arc::new(materialized)
        } else {
            compact
        };
        self.hydrated_flows
            .install(identity, std::sync::Arc::clone(&hydrated));
        Ok(hydrated)
    }

    fn machine_has_parameter_stored_effects(
        &mut self,
        identity: MachineId,
    ) -> Result<bool, DescriptorGraphError> {
        let incomplete = |position| DescriptorGraphError::IncompleteMachine {
            machine: identity,
            position,
            successor: None,
            detail: None,
        };
        let machine = self
            .dataflow
            .machine(identity)
            .ok_or_else(|| incomplete(None))?;
        for &position in machine.flow.keys() {
            let direct = machine
                .direct_call(position)
                .filter(|call| call.argument_contents.iter().all(Option::is_some));
            let cleanups = machine
                .calls_at(position)
                .iter()
                .filter(|call| matches!(call.owner, DescriptorInvocationOwner::Cleanup { .. }));
            for call in direct.into_iter().chain(cleanups) {
                let Some(summary) = self.dataflow.invocation_summary(call, 0) else {
                    return Ok(true);
                };
                if let Some(effects) = summary.effects.observed()
                    && effects.iter().any(|effect| {
                        effect.origins.iter().any(|origin| {
                            matches!(origin, DescriptorStoredOrigin::Parameter { .. })
                        })
                    })
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    pub(crate) fn residence_flow_if_needed(
        &mut self,
        identity: MachineId,
        rules: &mut crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules,
    ) -> Result<Option<std::sync::Arc<PreparedFlow>>, DescriptorGraphError> {
        let mut formations = std::mem::take(&mut rules.observations);
        formations.extend(
            std::mem::take(&mut rules.captures)
                .into_iter()
                .map(|(at, source, destination)| (at, at, source, destination)),
        );
        // Skip flow preparation for machines with no residence work.
        let has_param_stored_effects = self.machine_has_parameter_stored_effects(identity)?;
        if formations.is_empty() && !has_param_stored_effects {
            return Ok(None);
        }
        let flow = if has_param_stored_effects {
            std::sync::Arc::new(self.prepare_flow(identity, Some(rules))?)
        } else {
            let flow = self.compact_flow_arc(identity)?;
            let needs_binding_canon = flow.iter().any(|(_,step)| {
                step.successors.iter().any(|edge| {
                    edge.bindings.iter().any(|binding| {
                        matches!(
                            binding.source,
                            crate::descriptors::descriptor_lifetimes::DescriptorFlowSource::Location(_)
                        )
                    })
                })
            });
            if needs_binding_canon {
                let incomplete = |position| DescriptorGraphError::IncompleteMachine {
                    machine: identity,
                    position,
                    successor: None,
                    detail: None,
                };
                self.dataflow.prepare_states_checked(identity)?;
                let machine = self
                    .dataflow
                    .machine(identity)
                    .ok_or_else(|| incomplete(None))?;
                let states = self
                    .dataflow
                    .snapshots
                    .get(&identity)
                    .and_then(|entry| entry.ready())
                    .map(|prepared| std::sync::Arc::clone(&prepared.before))
                    .ok_or_else(|| incomplete(None))?;
                for (position, step) in flow.iter() {
                    let has_loc_binding = step.successors.iter().any(|edge| {
                        edge.bindings.iter().any(|binding| {
                            matches!(
                                binding.source,
                                crate::descriptors::descriptor_lifetimes::DescriptorFlowSource::Location(_)
                            )
                        })
                    });
                    if !has_loc_binding {
                        continue;
                    }
                    let Some(before) = states.get(position) else {
                        continue;
                    };
                    let call = machine.direct_call(*position);
                    let package_homes =
                        self.opened_call_homes(identity, *position, call.map(|call| call.owner));
                    let dataflow = &self.dataflow;
                    for (edge_index, edge) in step.successors.iter().enumerate() {
                        for (binding_index, binding) in edge.bindings.iter().enumerate() {
                            if let crate::descriptors::descriptor_lifetimes::DescriptorFlowSource::Location(source) =
                                &binding.source
                                && !before.slots.is_direct_storage(source)
                            {
                                let resolution =
                                    Self::resolved_storage(dataflow, machine, before, source);
                                let canonical = dataflow
                                    .flow_location(
                                        machine,
                                        before,
                                        source,
                                        resolution.or_else(|| {
                                            Self::local_input_home(source, &package_homes)
                                        }),
                                    )
                                    .map_err(|error| error.at(identity, *position))?;
                                if canonical != *source {
                                    rules.binding_sources.insert((*position, edge_index, binding_index), canonical);
                                }
                            }
                        }
                    }
                }
            }
            flow
        };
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
                let step = flow
                    .get(&position)
                    .ok_or_else(|| failed("captured residence has no flow step"))?;
                rules.add_step_capture(position, step, source, destination);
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
                .get(&position)
                .ok_or_else(|| failed("captured residence has no flow step"))?;
            for location in residences {
                rules.add_step_capture(position, step, location, destination.clone());
            }
        }
        Ok(Some(flow))
    }

    fn captured_origin_residences(
        &self,
        identity: MachineId,
        origins: &[DescriptorCallOrigin],
    ) -> Result<Vec<DescriptorLocation>, &'static str> {
        let machine = self
            .dataflow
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
                let location = self
                    .dataflow
                    .type_index
                    .descriptor_location(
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
                machine.export_input_projection(projection, Some((self.dataflow.types, root_type)));
            let Some(path) = fixed.captured_storage_path() else {
                // Export drops nonliteral selectors. Inside this machine their
                // formation points are still available. Pin every possible
                // inline field without treating any one as the chosen address.
                let missing = "captured residence has no fixed inline address";
                let captured = projection
                    .validate_captured_storage_address(|at| machine.flow.contains_key(&at))?
                    .ok_or(missing)?;
                let alternatives = crate::descriptor_lifetimes::fixed_runtime_index_alternatives(
                    self.dataflow.types,
                    *source,
                    root_type,
                    &captured,
                )
                .ok_or(missing)?;
                if alternatives
                    .iter()
                    .any(|location| location.path.contains(&DescriptorPathSegment::Referent))
                {
                    return Err(
                        "captured residence requires the storage on the far side of a reference",
                    );
                }
                residences.extend(alternatives);
                continue;
            };
            let location = self
                .dataflow
                .type_index
                .descriptor_location(*source, root_type, &path, None)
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
        let machine = self.dataflow.machine(identity)?;
        let carrier = if let Some(referent_index) = source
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
        };
        let mut pending = self.symbolic_source_origins(identity, observed_at, &carrier)?;
        if pending.is_empty() {
            return None;
        }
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
                DescriptorSourceOrigin::OwnerBacking(held) => {
                    pending.push(std::sync::Arc::unwrap_or_clone(held.owner))
                }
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
                            .map(|ty| (self.dataflow.types, *ty)),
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
                    let location = self
                        .dataflow
                        .type_index
                        .descriptor_location(source, root_type, &path, None)?;
                    residences.push(location);
                }
            }
        }
        if residences.len() > 1 && residences.windows(2).any(|pair| pair[0] >= pair[1]) {
            residences.sort();
            residences.dedup();
        }
        Some(residences)
    }

    fn prepare_flow(
        &mut self,
        identity: MachineId,
        mut residence_rules: Option<
            &mut crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules,
        >,
    ) -> Result<PreparedFlow, DescriptorGraphError> {
        let incomplete = |position| DescriptorGraphError::IncompleteMachine {
            machine: identity,
            position,
            successor: None,
            detail: None,
        };
        self.dataflow.prepare_states_checked(identity)?;
        let machine = self
            .dataflow
            .machine(identity)
            .ok_or_else(|| incomplete(None))?;
        let states = self
            .dataflow
            .snapshots
            .get(&identity)
            .and_then(|entry| entry.ready())
            .map(|prepared| std::sync::Arc::clone(&prepared.before))
            .ok_or_else(|| incomplete(None))?;
        let mut flow = PreparedFlow::new(&machine.flow);
        let mut cached_indirect_key = None;
        let mut cached_indirect: Vec<(&DescriptorLocation, DescriptorLocation)> = Vec::new();
        let mut alias_scratch: Vec<DescriptorLocation> = Vec::new();
        for (index, (position, raw)) in machine.flow.iter().enumerate() {
            let Some(before) = states.get(position) else {
                continue;
            };
            // Keep the raw step until the first actual edit. Unreachable
            // positions above and already-canonical positions share storage.
            let mut step = std::borrow::Cow::Borrowed(raw);
            self.resolve_copied_fields(machine, *position, before, &mut step);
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
                && let Some(summary) = self.dataflow.invocation_summary(call, 0)
                && !summary.result.is_unobserved()
                && !summary.invalidates_contents
                && summary.effects.observed().is_some_and(Vec::is_empty)
            {
                step.to_mut().may_escape = false;
            }
            let package_homes =
                self.opened_call_homes(identity, *position, call.map(|call| call.owner));
            let dataflow = &self.dataflow;
            let canonical = |location: &DescriptorLocation| {
                if before.slots.is_direct_storage(location) {
                    return Ok(location.clone());
                }
                let resolution = Self::resolved_storage(dataflow, machine, before, location);
                dataflow
                    .flow_location(
                        machine,
                        before,
                        location,
                        resolution.or_else(|| Self::local_input_home(location, &package_homes)),
                    )
                    .map_err(|error| error.at(identity, *position))
            };
            let canonicalize =
                |location: &mut DescriptorLocation| -> Result<(), DescriptorGraphError> {
                    if !before.slots.is_direct_storage(location) {
                        *location = canonical(location)?;
                    }
                    Ok(())
                };
            let indirect =
                |location: &DescriptorLocation| !before.slots.is_direct_storage(location);
            if step.definitions.iter().any(indirect) {
                for location in &mut step.to_mut().definitions {
                    canonicalize(location)?;
                }
            }
            if !step.definitions.is_empty() {
                if package_homes.is_empty()
                    && let Some(indirect_keys) = before.slots.indirect_keys()
                {
                    let state_key = before.alias_cache_key();
                    if cached_indirect_key != Some(state_key) {
                        cached_indirect.clear();
                        cached_indirect.reserve(indirect_keys.len());
                        for key in indirect_keys {
                            if let Ok(coordinate) = canonical(key) {
                                cached_indirect.push((key, coordinate));
                            }
                        }
                        cached_indirect_key = Some(state_key);
                    }
                    alias_scratch.clear();
                    before.slots.push_direct_and_cached_aliases(
                        &step.definitions,
                        &cached_indirect,
                        &mut alias_scratch,
                    );
                    if !alias_scratch.is_empty() {
                        step.to_mut().definitions.append(&mut alias_scratch);
                    }
                } else {
                    let aliases = before
                        .slots
                        .aliases(&step.definitions, |location| canonical(location).ok());
                    if !aliases.is_empty() {
                        step.to_mut().definitions.extend(aliases);
                    }
                }
                if step.definitions.len() > 1
                    && step.definitions.windows(2).any(|pair| pair[0] >= pair[1])
                {
                    let step = step.to_mut();
                    step.definitions.sort_unstable();
                    step.definitions.dedup();
                }
            }
            // This is a derived loan-liveness account. Canonical alias
            // observations do not become additional memory operations.
            if step.inputs.iter().any(|(input, _)| input.is_some()) {
                let already_canonical =
                    step.inputs.iter().all(|(input, extra)| {
                        extra.is_none()
                            && input.as_ref().is_some_and(|loc| {
                                before.slots.is_direct_storage(loc)
                                    && (!loc.path.is_empty()
                                        || !matches!(
                                            before.slots.get(loc),
                                            Some(Some(origins))
                                                if origins.iter().any(|origin| match origin {
                                                    Origin::Storage(_) => true,
                                                    Origin::CapturedStorage(account) => {
                                                        account.local_coordinate().is_some()
                                                    }
                                                    _ => false,
                                                })
                                        ))
                            })
                    }) && step.inputs.windows(2).all(|pair| pair[0].0 < pair[1].0);
                if !already_canonical {
                    let mut inputs = Vec::with_capacity(step.inputs.len() * 2);
                    for input in step.observed_inputs() {
                        inputs.push(input.clone());
                        if !before.slots.is_direct_storage(input) {
                            inputs.push(canonical(input)?);
                        }
                        if input.path.is_empty()
                            && let Some(Some(origins)) = before.slots.get(input)
                        {
                            inputs.extend(origins.iter().filter_map(|origin| match origin {
                                Origin::Storage(location) => Some(location.clone()),
                                Origin::CapturedStorage(account) => {
                                    account.local_coordinate().cloned()
                                }
                                _ => None,
                            }));
                        }
                    }
                    if inputs.len() > 1 && inputs.windows(2).any(|pair| pair[0] >= pair[1]) {
                        inputs.sort_unstable();
                        inputs.dedup();
                    }
                    let step = step.to_mut();
                    step.inputs.clear();
                    step.inputs
                        .extend(inputs.into_iter().map(|input| (Some(input), None)));
                }
            } else if !step.inputs.is_empty() {
                step.to_mut().inputs.clear();
            }
            // A whole descriptor arrival (such as a block parameter holding an
            // `ElementView` or `BorrowedView`) is its own carrier home for loan
            // authorization and value copies; rewriting it to its pointed-to
            // backing storage drops descriptor-carrier derivations across copies.
            let is_whole_descriptor = |location: &DescriptorLocation| -> bool {
                location.path.is_empty()
                    && machine
                        .place_types
                        .get(&location.root)
                        .is_some_and(|&ty| self.dataflow.is_descriptor(ty))
            };
            let canonicalize_carrier =
                |location: &mut DescriptorLocation| -> Result<(), DescriptorGraphError> {
                    if !is_whole_descriptor(location) {
                        canonicalize(location)?;
                    }
                    Ok(())
                };
            let indirect_carrier = |location: &DescriptorLocation| {
                !is_whole_descriptor(location) && indirect(location)
            };
            let rewrite_transfers = step
                .derivations
                .iter()
                .chain(&step.value_transfers)
                .chain(&step.authority_derivations)
                .any(|(source, destination)| {
                    indirect_carrier(source) || indirect_carrier(destination)
                });
            if rewrite_transfers
                || step
                    .scalar_value_stores
                    .iter()
                    .any(|(destination, _)| indirect(destination))
            {
                let step = step.to_mut();
                for (source, destination) in
                    step.derivations.iter_mut().chain(&mut step.value_transfers)
                {
                    canonicalize_carrier(source)?;
                    canonicalize_carrier(destination)?;
                }
                for (destination, _) in &mut step.scalar_value_stores {
                    canonicalize(destination)?;
                }
                for (source, destination) in &mut step.authority_derivations {
                    canonicalize_carrier(source)?;
                    canonicalize_carrier(destination)?;
                }
            }
            if step
                .successors
                .iter()
                .any(|edge| edge.definitions.iter().any(indirect))
            {
                for edge in &mut step.to_mut().successors {
                    for definition in &mut edge.definitions {
                        canonicalize(definition)?;
                    }
                }
            }
            if residence_rules.is_some() {
                use crate::descriptor_lifetimes::DescriptorFlowSource;
                for edge_index in 0..step.successors.len() {
                    for binding_index in 0..step.successors[edge_index].bindings.len() {
                        if let DescriptorFlowSource::Location(source) =
                            &step.successors[edge_index].bindings[binding_index].source
                            && indirect(source)
                        {
                            let location = canonical(source)?;
                            if location != *source {
                                step.to_mut().successors[edge_index].bindings[binding_index]
                                    .source = DescriptorFlowSource::Location(location);
                            }
                        }
                    }
                }
            }
            let mut appended_call_flow = false;
            if let Some(call) =
                call.filter(|call| call.argument_contents.iter().all(Option::is_some))
                && self.invocation_flow_may_mutate(machine, *position, call)?
            {
                appended_call_flow = true;
                self.append_invocation_flow(
                    machine,
                    *position,
                    call,
                    before,
                    step.to_mut(),
                    &package_homes,
                    residence_rules.as_deref_mut(),
                )?;
            }
            if step.successors.iter().any(|edge| !edge.effects.is_empty()) {
                for edge in &mut step.to_mut().successors {
                    edge.effects.clear();
                }
            }
            for call in machine.calls_at(*position) {
                let DescriptorInvocationOwner::Cleanup {
                    edge: owner_edge, ..
                } = call.owner
                else {
                    continue;
                };
                let Some(before) = self
                    .dataflow
                    .invocation_state(identity, *position, call.owner)
                else {
                    continue;
                };
                appended_call_flow = true;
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
                let step = step.to_mut();
                step.inputs.extend(effect.inputs.iter().cloned());
                step.inputs.extend(
                    effect
                        .derivations
                        .iter()
                        .map(|(source, _)| (Some(source.clone()), None)),
                );
                step.may_escape |= effect.may_escape;
                if let Some(index) = step
                    .successors
                    .iter()
                    .position(|edge| edge.edge == Some(owner_edge))
                {
                    step.successors[index].effects.push((call.owner, effect));
                } else if !machine.normal_exits.contains(position) {
                    return Err(incomplete_step());
                }
            }
            if appended_call_flow {
                let mut inputs: Vec<_> = step.observed_inputs().cloned().collect();
                if inputs.len() > 1 && inputs.windows(2).any(|pair| pair[0] >= pair[1]) {
                    inputs.sort_unstable();
                    inputs.dedup();
                }
                step.to_mut().replace_value_inputs(inputs);
            }
            if let std::borrow::Cow::Owned(edited) = step {
                flow.replace(index, edited);
            }
        }
        flow.compact();
        Ok(flow)
    }

    /// A copy through a slice preserves the loan stored in each selected
    /// field. The slice itself borrows the array containing those fields.
    fn resolve_copied_fields(
        &self,
        machine: &DescriptorMachine,
        position: DescriptorPosition,
        before: &State,
        step: &mut std::borrow::Cow<'_, DescriptorFlowStep>,
    ) {
        if !step.may_escape || step.derivations.is_empty() || machine.contents_queries.is_empty() {
            return;
        }
        let mut copied = Vec::new();
        let mut authority = Vec::new();
        for (source, destination) in &step.derivations {
            if destination
                .path
                .contains(&DescriptorPathSegment::UnknownContents)
            {
                return;
            }
            let key = (position, source.clone(), destination.clone());
            let Some(query) = machine.contents_queries.get(&key) else {
                return;
            };
            // A subslice or fixed-array reference applies a projection to the
            // observed value. Neither copies the descriptor unchanged.
            if machine.storage_derivations.contains(&key) || machine.projections.contains_key(&key)
            {
                return;
            }
            let Some(targets) = self.dataflow.contents_targets(machine, before, query) else {
                return;
            };
            if targets.is_empty() {
                return;
            }
            let transports_authority =
                step.authority_derivations
                    .iter()
                    .any(|(entry_source, entry_destination)| {
                        entry_source == source && entry_destination == destination
                    });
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
        let step = step.to_mut();
        step.may_escape = false;
        step.derivations = copied;
        step.authority_derivations = authority;
    }
}
