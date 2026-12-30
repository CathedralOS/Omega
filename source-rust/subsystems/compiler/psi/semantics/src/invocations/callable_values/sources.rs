// Extracts one-step scalar, SSA-join, written-argument, stored-projection, and
// call-result origins for a `CallableValueQuery` (`callable_values` submodule).

use super::*;

impl<'p> CallableValueView<'p> {
    pub(super) fn scalar_query(
        &self,
        machine: MachineId,
        value: ValueId,
        contract: CallableContractId,
    ) -> CallableValueResult<CallableValueQuery> {
        if self.body(machine)?.scalar_type(value) != Some(ScalarType::Callable(contract)) {
            return Err("callable provenance SSA type disagrees with its exact contract");
        }
        Ok(CallableValueQuery::Scalar {
            machine,
            value,
            contract,
        })
    }

    pub(super) fn sources_with_analysis<'a>(
        &self,
        query: &CallableValueQuery,
        analysis: &mut DescriptorAnalysis<'a>,
    ) -> CallableValueResult<Vec<Source>>
    where
        'p: 'a,
    {
        self.catalog
            .contract(query.contract())
            .ok_or("callable provenance contract is absent or stale")?;
        match query {
            CallableValueQuery::Scalar {
                machine,
                value,
                contract,
            } => {
                let body = self.body(*machine)?;
                if body.scalar_type(*value) != Some(ScalarType::Callable(*contract)) {
                    return Err("callable provenance SSA type disagrees with its exact contract");
                }
                let source = match body
                    .definition(*value)
                    .ok_or("callable provenance SSA definition is absent")?
                {
                    CallableDefinition::Constructed(descriptor) => Source::Constructed(*descriptor),
                    CallableDefinition::Formal(position) => Source::Input(CallableFormalInput {
                        machine: *machine,
                        parameter: CallableParameter::Scalar(*position),
                        contract: *contract,
                    }),
                    CallableDefinition::Incoming(block) => {
                        return self.incoming(*machine, *block, *value, *contract);
                    }
                    CallableDefinition::Stored {
                        position,
                        location,
                        storage_contract,
                    } => Source::Value(CallableValueQuery::Storage {
                        machine: *machine,
                        position: *position,
                        location: location.clone(),
                        contract: storage_contract.unwrap_or(*contract),
                    }),
                    CallableDefinition::Invocation(position) => Source::Invocation(
                        self.bound(body.primary_invocation(*position)?)?
                            .into_owned(),
                        CallOutput::Result(None),
                    ),
                    CallableDefinition::Opaque => Source::Ceiling,
                    CallableDefinition::Unsupported => {
                        return Err("callable provenance uses an unsupported scalar definition");
                    }
                };
                Ok(vec![source])
            }
            CallableValueQuery::Storage {
                machine,
                position,
                location,
                contract,
            } => self
                .stored_sources_with_analysis(*machine, *position, location, *contract, analysis),
        }
    }

    fn incoming(
        &self,
        machine: MachineId,
        block: BlockId,
        value: ValueId,
        contract: CallableContractId,
    ) -> CallableValueResult<Vec<Source>> {
        let flow = self.flow(machine)?;
        let reach = crate::descriptors::descriptor_results::payload_reachability::predecessors(
            flow,
            (block, 0),
        )
        .ok_or("callable SSA join has unresolved incoming flow")?;
        let mut result = Vec::new();
        for (position, step) in &flow.flow {
            for (ordinal, edge) in step.successors.iter().enumerate() {
                if edge.target != (block, 0) || !reach.includes_edge(*position, ordinal) {
                    continue;
                }
                let bindings = flow
                    .payload_scalar_bindings
                    .get(&(*position, ordinal))
                    .ok_or("callable SSA join lost an incoming actual binding")?;
                let mut bindings = bindings.iter().filter(|(formal, _)| *formal == value);
                let (_, actual) = bindings
                    .next()
                    .ok_or("callable SSA join has no actual for its formal")?;
                if bindings.next().is_some() {
                    return Err("callable SSA join has ambiguous actual bindings");
                }
                let ScalarTerm::Value { id, scalar_type } = actual else {
                    return Err("callable SSA join has a non-value actual");
                };
                if *scalar_type != ScalarType::Callable(contract) {
                    return Err("callable SSA join changes its contract");
                }
                result.push(Source::Value(self.scalar_query(machine, *id, contract)?));
            }
        }
        if result.is_empty() {
            return Err("callable SSA join has no feasible incoming value");
        }
        Ok(result)
    }

    /// When a direct callee writes a callable field in its sole mutable
    /// argument, read that record's selected field at each normal exit.
    /// Formal inputs that reach those exits are read at the call's entry.
    fn written_argument(
        &self,
        analysis: &mut DescriptorAnalysis<'_>,
        caller: MachineId,
        at: DescriptorPosition,
        stored: &DescriptorLocation,
    ) -> Option<Source> {
        let invocation = self.body(caller).ok()?.primary_invocation(at).ok()?;
        let CallableInvocationTarget::Machine(callee) = invocation.target else {
            return None;
        };
        let [actual] = invocation.structural_arguments.as_slice() else {
            return None;
        };
        let [(_, StructuralAccess::MutableBorrow)] = invocation.structural_actual_types.as_slice()
        else {
            return None;
        };
        let base = analysis.location(caller, at, actual)?;
        DescriptorLocation::captured(base.root, &base.path)?;
        let flow = self.flow(callee).ok()?;
        if flow.normal_exits.is_empty() {
            return None;
        }
        let formal = flow.places.iter().find(|place| {
            matches!(
                place.definition,
                DescriptorDefinition::Parameter {
                    position: 0,
                    access: StructuralAccess::MutableBorrow,
                    ..
                }
            )
        })?;
        let output = stored.transported(&base, &DescriptorLocation::whole(formal.place))?;
        DescriptorLocation::captured(output.root, &output.path)?;
        let (DescriptorPathSegment::Field(_), owner) = output.path.split_last()? else {
            return None;
        };
        let body = self.body(callee).ok()?;
        let writes_callable = flow.flow.values().any(|step| {
            step.scalar_value_stores.iter().any(|(target, value)| {
                let Some((DescriptorPathSegment::Field(_), parent)) = target.path.split_last()
                else {
                    return false;
                };
                target.root == formal.place
                    && parent == owner
                    && matches!(body.scalar_type(*value), Some(ScalarType::Callable(_)))
            })
        });
        if !writes_callable {
            return None;
        }
        Some(Source::Invocation(
            invocation.clone(),
            CallOutput::WrittenArgument(output),
        ))
    }

    pub(super) fn new_reference_analysis(&self) -> DescriptorAnalysis<'p> {
        match self.type_index {
            Some(index) => DescriptorAnalysis::with_reference_slots_indexed(
                self.structural_types,
                index,
                self.graph,
            ),
            None => DescriptorAnalysis::with_reference_slots(self.structural_types, self.graph),
        }
    }

    fn stored_sources_with_analysis<'a>(
        &self,
        machine: MachineId,
        position: DescriptorPosition,
        observed: &DescriptorLocation,
        contract: CallableContractId,
        analysis: &mut DescriptorAnalysis<'a>,
    ) -> CallableValueResult<Vec<Source>>
    where
        'p: 'a,
    {
        let flow = self.flow(machine)?;
        if !flow.flow.contains_key(&position) {
            return Err("callable storage query has a stale observation cut");
        }
        let (location, unresolved_address) = match analysis
            .location(machine, position, observed)
            .or_else(|| analysis.projected_storage_location(machine, position, observed))
        {
            Some(location) => (location, false),
            None => {
                let incoming_borrow = observed.path.contains(&DescriptorPathSegment::Referent)
                    || flow.places.iter().any(|place| {
                        place.place == observed.root
                            && matches!(place.definition,
                                    DescriptorDefinition::Parameter { access, .. }
                                        | DescriptorDefinition::Arrival { access }
                                    if access != terminal_psi::StructuralAccess::Owned)
                    });
                (observed.clone(), incoming_borrow)
            }
        };
        let element_index = location.path.iter().position(|segment| {
            matches!(
                segment,
                DescriptorPathSegment::AnyElement | DescriptorPathSegment::RuntimeIndex { .. }
            )
        });
        let has_element_wildcard = element_index.is_some();
        if let Some(element_index) = element_index {
            let prefix = &location.path[..element_index];
            let suffix = &location.path[element_index + 1..];
            let container = DescriptorLocation {
                root: location.root,
                path: prefix.to_vec(),
            };
            if let Some(&root_type) = flow.place_types.get(&container.root)
                && let Some(container_type) = match self.type_index {
                    Some(index) => index.descriptor_location_type(root_type, &container.path),
                    None => crate::descriptor_lifetimes::descriptor_location_type(
                        self.structural_types,
                        root_type,
                        &container.path,
                    ),
                }
                && let Some(declaration) = match self.type_index {
                    Some(index) => index.unique(container_type),
                    None => crate::exactly_one::exactly_one(self.structural_types.iter(), |decl| {
                        decl.id == container_type
                    }),
                }
            {
                match declaration.shape {
                    // Expand small fixed arrays element-by-element so per-slot
                    // writes stay precise; larger arrays fall through to the
                    // general wildcard path rather than exploding query count.
                    terminal_psi::StructuralTypeShape::FixedArray { length, .. } => {
                        if let Some(count) = length.literal().filter(|count| *count <= 4096) {
                            let mut expanded = Vec::with_capacity(count as usize);
                            for index in 0..count {
                                let mut path = Vec::with_capacity(prefix.len() + 1 + suffix.len());
                                path.extend_from_slice(prefix);
                                path.push(DescriptorPathSegment::FixedIndex(index));
                                path.extend_from_slice(suffix);
                                expanded.push(Source::Value(CallableValueQuery::Storage {
                                    machine,
                                    position,
                                    location: DescriptorLocation {
                                        root: container.root,
                                        path,
                                    },
                                    contract,
                                }));
                            }
                            return Ok(expanded);
                        }
                    }
                    terminal_psi::StructuralTypeShape::ElementView { .. }
                        if position != flow.entry =>
                    {
                        if let Some(origins) =
                            analysis.symbolic_source_origins(machine, position, &container)
                            && !origins.is_empty()
                        {
                            let mut redirected = Vec::new();
                            let mut stays_on_container = false;
                            for origin in origins {
                                match origin {
                                    crate::descriptor_results::DescriptorSourceOrigin::Backing(
                                        crate::descriptor_results::DescriptorCallOrigin::Argument {
                                            source,
                                            projection,
                                        },
                                    ) => {
                                        if let Some(enclosing) = projection.enclosing_storage()
                                            && let Some(&source_type) =
                                                flow.place_types.get(&source)
                                            && let Ok(backing_path) = match self.type_index {
                                                Some(index) => crate::resolved_structural_path(
                                                    index,
                                                    source_type,
                                                    &enclosing.path,
                                                ),
                                                None => crate::resolved_structural_path(
                                                    self.structural_types.iter(),
                                                    source_type,
                                                    &enclosing.path,
                                                ),
                                            }
                                        {
                                            let backing = DescriptorLocation {
                                                root: source,
                                                path: backing_path,
                                            };
                                            if backing == container {
                                                stays_on_container = true;
                                            } else {
                                                let mut path = backing.path;
                                                path.push(DescriptorPathSegment::AnyElement);
                                                path.extend_from_slice(suffix);
                                                redirected.push(Source::Value(
                                                    CallableValueQuery::Storage {
                                                        machine,
                                                        position,
                                                        location: DescriptorLocation {
                                                            root: backing.root,
                                                            path,
                                                        },
                                                        contract,
                                                    },
                                                ));
                                            }
                                        } else {
                                            redirected.push(Source::Ceiling);
                                        }
                                    }
                                    crate::descriptor_results::DescriptorSourceOrigin::IncomingSlot(
                                        backing,
                                    ) => {
                                        if backing == container {
                                            stays_on_container = true;
                                        } else {
                                            let mut path = backing.path;
                                            path.push(DescriptorPathSegment::AnyElement);
                                            path.extend_from_slice(suffix);
                                            redirected.push(Source::Value(
                                                CallableValueQuery::Storage {
                                                    machine,
                                                    position,
                                                    location: DescriptorLocation {
                                                        root: backing.root,
                                                        path,
                                                    },
                                                    contract,
                                                },
                                            ));
                                        }
                                    }
                                    _ => {
                                        redirected.push(Source::Ceiling);
                                    }
                                }
                            }
                            if !stays_on_container && !redirected.is_empty() {
                                return Ok(redirected);
                            }
                        }
                    }
                    terminal_psi::StructuralTypeShape::Opaque
                    | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                    | terminal_psi::StructuralTypeShape::Reference { .. }
                    | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                    | terminal_psi::StructuralTypeShape::ByteSequence(_)
                    | terminal_psi::StructuralTypeShape::ElementView { .. }
                    | terminal_psi::StructuralTypeShape::Record { .. }
                    | terminal_psi::StructuralTypeShape::Sum { .. }
                    | terminal_psi::StructuralTypeShape::Mixed { .. }
                    | terminal_psi::StructuralTypeShape::TargetSum { .. }
                    | terminal_psi::StructuralTypeShape::AtomicCell(_)
                    | terminal_psi::StructuralTypeShape::TypeParameter => {}
                }
            }
        }
        if position == flow.entry {
            let mut places = flow
                .places
                .iter()
                .filter(|place| place.place == location.root);
            let place = places.next().ok_or("callable storage root is absent")?;
            if places.next().is_some() {
                return Err("callable storage root is ambiguous");
            }
            let DescriptorDefinition::Parameter { position, .. } = place.definition else {
                return Err("callable storage has no initialized incoming value");
            };
            let path = location
                .path
                .into_iter()
                .map(|segment| match segment {
                    DescriptorPathSegment::RuntimeIndex { .. } => DescriptorPathSegment::AnyElement,
                    other => other,
                })
                .collect();
            return Ok(vec![Source::Input(CallableFormalInput {
                machine,
                parameter: CallableParameter::Structural { position, path },
                contract,
            })]);
        }
        // The existing version proof is a fast path for a single definition
        // that reaches every incoming path. Branch-dependent definitions fall
        // through to the general reaching-definition equations below.
        let body = self.body(machine)?;
        let package = &body.package_sites;
        if !unresolved_address
            && !has_element_wildcard
            && let Some(sources) = crate::descriptor_results::unchanged_stored_projection_sources_in(
                self.structural_types,
                self.graph,
                &mut *analysis,
                machine,
                position,
                &location,
                |producer| {
                    flow.scalar_payload_writes
                        .get(&producer)
                        .into_iter()
                        .flatten()
                        .filter_map(|(written, term)| match term {
                            ScalarTerm::Value {
                                id,
                                scalar_type: ScalarType::Callable(actual),
                            } if *actual == contract
                                || package.admits_write(producer, written, contract, *actual)
                                || self.catalog.structural_widens_from(contract, *actual) =>
                            {
                                Some((written.clone(), (*id, *actual)))
                            }
                            _ => None,
                        })
                        .collect()
                },
            )
            && let [(value, actual)] = sources.as_slice()
        {
            return Ok(vec![Source::Value(
                self.scalar_query(machine, *value, *actual)?,
            )]);
        }
        let reach = crate::descriptors::descriptor_results::payload_reachability::predecessors(
            flow, position,
        )
        .ok_or("callable storage query has unresolved incoming flow")?;
        let mut result = Vec::new();
        let mut incoming_edges: Vec<(
            usize,
            DescriptorPosition,
            Option<&crate::descriptor_lifetimes::DescriptorFlowEdge>,
        )> = Vec::new();
        for (producer, step) in &flow.flow {
            incoming_edges.clear();
            match step.flow_successors() {
                crate::descriptor_lifetimes::FlowSuccessors::Fallthrough(target) => {
                    if target == position && reach.includes_edge(*producer, 0) {
                        incoming_edges.push((0, target, None));
                    }
                }
                crate::descriptor_lifetimes::FlowSuccessors::Edges(edges) => {
                    for (ordinal, edge) in edges.iter().enumerate() {
                        if edge.target == position && reach.includes_edge(*producer, ordinal) {
                            incoming_edges.push((ordinal, edge.target, Some(edge)));
                        }
                    }
                }
            }
            for &(_, _, maybe_edge) in &incoming_edges {
                let mut arrival = location.clone();
                let mut replaced = false;
                let mut matched_binding = false;
                if let Some(edge) = maybe_edge {
                    for binding in &edge.bindings {
                        if binding.parameter.contains(&arrival) {
                            matched_binding = true;
                            let Some((actual, formal)) = binding.locations() else {
                                result.push(Source::Ceiling);
                                replaced = true;
                                break;
                            };
                            arrival = arrival
                                .transported(formal, actual)
                                .ok_or("callable storage arrival lost its exact projection")?;
                            break;
                        }
                    }
                    if replaced {
                        continue;
                    }
                    if !matched_binding
                        && edge
                            .parameters
                            .iter()
                            .any(|formal| formal.contains(&location))
                    {
                        return Err("callable storage arrival has no exact actual binding");
                    }
                }
                let overlaps = |other: &DescriptorLocation| other.overlaps(&arrival);
                let mut overlapping = flow
                    .scalar_payload_writes
                    .get(producer)
                    .into_iter()
                    .flatten()
                    .filter(|(written, _)| overlaps(written));
                if let Some(first_write) = overlapping.next() {
                    if overlapping.next().is_some() || first_write.0 != arrival {
                        result.push(Source::Ceiling);
                        continue;
                    }
                    let ScalarTerm::Value { id, scalar_type } = &first_write.1 else {
                        return Err("callable storage write is not a code value");
                    };
                    let ScalarType::Callable(actual) = *scalar_type else {
                        return Err("callable storage write changes its exact contract");
                    };
                    if actual != contract
                        && !package.admits_write(*producer, &arrival, contract, actual)
                        && !self.catalog.structural_widens_from(contract, actual)
                    {
                        return Err("callable storage write changes its exact contract");
                    }
                    result.push(Source::Value(self.scalar_query(machine, *id, actual)?));
                    continue;
                }
                if unresolved_address
                    && flow
                        .scalar_payload_writes
                        .get(producer)
                        .is_some_and(|writes| !writes.is_empty())
                {
                    result.push(Source::Ceiling);
                    continue;
                }
                if body.structural_result(*producer) == Some(arrival.root)
                    && body.has_primary_invocation(*producer)
                {
                    result.push(Source::Invocation(
                        self.bound(body.primary_invocation(*producer)?)?
                            .into_owned(),
                        CallOutput::Result(Some(arrival.clone())),
                    ));
                    continue;
                }
                let before_copies = result.len();
                for (source, destination) in &step.derivations {
                    if !destination.contains(&arrival) {
                        continue;
                    }
                    let Some(transported) = arrival.transported(destination, source) else {
                        continue;
                    };
                    let Some(&root) = flow.place_types.get(&transported.root) else {
                        continue;
                    };
                    if Self::callable_storage_contract(
                        self.structural_types,
                        self.type_index,
                        root,
                        &transported.path,
                    )
                    .is_some()
                    {
                        result.push(Source::Value(CallableValueQuery::Storage {
                            machine,
                            position: *producer,
                            location: transported,
                            contract,
                        }));
                    }
                }
                if result.len() > before_copies {
                    continue;
                }
                let invalidated = flow.unresolved_contents_writes.contains(producer)
                    || step.definitions.iter().any(overlaps)
                    || !body.unexposed_inputs.preserves(*producer, &arrival)
                        && flow.payload_invalidations.get(producer).into_iter().flatten().any(|query| {
                        !query.as_ref().and_then(|query| analysis.payload_targets(machine, *producer, query))
                            .is_some_and(|targets| targets.iter().all(|target| match target {
                                crate::descriptor_results::DescriptorPayloadTarget::Storage {
                                    location,
                                    completed: None,
                                } => !overlaps(location),
                                // A completed constructor is an immutable
                                // captured value, not current writable storage.
                                // An unresolved write to it supplies no fact
                                // that the stored code survived unchanged.
                                crate::descriptor_results::DescriptorPayloadTarget::Storage {
                                    completed: Some(_), ..
                                } => false,
                                crate::descriptor_results::DescriptorPayloadTarget::Incoming(_) => false,
                            }))
                    });
                result.push(if invalidated {
                    if unresolved_address {
                        Source::Ceiling
                    } else {
                        self.written_argument(&mut *analysis, machine, *producer, &arrival)
                            .unwrap_or(Source::Ceiling)
                    }
                } else {
                    Source::Value(CallableValueQuery::Storage {
                        machine,
                        position: *producer,
                        location: arrival,
                        contract,
                    })
                });
            }
        }
        if result.is_empty() {
            return Err("callable storage read has no feasible initialized source");
        }
        Ok(result)
    }

    pub(super) fn result_queries(
        &self,
        machine: MachineId,
        projection: &Option<DescriptorLocation>,
        contract: CallableContractId,
    ) -> CallableValueResult<Vec<CallableValueQuery>> {
        let body = self.body(machine)?;
        match projection {
            None if body.scalar_result != Some(ScalarType::Callable(contract)) => {
                return Err("callable result query changes the selected result contract");
            }
            Some(_) if body.structural_result.is_none() => {
                return Err("callable result projection has no selected structural result");
            }
            Some(_) | None => {}
        }
        let result = match projection {
            None => body
                .scalar_returns
                .iter()
                .map(|value| self.scalar_query(machine, *value, contract))
                .collect::<CallableValueResult<Vec<_>>>()?,
            Some(location) => {
                let flow = self.flow(machine)?;
                body.structural_returns
                    .iter()
                    .map(|(position, root)| {
                        if flow.place_types.get(root).copied() != body.structural_result {
                            return Err(
                                "callable structural return changes its selected result type",
                            );
                        }
                        Ok(CallableValueQuery::Storage {
                            machine,
                            position: *position,
                            location: DescriptorLocation {
                                root: *root,
                                path: location.path.clone(),
                            },
                            contract,
                        })
                    })
                    .collect::<CallableValueResult<Vec<_>>>()?
            }
        };
        if result.is_empty() {
            return Err("callable result has no normal return source");
        }
        Ok(result)
    }
}
