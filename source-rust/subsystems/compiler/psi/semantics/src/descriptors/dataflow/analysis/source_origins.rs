// Queries symbolic and flattened descriptor source origins, unchanged incoming-storage proofs, and call/input origin substitution.

use super::*;

impl<'a> DescriptorAnalysis<'a> {
    pub fn source_origins(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<Vec<DescriptorCallOrigin>> {
        let origins = self.symbolic_source_origins(identity, position, location)?;
        let machine = self.dataflow.machine(identity)?;
        origins
            .into_iter()
            .map(|origin| self.dataflow.flatten(machine, origin))
            .collect()
    }

    /// Read the length of a view sourced from a fixed byte array. Only the
    /// original machine can resolve live endpoint IDs in its captured window.
    pub fn fixed_byte_view_extent(
        &self,
        identity: MachineId,
        origin: &DescriptorSourceOrigin,
    ) -> Option<u64> {
        let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument { source, projection }) =
            origin
        else {
            return None;
        };
        let machine = self.dataflow.machine(identity)?;
        let root_type = *machine.place_types.get(source)?;
        machine
            .export_input_projection(projection, Some((self.dataflow.types, root_type)))
            .fixed_byte_view_extent(self.dataflow.types, root_type)
    }

    pub(crate) fn prepare_backing_state<'s>(
        &'s mut self,
        identity: MachineId,
    ) -> Option<BackingSession<'s, 'a>> {
        self.dataflow.prepare_states(identity)?;
        let machine = self.dataflow.machine(identity)?;
        let prepared = self.dataflow.snapshots.get(&identity)?.ready()?;
        Some(BackingSession {
            analysis: self,
            machine,
            prepared,
        })
    }

    pub fn symbolic_source_origins(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        self.symbolic_read_at(identity, position, |dataflow, machine, state| {
            dataflow.read(machine, state, location)
        })
    }

    /// A byte view can be selected from a field or an indexed collection of
    /// views. Read the selected value before the operation changes the program.
    pub(crate) fn symbolic_contents_origins(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        if let Some(location) = query.exact_location() {
            return self.symbolic_source_origins(identity, position, &location);
        }
        self.symbolic_read_at(identity, position, |dataflow, machine, state| {
            dataflow.read_contents(machine, state, query)
        })
    }

    fn symbolic_read_at(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        read: impl FnOnce(
            &DescriptorDataflow<'_>,
            &DescriptorMachine,
            &State,
        ) -> super::super::engine::Value,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        self.dataflow.prepare_states(identity)?;
        let machine = self.dataflow.machine(identity)?;
        let state = self
            .dataflow
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        self.dataflow
            .symbolic(machine, read(&self.dataflow, machine, state)?)
    }

    /// The address of a reference inside a borrowed slice is distinct from
    /// the pointer stored there. Recover its input loan only when the checked
    /// capture selects a single element and the input value still reaches
    /// this observation on every path.
    pub(crate) fn unchanged_selected_input_reference(
        &mut self,
        machine: &TerminalMachine,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<DescriptorCallOrigin> {
        if self.dataflow.slot_kind != DescriptorSlotKind::BorrowedStorage {
            return None;
        }
        let types = self.dataflow.types;
        let graph = self.dataflow.machine(machine.id)?;
        let (current, access) = {
            let indexed: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_> =
                &self.dataflow.type_index;
            let current = indexed.descriptor_location_type(
                machine.structural_place_type(location.root)?,
                &location.path,
            )?;
            let StructuralTypeShape::Reference { access, .. } = indexed.find(current)?.shape else {
                return None;
            };
            (current, access)
        };
        if !matches!(
            access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        ) {
            return None;
        }
        let origin = self.storage_projection(machine.id, position, location)?;
        let DescriptorCallOrigin::Argument { source, projection } = &origin else {
            return None;
        };
        let parameter = exactly_one(machine.structural_parameters.iter(), |parameter| {
            parameter.place == *source
        })?;
        if !matches!(
            parameter.access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        ) {
            return None;
        }
        let indexed: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_> =
            &self.dataflow.type_index;
        let StructuralTypeShape::ElementView { .. } =
            indexed.find(parameter.structural_type)?.shape
        else {
            return None;
        };
        let path = projection.captured_storage_path()?;
        let [StructuralPathSegment::RuntimeIndex { .. }, ..] = path.as_slice() else {
            return None;
        };
        if !crate::reference_source_projection_accessible(
            indexed,
            parameter.structural_type,
            parameter.multiplicity,
            parameter.access,
            &path,
            access,
        ) {
            return None;
        }
        let query = crate::descriptor_results::descriptor_contents_query_with_indexed(
            indexed,
            *source,
            parameter.structural_type,
            &path,
            None,
            |id| {
                let scalar = machine
                    .parameters
                    .iter()
                    .find(|parameter| parameter.id == id)?;
                Some(semantic_vocabulary::ScalarTerm::Value {
                    id,
                    scalar_type: scalar.scalar_type,
                })
            },
        )?;
        if !query.is_symbolic_location()
            || query.selected_type_indexed(indexed, parameter.structural_type)? != Some(current)
            || query
                .inline_layout_indexed(indexed, parameter.structural_type)?
                .tail_start
                != 1
        {
            return None;
        }
        let targets = self.payload_targets(machine.id, position, &query)?;
        let [DescriptorPayloadTarget::Incoming(incoming)] = targets.as_slice() else {
            return None;
        };
        if *incoming != query && *incoming != query.without_selectors() {
            return None;
        }
        let flow = self.storage_queries.incoming(graph)?;
        crate::descriptor_results::payload_versions::require_unchanged_entry_storage_with_incoming(
            types,
            self.dataflow.machines,
            self,
            machine.id,
            position,
            &DescriptorPayloadTarget::Incoming(query),
            &flow,
        )
        .ok()?;
        Some(origin)
    }

    /// Recover incoming contents only when their entry version still
    /// reaches this exact observation on every path. Descriptor custody
    /// alone does not establish that the borrowed bytes are unchanged.
    pub(crate) fn unchanged_incoming_source_origins(
        &mut self,
        types: &[StructuralTypeDeclaration],
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        if !std::ptr::eq(types, self.dataflow.types)
            || self.dataflow.slot_kind != DescriptorSlotKind::BorrowedStorage
        {
            return None;
        }
        let machine = self.dataflow.machine(identity)?;
        if let Some(stored) = self
            .storage_queries
            .incoming_at(machine, position)?
            .get(location)
        {
            return stored.clone();
        }
        let result = (|| {
            let origins = self.symbolic_source_origins(identity, position, location)?;
            if origins.is_empty() {
                return None;
            }
            let mut incoming = None;
            for origin in &origins {
                let query = match origin {
                    DescriptorSourceOrigin::IncomingSlot(slot) => {
                        DescriptorContentsQuery::from_location(slot)
                    }
                    DescriptorSourceOrigin::IncomingContents { query, .. } => query.clone(),
                    // A view parameter already is the descriptor value;
                    // reference parameters instead carry IncomingSlot.
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        source,
                        ..
                    }) => {
                        let DescriptorDefinition::Parameter {
                            structural_type,
                            access: StructuralAccess::SharedBorrow,
                            ..
                        } = machine.place_definition(*source)?
                        else {
                            return None;
                        };
                        if !self
                            .dataflow
                            .type_index
                            .find(*structural_type)?
                            .shape
                            .is_shared_readable_byte_view()
                        {
                            return None;
                        }
                        DescriptorContentsQuery::from_location(&DescriptorLocation::whole(*source))
                    }
                    _ => return None,
                };
                let flow = match &incoming {
                    Some(flow) => flow,
                    None => incoming.insert(self.storage_queries.incoming(machine)?),
                };
                crate::descriptor_results::payload_versions::require_unchanged_entry_storage_with_incoming(
                    self.dataflow.types,
                    self.dataflow.machines,
                    self,
                    identity,
                    position,
                    &DescriptorPayloadTarget::Incoming(query),
                    flow,
                )
                .ok()?;
            }
            Some(origins)
        })();
        self.storage_queries
            .incoming_at(machine, position)?
            .insert(location.clone(), result.clone());
        result
    }

    /// Preserve the failing stage when an operation requires an exact
    /// origin. Optional discovery queries can still use the Option API.
    pub fn try_symbolic_source_origins(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Result<Vec<DescriptorSourceOrigin>, DescriptorReadError> {
        self.try_symbolic_read_at(
            identity,
            position,
            || format!("view loan in {identity:?} at {position:?}, descriptor {location:?}"),
            |dataflow, machine, state| dataflow.read(machine, state, location),
        )
    }

    /// Preserve the failing stage for a descriptor query that may step
    /// through an indexed collection element before reaching its descriptor.
    pub fn try_symbolic_contents_origins(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
    ) -> Result<Vec<DescriptorSourceOrigin>, DescriptorReadError> {
        if let Some(location) = query.exact_location() {
            return self.try_symbolic_source_origins(identity, position, &location);
        }
        self.try_symbolic_read_at(
            identity,
            position,
            || format!("view loan in {identity:?} at {position:?}, query {query:?}"),
            |dataflow, machine, state| dataflow.read_contents(machine, state, query),
        )
    }

    fn try_symbolic_read_at(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        context: impl Fn() -> String,
        read: impl FnOnce(
            &DescriptorDataflow<'_>,
            &DescriptorMachine,
            &State,
        ) -> super::super::engine::Value,
    ) -> Result<Vec<DescriptorSourceOrigin>, DescriptorReadError> {
        let unavailable = |reason: &str| {
            DescriptorReadError::Unavailable(format!("{}: {reason}", context()).into())
        };
        self.dataflow
            .prepare_states(identity)
            .ok_or_else(|| unavailable("descriptor snapshots cannot be reconstructed"))?;
        let machine = self
            .dataflow
            .machine(identity)
            .ok_or_else(|| unavailable("descriptor machine is absent"))?;
        let prepared = self
            .dataflow
            .snapshots
            .get(&identity)
            .and_then(|entry| entry.ready())
            .ok_or_else(|| unavailable("descriptor snapshots are absent"))?;
        let state = prepared
            .state_at(&position)
            .ok_or_else(|| unavailable("the query point is unreachable"))?;
        let value = read(&self.dataflow, machine, state);
        let missing_value = value.is_none();
        if let Some(value) = value
            && let Some(origins) = self.dataflow.symbolic(machine, value)
        {
            return Ok(origins);
        }
        if missing_value {
            Err(DescriptorReadError::Unestablished(
                format!(
                    "{}: the descriptor has no established value at this point",
                    context()
                )
                .into(),
            ))
        } else {
            Err(unavailable(
                "the descriptor's original borrow cannot be represented",
            ))
        }
    }

    #[cfg(test)]
    pub(crate) fn substitute_call_source(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        origin: &DescriptorSourceOrigin,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        let owner = self
            .dataflow
            .machine(identity)?
            .direct_call(position)?
            .owner;
        self.substitute_call_source_at(identity, position, owner, origin)
    }

    pub fn substitute_call_source_at(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
        origin: &DescriptorSourceOrigin,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        self.substitute_call_source_with_target(identity, position, owner, origin, false)
    }

    pub(super) fn substitute_call_source_with_target(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
        origin: &DescriptorSourceOrigin,
        stored_effects: bool,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        let machine = self.dataflow.machine(identity)?;
        let call = machine.invocation(position, owner)?;
        let callee = self.dataflow.machine(if stored_effects {
            call.stored_effects_callee()?
        } else {
            call.callee()?
        })?;
        let exported = self.export_source_origin(callee, origin)?;
        self.dataflow.prepare_states(identity)?;
        let state = self.dataflow.invocation_state(identity, position, owner)?;
        self.dataflow.symbolic(
            machine,
            self.dataflow.substitute(machine, state, call, &exported)?,
        )
    }

    pub fn substitute_input_source(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        callee: MachineId,
        actuals: DescriptorActualInputs<'_>,
        origin: &DescriptorSourceOrigin,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        if actuals.arguments.len() != actuals.argument_contents.len() {
            return None;
        }
        let machine = self.dataflow.machine(identity)?;
        let callee = self.dataflow.machine(callee)?;
        let parameter_count = callee
            .places
            .iter()
            .filter(|row| matches!(row.definition, DescriptorDefinition::Parameter { .. }))
            .count();
        if actuals.arguments.len() != parameter_count {
            return None;
        }
        let exported = self.export_source_origin(callee, origin)?;
        self.dataflow.prepare_states(identity)?;
        let state = self
            .dataflow
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        self.dataflow.symbolic(
            machine,
            self.dataflow
                .substitute_actuals(machine, state, actuals, &exported)?,
        )
    }

    fn export_source_origin(
        &self,
        callee: &DescriptorMachine,
        origin: &DescriptorSourceOrigin,
    ) -> Option<DescriptorStoredOrigin> {
        Some(match origin {
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Invocation {
                carrier_type,
                projection,
            }) => DescriptorStoredOrigin::Invocation {
                carrier_type: *carrier_type,
                projection: projection.clone(),
            },
            DescriptorSourceOrigin::OwnerBacking(_) | DescriptorSourceOrigin::Provider(_) => self
                .dataflow
                .exported(callee, &DescriptorDataflow::source_origin(origin)?)?,
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::AccessFormation {
                machine,
                operation,
                place,
                carrier,
                projection,
            }) => DescriptorStoredOrigin::AccessFormation {
                machine: *machine,
                operation: *operation,
                place: *place,
                carrier: *carrier,
                projection: projection.clone(),
            },
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::NativeAddress {
                opaque,
                exact_parameters,
                parameters,
                machine,
                operation,
                place,
                carrier,
                projection,
            }) => DescriptorStoredOrigin::NativeAddress {
                opaque: *opaque,
                exact_parameters: *exact_parameters,
                parameters: parameters.clone(),
                machine: *machine,
                operation: *operation,
                place: *place,
                carrier: *carrier,
                projection: projection.clone(),
            },
            DescriptorSourceOrigin::IncomingSlot(location) => {
                let (position, _, ty) = self.dataflow.parameter(callee, location.root)?;
                let template = self
                    .dataflow
                    .slot_kind
                    .inventory_template_indexed(&self.dataflow.type_index, ty)?;
                if !template.unknown_contents.is_empty()
                    || !template.slots.iter().any(|path| path == &location.path)
                {
                    return None;
                }
                DescriptorStoredOrigin::IncomingSlot {
                    position,
                    path: location.path.clone(),
                }
            }
            DescriptorSourceOrigin::IncomingContents { query, projection } => {
                let (position, _, root_type) = self.dataflow.parameter(callee, query.root)?;
                let tip = query.selected_type_indexed(&self.dataflow.type_index, root_type)?;
                DescriptorStoredOrigin::IncomingContents {
                    position,
                    steps: query.steps.clone(),
                    projection: callee.export_input_projection(
                        projection,
                        tip.map(|ty| (self.dataflow.types, ty)),
                    ),
                }
            }
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                source,
                projection,
            }) => {
                let (position, _, structural_type) = self.dataflow.parameter(callee, *source)?;
                DescriptorStoredOrigin::Parameter {
                    position,
                    projection: callee.export_input_projection(
                        projection,
                        Some((self.dataflow.types, structural_type)),
                    ),
                }
            }
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty) => {
                DescriptorStoredOrigin::Empty
            }
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal { machine, place }) => {
                DescriptorStoredOrigin::Literal {
                    machine: *machine,
                    place: *place,
                }
            }
        })
    }
}

/// Machine-scoped session for `reference_backing_uses` that prepares descriptor
/// snapshots once per machine and reuses caller-owned path/origin scratch buffers
/// across every `(position, input, slot)` query without repeated snapshot lookups,
/// `DescriptorReadDepth::at` rebuilds, or per-slot `Vec` allocations.
pub(crate) struct BackingSession<'a, 'b> {
    analysis: &'a DescriptorAnalysis<'b>,
    machine: &'a DescriptorMachine,
    prepared: &'a super::super::engine::PreparedStates,
}

impl<'a, 'b> BackingSession<'a, 'b> {
    pub(crate) fn state_at(&self, position: DescriptorPosition) -> Option<BackingState<'a, 'b>> {
        let state = self.prepared.state_at(&position)?;
        let depth = DescriptorReadDepth::at(self.machine, state, None);
        Some(BackingState {
            analysis: self.analysis,
            machine: self.machine,
            state,
            depth,
        })
    }
}

pub(crate) struct BackingState<'a, 'b> {
    analysis: &'a DescriptorAnalysis<'b>,
    machine: &'a DescriptorMachine,
    state: &'a State,
    depth: DescriptorReadDepth<'a>,
}

impl<'a, 'b> BackingState<'a, 'b> {
    pub(crate) fn case_is_impossible(
        &self,
        root: PlaceId,
        subject_path: &[DescriptorPathSegment],
        case: semantic_vocabulary::StructuralCaseId,
        subject_buf: &mut Vec<DescriptorPathSegment>,
    ) -> bool {
        subject_buf.clear();
        subject_buf.extend_from_slice(subject_path);
        let path = std::mem::take(subject_buf);
        let predicate = crate::descriptor_results::DescriptorCasePredicate {
            subject: DescriptorLocation { root, path }.into(),
            case,
        };
        let impossible = super::case_flow::membership(
            &self.analysis.dataflow,
            self.machine,
            self.state,
            &predicate,
        ) == FlowFeasibility::ProvedImpossible;
        match predicate.subject {
            crate::descriptor_lifetimes::DescriptorFlowSource::Location(exact) => {
                *subject_buf = exact.path;
            }
            crate::descriptor_lifetimes::DescriptorFlowSource::Contents(_)
            | crate::descriptor_lifetimes::DescriptorFlowSource::Unavailable(_) => {}
        }
        impossible
    }

    /// Appends backing root places for `slot` at this snapshot without
    /// allocating per-slot `Vec<DescriptorSourceOrigin>`. Returns `Ok(true)` if
    /// resolved via symbolic origins or direct referent location, `Ok(false)` if
    /// caller must fall back to `captured_storage_family`, or `Err(())` if a
    /// resolved referent root is outside `machine.place_types`.
    pub(crate) fn collect_slot_roots(
        &self,
        graph_id: MachineId,
        local_formations: &[(semantic_vocabulary::OperationId, PlaceId)],
        slot_buf: &mut DescriptorLocation,
        origins_buf: &mut Vec<DescriptorSourceOrigin>,
        position_roots: &mut Vec<PlaceId>,
    ) -> Result<bool, ()> {
        let dataflow = &self.analysis.dataflow;
        if let Some(raw_origins) =
            dataflow.read_with_depth(self.machine, self.state, slot_buf, &self.depth)
        {
            origins_buf.clear();
            let mut all_symbolic = true;
            for origin in raw_origins {
                match dataflow.symbolic_origin_pub(self.machine, origin) {
                    Some(symbolic) => origins_buf.push(symbolic),
                    None => {
                        all_symbolic = false;
                        break;
                    }
                }
            }
            if all_symbolic {
                while let Some(origin) = origins_buf.pop() {
                    match origin {
                        DescriptorSourceOrigin::Provider(provider) => {
                            origins_buf.extend(
                                provider
                                    .lifetime_dependencies
                                    .into_iter()
                                    .map(|debt| debt.origin),
                            );
                        }
                        DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                            source,
                            ..
                        }) => position_roots.push(source),
                        DescriptorSourceOrigin::OwnerBacking(held) => {
                            origins_buf.push(std::sync::Arc::unwrap_or_clone(held.owner));
                        }
                        DescriptorSourceOrigin::IncomingSlot(source) => {
                            position_roots.push(source.root);
                        }
                        DescriptorSourceOrigin::IncomingContents { query, .. } => {
                            position_roots.push(query.root);
                        }
                        DescriptorSourceOrigin::Backing(
                            DescriptorCallOrigin::AccessFormation {
                                machine,
                                operation,
                                place,
                                ..
                            },
                        ) if machine == graph_id => {
                            position_roots.push(place);
                            if let Ok(pos) = local_formations
                                .binary_search_by_key(&operation, |(op_id, _)| *op_id)
                            {
                                position_roots.push(local_formations[pos].1);
                            }
                        }
                        DescriptorSourceOrigin::Backing(_) => {}
                    }
                }
                return Ok(true);
            }
        }
        slot_buf.path.push(DescriptorPathSegment::Referent);
        let resolved = dataflow
            .resolve_storage_with_depth(self.machine, self.state, slot_buf, &self.depth)
            .and_then(|res| res.into_local_coordinate());
        if let Some(source) = resolved {
            slot_buf.path.pop();
            if !self.machine.place_types.contains_key(&source.root) {
                return Err(());
            }
            position_roots.push(source.root);
            return Ok(true);
        }
        Ok(false)
    }
}
