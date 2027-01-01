// Executes per-operation ownership transitions (moves, stores, decompositions,
// releases) and builds reverse-order residual, component, and join-equalization
// cleanup actions.

use super::*;

impl<'a> Analysis<'a> {
    #[cfg(test)]
    pub(super) fn operation(
        &mut self,
        state: &mut WorkState,
        operation: &terminal_psi::Operation,
        settled: bool,
    ) -> Result<(), Error> {
        let stable_accessor = if self.placed_transfers {
            self.module
                .and_then(|module| placed::stable_accessor(module, &operation.kind))
        } else {
            None
        };
        self.operation_with_accessor(state, operation, stable_accessor, settled)
    }

    pub(super) fn operation_with_accessor(
        &mut self,
        state: &mut WorkState,
        operation: &terminal_psi::Operation,
        stable_accessor: Option<placed::StableAccessor>,
        settled: bool,
    ) -> Result<(), Error> {
        use terminal_psi::OperationKind as Op;
        let site = Site::Operation(operation.id);
        if let Some(arguments) = operation
            .kind
            .module_invocation()
            .map(|call| call.erased_arguments)
            .or_else(|| {
                operation
                    .kind
                    .callable_invocation()
                    .map(|call| call.erased_arguments)
            })
        {
            self.erased_observations(state, arguments, site)?;
        }
        if let Op::DecomposeStructuralValue { subject } = &operation.kind {
            if operation.result != terminal_psi::OperationResult::Unit {
                return Err(Error::malformed(
                    "nominal decomposition has a non-Unit result",
                ));
            }
            let module = self.module.ok_or(Error::malformed(
                "nominal decomposition requires its exact module",
            ))?;
            let current = self
                .body
                .ok_or(Error::malformed("decomposition has no machine"))?
                .id;
            crate::nominal_cleanup::decomposition(module, current, subject).map_err(|detail| {
                match detail {
                    "nominal decomposition requires owned storage without a borrow crossing"
                    | "only an authorized consumer in the carrier's access plan may decompose it" => {
                        Error::Violation { detail, site: None }
                    }
                    "decomposition machine is absent"
                    | "decomposition subject has no exact declared type"
                    | "decomposition subject has no exact component shape"
                    | "decomposition lost its original machine declaration"
                    | "decomposition carrier declaration relation is not served" => {
                        Error::malformed(detail)
                    }
                    _ => Error::unsupported(detail),
                }
            })?;
            let root = self.root(subject.place)?.ok_or(Error::Violation {
                detail: "decomposition requires tracked owned storage",
                site: None,
            })?;
            if !root.owned || !root.affine {
                return Err(Error::Violation {
                    detail: "decomposition requires owned affine custody",
                    site: None,
                });
            }
            let path = self.canonical(subject.place, &subject.path)?;
            let affine = static_path(&path);
            if root.decomposition.requires_conservation_at(&path) {
                let machine = self
                    .body
                    .ok_or(Error::malformed("decomposition has no machine"))?;
                let entry = crate::content_transformations::partition::require_decomposition_laws(
                    module,
                    machine,
                    subject,
                    self.claim_flow.as_ref().is_some_and(|flow| flow.verifies()),
                )
                .map_err(|detail| {
                    if std::ptr::eq(
                        detail,
                        crate::content_transformations::partition::UNCONSERVED_OPENING,
                    ) {
                        Error::Violation { detail, site: None }
                    } else {
                        Error::unsupported(detail)
                    }
                })?;
                if entry
                    && self.claim_flow.is_some()
                    && !state.claims.original_content_at(machine, subject)
                {
                    return Err(Error::malformed(
                        "qualified decomposition lost its original content claim",
                    ));
                }
            }
            // Independent claims and qualifications are not a wrapper's disposition.
            // The bounded record operation serves no implicit claim settlement.
            if !self.nominal_ancestors_partitioned(state, subject.place, &affine)? {
                return Err(Error::Violation {
                    detail: "decomposition crosses an intact nominal wrapper",
                    site: None,
                });
            }
            let raw = index(subject.place.get())?;
            let region = state.regions[raw];
            if region.is_none() {
                return Err(Error::malformed("decomposition source home has ended"));
            }
            if self.regions.initializing_at(region, &affine) {
                return Err(Error::Unavailable(Unavailable {
                    site,
                    place: subject.place,
                    reason: UnavailableReason::Uninitialized,
                }));
            }
            if !self.regions.available_static(region, &path) {
                return Err(Error::Violation {
                    detail: "decomposition source is not a complete live value",
                    site: None,
                });
            }
            let partitioned = self.regions.partition(region, &affine);
            state.set_region(raw, partitioned);
        }
        if let Some(accessor) = stable_accessor
            && self.placed_operation(state, operation, accessor, settled)?
        {
            if let Some(result) = operation.result.as_structural() {
                self.establish(state, result.place, true, site)?;
            }
            return Ok(());
        }
        for argument in terminal_psi::call_structural_arguments(&operation.kind) {
            self.resident_call_argument(state, argument, site)?;
        }
        // Claims moved or stored through a reference live at its exact
        // backing, which the availability checks below resolve the same way.
        let window = match &operation.kind {
            Op::MoveStructuralField { source, path, .. }
                if self.claim_flow.is_some() && path.contains(&StructuralPathSegment::Referent) =>
            {
                self.backings(state, *source, path, site, None)?.exact()
            }
            Op::StoreStructuralField {
                destination, path, ..
            } if self.claim_flow.is_some() && path.contains(&StructuralPathSegment::Referent) => {
                if self.references.is_some() {
                    self.backings(state, *destination, path, site, None)?
                        .exact()
                } else {
                    Some((*destination, path.clone()))
                }
            }
            _ => None,
        };
        // Detect direct partial constructor-to-place stores before claim transport so
        // claim frontier verification distinguishes partial initialization from complete
        // restoration without mutating region availability early.
        let is_partial_initializer = if let Op::StoreStructuralField {
            value, destination, ..
        } = &operation.kind
            && value.place != *destination
            && state
                .regions
                .get(index(value.place.get())?)
                .copied()
                .is_some_and(|region| {
                    region.is_some() && self.regions.mode(region) == Mode::Initializing
                })
            && let Some((block, position)) = self.position
        {
            self.body
                .and_then(|_| {
                    self.body_view.direct_partial_initializer(
                        block,
                        usize::try_from(position).ok()?,
                        value,
                    )
                })
                .is_some()
        } else {
            false
        };
        if let Some(flow) = &mut self.claim_flow {
            let body = self.body;
            let body_view = self.body_view;
            let module = self.module;
            let position = self.position;
            let successor = self.successor;
            let block = position.map(|(block, _)| block);
            let index_relations = &mut self.index_relations;
            let references = &mut self.references;
            let type_index = self.type_index;
            let roots = &self.roots;
            flow.operation_with_indices(
                &mut state.claims,
                operation,
                type_index,
                roots,
                window.as_ref(),
                is_partial_initializer,
                settled,
                |selector| {
                    let (Some(body), Some(block)) = (body, block) else {
                        return None;
                    };
                    let relations = index_relations.get_or_insert_with(|| {
                        IndexRelations::with_module_body(body, body_view, module)
                    });
                    relations.fixed_value(block, selector)
                },
                |argument| {
                    let (Some(body), Some(at), Some(references)) =
                        (body, position, references.as_mut())
                    else {
                        return None;
                    };
                    let root_type = body.structural_place_type(argument.place)?;
                    let subject = type_index.descriptor_location(
                        argument.place,
                        root_type,
                        &argument.path,
                        None,
                    )?;
                    references.established_case(body.id, at, successor, &subject)
                },
            )?;
        }
        if matches!(operation.kind, Op::DecomposeStructuralValue { .. }) {
            return Ok(());
        }
        for argument in terminal_psi::call_structural_arguments(&operation.kind) {
            self.restore_reference_leaves(
                state,
                argument.place,
                &argument.path,
                site,
                ReferenceExit::Handed,
            )?;
        }
        // A direct constructor-to-place store moves the partial initialization
        // into that destination. Every other transfer consumes an established value.
        let partial_source = if is_partial_initializer
            && let Op::StoreStructuralField { value, .. } = &operation.kind
        {
            let raw = index(value.place.get())?;
            state.take_region(raw)
        } else {
            RegionHandle::NONE
        };
        if let Op::StructuralLeafCopy { source, path } = &operation.kind
            && let Some(root) = self.root(*source)?
            && crate::canonical_static_projection(self.type_index, root.structural_type, path)
                .is_some_and(|(_, declaration)| !declaration.is_copyable())
        {
            return Err(Error::malformed("a leaf copy duplicates an affine region"));
        }
        match &operation.kind {
            Op::MoveStructuralField {
                source,
                path,
                field,
            } => {
                if path.contains(&StructuralPathSegment::Referent) {
                    let declared = self
                        .body
                        .and_then(|body| body.structural_place_type(*source))
                        .ok_or(Error::malformed(
                            "a borrowed extraction has no reference carrier type",
                        ))?;
                    for (position, segment) in path.iter().enumerate() {
                        if *segment == StructuralPathSegment::Referent
                            && !crate::runtime_structural_path_tip(
                                self.type_index,
                                declared,
                                &path[..position],
                            )
                            .is_some_and(|row| {
                                matches!(
                                    row.shape,
                                    terminal_psi::StructuralTypeShape::Reference {
                                        access: StructuralAccess::MutableBorrow,
                                        ..
                                    }
                                )
                            })
                        {
                            return Err(Error::malformed(
                                "a borrowed extraction crosses a nonexclusive reference",
                            ));
                        }
                    }
                }
                // The extracted value transfers its own custody. Its original
                // exclusive loan retains the same storage for handback, so an
                // empty path is a vacancy, not an ended owned home.
                let (source, path) = self.backing(state, *source, path, site)?;
                let root = self.root(source)?.ok_or(Error::unsupported(
                    "a borrowed move requires tracked storage contents",
                ))?;
                if !root.owned && !root.exclusive {
                    return Err(Error::Violation {
                        detail: "a borrowed move requires its incoming mutable loan",
                        site: None,
                    });
                }
                let root_owned = root.owned;
                let declared = root.structural_type;
                if root_owned {
                    let terminal_psi::OperationKind::MoveStructuralField {
                        path: carrier_path,
                        field,
                        ..
                    } = &operation.kind
                    else {
                        unreachable!()
                    };
                    if !carrier_path.contains(&StructuralPathSegment::Referent) {
                        return Err(Error::malformed(
                            "an owned storage window requires an exclusive reference crossing",
                        ));
                    }
                    if !crate::structural_window_selects_child(carrier_path, *field) {
                        self.verify_whole_referent_extraction(
                            source,
                            &path,
                            operation.result.as_structural(),
                        )?;
                    }
                }
                let mut selected = self.affine_path(source, &path)?;
                if let Some(field) = field {
                    selected.push(AffineSegment::Static(Segment::Field(*field)));
                }
                let selected_type = affine_path_tip(self.type_index, declared, &selected)
                    .ok_or(Error::malformed("a borrowed move has no selected type"))?;
                if operation
                    .result
                    .as_structural()
                    .map(|result| result.structural_type)
                    != Some(selected_type.id)
                {
                    return Err(Error::malformed(
                        "a borrowed move changes its selected type",
                    ));
                }
                if !self.nominal_ancestors_partitioned(state, source, &selected)? {
                    return Err(Error::Violation {
                        detail: "projected owned transfer crosses an intact nominal wrapper",
                        site: None,
                    });
                }
                self.read(state, source, &selected, site)?;
                // The value leaves, but the authenticated reference still
                // owns access to this allocated home until repair and release.
                // Mark whole-owner extraction with `WHOLE_WINDOW_VACANT` so
                // retiring, returning, or joining before repair fails closed.
                if root_owned && selected.is_empty() {
                    let raw = index(source.get())?;
                    let region = state.regions[raw];
                    if region.is_some() {
                        if self.regions.contains_partition_static(region, &[]) {
                            return Err(Error::Violation {
                                detail: "a storage extraction cannot vacate an ended nominal wrapper",
                                site: None,
                            });
                        }
                        state.set_region(raw, RegionHandle::WHOLE_WINDOW_VACANT);
                    }
                } else {
                    self.vacate_contents(state, source, &selected)?;
                }
            }
            Op::ScalarStructuralField {
                source,
                path,
                field,
            } => {
                let mut path = static_path(path);
                path.push(AffineSegment::Static(Segment::Field(*field)));
                self.read(state, *source, &path, site)?;
            }
            Op::StructuralByteSequenceFieldRead {
                source,
                path,
                field,
                ..
            }
            | Op::StructuralByteSequenceFieldLength {
                source,
                path,
                field,
            }
            | Op::StructuralByteSequenceFieldByteStore {
                destination: source,
                path,
                field,
                ..
            } => {
                if self.root(*source)?.is_some() {
                    let (path, _) = self.observed_field(*source, path, Some(*field))?;
                    self.read(state, *source, &path, site)?;
                }
            }
            // A store requires a live receiving home, not a value in its hole.
            Op::StructuralScalarFieldStore {
                destination,
                path,
                field,
                ..
            } => {
                if self.root(*destination)?.is_some() {
                    // A scalar written into an element chosen at run time
                    // needs that element's home live.
                    let (observed_path, observation) =
                        self.observed_field(*destination, path, Some(*field))?;
                    let path = self.resolve_affine_indices(&observed_path);
                    let exact = observation == super::analysis_access::Observation::Exact;
                    let destination_raw = index(destination.get())?;
                    let region = state.regions[destination_raw];
                    if region.is_none() {
                        self.read(state, *destination, &path, site)?;
                    } else {
                        let block = self.position.map(|(block, _)| block);
                        let mut rel = Self::relation_fn(
                            &mut self.index_relations,
                            self.body,
                            self.body_view,
                            self.module,
                            block,
                        );
                        if !self.regions.available_with(region, &path, &mut rel) {
                            if exact
                                && self.regions.initializing_with(region, &path, &mut rel)
                                && self
                                    .regions
                                    .selected_with(region, &path, &mut rel)
                                    .is_some_and(|field| self.regions.is_empty_vacant(field))
                            {
                                let updated = self.regions.set_with(region, &path, true, &mut rel);
                                state.set_region(destination_raw, updated);
                            } else {
                                return Err(Error::unsupported(
                                    "scalar reconstruction of a moved affine carrier",
                                ));
                            }
                        }
                    }
                }
            }
            Op::WriteOnlyPrimitiveStore {
                destination, path, ..
            } => {
                if self.root(*destination)?.is_some() {
                    let (home, exact) = self.observed(*destination, path)?;
                    // Writing an uninitialized primitive needs no old value.
                    // An indirect destination still needs its descriptor live;
                    // that requirement does not read or establish its backing.
                    if !exact {
                        self.read(state, *destination, &home, site)?;
                    }
                }
            }
            // A view retains its descriptor while an element is vacant.
            // Measuring it must still require a live, established descriptor,
            // but does not read the contents of any indexed child.
            Op::ElementViewLength { source }
                if source.path.is_empty()
                    && self.root(source.place)?.is_some_and(|root| {
                        !root.owned
                            && root.exclusive
                            && self
                                .type_index
                                .find(root.structural_type)
                                .is_some_and(|record| {
                                    matches!(record.shape, StructuralTypeShape::ElementView { .. })
                                })
                    }) =>
            {
                let live = state
                    .regions
                    .get(index(source.place.get())?)
                    .copied()
                    .is_some_and(|region| {
                        region.is_some()
                            && self.regions.mode(region) == Mode::Value
                            && self.regions.base(region)
                    });
                if !live {
                    self.read(state, source.place, &[], site)?;
                }
            }
            Op::StoreStructuralField { value, .. } => {
                if partial_source.is_none() {
                    self.argument(state, value, site, false)?;
                }
            }
            Op::StructuralByteViewFieldStore { source, .. } => {
                self.read(state, *source, &[], site)?;
            }
            kind => {
                let mut outcome = Ok(());
                kind.visit_storage_uses_with_arguments(
                    |_| true,
                    |used, _| {
                        if outcome.is_ok() {
                            outcome = self.storage_use(state, used, site);
                        }
                    },
                );
                outcome?;
            }
        }
        match &operation.kind {
            Op::EstablishByteSequenceLiteral { destination, .. } => {
                self.establish(state, *destination, true, site)?;
            }
            Op::MoveStructuralValue { source } => {
                if self.root(source.place)?.is_some_and(|root| !root.owned) {
                    return Err(Error::Violation {
                        detail: "owned extraction from borrowed storage",
                        site: None,
                    });
                }
                self.argument(state, source, site, true)?;
            }
            // An activation release consumes the claim's owned descriptor.
            Op::ReleaseActivationClaim { source, .. } => {
                if self.root(source.place)?.is_some_and(|root| !root.owned) {
                    return Err(Error::Violation {
                        detail: "activation release from borrowed storage",
                        site: None,
                    });
                }
                self.argument(state, source, site, true)?;
            }
            Op::ReleaseReference { source, path } => {
                if !self.root(*source)?.is_some_and(|root| root.owned) {
                    return Err(Error::Violation {
                        detail: "owned extraction from borrowed storage",
                        site: None,
                    });
                }
                let region = static_path(&self.canonical(*source, path)?);
                self.read(state, *source, &region, site)?;
                if !self.nominal_ancestors_partitioned(state, *source, &region)? {
                    return Err(Error::Violation {
                        detail: "reference release crosses an intact nominal wrapper",
                        site: None,
                    });
                }
                self.restore_reference_leaves(state, *source, path, site, ReferenceExit::Ended)?;
                self.vacate(state, *source, &region)?;
            }
            kind if kind.constructor_arguments().next().is_some() => {
                for argument in kind.constructor_arguments() {
                    self.stored_argument(state, argument, site)?;
                }
            }
            Op::StoreStructuralField {
                destination,
                path,
                field,
                ..
            }
            | Op::StructuralByteViewFieldStore {
                destination,
                path,
                field,
                ..
            } => {
                let declared_disposition =
                    if let Op::StoreStructuralField {
                        disposition, value, ..
                    } = &operation.kind
                    {
                        if partial_source.is_none() {
                            self.stored_argument(state, value, site)?;
                        }
                        Some(*disposition)
                    } else {
                        // Storing a shared byte view copies its descriptor.
                        None
                    };
                let backings = if self.references.is_some() {
                    self.backings(state, *destination, path, site, None)?
                } else {
                    WindowBacking::Exact((*destination, path.clone()))
                };
                // Replacing one of several occupied fields leaves the same
                // availability frontier whichever field was chosen. Filling
                // a vacancy requires knowing which field to establish.
                let unique = matches!(backings, WindowBacking::Exact(_));
                if partial_source.is_some() && !unique {
                    return Err(Error::unsupported(
                        "an incomplete literal requires an exact mutable destination",
                    ));
                }
                let whole_referent_store = matches!(
                    &operation.kind,
                    Op::StoreStructuralField { path, field, .. }
                        if path.contains(&StructuralPathSegment::Referent)
                            && !crate::structural_window_selects_child(path, *field)
                );
                let store_value = if let Op::StoreStructuralField { value, .. } = &operation.kind {
                    Some(value)
                } else {
                    None
                };
                let mut required_disposition =
                    (!unique).then_some(StructuralStoreDisposition::ReplaceDiscardable);
                for (destination, backing_path) in backings.targets() {
                    let Some(root) = self.root(*destination)? else {
                        continue;
                    };
                    let root_owned = root.owned;
                    let root_multiplicity = root.multiplicity;
                    let root_restoration = root.whole_restoration;
                    let root_type = root.structural_type;
                    let destination_raw = index(destination.get())?;
                    if root_owned
                        && let Some(value) = store_value
                        && (whole_referent_store
                            || self
                                .regions
                                .is_window_vacant(state.regions[destination_raw]))
                    {
                        self.verify_whole_referent_restoration(
                            *destination,
                            backing_path,
                            value,
                            partial_source.is_some(),
                        )?;
                    }
                    // The incoming value transfers from its exact source
                    // above. The receiving region may be an indexed element
                    // only when the entire reached array is already intact:
                    // replacing one discardable value then preserves that
                    // availability without identifying or filling a hole.
                    let (mut receiving, observation) =
                        self.observed_field(*destination, backing_path, *field)?;
                    let exact = observation == super::analysis_access::Observation::Exact;
                    if partial_source.is_some() && !exact {
                        return Err(Error::unsupported(
                            "an incomplete literal requires an exact mutable projection",
                        ));
                    }
                    // A store through a reference lands in that reference's
                    // backing, which is not this root's affine storage
                    // (structural_access.md: "the explicit `Referent` path
                    // segment crosses the borrowed boundary. Owned transfer,
                    // claims, and referent cleanup cannot cross that
                    // segment"). What this root owes is its descriptor, live
                    // at the store. The backing is established for as long
                    // as a reference to it exists (ownership.md: `@write T`
                    // "requires an existing valid `T`, not vacant construction
                    // storage"), so the store displaces a discardable value
                    // and no region of this root changes.
                    if matches!(
                        observation,
                        super::analysis_access::Observation::ThroughDescriptor
                            | super::analysis_access::Observation::RepresentationView
                    ) || (!exact && backing_path.contains(&StructuralPathSegment::Referent))
                    {
                        self.read(state, *destination, &receiving, site)?;
                        required_disposition = Some(StructuralStoreDisposition::ReplaceDiscardable);
                        continue;
                    }
                    // An inline array owns its elements, not the external
                    // storage reached through one of their views/references.
                    if !exact
                        && !crate::projection_stays_in_inline_storage(
                            self.type_index,
                            root_type,
                            backing_path,
                        )
                    {
                        return Err(Error::unsupported(
                            "indexed replacement crosses outside its intact array storage",
                        ));
                    }
                    let path = &mut receiving;
                    // A whole move ends an owned root's home (`vacate`). A
                    // later whole assignment stores into that same home, so
                    // it re-establishes it vacant and fills it, exactly as a
                    // local's `EstablishStructuralLocal` and vacant store do
                    // (structural_access.md: "Root, field, and indexed
                    // destinations do not change construction semantics").
                    if unique
                        && exact
                        && path.is_empty()
                        && root_owned
                        && state.regions[destination_raw].is_none()
                    {
                        self.establish(state, *destination, false, site)?;
                    }
                    if state.regions[destination_raw].is_none() {
                        self.read(state, *destination, path, site)?;
                    } else {
                        let resolved = self.resolve_affine_indices(path);
                        let path = resolved.as_ref();
                        let block = self.position.map(|(block, _)| block);
                        let mut rel = Self::relation_fn(
                            &mut self.index_relations,
                            self.body,
                            self.body_view,
                            self.module,
                            block,
                        );
                        let mut region = state.regions[destination_raw];
                        if region.is_some() {
                            if self.regions.contains_partition_with(region, path, &mut rel) {
                                return Err(Error::Violation {
                                    detail: "store cannot reconstruct a decomposed nominal wrapper",
                                    site: None,
                                });
                            }
                            if (!exact || !unique)
                                && !self.regions.available_with(region, path, &mut rel)
                            {
                                return Err(Error::unsupported(if unique {
                                    "runtime-indexed replacement in an incomplete affine array"
                                } else {
                                    "replacement through a choice requires every receiving field occupied"
                                }));
                            }
                            if !self.regions.base(region) && !path.is_empty() {
                                return Err(Error::Violation {
                                    detail: "projected reestablishment of an ended owner",
                                    site: None,
                                });
                            }
                            let target = classify_store(
                                self.type_index,
                                root_type,
                                &self.regions,
                                region,
                                path,
                                &mut rel,
                            )?;
                            match target {
                                StoreTarget::Occupied => {
                                    if settled {
                                        if root_owned && path.is_empty() {
                                            if root_multiplicity
                                                == terminal_psi::StructuralMultiplicity::Linear
                                            {
                                                return Err(Error::LinearReplacement(operation.id));
                                            }
                                            if root_restoration.has_content_projection() {
                                                return Err(Error::Violation {
                                                    detail: "whole-value replacement cannot discard storage carrying a conserved content projection",
                                                    site: Some(site),
                                                });
                                            }
                                        }
                                        required_disposition =
                                            Some(StructuralStoreDisposition::ReplaceDiscardable);
                                    }
                                }
                                StoreTarget::Vacant => {
                                    if settled {
                                        required_disposition =
                                            Some(StructuralStoreDisposition::Vacant);
                                    }
                                    if unique && exact {
                                        region =
                                            self.regions.set_with(region, path, true, &mut rel);
                                    }
                                }
                                StoreTarget::AmbiguousIndex => {
                                    if settled {
                                        self.plan.unavailable.push(Unavailable {
                                            site,
                                            place: *destination,
                                            reason: UnavailableReason::AmbiguousIndexStore,
                                        });
                                        required_disposition = None;
                                    }
                                }
                                StoreTarget::Partial => {
                                    if settled {
                                        return Err(Error::unsupported(
                                            "replacement of a partially moved region",
                                        ));
                                    }
                                    if unique && exact {
                                        region =
                                            self.regions.set_with(region, path, true, &mut rel);
                                    }
                                }
                            }
                            if partial_source.is_some() {
                                region = self.regions.replace_with(
                                    region,
                                    path,
                                    partial_source,
                                    &mut rel,
                                );
                            }
                            state.set_region(destination_raw, region);
                        }
                    }
                }
                if settled
                    && let (Some(disposition), Some(required)) =
                        (declared_disposition, required_disposition)
                {
                    if self.verify_stores && disposition != required {
                        return Err(Error::malformed(match required {
                            StructuralStoreDisposition::Vacant => {
                                "an occupied replacement store targets vacated affine contents"
                            }
                            StructuralStoreDisposition::ReplaceDiscardable => {
                                "a vacant store displaces established affine contents"
                            }
                        }));
                    }
                    self.plan.stores.push((operation.id, required));
                }
            }
            kind => {
                for argument in terminal_psi::call_structural_arguments(kind) {
                    self.argument(state, argument, site, true)?;
                }
            }
        }
        if let Some(result) = operation.result.as_structural() {
            self.establish(
                state,
                result.place,
                !matches!(operation.kind, Op::EstablishStructuralLocal {}),
                site,
            )?;
            if let Some((case, fields)) = operation.kind.constructor_fields() {
                for (ordinal, field) in fields.iter().enumerate().filter(|(_, field)| {
                    field.value == terminal_psi::RecordFieldValue::Uninitialized
                }) {
                    let owner = self
                        .type_index
                        .find(result.structural_type)
                        .ok_or(Error::malformed("partial literal has no declared carrier"))?;
                    let member = terminal_psi::structural_initializer_path(
                        &owner.shape,
                        case,
                        ordinal,
                        field.field,
                    )
                    .ok_or(Error::malformed(
                        "omitted field is outside its literal roster",
                    ))?;
                    let path = self.affine_path(result.place, &member)?;
                    let result_raw = index(result.place.get())?;
                    let region = state.regions[result_raw];
                    if region.is_none() {
                        return Err(Error::malformed("partial literal has no tracked storage"));
                    }
                    let updated =
                        self.regions
                            .set_with(region, &path, false, &mut static_index_relation);
                    let initialized = self.regions.set_mode_initializing(updated);
                    state.set_region(result_raw, initialized);
                }
            }
        }
        Ok(())
    }

    pub(super) fn vacant_region(
        &self,
        place: PlaceId,
        region: RegionHandle,
        path: &[Segment],
    ) -> Result<bool, Error> {
        let root = self
            .root(place)?
            .ok_or(Error::malformed("vacancy has no affine owner"))?;
        let path = static_path(path);
        vacant_region_with(
            self.type_index,
            root.structural_type,
            &self.regions,
            region,
            &path,
            &mut static_index_relation,
        )
    }

    pub(super) fn dispose_components(
        &mut self,
        place: PlaceId,
        structural_type: StructuralTypeId,
        region: RegionHandle,
        path: Vec<StructuralPathSegment>,
        action_limit: usize,
        actions: &mut Vec<TerminalAffineCleanupAction>,
    ) -> Result<(), Error> {
        if self.regions.is_empty_vacant(region) {
            return Ok(());
        }
        if self.regions.has_rebuilt_hole(region) {
            return Err(Error::unsupported(
                "component cleanup of a partially rebuilt home",
            ));
        }
        let declaration = self
            .types
            .get(index(structural_type.get())?)
            .ok_or(Error::malformed(
                "component disposition type is outside the catalog",
            ))?;
        if self.regions.is_whole(region) {
            if let Some(selection) = &declaration.nominal_cleanup {
                let Some(cleanup_machine) = selection.cleanup_machine else {
                    return Err(Error::Violation {
                        detail: "consumer-restricted value without automatic cleanup cannot be implicitly discarded",
                        site: None,
                    });
                };
                let module = self
                    .module
                    .ok_or(Error::malformed("owned cleanup requires its exact module"))?;
                let cleanup = terminal_psi::OwnedCleanupInvocation {
                    subject: StructuralArgument {
                        place,
                        path: path.into(),
                        access: StructuralAccess::Owned,
                    },
                    structural_type,
                    cleanup_machine,
                    claim_transfers: Vec::new(),
                    requirement_obligations: Vec::new(),
                };
                crate::nominal_cleanup::owned_target(
                    self.type_index.find(cleanup.structural_type).into_iter(),
                    module.machines.iter(),
                    &cleanup,
                )
                .map_err(Error::malformed)?;
                if actions.len() >= action_limit {
                    return Err(Error::malformed(
                        "component cleanup exceeds its supplied action bound",
                    ));
                }
                actions.push(TerminalAffineCleanupAction::InvokeOwned(cleanup));
                return Ok(());
            }
            let disposable_parameter =
                matches!(declaration.shape, StructuralTypeShape::TypeParameter)
                    && declaration.multiplicity != terminal_psi::StructuralMultiplicity::Linear;
            if disposable_parameter
                || (declaration.no_code_affine_cleanup && declaration.descriptor_cleanup)
            {
                if actions.len() >= action_limit {
                    return Err(Error::malformed(
                        "component cleanup exceeds its supplied action bound",
                    ));
                }
                actions.push(if path.is_empty() {
                    TerminalAffineCleanupAction::DiscardRoot(place)
                } else {
                    TerminalAffineCleanupAction::DiscardResidual(
                        terminal_psi::StructuralAffineDiscard {
                            place,
                            path,
                            structural_type,
                        },
                    )
                });
                return Ok(());
            }
        }
        if let StructuralTypeShape::FixedArray { element, length } = declaration.shape
            && let Some(count) = length.literal()
            && !declaration.owns_linear_claim
        {
            // Literal fixed arrays clean live elements in decreasing index
            // order (ownership.md, "Construction and disposal order").
            for element_index in (0..count).rev() {
                let mut child_path = path.clone();
                child_path.push(StructuralPathSegment::FixedIndex(element_index));
                let child_region = self
                    .regions
                    .view_static(region, &[Segment::FixedIndex(element_index)]);
                self.dispose_components(
                    place,
                    element,
                    child_region,
                    child_path,
                    action_limit,
                    actions,
                )?;
            }
            return Ok(());
        }
        if self.regions.mode(region) != Mode::Components
            && (declaration.nominal_cleanup.is_some()
                || declaration.multiplicity == terminal_psi::StructuralMultiplicity::Linear)
        {
            return Err(Error::Violation {
                detail: "partial nominal cleanup requires its authorized component partition",
                site: None,
            });
        }
        let components =
            self.components(place, structural_type, &path)?
                .ok_or(Error::unsupported(
                    "component disposition has no exact structural components",
                ))?;
        // Exactly the declared relevant components, in the same reverse order
        // as the ordinary residual family. The event never invents a new home.
        for (case, field) in components.fields().rev() {
            if field.relevance.is_erased() {
                if matches!(
                    field.field_type,
                    terminal_psi::StructuralFieldType::Erased { .. }
                ) {
                    continue;
                }
                return Err(Error::unsupported(
                    "erased component disposition is not served",
                ));
            }
            // Inline byte views still have a declared descriptor type. Resolve
            // it exactly as path traversal does before disposing a live field.
            let child = if field
                .field_type
                .byte_sequence_carrier()
                .is_some_and(|carrier| carrier.is_borrowed())
            {
                let carrier = field.inline_carrier.and_then(|id| self.type_index.find(id));
                let declaration = crate::inline_carrier_declaration(carrier.into_iter(), field)
                    .ok_or(Error::unsupported(
                        "inline descriptor component disposition requires its exact carrier type",
                    ))?;
                Some(declaration.id)
            } else {
                field.field_type.as_structural()
            };
            if let Some(child) = child {
                let mut child_path = path.clone();
                if let Some(case) = case {
                    child_path.push(StructuralPathSegment::Case(case));
                }
                child_path.push(StructuralPathSegment::Field(field.identity));
                let child_region = match case {
                    Some(case) => self
                        .regions
                        .view_static(region, &[Segment::Case(case), Segment::Field(field.id)]),
                    None => self
                        .regions
                        .view_static(region, &[Segment::Field(field.id)]),
                };
                self.dispose_components(
                    place,
                    child,
                    child_region,
                    child_path,
                    action_limit,
                    actions,
                )?;
            }
        }
        Ok(())
    }

    /// Retire an emptied sum on its arm while the case is still known.
    /// Disposal still checks root claims and any protected fields.
    pub(super) fn empty_sum_payload(
        &mut self,
        place: PlaceId,
        structural_type: StructuralTypeId,
        region: RegionHandle,
    ) -> Result<bool, Error> {
        if self.regions.is_whole(region)
            || self.regions.mode(region) != Mode::Value
            || self.regions.contains_partition_static(region, &[])
        {
            return Ok(false);
        }
        let declaration = &self.types[index(structural_type.get())?];
        if !matches!(declaration.shape, StructuralTypeShape::Sum { .. })
            || declaration.nominal_cleanup.is_some()
            || declaration.owns_linear_claim
        {
            return Ok(false);
        }
        let selected = match self.components(place, structural_type, &[]) {
            Ok(Some(components)) => components.case,
            Ok(None) | Err(Error::MissingActiveCase { .. }) => None,
            Err(error) => return Err(error),
        };
        Ok(selected.is_some_and(|case| {
            !case.fields.is_empty()
                && case.fields.iter().all(|field| {
                    let payload = self
                        .regions
                        .view_static(region, &[Segment::Case(case.id), Segment::Field(field.id)]);
                    payload.is_whole_vacant_value()
                })
        }))
    }

    /// Unread storage still owes its value unless ordinary cleanup is allowed
    /// or every component has moved out of an unclaimed home. Retiring that
    /// empty home grants no disposition of a surviving value or root claim.
    pub(super) fn needs_explicit_disposition(
        &mut self,
        place: PlaceId,
        region: RegionHandle,
    ) -> Result<bool, Error> {
        if self.regions.is_window_vacant(region) {
            return Ok(true);
        }
        let info = self
            .root(place)?
            .cloned()
            .ok_or(Error::malformed("missing affine owner"))?;
        let declaration = &self.types[index(info.structural_type.get())?];
        let region_whole = self.regions.is_whole(region);
        let has_partition = self.regions.contains_partition_static(region, &[]);
        let linear_whole_disposable = region_whole
            && declaration.multiplicity == info.multiplicity
            && (declaration.nominal_cleanup.is_some()
                || (!declaration.owns_linear_claim
                    && matches!(
                        declaration.shape,
                        StructuralTypeShape::FixedArray { length, .. } if length.literal().is_some()
                    )));
        if (info.multiplicity != terminal_psi::StructuralMultiplicity::Linear
            || linear_whole_disposable)
            && self.can_dispose(info.structural_type)?
        {
            return Ok(false);
        }
        if info.multiplicity == terminal_psi::StructuralMultiplicity::Linear
            && region_whole
            && !has_partition
        {
            return Ok(true);
        }
        if !has_partition
            && !region_whole
            && !declaration.owns_linear_claim
            && declaration.nominal_cleanup.is_none()
            && !matches!(info.decomposition, Decomposition::QualifiedRoot)
            && self.vacant_region(place, region, &[])?
        {
            return Ok(false);
        }
        if has_partition || region_whole || info.can_dispose_remaining_fields(declaration) {
            return self.components_need_disposition(
                place,
                info.structural_type,
                region,
                &mut Vec::new(),
            );
        }
        Ok(declaration.owns_linear_claim || !self.vacant_region(place, region, &[])?)
    }

    /// Whether the part of a `ty` value that `region` still holds contains a
    /// linear obligation no declared cleanup ends: an intact linear value or
    /// linear claim. A sum's payloads are searched in every case, which only
    /// matters for a partly moved sum; an answer of `false` leaves the caller
    /// with its refusal as a limit of the check.
    pub(super) fn holds_live_linear(
        &self,
        type_id: StructuralTypeId,
        region: RegionHandle,
    ) -> Result<bool, Error> {
        let declaration = &self.types[index(type_id.get())?];
        if self.regions.is_empty_vacant(region) {
            return Ok(false);
        }
        if declaration.nominal_cleanup.is_some() {
            return Ok(false);
        }
        // A claim the value itself owns stays live until the whole value is
        // consumed: moving its fields out does not end it.
        if declaration.owns_linear_claim
            || self.regions.is_whole(region)
                && declaration.multiplicity == terminal_psi::StructuralMultiplicity::Linear
        {
            return Ok(true);
        }
        for (case, field) in declaration.shape.fields_with_case() {
            if field.relevance.is_erased() {
                continue;
            }
            let Some(child) = field.field_type.as_structural() else {
                continue;
            };
            let held = match case {
                Some(case) => self
                    .regions
                    .view_static(region, &[Segment::Case(case.id), Segment::Field(field.id)]),
                None => self
                    .regions
                    .view_static(region, &[Segment::Field(field.id)]),
            };
            if self.holds_live_linear(child, held)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether an arrival holding `held` keeps a linear obligation in a part
    /// the join's `joined` region has vacant.
    pub(super) fn loses_live_linear(
        &self,
        type_id: StructuralTypeId,
        held: RegionHandle,
        joined: RegionHandle,
    ) -> Result<bool, Error> {
        Ok(self
            .regions
            .try_visit_vacancies(joined, &mut Vec::new(), &mut |path| {
                let tip = if path.is_empty() {
                    Some(type_id)
                } else {
                    affine_path_tip(self.type_index, type_id, path)
                        .map(|declaration| declaration.id)
                };
                if let Some(tip) = tip
                    && self.holds_live_linear(tip, self.regions.view_affine(held, path))?
                {
                    return Ok(std::ops::ControlFlow::Break(()));
                }
                Ok(std::ops::ControlFlow::Continue(()))
            })?
            .is_break())
    }

    /// Ending a wrapper does not end any intact linear component inside it.
    pub(super) fn components_need_disposition(
        &mut self,
        place: PlaceId,
        structural_type: StructuralTypeId,
        region: RegionHandle,
        path: &mut Vec<StructuralPathSegment>,
    ) -> Result<bool, Error> {
        if self.regions.is_empty_vacant(region) {
            return Ok(false);
        }
        let types = self.types;
        let declaration = &types[index(structural_type.get())?];
        let has_partition = self.regions.contains_partition_static(region, &[]);
        if !has_partition && self.can_dispose(structural_type)? {
            return Ok(false);
        }
        if self.regions.mode(region) != Mode::Components
            && (declaration.owns_linear_claim
                || declaration.multiplicity == terminal_psi::StructuralMultiplicity::Linear
                || declaration.nominal_cleanup.is_some())
        {
            return Ok(true);
        }
        let Some(components) = self.components(place, structural_type, path)? else {
            return Ok(true);
        };
        // An intact record without a general disposition needs evidence
        // that a field which normally blocks cleanup can end on this path.
        // Merely having trivial fields cannot authorize a transfer-only record.
        let intact_record = self.regions.is_whole(region)
            && !has_partition
            && matches!(declaration.shape, StructuralTypeShape::Record { .. });
        let mut resolved_field = false;
        for (case, field) in components.fields() {
            if field.relevance.is_erased() {
                if matches!(
                    field.field_type,
                    terminal_psi::StructuralFieldType::Erased { .. }
                ) {
                    continue;
                }
                return Err(Error::unsupported(
                    "erased component disposition is not served",
                ));
            }
            if let Some(child) = field.field_type.as_structural() {
                let child_region = match case {
                    Some(case) => self
                        .regions
                        .view_static(region, &[Segment::Case(case), Segment::Field(field.id)]),
                    None => self
                        .regions
                        .view_static(region, &[Segment::Field(field.id)]),
                };
                if let Some(case) = case {
                    path.push(StructuralPathSegment::Case(case));
                }
                path.push(StructuralPathSegment::Field(field.identity));
                let needed = self.components_need_disposition(place, child, child_region, path);
                path.pop();
                if case.is_some() {
                    path.pop();
                }
                match needed {
                    Ok(true) => return Ok(true),
                    Ok(false) => {
                        resolved_field |= intact_record && !self.can_dispose(child)?;
                    }
                    // An unknown tag leaves the record owed. A later dispatch
                    // may establish the case before the owner leaves scope.
                    Err(Error::MissingActiveCase { .. }) if intact_record => return Ok(true),
                    Err(error) => return Err(error),
                }
            }
        }
        Ok(intact_record && !resolved_field)
    }

    /// Case membership selects the live components; it supplies neither a
    /// disposition for a child nor permission to end an intrinsic root claim.
    pub(super) fn components(
        &mut self,
        place: PlaceId,
        structural_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Result<Option<Components<'a>>, Error> {
        let types = self.types;
        let declaration = &types[index(structural_type.get())?];
        let Some((common, cases)) = (match &declaration.shape {
            StructuralTypeShape::Record { fields, .. } => {
                return Ok(Some(Components {
                    common: fields,
                    case: None,
                }));
            }
            StructuralTypeShape::Sum { cases } => Some((&[][..], cases)),
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                Some((fields.as_slice(), cases))
            }
            _ => None,
        }) else {
            return Ok(None);
        };
        let root = self
            .root(place)?
            .ok_or(Error::malformed("component cleanup has no root"))?
            .structural_type;
        let subject = self
            .type_index
            .descriptor_location(place, root, path, None)
            .ok_or(Error::malformed(
                "component cleanup has no exact case subject",
            ))?;
        let machine = self
            .body
            .ok_or(Error::malformed(
                "case component cleanup requires its exact body",
            ))?
            .id;
        let at = self
            .position
            .ok_or(Error::malformed("case component cleanup has no position"))?;
        let selected = self
            .references
            .as_mut()
            .and_then(|references| {
                references.established_case(machine, at, self.successor, &subject)
            })
            .ok_or_else(|| Error::MissingActiveCase {
                place,
                path: path.to_vec(),
                structural_type,
                site: None,
            })?;
        let case = terminal_psi::find_structural_case(cases, selected).ok_or(Error::malformed(
            "component disposition selects an undeclared case",
        ))?;
        Ok(Some(Components {
            common,
            case: Some(case),
        }))
    }

    #[cfg(test)]
    pub(super) fn dispose(
        &mut self,
        place: PlaceId,
        region: RegionHandle,
        max_residuals: usize,
    ) -> Result<Vec<TerminalAffineCleanupAction>, Error> {
        let mut actions = Vec::new();
        self.dispose_with_known_need_into(place, region, max_residuals, None, &mut actions)?;
        Ok(actions)
    }

    pub(super) fn dispose_with_known_need_into(
        &mut self,
        place: PlaceId,
        region: RegionHandle,
        max_residuals: usize,
        known_need: Option<bool>,
        actions: &mut Vec<TerminalAffineCleanupAction>,
    ) -> Result<(), Error> {
        if self.regions.is_window_vacant(region) {
            return Err(Error::Violation {
                detail: "cannot dispose or retire owned storage while a whole-referent restoration window is open",
                site: None,
            });
        }
        let info = self
            .root(place)?
            .cloned()
            .ok_or(Error::malformed("missing affine owner"))?;
        let declaration = &self.types[index(info.structural_type.get())?];
        let needs_explicit = match known_need {
            Some(known) => known,
            None => self.needs_explicit_disposition(place, region)?,
        };
        if needs_explicit {
            if self.holds_live_linear(info.structural_type, region)? {
                return Err(Error::Unconsumed {
                    place,
                    at_join: false,
                    site: None,
                });
            }
            return Err(Error::Violation {
                detail: "normal edge cannot implicitly dispose storage without an authorized disposition",
                site: None,
            });
        }
        let region_whole = self.regions.is_whole(region);
        let region_mode = self.regions.mode(region);
        let has_partition = self.regions.contains_partition_static(region, &[]);
        if !has_partition
            && !region_whole
            && !declaration.owns_linear_claim
            && declaration.nominal_cleanup.is_none()
            && !matches!(info.decomposition, Decomposition::QualifiedRoot)
            && self.vacant_region(place, region, &[])?
        {
            actions.push(TerminalAffineCleanupAction::RetireHome(place));
            return Ok(());
        }
        if !has_partition
            && !region_whole
            && !info.can_dispose_remaining_fields(declaration)
            && (info.multiplicity == terminal_psi::StructuralMultiplicity::Linear
                || !self.can_dispose(info.structural_type)?)
        {
            actions.push(TerminalAffineCleanupAction::RetireHome(place));
            return Ok(());
        }
        let disposable_parameter = matches!(declaration.shape, StructuralTypeShape::TypeParameter)
            && info.multiplicity != terminal_psi::StructuralMultiplicity::Linear;
        if !disposable_parameter
            && (has_partition
                || declaration.nominal_cleanup.is_some()
                || !declaration.no_code_affine_cleanup
                || !declaration.descriptor_cleanup)
        {
            let start = actions.len();
            let action_limit = start.saturating_add(max_residuals);
            let whole_nominal_cleanup = region_whole && declaration.nominal_cleanup.is_some();
            // Components mode can only be reached by the checked consuming
            // operation on this exact root. Its content obligations survive
            // retirement of the storage that held the opened wrapper.
            // Whole-value nominal cleanup transfers the intact root to its
            // declared `dropped by` machine rather than decomposing components.
            if matches!(info.decomposition, Decomposition::QualifiedRoot)
                && region_mode != Mode::Components
                && !whole_nominal_cleanup
            {
                return Err(Error::Violation {
                    detail: "component cleanup cannot settle qualifications or independent content custody",
                    site: None,
                });
            }
            let protected_fields = match &info.decomposition {
                Decomposition::QualifiedFields(fields) if !whole_nominal_cleanup => Some(fields),
                _ => None,
            };
            let vacant = protected_fields.is_some()
                && region_mode != Mode::Components
                && self.vacant_region(place, region, &[])?;
            if !vacant {
                self.dispose_components(
                    place,
                    info.structural_type,
                    region,
                    Vec::new(),
                    action_limit,
                    actions,
                )?;
            }
            if let Some(fields) = protected_fields {
                // A selected cleanup receives its whole subject, including any
                // qualified descendants. A sibling's cleanup cannot settle them.
                let mut delegated: Vec<Vec<Segment>> = Vec::new();
                for action in &actions[start..] {
                    if let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                        delegated.push(self.canonical(place, &cleanup.subject.path)?);
                    }
                }
                if delegated.len() > 1 && !delegated.windows(2).all(|pair| pair[0] < pair[1]) {
                    delegated.sort_unstable();
                    delegated.dedup();
                }
                for field in fields.iter() {
                    if !delegated.is_empty()
                        && (0..=field.len()).any(|prefix_length| {
                            delegated
                                .binary_search_by(|entry| {
                                    entry.as_slice().cmp(&field[..prefix_length])
                                })
                                .is_ok()
                        })
                    {
                        continue;
                    }
                    let survives = if self.regions.moved_whole(region, field) {
                        false
                    } else {
                        let mut active = true;
                        for (position, segment) in field.iter().enumerate() {
                            if let Segment::Case(case) = segment {
                                let prefix = &field[..position];
                                let mut path = Vec::with_capacity(prefix.len());
                                let sum =
                                    crate::structural::static_path::canonical_projection_type(
                                        self.type_index,
                                        info.structural_type,
                                        prefix,
                                        Some(&mut path),
                                    )
                                    .ok_or(
                                        Error::malformed(
                                            "qualification has no typed sum projection",
                                        ),
                                    )?;
                                let selected_case = self
                                    .components(place, sum, &path)?
                                    .and_then(|components| components.case)
                                    .map(|case| case.id)
                                    .ok_or(Error::malformed(
                                        "qualification names a case outside a sum",
                                    ))?;
                                if selected_case != *case {
                                    active = false;
                                    break;
                                }
                            }
                        }
                        active
                    };
                    if survives {
                        return Err(Error::Violation {
                            detail: "component cleanup cannot settle a surviving qualified field",
                            site: None,
                        });
                    }
                }
            }
            if !matches!(&actions[start..], [TerminalAffineCleanupAction::InvokeOwned(cleanup)] if cleanup.subject.path.is_empty())
            {
                actions.push(TerminalAffineCleanupAction::RetireHome(place));
            }
            return Ok(());
        }
        // Retire the unrestricted home after its last use. Each surviving
        // reference copy retains its own link to the checked backing.
        if info.multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted {
            actions.push(TerminalAffineCleanupAction::RetireHome(place));
            return Ok(());
        }
        if region_whole {
            actions.push(TerminalAffineCleanupAction::DiscardRoot(place));
            return Ok(());
        }
        if !self.regions.base(region) {
            actions.push(TerminalAffineCleanupAction::RetireHome(place));
            return Ok(());
        }
        let mut moved = Vec::new();
        let mut static_path = Vec::new();
        let type_index = self.type_index;
        self.regions
            .try_for_each_vacancy(region, &mut Vec::new(), &mut |path| {
                if !to_static_path_into(path, &mut static_path) {
                    return Err(Error::unsupported(
                        "runtime-indexed partial disposal has no static residual schedule",
                    ));
                }
                let storage = crate::canonical_structural_storage_path(
                    type_index,
                    info.structural_type,
                    &static_path,
                )
                .ok_or(Error::malformed("moved region has no typed storage path"))?;
                moved.push(storage);
                Ok(())
            })?;
        if moved.len() > 1 && !moved.windows(2).all(|pair| pair[0] < pair[1]) {
            moved.sort_unstable();
            moved.dedup();
        }
        let residuals = crate::partial_affine_residuals(
            self.types,
            info.structural_type,
            &moved,
            max_residuals,
        )
        .ok_or(Error::malformed(
            "affine residual partition exceeds its output or has no typed complement",
        ))?;
        actions.extend(residuals.into_iter().map(|(path, structural_type)| {
            TerminalAffineCleanupAction::DiscardResidual(terminal_psi::StructuralAffineDiscard {
                place,
                path,
                structural_type,
            })
        }));
        actions.push(TerminalAffineCleanupAction::RetireHome(place));
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn equalize(
        &mut self,
        place: PlaceId,
        held: RegionHandle,
        joined: RegionHandle,
        max_residuals: usize,
    ) -> Result<Vec<TerminalAffineCleanupAction>, Error> {
        let mut actions = Vec::new();
        self.equalize_into(place, held, joined, max_residuals, &mut actions)?;
        Ok(actions)
    }

    /// Discards the live complement this arrival holds inside the join's
    /// vacancies, keeping the allocated home. The shared typed partition
    /// retains reverse declaration/index order across all receiving regions,
    /// including a region this arrival has already moved out of in part.
    pub(super) fn equalize_into(
        &mut self,
        place: PlaceId,
        held: RegionHandle,
        joined: RegionHandle,
        max_residuals: usize,
        actions: &mut Vec<TerminalAffineCleanupAction>,
    ) -> Result<(), Error> {
        let info = self
            .root(place)?
            .cloned()
            .ok_or(Error::malformed("missing affine owner"))?;
        // A missing ancestor with individually rebuilt children cannot be
        // flattened to an absent ancestor: that would hide its live children.
        // Receiving stores do not serve that partial-construction state yet.
        if self.regions.has_rebuilt_hole(held) || self.regions.has_rebuilt_hole(joined) {
            return Err(Error::unsupported(
                "a partially rebuilt home at a reconvergence",
            ));
        }
        if self.regions.eq_handles(held, joined) {
            return Ok(());
        }
        if self.regions.is_window_vacant(held) || self.regions.is_window_vacant(joined) {
            return Err(Error::Violation {
                detail: "arrivals that disagree on a window open in owned storage",
                site: None,
            });
        }
        let mut vacancy_segments: Vec<AffineSegment> = Vec::new();
        let mut vacancy_ranges: Vec<(u32, u32)> = Vec::new();
        self.regions
            .try_for_each_vacancy(joined, &mut Vec::new(), &mut |scope| {
                let start = u32::try_from(vacancy_segments.len())
                    .expect("equalize vacancy scratch fits in u32");
                vacancy_segments.extend_from_slice(scope);
                vacancy_ranges.push((
                    start,
                    u32::try_from(scope.len()).expect("equalize scope length fits in u32"),
                ));
                Ok::<_, Error>(())
            })?;
        let mut all_held_differences_inactive = true;
        let mut static_check = Vec::new();
        for &(start, len) in &vacancy_ranges {
            let start = start as usize;
            let scope = &vacancy_segments[start..start + len as usize];
            let held_view = self.regions.view_affine(held, scope);
            if self.regions.is_empty_vacant(held_view) {
                continue;
            }
            if !to_static_path_into(scope, &mut static_check) {
                all_held_differences_inactive = false;
                continue;
            }
            let Some(path) = crate::canonical_structural_storage_path(
                self.type_index,
                info.structural_type,
                &static_check,
            ) else {
                all_held_differences_inactive = false;
                continue;
            };
            if !self.is_inactive_case_path(place, info.structural_type, &path)? {
                all_held_differences_inactive = false;
            }
        }
        if all_held_differences_inactive && self.regions.same_partitions(held, joined) {
            return Ok(());
        }
        if info.multiplicity == terminal_psi::StructuralMultiplicity::Linear
            || !self.can_dispose(info.structural_type)?
        {
            if self.loses_live_linear(info.structural_type, held, joined)? {
                return Err(Error::Unconsumed {
                    place,
                    at_join: true,
                    site: None,
                });
            }
            return Err(Error::Violation {
                detail: "reconvergence cannot implicitly dispose storage without an authorized disposition",
                site: None,
            });
        }
        let declaration = &self.types[index(info.structural_type.get())?];
        if self.regions.contains_partition_static(held, &[])
            || declaration.nominal_cleanup.is_some()
            || !declaration.no_code_affine_cleanup
            || !declaration.descriptor_cleanup
        {
            if !self.regions.same_partitions(held, joined) {
                return Err(Error::unsupported(
                    "affine reconvergence changes a nominal component partition",
                ));
            }
            let action_limit = actions.len().saturating_add(max_residuals);
            let mut static_scope = Vec::new();
            for &(start, len) in &vacancy_ranges {
                let start = start as usize;
                let scope = &vacancy_segments[start..start + len as usize];
                if !to_static_path_into(scope, &mut static_scope) {
                    return Err(Error::unsupported(
                        "runtime-indexed partial reconvergence has no static residual schedule",
                    ));
                }
                let selected = crate::canonical_structural_path_tip(
                    self.type_index,
                    info.structural_type,
                    &static_scope,
                )
                .ok_or(Error::malformed(
                    "component reconvergence has no selected type",
                ))?;
                let path = crate::canonical_structural_storage_path(
                    self.type_index,
                    info.structural_type,
                    &static_scope,
                )
                .ok_or(Error::malformed(
                    "component reconvergence has no exact storage path",
                ))?;
                let held_view = self.regions.view_affine(held, scope);
                if !self.regions.is_empty_vacant(held_view)
                    && self.is_inactive_case_path(place, info.structural_type, &path)?
                {
                    continue;
                }
                self.dispose_components(
                    place,
                    selected.id,
                    held_view,
                    path,
                    action_limit,
                    actions,
                )?;
            }
            return Ok(());
        }
        let missing = |region: RegionHandle| {
            let mut storage_paths = Vec::new();
            let mut static_path = Vec::new();
            let type_index = self.type_index;
            self.regions
                .try_for_each_vacancy(region, &mut Vec::new(), &mut |path| {
                    if !to_static_path_into(path, &mut static_path) {
                        return Err(Error::unsupported(
                            "runtime-indexed partial reconvergence has no static residual schedule",
                        ));
                    }
                    let storage = crate::canonical_structural_storage_path(
                        type_index,
                        info.structural_type,
                        &static_path,
                    )
                    .ok_or(Error::malformed("moved region has no typed storage path"))?;
                    storage_paths.push(storage);
                    Ok(())
                })?;
            if storage_paths.len() > 1 && !storage_paths.windows(2).all(|pair| pair[0] < pair[1]) {
                storage_paths.sort_unstable();
                storage_paths.dedup();
            }
            Ok(storage_paths)
        };
        let moved_missing = missing(held)?;
        let joined_missing = missing(joined)?;
        let machine_id = self.body.map(|body| body.id);
        let at = self.position;
        let successor = self.successor;
        let types = self.types;
        let type_index = self.type_index;
        let residuals = crate::partial_affine_residuals_in_regions_with_cases(
            types,
            info.structural_type,
            &moved_missing,
            &joined_missing,
            max_residuals,
            &mut |path, case| {
                let (Some(references), Some(machine), Some(at)) =
                    (self.references.as_mut(), machine_id, at)
                else {
                    return false;
                };
                let Some(subject) =
                    type_index.descriptor_location(place, info.structural_type, path, None)
                else {
                    return false;
                };
                references.established_case(machine, at, successor, &subject) == Some(case)
            },
        )
        .ok_or(Error::malformed(
            "affine reconvergence partition exceeds its output or has no typed complement",
        ))?;
        actions.extend(residuals.into_iter().map(|(path, structural_type)| {
            TerminalAffineCleanupAction::DiscardResidual(terminal_psi::StructuralAffineDiscard {
                place,
                path,
                structural_type,
            })
        }));
        Ok(())
    }

    /// Returns `true` when `path` enters a sum case that is proved distinct
    /// from the established active case on this edge. Fails closed with
    /// `Error::MissingActiveCase` if a sum prefix has no established active case.
    fn is_inactive_case_path(
        &mut self,
        place: PlaceId,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Result<bool, Error> {
        for (prefix_len, segment) in path.iter().enumerate() {
            if let StructuralPathSegment::Case(case) = *segment {
                let sum_prefix = &path[..prefix_len];
                let sum_type = if sum_prefix.is_empty() {
                    root_type
                } else {
                    crate::runtime_structural_path_tip(self.types.iter(), root_type, sum_prefix)
                        .map(|declaration| declaration.id)
                        .ok_or(Error::malformed(
                            "component reconvergence case has no sum type",
                        ))?
                };
                let active = self
                    .components(place, sum_type, sum_prefix)?
                    .and_then(|components| components.case)
                    .map(|selected| selected.id)
                    .ok_or(Error::malformed(
                        "component reconvergence names a case outside a sum",
                    ))?;
                if active != case {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    pub(super) fn can_dispose(&self, type_id: StructuralTypeId) -> Result<bool, Error> {
        self.dispositions
            .get(index(type_id.get())?)
            .ok_or(Error::malformed("disposition type was not prepared"))
    }
}
