// Executes primitive local establishment, scalar reads, restriction- and UTF-8-checked stores, and frame/block local retirement.

use super::*;

impl TerminalExecution<'_> {
    pub(crate) fn execute_primitive_establishment(
        &mut self,
        operation: &Operation,
        value: ValueId,
    ) -> Result<(), TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        let (machine, body) = self
            .program
            .verified_machine_with_body(self.current_machine)?;
        if local_type(machine, body, result.place) != Some(result.structural_type)
            || !machine.structural_places.iter().any(|place| {
                place.id == result.place
                    && matches!(place.kind,
                StructuralPlaceKind::OperationResult { producer, .. } if producer == operation.id)
            })
            || self.structural_values.contains_key(&result.place)
            || self.live_affine_discard_at(result.place).is_some()
        {
            return Err(malformed());
        }
        let Some(terminal_psi::StructuralTypeShape::PrimitiveScalar(expected)) = self
            .structural_types()
            .get(&result.structural_type)
            .map(|entry| &entry.shape)
        else {
            return Err(malformed());
        };
        let scalar = self.scalar_value(value)?;
        let restriction = self
            .structural_types()
            .get(&result.structural_type)
            .and_then(|declaration| declaration.scalar_restriction.as_ref());
        if scalar.scalar_type() != *expected
            || !terminal_scalar_belongs_to_type(&scalar)
            || restriction.is_some_and(|restriction| !scalar.satisfies_field(restriction))
        {
            return Err(malformed());
        }
        let mut cursor = self.local_structural_identities.cursor();
        let identity = self
            .local_structural_identities
            .allocate_staged(&mut cursor)?;
        let view = TerminalStructuralValue::minted(
            identity,
            result.structural_type,
            result.qualifications.to_vec(),
        );
        let storage_key = StructuralRuntimePlace::from(&view);
        let mut staged_value = crate::storage::runtime_rows::DensePlaceRows::from_rows(
            self.account.as_ref(),
            [(result.place, view)],
        )?;
        self.structural_values.validate_append(&staged_value)?;
        self.structural_primitive_storage
            .insert(storage_key, scalar)?;
        self.structural_values.append(&mut staged_value)?;
        self.local_structural_identities.commit_cursor(cursor);
        Ok(())
    }

    pub(crate) fn scalar_field_at_carrier(
        &self,
        mut carrier: TerminalStructuralValue,
        view: Option<crate::storage::reference::AggregateViewTip>,
        field_path: &[StructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Option<ObservedScalarField<'_>>, TerminalInterpretError> {
        let translated;
        let (field_path, stored_type) = match view {
            None => (field_path, scalar_type),
            Some(crate::storage::reference::AggregateViewTip::Aggregate { view, backing })
                if backing == carrier.structural_type =>
            {
                let (path, tip) = crate::storage::reference::translate_aggregate_view_path(
                    &self.structural_types(),
                    view,
                    backing,
                    field_path,
                )
                .ok_or(malformed())?;
                let crate::storage::reference::AggregateViewTip::Scalar {
                    view: observed,
                    backing: stored,
                } = tip
                else {
                    return Ok(None);
                };
                if observed.logical_scalar != scalar_type {
                    return Err(malformed());
                }
                let Some((prefix, namespace)) = scalar_field_projection(&path) else {
                    return Ok(None);
                };
                carrier = crate::engine::custody::project_shared_structural_observation(
                    &self.structural_types(),
                    &carrier,
                    prefix,
                )?;
                translated = namespace.to_vec();
                (translated.as_slice(), stored.logical_scalar)
            }
            Some(crate::storage::reference::AggregateViewTip::ScalarRegion { .. }) => {
                return Ok(None);
            }
            Some(_) => return Err(malformed()),
        };
        let Some(field) = terminal_semantics::runtime_structural_field(
            self.structural_types(),
            carrier.structural_type,
            field_path,
        ) else {
            return Ok(None);
        };
        if matches!(
            field.field_type,
            terminal_psi::StructuralFieldType::Atomic(_)
                | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
        ) {
            return Err(malformed());
        }
        let Some(declared) = field.field_type.scalar_type() else {
            return Ok(None);
        };
        if declared != stored_type {
            return Err(malformed());
        }
        let (_, namespace) = field_path.split_last().ok_or(malformed())?;
        let namespace = match namespace {
            [] => Vec::new(),
            [StructuralPathSegment::Case(case)] => {
                vec![semantic_vocabulary::CanonicalStructuralPathSegment::Case(
                    *case,
                )]
            }
            _ => return Err(malformed()),
        };
        let cell = self.observed_field_cell_in(&carrier, None, &namespace, field.id)?;
        let mut leaf = carrier.clone();
        leaf.path.extend_from_slice(field_path);
        Ok(Some(ObservedScalarField {
            carrier,
            leaf,
            declaration: field,
            stored_type,
            cell,
        }))
    }

    fn scalar_field_read(
        &self,
        source: PlaceId,
        path: &[StructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
        let Some((prefix, field_path)) = scalar_field_projection(path) else {
            return Ok(None);
        };
        if self
            .program
            .machine_with_body(self.current_machine)
            .and_then(|(machine, body)| body.structural_parameter(machine, source))
            .is_some_and(|parameter| parameter.access == StructuralAccess::WriteOnlyBorrow)
        {
            return Err(malformed());
        }
        let projection =
            self.resolve_live_storage_projection(source, prefix, StructuralAccess::SharedBorrow)?;
        self.scalar_field_projection_read(
            source,
            projection,
            field_path,
            scalar_type,
            self.aggregate_argument_backings
                .get(&source)
                .and_then(|backing| backing.collection_home.as_ref()),
        )
    }

    fn scalar_field_projection_read(
        &self,
        source: PlaceId,
        projection: crate::storage::reference::ResolvedStructuralProjection,
        field_path: &[StructuralPathSegment],
        scalar_type: ScalarType,
        fallback_collection_home: Option<&crate::storage::element_views::ElementViewHome>,
    ) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
        let carrier = projection.value;
        let view = projection.view_tip;
        if let Some(view) = view {
            let (storage, logical_scalar, shared_view) = self.aggregate_view_primitive_access(
                &carrier,
                view,
                field_path,
                projection
                    .collection_home
                    .as_ref()
                    .or(fallback_collection_home),
                false,
            )?;
            return self
                .read_primitive_storage(source, storage, logical_scalar, scalar_type, shared_view)
                .map(Some);
        }
        let Some(observed) =
            self.scalar_field_at_carrier(carrier, view, field_path, scalar_type)?
        else {
            return Ok(None);
        };
        if let Some(region) = &projection.byte_region {
            let relative = observed
                .leaf
                .path
                .strip_prefix(observed.carrier.path.as_slice())
                .ok_or(malformed())?;
            let (storage, logical_scalar) =
                self.captured_byte_region_access(&observed.carrier, region, relative)?;
            return self
                .read_primitive_storage(source, storage, logical_scalar, scalar_type, false)
                .map(Some);
        }
        if let Some((storage, logical_scalar)) =
            self.reference_byte_region_access(&observed.carrier, &observed.leaf)?
        {
            return self
                .read_primitive_storage(source, storage, logical_scalar, scalar_type, false)
                .map(Some);
        }
        let mut value = self.scalar_field_contents(&observed.cell)?.ok_or(
            TerminalInterpretError::StructuralScalarFieldMissing {
                source,
                field: observed.declaration.id,
            },
        )?;
        let widens = matches!(
            (observed.stored_type, value.scalar_type()),
            (ScalarType::Callable(dst), ScalarType::Callable(src))
                if self
                    .program
                    .catalogs
                    .execution
                    .callables
                    .structural_widens_from(dst, src)
        );
        if value.scalar_type() != observed.stored_type && !widens {
            return Err(malformed());
        }
        if observed.stored_type != scalar_type {
            value = scalar_reference_observation(value, scalar_type)?;
        }
        Ok(Some(value))
    }

    pub(crate) fn execute_primitive_read(
        &mut self,
        operation: &Operation,
        source: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Result<(), TerminalInterpretError> {
        let result = operation.result.scalar().ok_or(malformed())?;
        let sites = self.program.package_sites()?;
        let scalar = if let Some(field) = sites.projected_field(self.current_machine, operation.id)
        {
            let (_, parent) = path.split_last().ok_or(malformed())?;
            let package = self.resolve_live_storage_projection(
                source,
                parent,
                StructuralAccess::SharedBorrow,
            )?;
            let cell = self.observed_field_cell_in(&package.value, package.view_tip, &[], field)?;
            let stored = self.scalar_field_contents(&cell)?.ok_or(malformed())?;
            let TerminalScalarValue::Callable {
                contract,
                descriptor,
            } = stored
            else {
                return Err(malformed());
            };
            let module = &self.program.catalogs;
            if (stored
                .selected_machine(&module.execution.callables, contract)
                .is_none()
                && !self.is_registered_runtime_callable(contract, descriptor))
                || !sites.admits_descriptor(module, self.current_machine, operation.id, contract)
            {
                return Err(malformed());
            }
            stored
        } else {
            self.read_primitive_place(source, path, result.scalar_type)?
        };
        self.values
            .insert_with_secrecy(result.id, scalar, result.secrecy)?;
        Ok(())
    }

    pub(crate) fn read_primitive_place(
        &self,
        source: PlaceId,
        path: &[StructuralPathSegment],
        expected: ScalarType,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        if let Some(value) =
            self.element_view_scalar_read(self.capture_primitive_home(source)?, path, expected)?
        {
            return Ok(value);
        }
        if let Some(value) = self.scalar_field_read(source, path, expected)? {
            if !terminal_scalar_belongs_to_type(&value) {
                return Err(malformed());
            }
            return Ok(value);
        }
        let (storage, scalar_type, shared_view) = self.primitive_access(source, false, path)?;
        self.read_primitive_storage(source, storage, scalar_type, expected, shared_view)
    }

    pub(crate) fn read_primitive_argument(
        &self,
        argument: &StructuralArgument,
        completed: &TerminalStructuralValue,
        relative_path: &[StructuralPathSegment],
        expected: ScalarType,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        if !matches!(
            argument.access,
            StructuralAccess::Owned
                | StructuralAccess::SharedBorrow
                | StructuralAccess::MutableBorrow
        ) {
            return Err(malformed());
        }
        let mut path = argument.path.clone();
        path.extend_from_slice(relative_path);
        if path.is_empty() {
            let (machine, body) = self
                .program
                .verified_machine_with_body(self.current_machine)?;
            if let Some(parameter) = body
                .structural_parameter(machine, argument.place)
                .filter(|parameter| parameter.access == StructuralAccess::Owned)
            {
                let current = self.structural_value(argument.place)?;
                if current != completed
                    || current.structural_type != parameter.structural_type
                    || !matches!(self.structural_declaration(parameter.structural_type)?.shape,
                    terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar) if scalar == expected)
                {
                    return Err(malformed());
                }
                let (storage, actual, shared) =
                    self.primitive_view_access(completed, &[], expected, false)?;
                return self.read_primitive_storage(
                    argument.place,
                    storage,
                    actual,
                    expected,
                    shared,
                );
            }
        }
        self.read_primitive_place(argument.place, &path, expected)
    }

    pub(crate) fn read_primitive_home(
        &self,
        home: PrimitiveStorageHome,
        path: &[StructuralPathSegment],
        expected: ScalarType,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        if let Some(value) = self.element_view_scalar_read(home, path, expected)? {
            return Ok(value);
        }
        let (storage, scalar_type, shared_view) = self.primitive_home_access(home, false, path)?;
        self.read_primitive_storage(home.place, storage, scalar_type, expected, shared_view)
    }

    pub(crate) fn read_primitive_storage(
        &self,
        source: PlaceId,
        storage: PrimitiveStorage,
        scalar_type: ScalarType,
        expected: ScalarType,
        shared_view: bool,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        if expected != scalar_type {
            return Err(malformed());
        }
        if let Some(encoding) = storage.encoding {
            if encoding.view != encoding.source {
                let stored = self.read_encoded_primitive(
                    source,
                    &storage.endpoint,
                    encoding.source,
                    encoding.source,
                )?;
                let bits = encoding::encode(encoding.source, stored)?;
                return encoding::decode_observation(encoding.view, expected, bits);
            }
            return self.read_encoded_primitive(
                source,
                &storage.endpoint,
                encoding.source,
                expected,
            );
        }
        if let PrimitiveStorageEndpoint::Projection {
            fragments,
            logical,
            stored,
        } = &storage.endpoint
        {
            if *logical != scalar_type {
                return Err(malformed());
            }
            return self.read_storage_projection(source, fragments, *stored, expected);
        }
        let scalar = match storage.endpoint {
            PrimitiveStorageEndpoint::CaseTagByte { home, owner, index } => {
                let case = self.require_case(&home)?;
                let declaration = self.structural_declaration(owner)?;
                let terminal_psi::StructuralTypeShape::TargetSum {
                    storage: terminal_psi::StructuralSumStorage::Resolved(layout),
                    cases,
                    ..
                } = &declaration.shape
                else {
                    return Err(malformed());
                };
                if case.structural_type != owner || u64::from(index) >= layout.tag.byte_size {
                    return Err(malformed());
                }
                let ordinal =
                    terminal_psi::structural_case_position(cases, case.case).ok_or(malformed())?;
                let tag = layout.tag_for_case(ordinal).ok_or(malformed())?;
                let shift = if self
                    .program
                    .target_layouts
                    .as_ref()
                    .is_some_and(|selected| !selected.target_facts().little_endian)
                {
                    layout.tag.byte_size - 1 - u64::from(index)
                } else {
                    u64::from(index)
                };
                let bit_shift = shift
                    .checked_mul(8)
                    .filter(|bits| *bits < 64)
                    .ok_or(malformed())?;
                encoding::unsigned_byte_scalar((tag >> bit_shift) as u8)
            }
            PrimitiveStorageEndpoint::RepresentationByte(byte) => {
                let value = self.read_representation_byte(&byte.view, byte.index)?;
                encoding::unsigned_byte_scalar(value)
            }
            PrimitiveStorageEndpoint::OwnedArrayElement { home, index } => {
                self.owned_array_home(&home)?;
                let arrays = crate::storage_primitives::frame_fields!(
                    self,
                    home.depth => scalar_array_values
                );
                arrays
                    .backing(&home.place)
                    .filter(|array| array.structural_type == home.structural_type)
                    .ok_or(malformed())?
                    .element(index)?
                    .ok_or(TerminalInterpretError::StructuralPrimitiveStorageMissing(
                        source,
                    ))
            }
            PrimitiveStorageEndpoint::Scalar(storage) => self
                .primitive_cell(&storage)?
                .map(|cell| cell.read())
                .transpose()?
                .ok_or(TerminalInterpretError::StructuralPrimitiveStorageMissing(
                    source,
                )),
            PrimitiveStorageEndpoint::ScalarField(field) => self
                .scalar_field_contents(&field)?
                .ok_or(TerminalInterpretError::StructuralScalarFieldMissing {
                    source,
                    field: field.field,
                }),
            PrimitiveStorageEndpoint::Projection { .. } => return Err(malformed()),
            PrimitiveStorageEndpoint::ViewByte { bytes, index } => {
                let Some(integer) = scalar_type.as_integer() else {
                    return Err(malformed());
                };
                bytes
                    .get(index)
                    .map(|byte| TerminalScalarValue::Integer {
                        scalar_type: integer,
                        value: IntegerValue::Unsigned(u128::from(*byte)),
                    })
                    .ok_or(malformed())
            }
            PrimitiveStorageEndpoint::ArrayElement { array, index } => {
                let Some(integer) = scalar_type.as_integer() else {
                    return Err(malformed());
                };
                self.stored_byte_array_read(&array, index).map(|byte| {
                    TerminalScalarValue::Integer {
                        scalar_type: integer,
                        value: IntegerValue::Unsigned(u128::from(byte)),
                    }
                })
            }
        }?;
        if expected != scalar_type || !terminal_scalar_belongs_to_type(&scalar) {
            return Err(malformed());
        }
        if scalar.scalar_type() == scalar_type {
            return Ok(scalar);
        }
        if !shared_view {
            return Err(malformed());
        }
        scalar_reference_observation(scalar, scalar_type)
    }

    pub(crate) fn execute_primitive_store(
        &mut self,
        operation: &Operation,
        destination: PlaceId,
        value: ValueId,
        path: &[StructuralPathSegment],
    ) -> Result<(), TerminalInterpretError> {
        if operation.result != OperationResult::Unit {
            return Err(malformed());
        }
        let scalar = self.scalar_value(value)?;
        let plan = self.program.primitive_store_plan(
            self.current_machine,
            operation,
            destination,
            path,
        )?;
        if plan.validates_utf8 {
            self.validate_utf8_primitive_write(destination, plan.root, path, scalar.clone())?;
        }
        if let Some(restriction) = &plan.restriction
            && (!crate::engine::scalar_operations::terminal_scalar_belongs_to_type(&scalar)
                || !scalar.satisfies_field(restriction))
        {
            return Err(malformed());
        }
        drop(plan);
        self.store_primitive_place(destination, path, scalar)
    }

    fn validate_utf8_primitive_write(
        &self,
        destination: PlaceId,
        root: StructuralTypeId,
        path: &[StructuralPathSegment],
        replacement: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        let Some((StructuralPathSegment::FixedIndex(written_index), array_path)) =
            path.split_last()
        else {
            return Err(malformed());
        };
        let declaration = terminal_semantics::runtime_structural_path_tip(
            self.structural_types(),
            root,
            array_path,
        )
        .ok_or(malformed())?;
        let terminal_psi::StructuralTypeShape::FixedArray {
            length: terminal_psi::ArrayExtent::Literal(length),
            ..
        } = declaration.shape
        else {
            return Err(malformed());
        };
        let byte_type =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .map_err(|_| malformed())?;
        let TerminalScalarValue::Integer {
            scalar_type,
            value: IntegerValue::Unsigned(value),
        } = replacement
        else {
            return Err(malformed());
        };
        if scalar_type != byte_type || *written_index >= length {
            return Err(malformed());
        }
        let replacement = u8::try_from(value).map_err(|_| malformed())?;
        // Keep only the current UTF-8 scalar while walking the candidate array.
        let mut encoded = [0u8; 4];
        let mut pending = 0;
        let mut selected = array_path.to_vec();
        for index in 0..length {
            selected.push(StructuralPathSegment::FixedIndex(index));
            let (storage, stored_type, shared_view) =
                self.primitive_access(destination, true, &selected)?;
            let byte = self.read_primitive_storage(
                destination,
                storage,
                stored_type,
                semantic_vocabulary::ScalarType::Integer(byte_type),
                shared_view,
            )?;
            selected.pop();
            let TerminalScalarValue::Integer {
                value: IntegerValue::Unsigned(value),
                ..
            } = byte
            else {
                return Err(malformed());
            };
            let candidate = if index == *written_index {
                replacement
            } else {
                u8::try_from(value).map_err(|_| malformed())?
            };
            if pending == 0 && candidate.is_ascii() {
                continue;
            }
            encoded[pending] = candidate;
            pending += 1;
            match std::str::from_utf8(&encoded[..pending]) {
                Ok(_) => pending = 0,
                Err(error) if error.error_len().is_none() && pending < encoded.len() => {}
                Err(_) => return Err(malformed()),
            }
        }
        if pending != 0 {
            return Err(malformed());
        }
        Ok(())
    }

    pub(crate) fn store_primitive_place(
        &mut self,
        destination: PlaceId,
        path: &[StructuralPathSegment],
        scalar: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        let (storage, scalar_type, _) = self.primitive_access(destination, true, path)?;
        self.store_primitive_storage(destination, storage, scalar_type, scalar)
    }

    pub(crate) fn store_primitive_home(
        &mut self,
        home: PrimitiveStorageHome,
        path: &[StructuralPathSegment],
        scalar: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        let (storage, scalar_type, _) = self.primitive_home_access(home, true, path)?;
        self.store_primitive_storage(home.place, storage, scalar_type, scalar)
    }

    pub(crate) fn store_primitive_storage(
        &mut self,
        destination: PlaceId,
        storage: PrimitiveStorage,
        scalar_type: ScalarType,
        scalar: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        let mut writes = PrimitiveStorageWrites::default();
        writes.stage(self, destination, storage, scalar_type, scalar)?;
        writes.commit(self)
    }

    pub(super) fn commit_primitive_store(
        &mut self,
        destination: PlaceId,
        endpoint: PrimitiveStorageEndpoint,
        scalar: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        match endpoint {
            PrimitiveStorageEndpoint::OwnedArrayElement { home, index } => {
                let arrays = frame_field_mut!(self, home.depth, scalar_array_values);
                let array = arrays.backing_mut(&home.place).ok_or(
                    TerminalInterpretError::StructuralPrimitiveStorageMissing(destination),
                )?;
                array.set_element(index, scalar)?;
            }
            PrimitiveStorageEndpoint::Scalar(storage) => {
                self.structural_primitive_storage
                    .insert(storage.clone(), scalar)?;
                self.invalidate_stored_provenance(&storage);
            }
            PrimitiveStorageEndpoint::ScalarField(field) => {
                self.invalidate_stored_provenance(&field.parent);
                if !self.ensure_scalar_field_cell(&field)? {
                    return Err(TerminalInterpretError::StructuralScalarFieldMissing {
                        source: destination,
                        field: field.field,
                    });
                }
                self.structural_scalar_fields
                    .write_existing(&field, scalar)?;
            }
            PrimitiveStorageEndpoint::ArrayElement { array, index } => {
                let TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(value),
                    ..
                } = scalar
                else {
                    return Err(malformed());
                };
                let byte = u8::try_from(value).map_err(|_| malformed())?;
                self.stored_byte_array_write(&array, index, byte)?;
            }
            PrimitiveStorageEndpoint::RepresentationByte(byte) => {
                let TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(value),
                    ..
                } = scalar
                else {
                    return Err(malformed());
                };
                let raw_byte = u8::try_from(value).map_err(|_| malformed())?;
                self.write_representation_byte(&byte.view, byte.index, raw_byte)?;
            }
            PrimitiveStorageEndpoint::ViewByte { .. }
            | PrimitiveStorageEndpoint::CaseTagByte { .. }
            | PrimitiveStorageEndpoint::Projection { .. } => return Err(malformed()),
        }
        Ok(())
    }

    pub(crate) fn retire_plain_locals(&mut self) {
        self.retire_unrestricted_views();
        let Some((machine, body)) = self.program.machine_with_body(self.current_machine) else {
            return;
        };
        for place in &machine.structural_places {
            if local_type(machine, body, place.id).is_some()
                && let Some(view) = self.structural_values.remove(&place.id)
            {
                self.structural_primitive_storage
                    .remove(&StructuralRuntimePlace::from(&view));
                let origin = self
                    .reference_referents
                    .get(&StructuralRuntimePlace::from(&view))
                    .cloned();
                crate::storage::reference::push_retired_structural_home(
                    &mut self.retired_structural_homes,
                    Some((machine, body)),
                    place.id,
                    view,
                    origin,
                );
            }
        }
    }

    // On block entry, retire every structural place defined in `target` itself
    // or in blocks that do not dominate `target`, reading precomputed lists
    // from `CompiledBlock` when compiled and falling back to cached dominators
    // otherwise.
    pub(crate) fn retire_reentered_results(
        &mut self,
        target: semantic_vocabulary::BlockId,
    ) -> Result<(), TerminalInterpretError> {
        let machine_id = self.current_machine;
        let compiled_retire = self
            .program
            .compiled()
            .and_then(|compiled| {
                let body = self.program.machine_body(machine_id)?;
                compiled.compiled_block_if_ready(machine_id, target, body)
            })
            .map(|(compiled_machine, compiled_block)| {
                (
                    std::sync::Arc::clone(&compiled_machine.pools.places),
                    compiled_block.retire_places,
                    compiled_block.retire_has_primitive_locals,
                )
            });
        let (places_arc, range, retire_has_primitive_locals, used_compiled) =
            if let Some((pool_places, retire_range, has_primitive_locals)) = compiled_retire {
                if retire_range.len == 0 {
                    return Ok(());
                }
                (pool_places, retire_range, has_primitive_locals, true)
            } else if let Some(entry_places) =
                self.retired_on_block_entry.get(&(machine_id, target))
            {
                if entry_places.is_empty() {
                    return Ok(());
                }
                let length = u32::try_from(entry_places.len()).map_err(|_| malformed())?;
                (
                    std::sync::Arc::clone(entry_places),
                    crate::instructions::vm::VmPoolRange {
                        start: 0,
                        len: length,
                    },
                    true,
                    false,
                )
            } else {
                let (machine, body) = self.program.verified_machine_with_body(machine_id)?;
                let target_slot = body
                    .block_slot(target)
                    .ok_or(TerminalInterpretError::VerifiedBlockMissing)?;
                let dominators = body.dominators(machine.entry);
                let mut retired_places = Vec::new();
                for block_index in 0..body.block_count() {
                    if block_index == target_slot {
                        body.for_each_block_structural_result(block_index, |result| {
                            retired_places.push(result.place);
                        });
                    } else if !dominators.dominates_slots(block_index, target_slot) {
                        if let Some(fields) = body.block_fields(block_index) {
                            retired_places.extend(
                                fields
                                    .structural_parameters
                                    .iter()
                                    .map(|parameter| parameter.place),
                            );
                        }
                        body.for_each_block_structural_result(block_index, |result| {
                            retired_places.push(result.place);
                        });
                    }
                }
                let entry_places: std::sync::Arc<[PlaceId]> = retired_places.into();
                self.retired_on_block_entry
                    .insert((machine_id, target), std::sync::Arc::clone(&entry_places));
                if entry_places.is_empty() {
                    return Ok(());
                }
                let length = u32::try_from(entry_places.len()).map_err(|_| malformed())?;
                (
                    entry_places,
                    crate::instructions::vm::VmPoolRange {
                        start: 0,
                        len: length,
                    },
                    true,
                    false,
                )
            };
        let places = range.slice(&places_arc);
        let has_affine = !self.live_affine_frontier.is_empty();
        let has_claims = !self.live_claims.is_empty();
        let has_structural = !self.structural_values.is_empty();
        let has_linear = !self.linear_homes.is_empty();
        let has_agg = !self.aggregate_argument_backings.is_empty();
        let has_arrays = !self.scalar_array_values.is_empty();
        let has_bytes = !self.byte_sequence_values.is_empty();
        let has_loans = !self.primitive_loan_values.is_empty();
        let has_views = !self.element_view_values.is_empty();
        if !has_affine
            && !has_claims
            && !has_structural
            && !has_linear
            && !has_agg
            && !has_arrays
            && !has_bytes
            && !has_loans
            && !has_views
        {
            return Ok(());
        }
        if used_compiled && places.len() > 8 {
            let last_index = places.len() - 1;
            let first_retire = places[0];
            let last_retire = places[last_index];
            let first_raw = first_retire.get();
            let is_contiguous = last_retire.get() - first_raw == last_index as u64;
            let in_retire_set = |place: PlaceId| -> bool {
                if place < first_retire || place > last_retire {
                    return false;
                }
                if is_contiguous || place == first_retire || place == last_retire {
                    return true;
                }
                let offset = (place.get() - first_raw) as usize;
                (offset < last_index && places[offset] == place)
                    || places[1..last_index].binary_search(&place).is_ok()
            };
            if has_affine {
                if self.live_affine_frontier.len() < places.len() {
                    if self
                        .live_affine_frontier
                        .iter()
                        .any(|entry| in_retire_set(entry.place))
                    {
                        return Err(TerminalInterpretError::AffineFrontierMismatch);
                    }
                } else if places
                    .iter()
                    .any(|&place| self.live_affine_discard_at(place).is_some())
                {
                    return Err(TerminalInterpretError::AffineFrontierMismatch);
                }
            }
            if has_claims {
                if self.live_claims.len() < places.len() {
                    if self
                        .live_claims
                        .values()
                        .any(|claim| claim.place.is_some_and(in_retire_set))
                    {
                        return Err(TerminalInterpretError::AffineFrontierMismatch);
                    }
                } else if places.iter().any(|&place| {
                    crate::engine::custody::place_is_claimed(&self.live_claims, place)
                }) {
                    return Err(TerminalInterpretError::AffineFrontierMismatch);
                }
            }
            if has_structural {
                if retire_has_primitive_locals {
                    let (machine, body) = self.program.verified_machine_with_body(machine_id)?;
                    for &place in places {
                        if let Some(previous) = self.structural_values.remove(&place) {
                            let root = StructuralRuntimePlace::from(&previous);
                            if local_type(machine, body, place).is_some() {
                                self.structural_primitive_storage.remove(&root);
                            }
                        }
                    }
                } else if self.structural_values.len() < places.len() {
                    self.structural_values
                        .retain(|&place, _| !in_retire_set(place));
                } else {
                    for &place in places {
                        self.structural_values.remove(&place);
                    }
                }
            }
            if has_linear {
                if self.linear_homes.len() < places.len() {
                    self.linear_homes.retain(|&place, _| !in_retire_set(place));
                } else {
                    for &place in places {
                        self.linear_homes.remove(&place);
                    }
                }
            }
            if has_agg {
                if self.aggregate_argument_backings.len() < places.len() {
                    self.aggregate_argument_backings
                        .retain(|&place, _| !in_retire_set(place));
                } else {
                    for &place in places {
                        self.aggregate_argument_backings.remove(&place);
                    }
                }
            }
            if has_arrays {
                for &place in places {
                    self.scalar_array_values.remove(&place);
                }
            }
            if has_bytes {
                if self.byte_sequence_values.len() < places.len() {
                    self.byte_sequence_values
                        .retain(|&place, _| !in_retire_set(place));
                } else {
                    for &place in places {
                        self.byte_sequence_values.remove(&place);
                    }
                }
            }
            if has_loans {
                if self.primitive_loan_values.len() < places.len() {
                    self.primitive_loan_values
                        .retain(|&place, _| !in_retire_set(place));
                } else {
                    for &place in places {
                        self.primitive_loan_values.remove(&place);
                    }
                }
            }
            if has_views {
                if self.element_view_values.len() < places.len() {
                    self.element_view_values
                        .retain(|&place, _| !in_retire_set(place));
                } else {
                    for &place in places {
                        self.element_view_values.remove(&place);
                    }
                }
            }
            return Ok(());
        }
        let machine_with_body = if has_structural && retire_has_primitive_locals {
            Some(self.program.verified_machine_with_body(machine_id)?)
        } else {
            None
        };
        for &place in places {
            if (has_affine && self.live_affine_discard_at(place).is_some())
                || (has_claims
                    && crate::engine::custody::place_is_claimed(&self.live_claims, place))
            {
                return Err(TerminalInterpretError::AffineFrontierMismatch);
            }
            if has_structural
                && let Some(previous) = self.structural_values.remove(&place)
                && let Some((machine, body)) = machine_with_body
                && local_type(machine, body, place).is_some()
            {
                let root = StructuralRuntimePlace::from(&previous);
                self.structural_primitive_storage.remove(&root);
            }
            if has_linear {
                self.linear_homes.remove(&place);
            }
            if has_agg {
                self.aggregate_argument_backings.remove(&place);
            }
            if has_arrays {
                self.scalar_array_values.remove(&place);
            }
            if has_bytes {
                self.byte_sequence_values.remove(&place);
            }
            if has_loans {
                self.primitive_loan_values.remove(&place);
            }
            if has_views {
                self.element_view_values.remove(&place);
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn retains_entry_array_element(
        &self,
        home: &PrimitiveStorageHome,
        index: usize,
    ) -> bool {
        self.owned_array_home(home).is_ok()
            && self
                .frame_array(home.depth, home.place)
                .is_some_and(|array| {
                    array.structural_type == home.structural_type && index < array.len()
                })
    }

    pub(crate) fn owned_array_home(
        &self,
        home: &PrimitiveStorageHome,
    ) -> Result<MachineId, TerminalInterpretError> {
        let owner_machine =
            *crate::storage_primitives::frame_fields!(self, home.depth => current_machine);
        if owner_machine != home.machine {
            return Err(malformed());
        }
        Ok(owner_machine)
    }
}
