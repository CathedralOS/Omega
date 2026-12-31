// Resolves a `PrimitiveStorageHome` and structural path into a concrete `PrimitiveStorage` endpoint across references, views, arrays, and fields.

use super::*;

impl TerminalExecution<'_> {
    pub(crate) fn primitive_home_access(
        &self,
        home: PrimitiveStorageHome,
        writing: bool,
        path: &[StructuralPathSegment],
    ) -> Result<(PrimitiveStorage, ScalarType, bool), TerminalInterpretError> {
        self.primitive_home_access_within(home, writing, path, None)
    }

    pub(super) fn primitive_home_access_within(
        &self,
        home: PrimitiveStorageHome,
        writing: bool,
        path: &[StructuralPathSegment],
        replaced: Option<&[StructuralPathSegment]>,
    ) -> Result<(PrimitiveStorage, ScalarType, bool), TerminalInterpretError> {
        let place = home.place;
        let (
            machine_id,
            structural_values,
            scalar_array_values,
            byte_sequence_values,
            primitive_loan_values,
            element_view_values,
            aggregate_argument_backings,
        ) = crate::storage_primitives::frame_fields!(
            self,
            home.depth =>
                current_machine,
                structural_values,
                scalar_array_values,
                byte_sequence_values,
                primitive_loan_values,
                element_view_values,
                aggregate_argument_backings
        );
        let machine_id = *machine_id;
        if machine_id != home.machine {
            return Err(malformed());
        }
        if home.depth == self.call_stack.current()
            && let Some(element) = self.byte_element_storage(
                place,
                path,
                if writing {
                    StructuralAccess::MutableBorrow
                } else {
                    StructuralAccess::SharedBorrow
                },
            )?
        {
            let (_, shared_view) = self.primitive_home_contract(home, writing, path, replaced)?;
            return Ok((
                element.storage,
                ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 8).map_err(|_| malformed())?,
                ),
                shared_view,
            ));
        }
        if path.contains(&StructuralPathSegment::Referent) {
            self.primitive_home_contract(home, writing, path, replaced)?;
            let owner = structural_values.require(&place)?;
            if owner.structural_type != home.structural_type {
                return Err(malformed());
            }
            if let Some(storage) = self.reference_primitive_access(owner, writing, path)? {
                return Ok(storage);
            }
        }
        if let Some(loan) = element_view_values.get(&place) {
            self.primitive_home_contract(home, writing, path, replaced)?;
            let owner = structural_values.require(&place)?;
            if owner.structural_type != home.structural_type || !loan.matches_descriptor_home(owner)
            {
                return Err(malformed());
            }
            return loan.scalar_storage(self, path, writing);
        }
        let (machine, body) = self.program.verified_machine_with_body(machine_id)?;
        if let Some(loan) = primitive_loan_values.get(&place) {
            let parameter = body
                .structural_parameter(machine, place)
                .ok_or(malformed())?;
            if !path.is_empty()
                || structural_values.get(&place) != Some(&loan.referent)
                || loan.referent.structural_type != home.structural_type
                || parameter.structural_type != home.structural_type
                || parameter.access != loan.access
                || parameter.multiplicity != StructuralMultiplicity::Unrestricted
                || if writing {
                    !matches!(loan.access, terminal_psi::exclusive_borrow_pair_pattern!())
                } else {
                    !matches!(loan.access, terminal_psi::reading_borrow_pair_pattern!())
                }
            {
                return Err(malformed());
            }
            return Ok((loan.storage.clone(), loan.scalar_type, loan.shared_view));
        }
        let (structural_type, shared_view) =
            self.primitive_home_contract(home, writing, path, replaced)?;
        if let Some(backing) = aggregate_argument_backings.get(&place) {
            if let Some(region) = backing.region {
                let (storage, scalar_type, _) = self.aggregate_view_primitive_access(
                    &backing.value,
                    crate::storage::reference::AggregateViewTip::Aggregate {
                        view: region,
                        backing: backing.value.structural_type,
                    },
                    path,
                    backing.collection_home.as_ref(),
                    writing,
                )?;
                return Ok((storage, scalar_type, shared_view));
            }
            let region = backing.byte_region.as_ref().ok_or(malformed())?;
            let (storage, scalar_type) =
                self.captured_byte_region_access(&backing.value, region, path)?;
            return Ok((storage, scalar_type, shared_view));
        }
        if let Some(binding) = byte_sequence_values.get(&place) {
            let descriptor = structural_values.require(&place)?;
            let [StructuralPathSegment::FixedIndex(index)] = path else {
                return Err(malformed());
            };
            let scalar_type = self.byte_element_scalar(structural_type, path)?;
            let byte_type = IntegerType::new(IntegerSign::Unsigned, 8).map_err(|_| malformed())?;
            if descriptor.structural_type != structural_type
                || scalar_type != ScalarType::Integer(byte_type)
            {
                return Err(malformed());
            }
            let element = self.bound_byte_element_storage(
                descriptor,
                binding,
                *index,
                if writing {
                    StructuralAccess::MutableBorrow
                } else {
                    StructuralAccess::SharedBorrow
                },
            )?;
            return Ok((element.storage, scalar_type, shared_view));
        }
        let projection_type = if writing {
            terminal_semantics::primitive_projection_type
        } else {
            terminal_semantics::primitive_read_projection_type
        };
        let types = self.structural_types();
        let scalar_type = projection_type(types, structural_type, path).ok_or(malformed())?;
        let canonical_path = if writing {
            terminal_semantics::canonical_primitive_path
        } else {
            terminal_semantics::canonical_primitive_read_path
        };
        let path = canonical_path(types, structural_type, path).ok_or(malformed())?;
        let path = path.as_slice();
        if let Some(array) = scalar_array_values.backing(&place) {
            if array.structural_type != structural_type || structural_values.contains_key(&place) {
                return Err(malformed());
            }
            let mut carrier = structural_type;
            let mut leaf_offset = 0_u64;
            for segment in path {
                let semantic_vocabulary::CanonicalStructuralPathSegment::FixedIndex(index) =
                    segment
                else {
                    return Err(malformed());
                };
                let terminal_psi::StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                } = self.structural_declaration(carrier)?.shape
                else {
                    return Err(malformed());
                };
                if *index >= length {
                    return Err(malformed());
                }
                let types = self.structural_types();
                let leaf_count = match types.declaration(&element)?.shape {
                    terminal_psi::StructuralTypeShape::PrimitiveScalar(_) => 1,
                    terminal_psi::StructuralTypeShape::Opaque
                    | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                    | terminal_psi::StructuralTypeShape::Reference { .. }
                    | terminal_psi::StructuralTypeShape::ByteSequence(_)
                    | terminal_psi::StructuralTypeShape::ElementView { .. }
                    | terminal_psi::StructuralTypeShape::Record { .. }
                    | terminal_psi::StructuralTypeShape::FixedArray { .. }
                    | terminal_psi::StructuralTypeShape::Sum { .. }
                    | terminal_psi::StructuralTypeShape::Mixed { .. }
                    | terminal_psi::StructuralTypeShape::TargetSum { .. }
                    | terminal_psi::StructuralTypeShape::AtomicCell(_)
                    | terminal_psi::StructuralTypeShape::TypeParameter => {
                        types.scalar_array_leaf_shape(element).ok_or(malformed())?.1
                    }
                };
                leaf_offset = leaf_offset
                    .checked_add(index.checked_mul(leaf_count).ok_or(malformed())?)
                    .ok_or(malformed())?;
                carrier = element;
            }
            let index = usize::try_from(leaf_offset).map_err(|_| malformed())?;
            if !array
                .cell(index)
                .is_some_and(|value| value.scalar_type() == scalar_type)
            {
                return Err(malformed());
            }
            return Ok((
                PrimitiveStorage::canonical(PrimitiveStorageEndpoint::OwnedArrayElement {
                    home,
                    index,
                }),
                scalar_type,
                shared_view,
            ));
        }
        let view = crate::engine::custody::verified_structural_place(structural_values, place)?;
        if view.structural_type != structural_type {
            return Err(malformed());
        }
        self.primitive_view_access(view, path, scalar_type, shared_view)
    }

    pub(crate) fn primitive_view_access(
        &self,
        view: &TerminalStructuralValue,
        path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
        shared_view: bool,
    ) -> Result<(PrimitiveStorage, ScalarType, bool), TerminalInterpretError> {
        self.resolve_scalar_view_storage(
            view,
            path,
            scalar_type,
            ScalarStorageObservation::OrdinaryReference { shared_view },
        )
    }

    pub(crate) fn boundary_scalar_storage(
        &self,
        view: &TerminalStructuralValue,
        path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
        access: StructuralAccess,
    ) -> Result<(PrimitiveStorage, ScalarType, bool), TerminalInterpretError> {
        let observation = match access {
            StructuralAccess::Owned => ScalarStorageObservation::OwnedSnapshot,
            StructuralAccess::MutableBorrow => ScalarStorageObservation::ExclusiveSnapshot,
            StructuralAccess::SharedBorrow => {
                ScalarStorageObservation::OrdinaryReference { shared_view: true }
            }
            _ => return Err(malformed()),
        };
        self.resolve_scalar_view_storage(view, path, scalar_type, observation)
    }

    fn resolve_scalar_view_storage(
        &self,
        view: &TerminalStructuralValue,
        path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
        observation: ScalarStorageObservation,
    ) -> Result<(PrimitiveStorage, ScalarType, bool), TerminalInterpretError> {
        if path.contains(&semantic_vocabulary::CanonicalStructuralPathSegment::Referent) {
            let physical = terminal_semantics::canonical_structural_storage_path(
                self.structural_types(),
                view.structural_type,
                path,
            )
            .ok_or(malformed())?;
            let resolved = self
                .reference_primitive_access(view, false, &physical)?
                .ok_or(malformed())?;
            if resolved.1 != scalar_type {
                return Err(malformed());
            }
            return Ok(resolved);
        }
        let shared_view = matches!(
            observation,
            ScalarStorageObservation::OrdinaryReference { shared_view: true }
        );
        let backing_view = view;
        let mut projected = view.clone();
        let mut carrier = view.structural_type;
        let mut selected_case = None;
        for (position, segment) in path.iter().enumerate() {
            let declaration = self.structural_declaration(carrier)?;
            match (segment, &declaration.shape) {
                (
                    semantic_vocabulary::CanonicalStructuralPathSegment::Case(case),
                    terminal_psi::sum_or_mixed_shape_pattern!(cases),
                ) => {
                    if selected_case.is_some() {
                        return Err(malformed());
                    }
                    let actual = self
                        .case_at(&StructuralRuntimePlace::from(&projected))
                        .ok_or(malformed())?;
                    if actual.structural_type != carrier || actual.case != *case {
                        return Err(malformed());
                    }
                    selected_case = Some(
                        cases
                            .iter()
                            .find(|row| row.id == *case)
                            .ok_or(malformed())?,
                    );
                }
                (semantic_vocabulary::CanonicalStructuralPathSegment::Field(identity), _) => {
                    let payload_case = selected_case.as_ref().map(|case| case.id);
                    let fields = if let Some(case) = selected_case.take() {
                        case.fields.as_slice()
                    } else {
                        declaration.shape.direct_fields().ok_or(malformed())?
                    };
                    let field = live_field_by_id(fields, *identity).ok_or(malformed())?;
                    // Atomic fields cannot be observed as ordinary scalar fields unless
                    // we are taking an exclusive snapshot; atomic operations route
                    // through `atomic_cell_storage` instead.
                    if position + 1 == path.len()
                        && (!matches!(
                            field.field_type,
                            terminal_psi::StructuralFieldType::Atomic(_)
                                | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                        ) || matches!(observation, ScalarStorageObservation::ExclusiveSnapshot))
                        && field.field_type.scalar_type() == Some(scalar_type)
                    {
                        if projected.opaque_identity != backing_view.opaque_identity
                            || !projected.path.starts_with(&backing_view.path)
                        {
                            return Err(malformed());
                        }
                        if self.has_reference_byte_region_for(backing_view.opaque_identity) {
                            let mut leaf_path = Vec::with_capacity(
                                projected.path.len() + 1 + usize::from(payload_case.is_some()),
                            );
                            leaf_path.extend_from_slice(&projected.path);
                            if let Some(case) = payload_case {
                                leaf_path.push(StructuralPathSegment::Case(case));
                            }
                            leaf_path.push(StructuralPathSegment::Field(field.identity));
                            if let Some((storage, logical_scalar)) =
                                self.reference_byte_region_access_at_path(backing_view, &leaf_path)?
                            {
                                if logical_scalar != scalar_type
                                    || matches!(
                                        field.field_type,
                                        terminal_psi::StructuralFieldType::Atomic(_)
                                            | terminal_psi::StructuralFieldType::AtomicBoundedInteger(
                                                _
                                            )
                                    )
                                {
                                    return Err(malformed());
                                }
                                return Ok((storage, scalar_type, shared_view));
                            }
                        }
                        return Ok((
                            PrimitiveStorage::canonical(PrimitiveStorageEndpoint::ScalarField(
                                if payload_case.is_some() {
                                    StructuralScalarRuntimeField::case_payload(
                                        StructuralRuntimePlace::from(&projected),
                                        field.id,
                                    )
                                } else {
                                    StructuralScalarRuntimeField::member(
                                        StructuralRuntimePlace::from(&projected),
                                        field.id,
                                    )
                                },
                            )),
                            scalar_type,
                            shared_view,
                        ));
                    }
                    let Some(child) = field.field_type.as_structural() else {
                        return Err(malformed());
                    };
                    if let Some(case) = payload_case {
                        projected.path.push(StructuralPathSegment::Case(case));
                    }
                    projected
                        .path
                        .push(StructuralPathSegment::Field(field.identity));
                    carrier = child;
                }
                (
                    semantic_vocabulary::CanonicalStructuralPathSegment::FixedIndex(index),
                    terminal_psi::StructuralTypeShape::FixedArray {
                        element,
                        length: terminal_psi::ArrayExtent::Literal(length),
                    },
                ) if index < length => {
                    projected
                        .path
                        .push(StructuralPathSegment::FixedIndex(*index));
                    carrier = *element;
                }
                _ => return Err(malformed()),
            }
        }
        projected.structural_type = carrier;
        let view = &projected;
        if let Some((storage, logical_scalar)) =
            self.reference_byte_region_access(backing_view, view)?
        {
            if logical_scalar != scalar_type {
                return Err(malformed());
            }
            return Ok((storage, scalar_type, shared_view));
        }
        if let Some((StructuralPathSegment::FixedIndex(index), parent_path)) =
            view.path.split_last()
        {
            let array = StructuralRuntimePlace {
                opaque_identity: view.opaque_identity,
                path: parent_path.to_vec(),
            };
            if let Some(length) = self.runtime_byte_array_length(&array)? {
                let byte_type =
                    IntegerType::new(IntegerSign::Unsigned, 8).map_err(|_| malformed())?;
                let index = usize::try_from(*index).map_err(|_| malformed())?;
                if scalar_type != ScalarType::Integer(byte_type)
                    || index >= length
                    || self
                        .structural_primitive_storage
                        .contains_key(&StructuralRuntimePlace::from(view))
                {
                    return Err(malformed());
                }
                return Ok((
                    PrimitiveStorage::canonical(PrimitiveStorageEndpoint::ArrayElement {
                        array: array.into(),
                        index,
                    }),
                    scalar_type,
                    shared_view,
                ));
            }
        }
        if StructuralRuntimePlace::has_prefix_in(
            self.structural_byte_storage.as_map(),
            view.opaque_identity,
            &view.path,
        ) {
            return Err(malformed());
        }
        if let Some((StructuralPathSegment::Field(identity), parent_path)) = view.path.split_last()
        {
            let field = self.scalar_leaf_field(
                view,
                *identity,
                parent_path,
                scalar_type,
                ScalarStorageObservation::OrdinaryReference { shared_view },
            )?;
            return Ok((
                PrimitiveStorage::canonical(PrimitiveStorageEndpoint::ScalarField(field)),
                scalar_type,
                shared_view,
            ));
        }
        Ok((
            PrimitiveStorage::canonical(PrimitiveStorageEndpoint::Scalar(
                StructuralRuntimePlace::from(view),
            )),
            scalar_type,
            shared_view,
        ))
    }

    pub(crate) fn atomic_cell_storage(
        &self,
        parent: &TerminalStructuralValue,
        view: Option<crate::storage::reference::AggregateViewTip>,
        path: &[StructuralPathSegment],
    ) -> Result<(PrimitiveStorage, ScalarType), TerminalInterpretError> {
        let declared = match view {
            None => parent.structural_type,
            Some(crate::storage::reference::AggregateViewTip::Aggregate { view, backing })
                if backing == parent.structural_type =>
            {
                view.structural_type
            }
            Some(_) => return Err(malformed()),
        };
        let types = self.structural_types();
        let cell = terminal_semantics::atomic_cell_type(types.values(), declared, path)
            .ok_or(malformed())?;
        let scalar = cell.scalar_type();
        let endpoint = if let Some((StructuralPathSegment::Field(identity), prefix)) =
            path.split_last()
        {
            let field = terminal_semantics::runtime_structural_field(types, declared, path)
                .ok_or(malformed())?;
            if field.identity != *identity || field.field_type.atomic_cell_type() != Some(cell) {
                return Err(malformed());
            }
            let (canonical, _) =
                terminal_semantics::static_field_projection(types, declared, prefix, field.id)
                    .ok_or(malformed())?;
            PrimitiveStorageEndpoint::ScalarField(
                self.observed_field_cell_in(parent, view, &canonical, field.id)?,
            )
        } else {
            if !path.is_empty()
                || self.structural_declaration(declared)?.shape
                    != terminal_psi::StructuralTypeShape::AtomicCell(cell)
            {
                return Err(malformed());
            }
            let mut leaf = parent.clone();
            leaf.structural_type = declared;
            match leaf.path.split_last() {
                Some((StructuralPathSegment::Field(identity), prefix)) => {
                    PrimitiveStorageEndpoint::ScalarField(self.scalar_leaf_field(
                        &leaf,
                        *identity,
                        prefix,
                        scalar,
                        ScalarStorageObservation::AtomicEvent,
                    )?)
                }
                _ if view.is_none() => {
                    PrimitiveStorageEndpoint::Scalar(StructuralRuntimePlace::from(&leaf))
                }
                _ => return Err(malformed()),
            }
        };
        Ok((PrimitiveStorage::canonical(endpoint), scalar))
    }

    fn scalar_leaf_field(
        &self,
        view: &TerminalStructuralValue,
        identity: terminal_psi::TerminalIdentityIndex,
        parent_path: &[StructuralPathSegment],
        scalar_type: ScalarType,
        observation: ScalarStorageObservation,
    ) -> Result<StructuralScalarRuntimeField, TerminalInterpretError> {
        let shared_view = matches!(
            observation,
            ScalarStorageObservation::OrdinaryReference { shared_view: true }
        );
        let root = self
            .live_structural_values()
            .filter(|value| value.path.is_empty())
            .find_map(|value| {
                (value.opaque_identity == view.opaque_identity).then_some(value.structural_type)
            })
            .ok_or(malformed())?;
        let parent = resolve_structural_path_type(&self.structural_types(), root, parent_path)?;
        let declaration = self.structural_declaration(parent)?;
        let parent_place = StructuralRuntimePlace {
            opaque_identity: view.opaque_identity,
            path: parent_path.to_vec(),
        };
        let member = match &declaration.shape {
            terminal_psi::record_or_mixed_shape_pattern!(fields) => {
                terminal_psi::live_field_by_identity(fields, identity)
            }
            terminal_psi::StructuralTypeShape::Opaque
            | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
            | terminal_psi::StructuralTypeShape::Reference { .. }
            | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
            | terminal_psi::StructuralTypeShape::ByteSequence(_)
            | terminal_psi::StructuralTypeShape::ElementView { .. }
            | terminal_psi::StructuralTypeShape::FixedArray { .. }
            | terminal_psi::StructuralTypeShape::Sum { .. }
            | terminal_psi::StructuralTypeShape::AtomicCell(_)
            | terminal_psi::StructuralTypeShape::TypeParameter => None,
        };
        let payload = match &declaration.shape {
            terminal_psi::sum_or_mixed_shape_pattern!(cases) => {
                let stored = self.require_case(&parent_place)?;
                if stored.structural_type != parent {
                    return Err(malformed());
                }
                let selected =
                    terminal_psi::find_structural_case(cases, stored.case).ok_or(malformed())?;
                terminal_psi::live_field_by_identity(&selected.fields, identity)
            }
            terminal_psi::StructuralTypeShape::Opaque
            | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
            | terminal_psi::StructuralTypeShape::Reference { .. }
            | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
            | terminal_psi::StructuralTypeShape::ByteSequence(_)
            | terminal_psi::StructuralTypeShape::ElementView { .. }
            | terminal_psi::StructuralTypeShape::Record { .. }
            | terminal_psi::StructuralTypeShape::FixedArray { .. }
            | terminal_psi::StructuralTypeShape::AtomicCell(_)
            | terminal_psi::StructuralTypeShape::TypeParameter => None,
        };
        let (field, namespace) = match (member, payload) {
            (Some(field), None) => (field, StructuralFieldNamespace::Member),
            (None, Some(field)) => (field, StructuralFieldNamespace::CasePayload),
            _ => return Err(malformed()),
        };
        if matches!(observation, ScalarStorageObservation::AtomicEvent) {
            let actual = field.field_type.atomic_cell_type().ok_or(malformed())?;
            if actual.scalar_type() != scalar_type
                || self.structural_declaration(view.structural_type)?.shape
                    != terminal_psi::StructuralTypeShape::AtomicCell(actual)
            {
                return Err(malformed());
            }
            return Ok(StructuralScalarRuntimeField {
                parent: parent_place,
                namespace,
                field: field.id,
            });
        }
        let access = if shared_view {
            StructuralAccess::SharedBorrow
        } else {
            let types = self.structural_types();
            let expected = types.declaration(&view.structural_type)?;
            let selected = terminal_semantics::borrowed_field_presentation(
                &field.field_type,
                StructuralAccess::MutableBorrow,
                Some(expected),
            )
            .and_then(|leaf| leaf.leaf_declaration(types.values()))
            .ok_or(malformed())?;
            if selected.id != view.structural_type {
                return Err(malformed());
            }
            StructuralAccess::MutableBorrow
        };
        let Some(terminal_psi::StructuralTypeShape::PrimitiveScalar(stored_type)) =
            field.field_type.shared_observation_shape()
        else {
            return Err(malformed());
        };
        if !terminal_semantics::scalar_reference_view_admits(access, stored_type, scalar_type) {
            return Err(malformed());
        }
        let cell = StructuralScalarRuntimeField {
            parent: parent_place,
            namespace,
            field: field.id,
        };
        Ok(cell)
    }
}
