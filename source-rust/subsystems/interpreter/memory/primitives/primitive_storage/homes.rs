// Captures primitive storage homes and loans, validates home access contracts, and resolves byte-element and aggregate-view endpoints.

use super::*;

impl TerminalExecution<'_> {
    pub(crate) fn array_cell(
        &self,
        storage: &PrimitiveStorage,
    ) -> Result<Option<ArrayCell>, TerminalInterpretError> {
        use crate::boundary::structural_inputs::byte_arrays::storage::ArrayStorageHome;
        let (home, index) = match &storage.endpoint {
            PrimitiveStorageEndpoint::OwnedArrayElement { home, index } => (*home, *index),
            PrimitiveStorageEndpoint::ArrayElement { array, index } => {
                let (depth, place, structural_type) = match array.home {
                    ArrayStorageHome::Frame {
                        depth,
                        place,
                        structural_type,
                    } => (depth, place, structural_type),
                    ArrayStorageHome::Component => return Ok(None),
                    ArrayStorageHome::Runtime => {
                        let length = self
                            .runtime_byte_array_length(&array.referent)?
                            .ok_or_else(malformed)?;
                        if *index >= length {
                            return Err(malformed());
                        }
                        return Ok(Some(ArrayCell::Structural {
                            array: array.referent.clone(),
                            index: *index,
                        }));
                    }
                };
                let (start, end) = self.frame_byte_array_window(array)?;
                let index = start
                    .checked_add(*index)
                    .filter(|index| *index < end)
                    .ok_or(malformed())?;
                let machine =
                    *crate::storage_primitives::frame_fields!(self, depth => current_machine);
                (
                    crate::storage::primitive_storage::PrimitiveStorageHome::captured_frame(
                        depth,
                        machine,
                        place,
                        structural_type,
                    ),
                    index,
                )
            }
            PrimitiveStorageEndpoint::CaseTagByte { .. }
            | PrimitiveStorageEndpoint::RepresentationByte(_)
            | PrimitiveStorageEndpoint::Projection { .. }
            | PrimitiveStorageEndpoint::Scalar(_)
            | PrimitiveStorageEndpoint::ScalarField(_)
            | PrimitiveStorageEndpoint::ViewByte { .. } => return Ok(None),
        };
        self.owned_array_home(&home)?;
        let (depth, place, structural_type) = home.scalar_array_frame();
        let array = self.frame_array(depth, place).ok_or(malformed())?;
        if array.structural_type != structural_type || index >= array.len() {
            return Err(malformed());
        }
        Ok(Some(ArrayCell::Frame { home, index }))
    }

    // Invalidates stored provenance for the mutated cell (and verifies that
    // array writes still hit a resident cell) after an in-place write.
    pub(crate) fn record_original_scalar_write(
        &mut self,
        storage: &PrimitiveStorage,
    ) -> Result<(), TerminalInterpretError> {
        let changed = match &storage.endpoint {
            PrimitiveStorageEndpoint::Projection { fragments, .. } => {
                for fragment in fragments {
                    self.record_original_scalar_write(&fragment.storage)?;
                }
                return Ok(());
            }
            PrimitiveStorageEndpoint::Scalar(home) => {
                self.invalidate_stored_provenance(home);
                return Ok(());
            }
            PrimitiveStorageEndpoint::ScalarField(field) => {
                self.invalidate_stored_provenance(&field.parent);
                return Ok(());
            }
            PrimitiveStorageEndpoint::ArrayElement { array, index } => {
                if *index >= self.stored_byte_array_length(array)? {
                    return Err(malformed());
                }
                let mut selected = array.referent.clone();
                selected.path.push(StructuralPathSegment::FixedIndex(
                    u64::try_from(*index).map_err(|_| malformed())?,
                ));
                Some(selected)
            }
            PrimitiveStorageEndpoint::OwnedArrayElement { .. } => None,
            PrimitiveStorageEndpoint::RepresentationByte(_)
            | PrimitiveStorageEndpoint::CaseTagByte { .. }
            | PrimitiveStorageEndpoint::ViewByte { .. } => return Err(malformed()),
        };
        let physical = match self.array_cell(storage)? {
            Some(ArrayCell::Frame { home, index }) => {
                self.owned_array_home(&home)?;
                let (depth, place, structural_type) = home.scalar_array_frame();
                let array = self.frame_array(depth, place).ok_or(malformed())?;
                if !matches!(
                    array.cell(index),
                    Some(crate::storage::scalar_storage::ScalarCell::Resident { .. })
                ) {
                    return Err(malformed()
                        .in_argument_preparation("original frame write lost its resident cell"));
                }
                let path = self
                    .structural_types()
                    .scalar_array_leaf_path(
                        structural_type,
                        u64::try_from(index).map_err(|_| malformed())?,
                    )
                    .ok_or(malformed())?;
                Some(StructuralRuntimePlace {
                    opaque_identity: array.storage_identity.ok_or(malformed())?,
                    path,
                })
            }
            Some(ArrayCell::Structural { array, index }) => {
                if self
                    .structural_byte_storage
                    .require(&array)?
                    .capture_scalar(index)?
                    .1
                    .is_none()
                {
                    return Err(malformed().in_argument_preparation(
                        "original structural write lost its resident cell",
                    ));
                }
                None
            }
            None => return Err(malformed()),
        };
        for owner in changed.into_iter().chain(physical) {
            self.invalidate_stored_provenance(&owner);
        }
        Ok(())
    }
    pub(crate) fn capture_primitive_loan(
        &self,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
        identity_cursor: &mut Option<u64>,
    ) -> Result<PrimitiveLoan, TerminalInterpretError> {
        let terminal_psi::StructuralTypeShape::PrimitiveScalar(expected) = self
            .structural_declaration(parameter.structural_type)?
            .shape
        else {
            return Err(malformed());
        };
        if parameter.access != argument.access
            || !matches!(
                parameter.access,
                StructuralAccess::SharedBorrow
                    | StructuralAccess::MutableBorrow
                    | StructuralAccess::WriteOnlyBorrow
            )
            || parameter.multiplicity != StructuralMultiplicity::Unrestricted
        {
            return Err(malformed());
        }
        if argument.path.is_empty()
            && let Some(loan) = self.primitive_loan_values.get(&argument.place)
        {
            let value = self.structural_value(argument.place)?;
            if *value != loan.referent
                || value.structural_type != parameter.structural_type
                || (parameter.access != StructuralAccess::SharedBorrow
                    && loan.access == StructuralAccess::SharedBorrow)
                || (parameter.access == StructuralAccess::SharedBorrow
                    && loan.access == StructuralAccess::WriteOnlyBorrow)
                || (parameter.access == StructuralAccess::MutableBorrow
                    && loan.access == StructuralAccess::WriteOnlyBorrow)
            {
                return Err(malformed());
            }
            let mut rebound = loan.clone();
            rebound.access = parameter.access;
            return Ok(rebound);
        }
        let retained_reference = if let Some(crossing) = argument
            .path
            .iter()
            .rposition(|segment| *segment == StructuralPathSegment::Referent)
            .filter(|crossing| *crossing + 1 == argument.path.len())
        {
            let carrier = self.resolve_live_projection(
                argument.place,
                &argument.path[..crossing],
                argument.access,
            )?;
            self.reference_referents
                .get(&StructuralRuntimePlace::from(&carrier))
                .and_then(|referent| referent.primitive_loan.as_ref())
        } else {
            None
        };
        let (referent, storage, scalar_type, shared_view) = if let Some(loan) = retained_reference {
            let referent =
                self.resolve_live_projection(argument.place, &argument.path, argument.access)?;
            if referent.structural_type != parameter.structural_type {
                return Err(malformed());
            }
            (
                referent,
                loan.storage.clone(),
                expected,
                parameter.access == StructuralAccess::SharedBorrow,
            )
        } else if let Some(mut element) =
            self.byte_element_storage(argument.place, &argument.path, argument.access)?
        {
            element.referent.structural_type = parameter.structural_type;
            (
                element.referent,
                element.storage,
                ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 8).map_err(|_| malformed())?,
                ),
                parameter.access == StructuralAccess::SharedBorrow,
            )
        } else if self.scalar_array_values.contains_key(&argument.place) {
            let (storage, scalar_type, shared_view) = self.primitive_access(
                argument.place,
                parameter.access != StructuralAccess::SharedBorrow,
                &argument.path,
            )?;
            let (opaque_identity, path) = match &storage.endpoint {
                PrimitiveStorageEndpoint::ArrayElement { array, index } => {
                    let mut path = array.referent.path.clone();
                    path.push(StructuralPathSegment::FixedIndex(
                        u64::try_from(*index).map_err(|_| malformed())?,
                    ));
                    (array.referent.opaque_identity, path)
                }
                PrimitiveStorageEndpoint::OwnedArrayElement { .. } => (
                    self.local_structural_identities
                        .allocate_staged(identity_cursor)?,
                    argument.path.to_vec(),
                ),
                PrimitiveStorageEndpoint::CaseTagByte { .. }
                | PrimitiveStorageEndpoint::RepresentationByte(_)
                | PrimitiveStorageEndpoint::Projection { .. }
                | PrimitiveStorageEndpoint::Scalar(_)
                | PrimitiveStorageEndpoint::ScalarField(_)
                | PrimitiveStorageEndpoint::ViewByte { .. } => return Err(malformed()),
            };
            (
                TerminalStructuralValue {
                    opaque_identity,
                    structural_type: parameter.structural_type,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    path,
                },
                storage,
                scalar_type,
                shared_view,
            )
        } else {
            let projected = self.resolve_live_primitive_projection(
                argument.place,
                &argument.path,
                argument.access,
                parameter.structural_type,
            )?;
            let value = projected.0;
            if value.structural_type != parameter.structural_type {
                return Err(malformed());
            }
            let (storage, scalar_type, shared_view) = match projected.1 {
                Some(storage) => (
                    storage,
                    expected,
                    parameter.access == StructuralAccess::SharedBorrow,
                ),
                None => {
                    let field = if let Some((prefix, field_path)) =
                        scalar_field_projection(&argument.path)
                    {
                        let (carrier, view) = self.resolve_live_view_projection(
                            argument.place,
                            prefix,
                            argument.access,
                        )?;
                        if view.is_none() && self.reference_byte_region(&carrier)?.is_none() {
                            // A field lent under another scalar carrier keeps its own
                            // stored carrier; the loan reads and writes through the
                            // admitted representation view of that storage.
                            let stored = terminal_semantics::runtime_structural_field(
                                self.structural_types(),
                                carrier.structural_type,
                                field_path,
                            )
                            .and_then(|field| field.field_type.scalar_type())
                            .filter(|stored| {
                                terminal_semantics::scalar_reference_view_admits(
                                    parameter.access,
                                    *stored,
                                    expected,
                                )
                            })
                            .unwrap_or(expected);
                            self.scalar_field_at_carrier(carrier, view, field_path, stored)?
                                .map(|observed| (observed.cell, stored))
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some((field, stored)) = field {
                        (
                            PrimitiveStorage {
                                endpoint: PrimitiveStorageEndpoint::ScalarField(field),
                                encoding: (stored != expected).then_some(
                                    PrimitiveStorageEncoding {
                                        source: stored,
                                        view: expected,
                                    },
                                ),
                            },
                            expected,
                            parameter.access == StructuralAccess::SharedBorrow,
                        )
                    } else {
                        self.primitive_view_access(
                            &value,
                            &[],
                            expected,
                            parameter.access == StructuralAccess::SharedBorrow,
                        )?
                    }
                }
            };
            (value, storage, scalar_type, shared_view)
        };
        if scalar_type != expected {
            return Err(malformed());
        }
        Ok(PrimitiveLoan {
            storage,
            scalar_type,
            shared_view,
            access: parameter.access,
            referent,
        })
    }

    pub(super) fn byte_element_storage(
        &self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        access: StructuralAccess,
    ) -> Result<Option<ByteElementStorage>, TerminalInterpretError> {
        let Some((StructuralPathSegment::FixedIndex(index), prefix)) = path.split_last() else {
            return Ok(None);
        };
        let types = self.structural_types();
        let root = self.live_structural_type(place)?;
        if !terminal_semantics::runtime_structural_path_tip(types, root, prefix).is_some_and(
            |row| {
                row.shape.is_borrowed_byte_carrier() || row.shape.is_bounded_owned_byte_sequence()
            },
        ) {
            return Ok(None);
        }
        let source = StructuralArgument {
            place,
            path: (prefix.to_vec()).into(),
            access,
        };
        self.validate_descriptor_borrow(&source, access)?;
        let descriptor = self.resolve_live_projection(source.place, prefix, source.access)?;
        let binding = self.byte_descriptor_binding(&source, &descriptor)?;
        self.bound_byte_element_storage(&descriptor, &binding, *index, access)
            .map(Some)
    }

    pub(crate) fn bound_byte_element_storage(
        &self,
        descriptor: &TerminalStructuralValue,
        binding: &crate::storage::byte_sequences::binding::ByteSequenceBinding,
        index: u64,
        access: StructuralAccess,
    ) -> Result<ByteElementStorage, TerminalInterpretError> {
        use crate::storage::byte_sequences::binding::ByteSequenceBinding;
        if index >= self.byte_descriptor_length(binding, descriptor)? {
            return Err(malformed());
        }
        let mut referent = descriptor.clone();
        referent.qualifications.clear();
        referent.projected_qualifications.clear();
        referent.path.push(StructuralPathSegment::FixedIndex(index));
        let endpoint = match binding {
            ByteSequenceBinding::Representation(view)
                if crate::storage::reference::access_covers(view.access(), access) =>
            {
                PrimitiveStorageEndpoint::RepresentationByte(RepresentationByte {
                    view: std::sync::Arc::clone(view),
                    index: usize::try_from(index).map_err(|_| malformed())?,
                })
            }
            ByteSequenceBinding::Immutable(bytes) if access == StructuralAccess::SharedBorrow => {
                PrimitiveStorageEndpoint::ViewByte {
                    bytes: bytes.clone(),
                    index: usize::try_from(index).map_err(|_| malformed())?,
                }
            }
            ByteSequenceBinding::MutableField { .. } | ByteSequenceBinding::MutableOwner { .. }
                if access == StructuralAccess::SharedBorrow =>
            {
                let (bytes, _) = self.exclusive_owner_bytes(binding)?;
                PrimitiveStorageEndpoint::ViewByte {
                    bytes: bytes.clone(),
                    index: usize::try_from(index).map_err(|_| malformed())?,
                }
            }
            ByteSequenceBinding::MutableArray {
                array,
                array_type,
                offset,
                ..
            } => {
                let extent = self
                    .checked_byte_array_extent(array, *array_type)
                    .ok_or(malformed())?;
                if self.stored_byte_array_length(array)? as u128 != u128::from(extent) {
                    return Err(malformed());
                }
                let index = offset.checked_add(index).ok_or(malformed())?;
                referent.opaque_identity = array.referent.opaque_identity;
                referent.path = array.referent.path.clone();
                referent.path.push(StructuralPathSegment::FixedIndex(index));
                PrimitiveStorageEndpoint::ArrayElement {
                    array: array.clone(),
                    index: usize::try_from(index).map_err(|_| malformed())?,
                }
            }
            ByteSequenceBinding::Immutable(_)
            | ByteSequenceBinding::Representation(_)
            | ByteSequenceBinding::MutableField { .. }
            | ByteSequenceBinding::MutableOwner { .. } => return Err(malformed()),
        };
        Ok(ByteElementStorage {
            storage: PrimitiveStorage::canonical(endpoint),
            referent,
        })
    }

    pub(crate) fn live_structural_type(
        &self,
        place: PlaceId,
    ) -> Result<StructuralTypeId, TerminalInterpretError> {
        match (
            self.structural_values.get(&place),
            self.scalar_array_values.get(&place),
        ) {
            (Some(value), None) => Ok(value.structural_type),
            (None, Some(array)) => Ok(array.structural_type),
            (None, None) => Err(TerminalInterpretError::VerifiedStructuralPlaceMissing(
                place,
            )),
            (Some(_), Some(_)) => Err(malformed()),
        }
    }

    pub(crate) fn primitive_access(
        &self,
        place: PlaceId,
        writing: bool,
        path: &[StructuralPathSegment],
    ) -> Result<(PrimitiveStorage, ScalarType, bool), TerminalInterpretError> {
        self.primitive_home_access(self.capture_primitive_home(place)?, writing, path)
    }

    /// One scalar write of a store that replaces the whole value at
    /// `replaced`, such as `holder.bytes = text as +Utf8` writing each
    /// byte of `bytes`. The replacement installs the stored value's own
    /// domains on `replaced` (`execute_store_structural_field` repairs
    /// those memberships), so a domain held at or under `replaced` does
    /// not restrict the single writes that make it up. A domain enclosing
    /// `replaced` still does, as for any other write.
    pub(crate) fn primitive_replacement_access(
        &self,
        place: PlaceId,
        replaced: &[StructuralPathSegment],
        path: &[StructuralPathSegment],
    ) -> Result<(PrimitiveStorage, ScalarType, bool), TerminalInterpretError> {
        if !path.starts_with(replaced) {
            return Err(malformed());
        }
        self.primitive_home_access_within(
            self.capture_primitive_home(place)?,
            true,
            path,
            Some(replaced),
        )
    }

    pub(super) fn reference_primitive_access(
        &self,
        owner: &TerminalStructuralValue,
        writing: bool,
        path: &[StructuralPathSegment],
    ) -> Result<Option<(PrimitiveStorage, ScalarType, bool)>, TerminalInterpretError> {
        if let Some(crossing) = path
            .iter()
            .rposition(|segment| *segment == StructuralPathSegment::Referent)
        {
            let access = if writing {
                StructuralAccess::WriteOnlyBorrow
            } else {
                StructuralAccess::SharedBorrow
            };
            let captured = self
                .resolve_reference_storage_projection(owner, path, access)?
                .ok_or(malformed())?;
            if let Some(storage) = captured.primitive_storage {
                let projection_type = if writing {
                    terminal_semantics::primitive_projection_type
                } else {
                    terminal_semantics::primitive_read_projection_type
                };
                let scalar_type =
                    projection_type(self.structural_types(), owner.structural_type, path)
                        .ok_or(malformed())?;
                return Ok(Some((storage, scalar_type, !writing)));
            }
            let projection = self
                .resolve_reference_storage_projection(owner, &path[..=crossing], access)?
                .ok_or(malformed())?;
            let (referent, view) = (projection.value, projection.view_tip);
            if let Some(view) = view {
                return self
                    .aggregate_view_primitive_access(
                        &referent,
                        view,
                        &path[crossing + 1..],
                        None,
                        writing,
                    )
                    .map(Some);
            }
            let suffix = &path[crossing + 1..];
            if let Some(region) = &projection.byte_region {
                let (storage, scalar_type) =
                    self.captured_byte_region_access(&referent, region, suffix)?;
                return Ok(Some((storage, scalar_type, !writing)));
            }
            if self.has_reference_byte_region_for(referent.opaque_identity) {
                let mut owned_projected_path;
                let projected_path: &[StructuralPathSegment] = if suffix.is_empty() {
                    &referent.path
                } else {
                    owned_projected_path = Vec::with_capacity(referent.path.len() + suffix.len());
                    owned_projected_path.extend_from_slice(&referent.path);
                    owned_projected_path.extend_from_slice(suffix);
                    &owned_projected_path
                };
                if let Some((storage, scalar_type)) =
                    self.reference_byte_region_access_at_path(&referent, projected_path)?
                {
                    return Ok(Some((storage, scalar_type, !writing)));
                }
            }
            let projection_type = if writing {
                terminal_semantics::primitive_projection_type
            } else {
                terminal_semantics::primitive_read_projection_type
            };
            let scalar_type =
                projection_type(self.structural_types(), referent.structural_type, suffix)
                    .ok_or(malformed())?;
            if suffix.is_empty() {
                let (carrier, _) = self
                    .resolve_reference_view_path(owner, &path[..crossing], access)?
                    .ok_or(malformed())?;
                if let Some(captured) = self
                    .reference_referents
                    .get(&StructuralRuntimePlace::from(&carrier))
                    && let Some(loan) = &captured.primitive_loan
                {
                    if captured.view != loan.referent
                        || (writing
                            && !matches!(
                                loan.access,
                                terminal_psi::exclusive_borrow_pair_pattern!()
                            ))
                    {
                        return Err(malformed());
                    }
                    return Ok(Some((loan.storage.clone(), scalar_type, !writing)));
                }
            }
            let canonical_path = if writing {
                terminal_semantics::canonical_primitive_path
            } else {
                terminal_semantics::canonical_primitive_read_path
            };
            let canonical =
                canonical_path(self.structural_types(), referent.structural_type, suffix)
                    .ok_or(malformed())?;
            return self
                .primitive_view_access(&referent, canonical.as_slice(), scalar_type, false)
                .map(Some);
        }
        Ok(None)
    }

    pub(super) fn byte_element_scalar(
        &self,
        structural_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Result<ScalarType, TerminalInterpretError> {
        if matches!(
            self.structural_declaration(structural_type)?.shape,
            terminal_psi::StructuralTypeShape::ByteSequence(_)
        ) {
            return Ok(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 8).map_err(|_| malformed())?,
            ));
        }
        terminal_semantics::primitive_projection_type(
            self.structural_types(),
            structural_type,
            path,
        )
        .ok_or(malformed())
    }

    pub(crate) fn aggregate_view_primitive_access(
        &self,
        referent: &TerminalStructuralValue,
        view: crate::storage::reference::AggregateViewTip,
        suffix: &[StructuralPathSegment],
        home: Option<&crate::storage::element_views::ElementViewHome>,
        writing: bool,
    ) -> Result<(PrimitiveStorage, ScalarType, bool), TerminalInterpretError> {
        let types = self.structural_types();
        let crate::storage::reference::AggregateViewTip::Aggregate { view, backing } = view else {
            return Err(malformed());
        };
        if backing != referent.structural_type {
            return Err(malformed());
        }
        let (suffix, tip) =
            crate::storage::reference::translate_aggregate_view_path(&types, view, backing, suffix)
                .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                    "aggregate re-view has no unique contiguous scalar endpoint",
                ))?;
        if let crate::storage::reference::AggregateViewTip::ScalarRegion {
            view: observed,
            byte_length,
        } = tip
        {
            return self.aggregate_projection_storage(
                referent,
                observed,
                byte_length,
                home,
                writing,
            );
        }
        let crate::storage::reference::AggregateViewTip::Scalar {
            view: observed,
            backing: stored,
        } = tip
        else {
            return Err(malformed());
        };
        let canonical = crate::storage::reference::backing_scalar_path(&types, backing, &suffix)
            .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                "aggregate re-view backing scalar has no retained cell coordinate",
            ))?;
        let (mut storage, _, shared_view) = self.original_view_primitive_access(
            referent,
            home,
            &canonical,
            stored.logical_scalar,
            writing,
        )?;
        if storage
            .encoding
            .is_some_and(|encoding| encoding.source != stored.stored_scalar)
            || !terminal_semantics::reference_storage_view_is_compatible(
                observed.stored_scalar,
                observed.logical_scalar,
            )
        {
            return Err(malformed());
        }
        if stored.stored_scalar != stored.logical_scalar
            || observed.logical_scalar != stored.logical_scalar
            || observed.stored_scalar != stored.stored_scalar
        {
            storage.encoding = Some(PrimitiveStorageEncoding {
                source: stored.stored_scalar,
                view: observed.stored_scalar,
            });
        }
        Ok((storage, observed.logical_scalar, shared_view))
    }

    pub(super) fn original_view_primitive_access(
        &self,
        referent: &TerminalStructuralValue,
        home: Option<&crate::storage::element_views::ElementViewHome>,
        path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
        writing: bool,
    ) -> Result<(PrimitiveStorage, ScalarType, bool), TerminalInterpretError> {
        match home {
            Some(home) => {
                let suffix = terminal_semantics::canonical_structural_storage_path(
                    self.structural_types(),
                    referent.structural_type,
                    path,
                )
                .ok_or(malformed())?;
                let mut selected = home.path.clone();
                selected.extend(suffix);
                self.primitive_home_access(home.storage, writing, &selected)
            }
            None => self.primitive_view_access(referent, path, scalar_type, false),
        }
    }

    pub(crate) fn capture_primitive_home(
        &self,
        place: PlaceId,
    ) -> Result<PrimitiveStorageHome, TerminalInterpretError> {
        if self.scalar_array_values.retains_retired(&place) {
            return Err(TerminalInterpretError::VerifiedStructuralPlaceMissing(
                place,
            ));
        }
        Ok(PrimitiveStorageHome {
            depth: self.call_stack.current(),
            machine: self.current_machine,
            place,
            structural_type: self.live_structural_type(place)?,
        })
    }

    pub(super) fn primitive_home_contract(
        &self,
        home: PrimitiveStorageHome,
        writing: bool,
        path: &[StructuralPathSegment],
        replaced: Option<&[StructuralPathSegment]>,
    ) -> Result<(StructuralTypeId, bool), TerminalInterpretError> {
        let machine_id = self.owned_array_home(&home)?;
        let machine = self.program.machine(machine_id)?;
        let preserves =
            |root,
             whole: &[semantic_vocabulary::StructuralDomainId],
             projected: &[terminal_psi::StructuralPathQualification],
             additional_input: &[terminal_psi::StructuralPathQualification]| {
                // `primitive_replacement_access`: the replaced value's
                // own domains are installed with it, not preserved.
                let enclosing: Vec<_>;
                let (whole, projected) = match replaced {
                    Some(replaced) => {
                        enclosing = projected
                            .iter()
                            .filter(|row| !row.path.starts_with(replaced))
                            .cloned()
                            .collect();
                        (
                            if replaced.is_empty() { &[][..] } else { whole },
                            enclosing.as_slice(),
                        )
                    }
                    None => (whole, projected),
                };
                terminal_semantics::primitive_store_restriction(
                    self.structural_types(),
                    self.program.catalogs.types.structural_domains.iter(),
                    root,
                    whole,
                    projected,
                    additional_input,
                    path,
                )
                .is_some()
            };
        let place = home.place;
        let (structural_type, shared_view) = local_type(machine, place)
            .map(|structural_type| (structural_type, false))
            .or_else(|| {
                if writing {
                    return None;
                }
                let semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
                    structural_type,
                    ..
                } = machine.structural_place(place)?.kind
                else {
                    return None;
                };
                Some((structural_type, true))
            })
            .or_else(|| {
                machine
                    .structural_parameter(place)
                    .filter(|parameter| {
                        ((!path.is_empty() && parameter.access == StructuralAccess::Owned)
                            || if writing {
                                matches!(
                                    parameter.access,
                                    terminal_psi::exclusive_borrow_pair_pattern!()
                                )
                            } else {
                                matches!(
                                    parameter.access,
                                    terminal_psi::reading_borrow_pair_pattern!()
                                )
                            })
                            && (!writing
                                || (terminal_semantics::primitive_store_preserves_custody(
                                    parameter.multiplicity,
                                    false,
                                    path,
                                ) && preserves(
                                    parameter.structural_type,
                                    &parameter.qualifications,
                                    &parameter.projected_qualifications,
                                    &parameter.additional_input_qualifications,
                                )))
                    })
                    .map(|parameter| {
                        (
                            parameter.structural_type,
                            parameter.access == StructuralAccess::SharedBorrow,
                        )
                    })
            })
            .or_else(|| {
                if writing && path.is_empty() {
                    return None;
                }
                machine
                    .operations()
                    .filter_map(|operation| operation.result.structural())
                    .find(|result| {
                        result.place == place
                            && (!writing
                                || ((result.claims.is_empty()
                                    || path.contains(&StructuralPathSegment::Referent))
                                    && preserves(
                                        result.structural_type,
                                        &result.qualifications,
                                        &result.projected_qualifications,
                                        &result.additional_input_qualifications,
                                    )))
                    })
                    .map(|result| (result.structural_type, false))
            })
            .ok_or(malformed())?;
        if structural_type != home.structural_type {
            return Err(malformed());
        }
        Ok((structural_type, shared_view))
    }

    pub(super) fn element_view_scalar_read(
        &self,
        home: PrimitiveStorageHome,
        path: &[StructuralPathSegment],
        expected: ScalarType,
    ) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
        let types = self.structural_types();
        for (position, segment) in path.iter().enumerate() {
            let StructuralPathSegment::FixedIndex(index) = segment else {
                continue;
            };
            let Some(descriptor) = terminal_semantics::runtime_structural_path_tip(
                types,
                home.structural_type,
                &path[..position],
            ) else {
                continue;
            };
            if !matches!(
                descriptor.shape,
                terminal_psi::StructuralTypeShape::ElementView { .. }
            ) {
                continue;
            }
            self.primitive_home_contract(home, false, path, None)?;
            let homes = crate::storage_primitives::frame_fields!(
                self,
                home.depth => structural_values
            );
            let owner = homes.get(&home.place).ok_or(malformed())?;
            if owner.structural_type != home.structural_type {
                return Err(malformed());
            }
            let (selected, aggregate_view) = self
                .resolve_reference_view_path(
                    owner,
                    &path[..position],
                    StructuralAccess::SharedBorrow,
                )?
                .ok_or(malformed())?;
            if selected.structural_type != descriptor.id || aggregate_view.is_some() {
                return Err(malformed());
            }
            let view = self.element_view_at_resolved_home(&selected)?;
            let value = self.read_element_view_scalar(
                view,
                usize::try_from(*index).map_err(|_| malformed())?,
                &path[position + 1..],
                expected,
            )?;
            return Ok(Some(value));
        }
        Ok(None)
    }

    pub(crate) fn initialized_empty_array_in_frame(
        &self,
        home: PrimitiveStorageHome,
        path: &[StructuralPathSegment],
        expected: StructuralTypeId,
    ) -> Result<bool, TerminalInterpretError> {
        let (machine, values, arrays, views) = crate::storage_primitives::frame_fields!(
            self,
            home.depth => current_machine, structural_values, scalar_array_values, element_view_values
        );
        if *machine != home.machine {
            return Err(malformed());
        }
        if let Some(loan) = views.get(&home.place) {
            let value = values.get(&home.place).ok_or(malformed())?;
            if value.structural_type != home.structural_type || !loan.matches_descriptor_home(value)
            {
                return Err(malformed());
            }
            return loan.initialized_empty_scalar_array(self, path, expected);
        }
        let types = self.structural_types();
        if crate::engine::custody::resolve_structural_path_type(&types, home.structural_type, path)?
            != expected
        {
            return Err(malformed());
        }
        if let Some(array) = arrays.backing(&home.place) {
            if array.structural_type != home.structural_type {
                return Err(malformed());
            }
            return Ok(types
                .scalar_array_leaf_shape(array.structural_type)
                .is_some_and(|(_, count)| count == 0 && array.is_empty()));
        }
        let value = values.get(&home.place).ok_or(malformed())?;
        if value.structural_type != home.structural_type {
            return Err(malformed());
        }
        let selected = crate::engine::custody::project_structural_value(&types, value, path)?;
        self.initialized_empty_scalar_array(&StructuralRuntimePlace::from(&selected), expected)
    }
}
