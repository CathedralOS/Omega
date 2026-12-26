// Establishes, validates, upgrades, and releases reference and view descriptors on `TerminalExecution`.

use super::*;
use crate::boundary::structural_inputs::case_membership::filter_projected_qualifications;
use crate::storage::primitive_storage::PrimitiveStorageEndpoint;

fn contains_sorted_qualification(
    projected: &[terminal_psi::StructuralPathQualification],
    target: &terminal_psi::StructuralPathQualification,
) -> bool {
    let Some(first) = projected.first() else {
        return false;
    };
    match target.cmp(first) {
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => {}
    }
    let last_index = projected.len() - 1;
    if last_index == 0 {
        return false;
    }
    match target.cmp(&projected[last_index]) {
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => {}
    }
    if last_index <= 1 {
        return false;
    }
    projected[1..last_index].binary_search(target).is_ok()
}

fn lookup_structural_domain(
    domains: &[terminal_psi::StructuralDomainDeclaration],
    identity: semantic_vocabulary::StructuralDomainId,
) -> Option<&terminal_psi::StructuralDomainDeclaration> {
    let first = domains.first()?;
    if identity < first.id {
        return None;
    }
    if identity == first.id {
        return Some(first);
    }
    let last_index = domains.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last = &domains[last_index];
    if identity > last.id {
        return None;
    }
    if identity == last.id {
        return Some(last);
    }
    if last_index <= 1 {
        return None;
    }
    if let Ok(dense_index) = usize::try_from(identity.get() - 1)
        && let Some(candidate) = domains.get(dense_index)
        && candidate.id == identity
    {
        return Some(candidate);
    }
    domains[1..last_index]
        .binary_search_by_key(&identity, |domain| domain.id)
        .ok()
        .map(|offset| &domains[offset + 1])
}

// Storage normalization only shortens a source prefix or appends one window.
// Keep the original argument for the common unchanged path and access.
fn capture_argument(
    source: &StructuralArgument,
    prefix_len: usize,
    window: Option<StructuralPathSegment>,
    access: StructuralAccess,
) -> std::borrow::Cow<'_, StructuralArgument> {
    if prefix_len == source.path.len() && window.is_none() && access == source.access {
        return std::borrow::Cow::Borrowed(source);
    }
    let mut path = Vec::with_capacity(prefix_len + usize::from(window.is_some()));
    path.extend_from_slice(&source.path[..prefix_len]);
    path.extend(window);
    std::borrow::Cow::Owned(StructuralArgument {
        place: source.place,
        path,
        access,
    })
}

fn resident_array_cell_matches(
    backing: &TerminalStructuralValue,
    index: u64,
    cell: &StructuralRuntimePlace,
    referent: &TerminalStructuralValue,
) -> bool {
    backing.opaque_identity == cell.opaque_identity
        && cell.opaque_identity == referent.opaque_identity
        && matches!(
            cell.path.split_last(),
            Some((StructuralPathSegment::FixedIndex(selected), parent))
                if *selected == index && parent == backing.path
        )
        && cell.path == referent.path
}

impl TerminalExecution<'_> {
    pub(crate) fn reference_carrier_access(
        &self,
        place: PlaceId,
        structural_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Result<StructuralAccess, TerminalInterpretError> {
        let authority = self.storage_carrier_access(place, structural_type, path)?;
        (authority != StructuralAccess::WriteOnlyBorrow)
            .then_some(authority)
            .ok_or(malformed())
    }

    pub(crate) fn storage_carrier_access(
        &self,
        place: PlaceId,
        structural_type: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Result<StructuralAccess, TerminalInterpretError> {
        let machine = self.program.machine(self.current_machine)?;
        let mut authority = StructuralAccess::Owned;
        if let Some(parameter) = machine
            .structural_parameter(place)
            .filter(|parameter| parameter.access != StructuralAccess::Owned)
        {
            if parameter.structural_type != structural_type
                || parameter.multiplicity == StructuralMultiplicity::Linear
                || !matches!(
                    parameter.access,
                    StructuralAccess::SharedBorrow
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow
                )
            {
                return Err(malformed());
            }
            authority = parameter.access;
            if parameter.multiplicity == StructuralMultiplicity::Unrestricted {
                return Ok(authority);
            }
        }
        if Self::owns_unrestricted_carrier(machine, place, structural_type) {
            return Ok(StructuralAccess::Owned);
        }
        // Only the prefix before the first Referent lives in this frame's local custody;
        // anything beyond Referent is owned by the captured target home.
        let prefix = &path[..path
            .iter()
            .position(|segment| *segment == StructuralPathSegment::Referent)
            .unwrap_or(path.len())];
        let resident = self
            .live_affine_frontier
            .range(crate::engine::custody::frontier_place_start(place)..)
            .take_while(|entry| entry.place == place)
            .any(|entry| {
                prefix.starts_with(&entry.path)
                    && (!entry.path.is_empty() || entry.structural_type == structural_type)
            })
            || self.live_claims.values().any(|claim| {
                claim.place == Some(place)
                    && claim.multiplicity == Some(StructuralMultiplicity::Linear)
                    && prefix.starts_with(&claim.path)
            });
        if resident || self.resident_storage_region(place, structural_type, prefix)? {
            Ok(authority)
        } else {
            Err(malformed())
        }
    }

    fn owns_unrestricted_carrier(
        machine: &terminal_psi::TerminalMachine,
        place: PlaceId,
        structural_type: StructuralTypeId,
    ) -> bool {
        if let Some(parameter) = machine.structural_parameter(place) {
            return parameter.structural_type == structural_type
                && parameter.multiplicity == StructuralMultiplicity::Unrestricted
                && parameter.access == StructuralAccess::Owned;
        }
        machine
            .producing_operation(place)
            .is_some_and(|(operation, declared_type)| {
                declared_type == structural_type
                    && operation.result.structural().is_some_and(|result| {
                        result.place == place
                            && result.structural_type == declared_type
                            && result.multiplicity == StructuralMultiplicity::Unrestricted
                    })
            })
    }

    fn resident_storage_region(
        &self,
        place: PlaceId,
        root_type: StructuralTypeId,
        prefix: &[StructuralPathSegment],
    ) -> Result<bool, TerminalInterpretError> {
        let types = self.structural_types();
        crate::boundary::structural_inputs::case_membership::validate_case_projection(
            &types,
            &self.structural_values,
            &self.array_initialization.cases(&self.structural_cases),
            place,
            prefix,
        )?;
        let selected_type = resolve_structural_path_type(&types, root_type, prefix)?;
        let root =
            crate::engine::custody::verified_structural_place(&self.structural_values, place)?;
        let mut remaining = crate::SortedIdSet::from([StructuralAffineDiscard {
            place,
            path: prefix.to_vec(),
            structural_type: selected_type,
        }]);
        let claims = self
            .live_claims
            .values()
            .filter(|claim| {
                claim.place == Some(place)
                    && claim.multiplicity == Some(StructuralMultiplicity::Linear)
                    && claim.path.starts_with(prefix)
            })
            .map(|claim| claim.path.as_slice());
        let affine = self
            .live_affine_frontier
            .range(crate::engine::custody::frontier_place_start(place)..)
            .take_while(|entry| entry.place == place)
            .filter(|entry| entry.path.starts_with(prefix))
            .map(|entry| entry.path.as_slice());
        crate::engine::custody::exclude_linear_regions(
            &types,
            &mut remaining,
            claims.chain(affine).map(|path| (place, path)),
            &|entry| self.stored_case_at_value(root, &entry.path),
        )?;
        Ok(remaining.is_empty())
    }

    pub(crate) fn validate_descriptor_borrow(
        &self,
        source: &StructuralArgument,
        requested: StructuralAccess,
    ) -> Result<(), TerminalInterpretError> {
        if !matches!(
            requested,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        ) || !access_covers(source.access, requested)
        {
            return Err(malformed());
        }
        let root_type = self.live_structural_type(source.place)?;
        let machine = self.program.verified_machine(self.current_machine)?;
        if let Some(parameter) = self.owned_block_source(source.place) {
            if parameter.structural_type != root_type {
                return Err(malformed());
            }
            if parameter.access != StructuralAccess::Owned {
                return (parameter.multiplicity != StructuralMultiplicity::Linear
                    && access_covers(parameter.access, requested))
                .then_some(())
                .ok_or(malformed());
            }
            if parameter.multiplicity == StructuralMultiplicity::Unrestricted
                && requested == StructuralAccess::SharedBorrow
            {
                return Ok(());
            }
        } else if requested == StructuralAccess::SharedBorrow {
            let unrestricted =
                machine
                    .structural_place(source.place)
                    .is_some_and(|place| match place.kind {
                        semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
                            ..
                        } => true,
                        semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer,
                            ..
                        } => machine
                            .operation(producer)
                            .and_then(|operation| operation.result.structural())
                            .is_some_and(|result| {
                                result.multiplicity == StructuralMultiplicity::Unrestricted
                            }),
                        semantic_vocabulary::StructuralPlaceKind::Parameter { .. }
                        | semantic_vocabulary::StructuralPlaceKind::BlockParameter { .. }
                        | semantic_vocabulary::StructuralPlaceKind::Result
                        | semantic_vocabulary::StructuralPlaceKind::ProviderAttachment { .. }
                        | semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal { .. } => {
                            false
                        }
                    });
            if unrestricted {
                return Ok(());
            }
        }
        let root = self.structural_value(source.place)?;
        self.reference_carrier_access(source.place, root.structural_type, &source.path)?;
        Ok(())
    }

    pub(crate) fn reference_contract(
        &self,
        reference_type: StructuralTypeId,
    ) -> Result<(StructuralTypeId, StructuralAccess), TerminalInterpretError> {
        let Some(StructuralTypeShape::Reference { referent, access }) = self
            .structural_types()
            .get(&reference_type)
            .map(|declaration| &declaration.shape)
        else {
            return Err(malformed());
        };
        if !self.structural_types().contains_key(referent) || *access == StructuralAccess::Owned {
            return Err(malformed());
        }
        Ok((*referent, *access))
    }

    pub(crate) fn capture_reference(
        &self,
        source: &StructuralArgument,
        reference_type: StructuralTypeId,
        projected_qualifications: &[terminal_psi::StructuralPathQualification],
        storage: Option<terminal_psi::ReferenceStorageView>,
        identity_cursor: &mut Option<u64>,
    ) -> Result<PreparedReference, TerminalInterpretError> {
        let (referent_type, access) = self.reference_contract(reference_type)?;
        let root_type = self.live_structural_type(source.place)?;
        let storage_path = terminal_semantics::reference_source_storage_path(
            self.structural_types(),
            root_type,
            &source.path,
        );
        let window = if let Some(terminal_psi::ReferenceStorageView {
            byte_offset,
            window_end: Some((end, _)),
            ..
        }) = storage
        {
            let endpoint = |id| {
                let crate::boundary::values::TerminalScalarValue::Integer {
                    scalar_type,
                    value: semantic_vocabulary::IntegerValue::Unsigned(number),
                } = self.scalar_value(id)?
                else {
                    return Err(malformed());
                };
                if scalar_type.bits() != Some(64)
                    || scalar_type.is_address()
                    || scalar_type.sign() != semantic_vocabulary::IntegerSign::Unsigned
                {
                    return Err(malformed());
                }
                u64::try_from(number).map_err(|_| malformed())
            };
            let start = endpoint(byte_offset)?;
            let end = endpoint(end)?;
            let geometry = crate::storage::provider_storage::value_image::geometry::ImageGeometry::for_execution(self);
            if !geometry
                .byte_window_recast(root_type, storage_path, reference_type)
                .is_some_and(|window| window.accepts(start, end))
            {
                return Err(malformed());
            }
            Some(StructuralPathSegment::FixedRange { start, end })
        } else {
            None
        };
        let mut normalized_source =
            capture_argument(source, storage_path.len(), window, source.access);
        let mut storage = storage;
        if let Some(view) = storage.as_mut()
            && view.stored_scalar.is_none()
            && let StructuralTypeShape::PrimitiveScalar(scalar) =
                self.structural_declaration(referent_type)?.shape
            && let Some((StructuralPathSegment::FixedRange { start, end }, backing)) =
                normalized_source.path.split_last()
        {
            // The scalar loan's byte codec starts at an array element. A runtime
            // window supplies its start through byte_offset; a fixed range
            // carries the start in its path and has zero additional offset.
            let first = if view.window_end.is_some() {
                0
            } else {
                let geometry = crate::storage::provider_storage::value_image::geometry::ImageGeometry::for_execution(self);
                if !geometry
                    .byte_window_recast(root_type, backing, reference_type)
                    .is_some_and(|window| window.accepts(*start, *end))
                    || !matches!(
                        self.scalar_value(view.byte_offset)?,
                        crate::boundary::values::TerminalScalarValue::Integer {
                            value: semantic_vocabulary::IntegerValue::Unsigned(0),
                            ..
                        }
                    )
                {
                    return Err(malformed());
                }
                *start
            };
            *normalized_source
                .to_mut()
                .path
                .last_mut()
                .ok_or(malformed())? = StructuralPathSegment::FixedIndex(first);
            view.stored_scalar = Some(scalar);
        }
        let source = normalized_source.as_ref();
        let mut byte_region = None;
        let mut region_referent = None;
        let mut aggregate_view = None;
        let mut collection_loan = if storage.is_none() && access_covers(source.access, access) {
            let argument = capture_argument(source, source.path.len(), None, access);
            self.prepare_scalar_array_reference(
                referent_type,
                &argument,
                identity_cursor,
                &mut crate::storage::runtime_rows::DensePlaceRows::new_local(
                    self.local_account.as_ref(),
                ),
            )
            .map_err(|error| error.in_reference_formation("capture collection backing"))?
        } else {
            None
        };
        let field_compatible = storage.is_none()
            && (terminal_semantics::reference_source_projection_compatible(
                self.structural_types(),
                root_type,
                &source.path,
                reference_type,
            ) || terminal_semantics::reference_byte_field_compatible(
                self.structural_types(),
                self.program.catalogs.types.structural_domains.iter(),
                root_type,
                &source.path,
                reference_type,
                projected_qualifications,
            ));
        let byte_owner_loan = if storage.is_none()
            && self
                .structural_types()
                .get(&referent_type)
                .is_some_and(|declaration| {
                    declaration.shape.is_bounded_owned_byte_sequence()
                        || declaration.shape.is_borrowed_byte_carrier()
                }) {
            let (qualifications, projected_qualifications) =
                terminal_psi::StructuralPathQualification::select(
                    &[],
                    projected_qualifications,
                    &[StructuralPathSegment::Referent],
                );
            let parameter = StructuralParameterDeclaration {
                place: source.place,
                position: 0,
                structural_type: referent_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                qualifications,
                projected_qualifications,
                additional_input_qualifications: Vec::new(),
            };
            Some(
                self.prepare_byte_sequence_loan(
                    &parameter,
                    source,
                    identity_cursor,
                    &mut crate::storage::runtime_rows::DensePlaceRows::new_local(
                        self.local_account.as_ref(),
                    ),
                )?
                .ok_or(malformed())?,
            )
        } else {
            None
        };
        let primitive_loan = if matches!(
            self.structural_declaration(referent_type)?.shape,
            StructuralTypeShape::PrimitiveScalar(_)
        ) {
            let observed = (source.access == StructuralAccess::SharedBorrow)
                .then(|| {
                    terminal_semantics::borrowed_primitive_projection_declaration(
                        self.structural_types(),
                        root_type,
                        &source.path,
                        Some(referent_type),
                    )
                })
                .flatten();
            let original_type = observed
                .or_else(|| {
                    terminal_semantics::runtime_structural_path_tip(
                        self.structural_types(),
                        root_type,
                        &source.path,
                    )
                    .map(|tip| tip.id)
                })
                .or_else(|| {
                    terminal_semantics::primitive_projection_declaration(
                        self.structural_types(),
                        root_type,
                        &source.path,
                    )
                });
            let mut loan = if original_type.is_none()
                && let Some(storage) = storage
                && let Some(terminal_semantics::Position::ScalarField(source_scalar)) =
                    terminal_semantics::runtime_read_projection_tip(
                        self.structural_types(),
                        root_type,
                        &source.path,
                    ) {
                let stored_scalar = storage.stored_scalar.ok_or(malformed())?;
                let crate::boundary::values::TerminalScalarValue::Integer {
                    scalar_type: offset_type,
                    value: semantic_vocabulary::IntegerValue::Unsigned(byte_offset),
                } = self.scalar_value(storage.byte_offset)?
                else {
                    return Err(malformed());
                };
                let StructuralTypeShape::PrimitiveScalar(logical_scalar) =
                    self.structural_declaration(referent_type)?.shape
                else {
                    return Err(malformed());
                };
                let geometry =
                    crate::storage::provider_storage::value_image::geometry::ImageGeometry::for_execution(self);
                if offset_type.is_address()
                    || offset_type.sign() != semantic_vocabulary::IntegerSign::Unsigned
                    || !geometry.storage_view_source_compatible(
                        root_type,
                        &source.path,
                        reference_type,
                        Some(stored_scalar),
                    )
                {
                    return Err(malformed());
                }
                let (prefix, field_path) =
                    crate::storage::primitive_storage::scalar_field_projection(&source.path)
                        .ok_or(malformed())?;
                let (carrier, view) =
                    self.resolve_live_view_projection(source.place, prefix, source.access)?;
                let observed = self
                    .scalar_field_at_carrier(carrier, view, field_path, source_scalar)?
                    .ok_or(malformed())?;
                let mut referent = observed.leaf;
                referent.structural_type = referent_type;
                let storage_cell = if self.reference_byte_region(&observed.carrier)?.is_some() {
                    self.primitive_view_access(
                        &referent,
                        &[],
                        source_scalar,
                        source.access == StructuralAccess::SharedBorrow,
                    )?
                    .0
                } else {
                    crate::storage::primitive_storage::PrimitiveStorage {
                        endpoint:
                            crate::storage::primitive_storage::PrimitiveStorageEndpoint::ScalarField(
                                observed.cell,
                            ),
                        encoding: None,
                    }
                };
                let mut loan = crate::storage::primitive_storage::PrimitiveLoan {
                    referent,
                    storage: storage_cell,
                    scalar_type: source_scalar,
                    access: source.access,
                    shared_view: source.access == StructuralAccess::SharedBorrow,
                };
                self.apply_reference_storage_view(
                    &mut loan,
                    usize::try_from(byte_offset).map_err(|_| malformed())?,
                    stored_scalar,
                    logical_scalar,
                )
                .map_err(|error| error.in_reference_formation("position scalar storage view"))?;
                loan
            } else {
                let original_type = match original_type {
                    Some(original_type) => original_type,
                    None => {
                        self.resolve_live_projection(source.place, &source.path, source.access)?
                            .structural_type
                    }
                };
                let parameter = StructuralParameterDeclaration {
                    place: source.place,
                    position: 0,
                    structural_type: original_type,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: source.access,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                };
                let mut loan = self
                    .capture_primitive_loan(&parameter, source, identity_cursor)
                    .map_err(|error| error.in_reference_formation("capture scalar backing"))?;
                if let Some(storage) = storage {
                    let stored_scalar = storage.stored_scalar.ok_or(malformed())?;
                    let crate::boundary::values::TerminalScalarValue::Integer {
                        scalar_type: offset_type,
                        value: semantic_vocabulary::IntegerValue::Unsigned(byte_offset),
                    } = self.scalar_value(storage.byte_offset)?
                    else {
                        return Err(malformed());
                    };
                    let StructuralTypeShape::PrimitiveScalar(logical_scalar) =
                        self.structural_declaration(referent_type)?.shape
                    else {
                        return Err(malformed());
                    };
                    if offset_type.is_address()
                        || offset_type.sign() != semantic_vocabulary::IntegerSign::Unsigned
                        || !terminal_semantics::reference_storage_source_compatible(
                            self.structural_types(),
                            original_type,
                            reference_type,
                            Some(stored_scalar),
                        )
                    {
                        return Err(malformed());
                    }
                    self.apply_reference_storage_view(
                        &mut loan,
                        usize::try_from(byte_offset).map_err(|_| malformed())?,
                        stored_scalar,
                        logical_scalar,
                    )
                    .map_err(|error| {
                        error.in_reference_formation("position scalar storage view")
                    })?;
                    loan.referent.structural_type = referent_type;
                }
                loan
            };
            loan.access = access;
            Some(loan)
        } else {
            if storage.is_none() && byte_owner_loan.is_none() && collection_loan.is_none() {
                let projected = self
                    .resolve_live_storage_projection(source.place, &source.path, source.access)
                    .map_err(|error| error.in_reference_formation("resolve source view"))?;
                let (backing, tip) = (projected.value, projected.view_tip);
                if let Some(AggregateViewTip::Aggregate {
                    view,
                    backing: actual,
                }) = tip
                {
                    if view.structural_type != referent_type || actual != backing.structural_type {
                        return Err(malformed());
                    }
                    aggregate_view = Some(view);
                    collection_loan = projected
                        .array_loan
                        .map(|loan| -> Result<_, TerminalInterpretError> {
                            let attenuated =
                                loan.subslice(0, loan.len(), access).ok_or(malformed())?;
                            Ok((backing.clone(), attenuated))
                        })
                        .transpose()?;
                    region_referent = Some(backing);
                }
            }
            if let Some(storage) = storage {
                if storage.stored_scalar.is_some() {
                    return Err(malformed());
                }
                let crate::boundary::values::TerminalScalarValue::Integer {
                    scalar_type: offset_type,
                    value: semantic_vocabulary::IntegerValue::Unsigned(byte_offset),
                } = self.scalar_value(storage.byte_offset)?
                else {
                    return Err(malformed());
                };
                let geometry = crate::storage::provider_storage::value_image::geometry::ImageGeometry::for_execution(self);
                let tip = terminal_semantics::runtime_structural_path_tip(
                    self.structural_types(),
                    root_type,
                    &source.path,
                )
                .map(|tip| tip.id);
                let inline_byte = match tip {
                    Some(_) => None,
                    None => terminal_semantics::primitive_projection_declaration(
                        self.structural_types(),
                        root_type,
                        &source.path,
                    ),
                };
                let array_window = geometry
                    .region(root_type, &source.path)
                    .and_then(|region| region.array);
                let backing_path = if array_window.is_some() {
                    source.path.split_last().ok_or(malformed())?.1
                } else {
                    source.path.as_slice()
                };
                let original_type = tip
                    .or(inline_byte)
                    .or_else(|| array_window.map(|window| window.declaration))
                    .ok_or(malformed())?;
                let compatible =
                    geometry.view_source_compatible(root_type, &source.path, reference_type);
                if offset_type.is_address()
                    || offset_type.sign() != semantic_vocabulary::IntegerSign::Unsigned
                    || !compatible
                {
                    return Err(TerminalInterpretError::ReferenceFormation {
                        stage: "validate aggregate storage view",
                        detail: format!(
                            "source_type={original_type:?}, reference={reference_type:?}, offset_type={offset_type:?}, compatible={compatible}: {:?}",
                            malformed()
                        )
                        .into(),
                    });
                }
                let byte_length = usize::try_from(
                    geometry
                        .layout(referent_type)
                        .ok()
                        .map(|(size, _)| size)
                        .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                            "reference aggregate has no closed byte geometry",
                        ))?,
                )
                .map_err(|_| malformed())?;
                let byte_endpoint = matches!(
                    self.structural_declaration(original_type)?.shape,
                    StructuralTypeShape::PrimitiveScalar(_)
                );
                let byte_loan = if byte_endpoint {
                    let parameter = StructuralParameterDeclaration {
                        place: source.place,
                        position: 0,
                        structural_type: original_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        access: source.access,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                        additional_input_qualifications: Vec::new(),
                    };
                    Some(
                        self.capture_primitive_loan(&parameter, source, identity_cursor)
                            .map_err(|error| {
                                error.in_reference_formation("capture byte endpoint")
                            })?,
                    )
                } else {
                    None
                };
                if collection_loan.is_none() && !byte_endpoint {
                    let argument = capture_argument(source, backing_path.len(), None, access);
                    collection_loan = self
                        .prepare_scalar_array_reference(
                            original_type,
                            &argument,
                            identity_cursor,
                            &mut crate::storage::runtime_rows::DensePlaceRows::new_local(
                                self.local_account.as_ref(),
                            ),
                        )
                        .map_err(|error| {
                            error.in_reference_formation("capture aggregate collection backing")
                        })?;
                }
                let (projected, projected_view) = match &byte_loan {
                    Some(loan) => (loan.referent.clone(), None),
                    None => {
                        if let Some((backing, _)) = &collection_loan {
                            (backing.clone(), None)
                        } else {
                            let projected = self.resolve_live_storage_projection(
                                source.place,
                                backing_path,
                                source.access,
                            )?;
                            collection_loan = projected
                                .array_loan
                                .clone()
                                .map(|loan| (projected.value.clone(), loan));
                            (projected.value, projected.view_tip)
                        }
                    }
                };
                let relative_offset = if storage.window_end.is_some() {
                    // The concrete range already includes its captured start.
                    0
                } else {
                    usize::try_from(byte_offset).map_err(|_| malformed())?
                };
                let array_offset = array_window.map_or(0, |window| window.byte_offset);
                let byte_offset = relative_offset
                    .checked_add(usize::try_from(array_offset).map_err(|_| malformed())?)
                    .ok_or(malformed())?;
                let captured = self.reference_byte_region(&projected)?;
                let resident_scalar = byte_loan
                    .as_ref()
                    .filter(|loan| captured.is_none() && loan.storage.encoding.is_none());
                let resident_array = if let Some(loan) = resident_scalar
                    && matches!(loan.storage.endpoint, PrimitiveStorageEndpoint::Scalar(_))
                {
                    self.capture_resident_array_region(
                        source,
                        loan,
                        referent_type,
                        byte_offset,
                        byte_length,
                        access,
                        identity_cursor,
                    )?
                } else {
                    None
                };
                let source_length = array_window
                    .map(|window| window.byte_length)
                    .or_else(|| geometry.layout(original_type).ok().map(|(size, _)| size))
                    .and_then(|length| usize::try_from(length).ok());
                let whole_source = relative_offset == 0 && source_length == Some(byte_length);
                // Keep the carrier of a whole scalar cell so projections into
                // several record fields can merge writes into that same cell.
                let whole_scalar = whole_source
                    && resident_scalar.is_some_and(|loan| {
                        match &loan.storage.endpoint {
                            PrimitiveStorageEndpoint::Scalar(cell) => {
                                *cell == StructuralRuntimePlace::from(&projected)
                            }
                            // Aggregate projections resolve the original scalar from the
                            // referent. Require that path to select the captured field.
                            PrimitiveStorageEndpoint::ScalarField(_) => self
                                .primitive_view_access(&projected, &[], loan.scalar_type, false)
                                .is_ok_and(|(storage, ..)| storage == loan.storage),
                            PrimitiveStorageEndpoint::CaseTagByte { .. }
                            | PrimitiveStorageEndpoint::RepresentationByte(_)
                            | PrimitiveStorageEndpoint::Projection { .. }
                            | PrimitiveStorageEndpoint::ArrayElement { .. }
                            | PrimitiveStorageEndpoint::OwnedArrayElement { .. }
                            | PrimitiveStorageEndpoint::ViewByte { .. } => false,
                        }
                    });
                if let Some((backing, loan, region)) = resident_array {
                    collection_loan = Some((backing.clone(), loan));
                    aggregate_view = Some(region);
                    region_referent = Some(backing);
                } else if captured.is_none() && (!byte_endpoint || whole_scalar) {
                    if !whole_source {
                        return Err(malformed());
                    }
                    let mut region =
                        AggregateViewRegion::whole(&self.structural_types(), referent_type)
                            .ok_or(malformed())?;
                    region.byte_offset = u64::try_from(byte_offset).map_err(|_| malformed())?;
                    if let Some(AggregateViewTip::Aggregate { view, backing }) = projected_view {
                        if backing != projected.structural_type
                            || geometry.layout(original_type).ok().map(|(size, _)| size)
                                != Some(view.byte_length)
                            || !region
                                .byte_offset
                                .checked_add(region.byte_length)
                                .is_some_and(|end| end <= view.byte_length)
                        {
                            return Err(malformed());
                        }
                        region.byte_offset = view
                            .byte_offset
                            .checked_add(region.byte_offset)
                            .ok_or(malformed())?;
                    }
                    aggregate_view = Some(region);
                    region_referent = Some(projected);
                } else {
                    let (mut view, region) = if let Some(region) = captured {
                        if !byte_offset
                            .checked_add(byte_length)
                            .is_some_and(|end| end <= region.byte_length)
                        {
                            return Err(malformed());
                        }
                        (
                            projected,
                            ReferenceByteRegion {
                                endpoint:
                                    crate::storage::primitive_storage::shifted_byte_region_endpoint(
                                        &region.endpoint,
                                        byte_offset,
                                        byte_length,
                                    )?,
                                byte_length,
                            },
                        )
                    } else {
                        let mut loan = byte_loan.ok_or(malformed())?;
                        self.position_reference_storage(&mut loan, byte_offset, byte_length)
                            .map_err(|error| {
                                error.in_reference_formation("position aggregate byte region")
                            })?;
                        (
                            loan.referent,
                            ReferenceByteRegion {
                                endpoint: loan.storage.endpoint,
                                byte_length,
                            },
                        )
                    };
                    view.structural_type = referent_type;
                    byte_region = Some(region);
                    region_referent = Some(view);
                }
            }
            None
        };
        let mut placed = None;
        let mut referent = match &primitive_loan {
            Some(loan) => loan.referent.clone(),
            None if collection_loan.is_some() => {
                collection_loan.as_ref().ok_or(malformed())?.0.clone()
            }
            None if byte_owner_loan.is_some() => {
                byte_owner_loan.as_ref().ok_or(malformed())?.0.clone()
            }
            None if region_referent.is_some() => region_referent.ok_or(malformed())?,
            None => {
                let projected = self
                    .resolve_live_projection_with_leaf_type(
                        source.place,
                        &source.path,
                        source.access,
                        None,
                        terminal_psi::StructuralFieldType::canonical_leaf_type,
                    )
                    .map_err(|error| error.in_reference_formation("resolve source storage"))?;
                placed = projected.placed;
                byte_region = match projected.byte_region {
                    Some(region) => Some(region),
                    None => self.reference_byte_region(&projected.value)?,
                };
                projected.value
            }
        };
        if let Some(ram) = &mut placed {
            self.validate_access_backing(ram)?;
            if !access_covers(ram.access, access) {
                return Err(malformed());
            }
            ram.access = access;
        }
        if access == StructuralAccess::SharedBorrow {
            let (whole, projected) = terminal_psi::StructuralPathQualification::select(
                &[],
                projected_qualifications,
                &[StructuralPathSegment::Referent],
            );
            let observable = |identity| {
                self.program
                    .catalogs
                    .types
                    .structural_domains
                    .iter()
                    .find(|domain| domain.id == identity)
                    .is_some_and(|domain| {
                        domain.content_projection.is_none()
                            && domain.establishment_routes.is_none()
                            && domain.has_no_required_memberships()
                            && match &domain.predicate {
                                Some(predicate) => terminal_semantics::domain_predicate_is_closed(
                                    self.structural_types(),
                                    domain.carrier,
                                    predicate,
                                ),
                                None => {
                                    terminal_semantics::byte_predicate_carrier(
                                        self.structural_types(),
                                        domain.carrier,
                                    ) && terminal_semantics::byte_qualification_predicates_in(
                                        self.program.catalogs.types.structural_domains.iter(),
                                        domain.carrier,
                                        &[identity],
                                    )
                                    .is_some()
                                }
                            }
                    })
            };
            for domain in whole {
                if !referent.qualifications.contains(&domain) && observable(domain) {
                    referent.qualifications.push(domain);
                }
            }
            for row in projected {
                if !referent.projected_qualifications.contains(&row) && observable(row.domain) {
                    referent.projected_qualifications.push(row);
                }
            }
            if !referent.qualifications.is_sorted() {
                referent.qualifications.sort_unstable();
            }
            if !referent.projected_qualifications.is_sorted() {
                referent.projected_qualifications.sort_unstable();
            }
            if let Some(ram) = &mut placed {
                ram.presentation = referent.clone();
            }
        }
        let (required_whole, required_paths) = terminal_psi::StructuralPathQualification::select(
            &[],
            projected_qualifications,
            &[StructuralPathSegment::Referent],
        );
        let required_paths = filter_projected_qualifications(required_paths, |path| {
            self.live_membership_is_active(&referent, path)
        })?;
        let memberships = self.program.intrinsic_memberships();
        for domain in &required_whole {
            if !referent.qualifications.contains(domain)
                && memberships.entails(
                    self.structural_types(),
                    referent.structural_type,
                    &[],
                    *domain,
                )
            {
                referent.qualifications.push(*domain);
            }
        }
        for row in &required_paths {
            if !referent.projected_qualifications.contains(row)
                && memberships.entails(
                    self.structural_types(),
                    referent.structural_type,
                    &row.path,
                    row.domain,
                )
            {
                referent.projected_qualifications.push(row.clone());
            }
        }
        drop(memberships);
        if referent.qualifications.len() > 1
            && !referent
                .qualifications
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        {
            if !referent.qualifications.is_sorted() {
                referent.qualifications.sort_unstable();
            }
            referent.qualifications.dedup();
        }
        if referent.projected_qualifications.len() > 1
            && !referent
                .projected_qualifications
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        {
            if !referent.projected_qualifications.is_sorted() {
                referent.projected_qualifications.sort_unstable();
            }
            referent.projected_qualifications.dedup();
        }
        let mut required_projected = Vec::new();
        terminal_psi::StructuralPathQualification::append_under(
            &required_whole,
            &required_paths,
            &[StructuralPathSegment::Referent],
            &mut required_projected,
        );
        let captured_paths = std::mem::take(&mut referent.projected_qualifications);
        referent.projected_qualifications =
            filter_projected_qualifications(captured_paths, |path| {
                self.live_membership_is_active(&referent, path)
            })?;
        let mut projected = Vec::new();
        terminal_psi::StructuralPathQualification::append_under(
            &referent.qualifications,
            &referent.projected_qualifications,
            &[StructuralPathSegment::Referent],
            &mut projected,
        );
        if projected.len() > 1 && !projected.windows(2).all(|pair| pair[0] < pair[1]) {
            if !projected.is_sorted() {
                projected.sort_unstable();
            }
            projected.dedup();
        }
        if !access_covers(source.access, access)
            || projected_qualifications
                .iter()
                .any(|row| !row.path.starts_with(&[StructuralPathSegment::Referent]))
            || required_projected
                .iter()
                .any(|row| !contains_sorted_qualification(&projected, row))
            || (access != StructuralAccess::SharedBorrow
                && projected.iter().any(|row| {
                    !contains_sorted_qualification(&required_projected, row)
                        && !lookup_structural_domain(
                            &self.program.catalogs.types.structural_domains,
                            row.domain,
                        )
                        .is_some_and(|domain| {
                            domain.is_pure_predicate()
                                && terminal_semantics::qualification_path_carrier(
                                    self.structural_types(),
                                    reference_type,
                                    &row.path,
                                ) == Some(domain.carrier)
                        })
                }))
            || (aggregate_view.is_none()
                && !field_compatible
                && !terminal_semantics::reference_source_compatible(
                    self.structural_types(),
                    referent.structural_type,
                    reference_type,
                ))
        {
            let summarize_memberships =
                |whole: &[semantic_vocabulary::StructuralDomainId],
                 paths: &[terminal_psi::StructuralPathQualification]| {
                    (
                        whole.len(),
                        whole.iter().take(4).copied().collect::<Vec<_>>(),
                        paths.len(),
                        paths
                            .iter()
                            .take(4)
                            .map(|row| {
                                (
                                    row.domain,
                                    row.path.len(),
                                    row.path.iter().take(4).cloned().collect::<Vec<_>>(),
                                )
                            })
                            .collect::<Vec<_>>(),
                    )
                };
            let describe_declaration = |machine: &terminal_psi::TerminalMachine, place| {
                machine
                    .structural_parameter(place)
                    .map(|parameter| {
                        (
                            "parameter",
                            parameter.structural_type,
                            parameter.multiplicity,
                            None,
                            summarize_memberships(
                                &parameter.qualifications,
                                &parameter.projected_qualifications,
                            ),
                        )
                    })
                    .or_else(|| {
                        let (operation, _) = machine.producing_operation(place)?;
                        let result = operation.result.structural()?;
                        Some((
                            terminal_semantics::OperationSemanticTag::for_operation(
                                &operation.kind,
                            )
                            .name(),
                            result.structural_type,
                            result.multiplicity,
                            Some(operation.id),
                            summarize_memberships(
                                &result.qualifications,
                                &result.projected_qualifications,
                            ),
                        ))
                    })
            };
            let machine = self.program.machine(self.current_machine).ok();
            let declared_source =
                machine.and_then(|machine| describe_declaration(machine, source.place));
            let mut whole_store_count = 0usize;
            let mut whole_stores = Vec::new();
            if let Some(machine) = machine {
                for block in &machine.blocks {
                    for (ordinal, operation) in block.operations.iter().enumerate() {
                        if let terminal_psi::OperationKind::StoreStructuralField {
                            destination,
                            path,
                            field: None,
                            value,
                            ..
                        } = &operation.kind
                            && *destination == source.place
                            && path.is_empty()
                        {
                            whole_store_count += 1;
                            if whole_stores.len() < 4 {
                                whole_stores.push((
                                    block.id,
                                    ordinal,
                                    operation.id,
                                    value.place,
                                    value.access,
                                    value.path.len(),
                                    value.path.iter().take(4).cloned().collect::<Vec<_>>(),
                                    describe_declaration(machine, value.place),
                                ));
                            }
                        }
                    }
                }
            }
            let runtime_source = self.structural_values.get(&source.place).map(|value| {
                (
                    value.opaque_identity,
                    value.structural_type,
                    value.path.len(),
                    summarize_memberships(&value.qualifications, &value.projected_qualifications),
                )
            });
            let packed_source = self.scalar_array_values.get(&source.place).map(|array| {
                (
                    array.structural_type,
                    array.len(),
                    array.qualifications.len(),
                    array
                        .qualifications
                        .iter()
                        .take(4)
                        .copied()
                        .collect::<Vec<_>>(),
                )
            });
            let captured_array_home = collection_loan.as_ref().map(|(_, loan)| {
                (
                    loan.len(),
                    loan.access(),
                    loan.descriptor_home().map(|home| {
                        (
                            home.opaque_identity,
                            home.structural_type,
                            home.path.len(),
                            summarize_memberships(
                                &home.qualifications,
                                &home.projected_qualifications,
                            ),
                        )
                    }),
                )
            });
            let source_array_home = self
                .element_view_values
                .get(&source.place)
                .and_then(|loan| loan.descriptor_home())
                .map(|home| {
                    (
                        home.opaque_identity,
                        home.structural_type,
                        home.path.len(),
                        summarize_memberships(&home.qualifications, &home.projected_qualifications),
                    )
                });
            return Err(TerminalInterpretError::ReferenceFormation {
                stage: "validate captured reference contract",
                detail: format!(
                    "source={source:?}, referent={:?}, reference={reference_type:?}, required={required_projected:?}, observed={projected:?}; declared_source={declared_source:?}, runtime_source={runtime_source:?}, packed_source={packed_source:?}, source_has_array_companion={}, source_has_aggregate_backing={}, requested_roster={:?}, captured_array_home={captured_array_home:?}, source_array_home={source_array_home:?}, static_whole_store_count={whole_store_count}, first_static_whole_stores={whole_stores:?}",
                    referent.structural_type,
                    self.element_view_values.contains_key(&source.place),
                    self.aggregate_argument_backings.contains_key(&source.place),
                    summarize_memberships(&[], projected_qualifications),
                )
                .into(),
            });
        }
        let collection_loan =
            collection_loan.map(|(_, loan)| loan.with_descriptor_home(referent.clone()));
        Ok(PreparedReference {
            projected_qualifications: projected,
            referent: ReferenceReferent {
                view: placed.as_ref().map_or(referent, |ram| ram.source.clone()),
                placed,
                primitive_loan,
                collection_loan,
                byte_owner: byte_owner_loan.map(|(_, binding)| binding),
                byte_region,
                aggregate_view,
            },
        })
    }

    fn capture_resident_array_region(
        &self,
        source: &StructuralArgument,
        byte_loan: &crate::storage::primitive_storage::PrimitiveLoan,
        referent_type: StructuralTypeId,
        byte_offset: usize,
        byte_length: usize,
        access: StructuralAccess,
        identity_cursor: &mut Option<u64>,
    ) -> Result<
        Option<(
            TerminalStructuralValue,
            crate::storage::element_views::ElementView,
            AggregateViewRegion,
        )>,
        TerminalInterpretError,
    > {
        let Some((StructuralPathSegment::FixedIndex(index), prefix)) = source.path.split_last()
        else {
            return Ok(None);
        };
        let types = self.structural_types();
        let Some(array) = terminal_semantics::runtime_structural_path_tip(
            types,
            self.live_structural_type(source.place)?,
            prefix,
        ) else {
            return Ok(None);
        };
        let StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } = array.shape
        else {
            return Ok(None);
        };
        if element != byte_loan.referent.structural_type
            || !matches!(
                self.structural_declaration(element)?.shape,
                StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(integer))
                    if integer.bits() == Some(8)
                        && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && !integer.is_address()
            )
        {
            return Ok(None);
        }
        let parent = StructuralArgument {
            place: source.place,
            path: prefix.to_vec(),
            access,
        };
        let Some((backing, loan)) = self.prepare_scalar_array_reference(
            array.id,
            &parent,
            identity_cursor,
            &mut crate::storage::runtime_rows::DensePlaceRows::new_local(
                self.local_account.as_ref(),
            ),
        )?
        else {
            return Ok(None);
        };
        let offset = usize::try_from(*index)
            .ok()
            .and_then(|index| index.checked_add(byte_offset))
            .ok_or(malformed())?;
        let mut region = AggregateViewRegion::whole(&types, referent_type).ok_or(malformed())?;
        region.byte_offset = u64::try_from(offset).map_err(|_| malformed())?;
        if !matches!(
            &byte_loan.storage.endpoint,
            crate::storage::primitive_storage::PrimitiveStorageEndpoint::Scalar(cell)
                if resident_array_cell_matches(&backing, *index, cell, &byte_loan.referent)
        ) {
            return Err(TerminalInterpretError::ReferenceFormation {
                stage: "capture resident array region",
                detail: "the selected byte does not belong to the captured array".into(),
            });
        }
        if *index >= length
            || u64::try_from(loan.len()).ok() != Some(length)
            || region.byte_length != u64::try_from(byte_length).map_err(|_| malformed())?
            || !region.fits(&types, backing.structural_type)
            || self.reference_byte_region(&backing)?.is_some()
        {
            return Err(TerminalInterpretError::ReferenceFormation {
                stage: "capture resident array region",
                detail: "the selected region exceeds its original array or retains a narrower byte window"
                    .into(),
            });
        }
        Ok(Some((backing, loan, region)))
    }

    pub(crate) fn establish_reference(
        &mut self,
        operation: &Operation,
        source: &StructuralArgument,
        storage: Option<terminal_psi::ReferenceStorageView>,
    ) -> Result<(), TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        let mut identity_cursor = self.local_structural_identities.cursor();
        let prepared = self
            .capture_reference(
                source,
                result.structural_type,
                &result.projected_qualifications,
                storage,
                &mut identity_cursor,
            )
            .map_err(|error| TerminalInterpretError::ReferenceFormation {
                stage: "establish reference",
                detail: format!(
                    "source={source:?} result={result:?} storage={storage:?}: {error:?}"
                )
                .into(),
            })?;
        self.install_formed_reference(operation, prepared, identity_cursor)
    }

    pub(crate) fn upgrade_mutability(
        &mut self,
        operation: &Operation,
        source: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        let descriptor = self.resolve_live_projection(source.place, &source.path, source.access)?;
        if !result
            .projected_qualifications
            .iter()
            .all(|row| descriptor.projected_qualifications.contains(row))
        {
            return Err(malformed());
        }
        if self
            .structural_declaration(descriptor.structural_type)?
            .shape
            .is_view_descriptor()
        {
            return self.upgrade_view_descriptor(operation, source, &descriptor);
        }
        let (input_type, input_access) = self.reference_contract(descriptor.structural_type)?;
        let (result_type, result_access) = self.reference_contract(result.structural_type)?;
        if source.access != StructuralAccess::SharedBorrow
            || input_type != result_type
            || input_access != StructuralAccess::SharedBorrow
            || result_access != StructuralAccess::MutableBorrow
        {
            return Err(malformed());
        }
        let mut referent = self
            .reference_referents
            .get(&StructuralRuntimePlace::from(&descriptor))
            .ok_or(malformed())?
            .clone();

        // A new descriptor lends the same storage occurrence. A byte window
        // read through a snapshot must write its original array element.
        if let Some(loan) = &mut referent.primitive_loan {
            loan.storage.endpoint =
                crate::storage::primitive_storage::original_scalar_storage_endpoint(
                    self,
                    &loan.storage.endpoint,
                )?;
            loan.access = result_access;
            loan.shared_view = false;
        }
        if let Some(view) = &mut referent.collection_loan {
            *view = view.exclusive_reborrow()?;
        }
        if let Some(binding) = &mut referent.byte_owner {
            *binding = binding.exclusive_reborrow(self, &referent.view)?;
        }
        if let Some(placed) = &referent.placed {
            self.validate_access_backing(placed)?;
            if !access_covers(placed.access, result_access) {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "upgrade_mutability requires writable placed storage",
                ));
            }
        }
        let prepared = PreparedReference {
            referent,
            projected_qualifications: result.projected_qualifications.clone(),
        };
        self.install_formed_reference(
            operation,
            prepared,
            self.local_structural_identities.cursor(),
        )
    }

    fn upgrade_view_descriptor(
        &mut self,
        operation: &Operation,
        source: &StructuralArgument,
        descriptor: &TerminalStructuralValue,
    ) -> Result<(), TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        let input = &self
            .structural_declaration(descriptor.structural_type)?
            .shape;
        let output = &self.structural_declaration(result.structural_type)?.shape;
        if source.access != StructuralAccess::SharedBorrow
            || !terminal_semantics::mutability_upgrade_shapes_match(
                input,
                Some(source.access),
                output,
            )
            || result.multiplicity != StructuralMultiplicity::Affine
            || !result.qualifications.is_empty()
            || !result.claims.is_empty()
            || self.structural_values.contains_key(&result.place)
            || self.live_affine_discard_at(result.place).is_some()
            || self
                .program
                .verified_machine(self.current_machine)?
                .structural_place(result.place)
                .and_then(|place| place.kind.as_operation_result())
                != Some((operation.id, result.structural_type))
        {
            return Err(malformed());
        }
        self.validate_descriptor_borrow(source, source.access)?;
        let mut cursor = self.local_structural_identities.cursor();
        let mut destination = self.mint_staged(&mut cursor, result.structural_type)?;
        destination
            .projected_qualifications
            .clone_from(&result.projected_qualifications);
        let (byte_row, view_row) = if input.is_borrowed_byte_carrier() {
            let binding = self.byte_descriptor_binding(source, descriptor)?;
            let length = self.byte_descriptor_length(&binding, descriptor)?;
            if let StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. },
            ) = output
                && length != *capacity
            {
                return Err(malformed());
            }
            let exclusive = binding.exclusive_view_descriptor(self, &destination)?;
            (
                Some(crate::storage::runtime_rows::DensePlaceRows::from_rows(
                    self.account.as_ref(),
                    [(result.place, exclusive)],
                )?),
                None,
            )
        } else {
            let exclusive = self
                .element_view_argument(source, descriptor)?
                .exclusive_reborrow()?
                .with_descriptor_home(destination.clone());
            (
                None,
                Some(crate::storage::runtime_rows::DensePlaceRows::from_rows(
                    self.account.as_ref(),
                    [(result.place, exclusive)],
                )?),
            )
        };
        let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(result.place, destination)],
        )?;
        if let Some(byte_row) = &byte_row {
            self.byte_sequence_values.validate_append(byte_row)?;
        }
        if let Some(view_row) = &view_row {
            self.element_view_values.validate_append(view_row)?;
        }
        self.structural_values.validate_append(&value_row)?;
        if let Some(mut byte_row) = byte_row {
            self.byte_sequence_values.append(&mut byte_row)?;
        }
        if let Some(mut view_row) = view_row {
            self.element_view_values.append(&mut view_row)?;
        }
        self.structural_values.append(&mut value_row)?;
        self.local_structural_identities.commit_cursor(cursor);
        self.track_affine_result(result);
        Ok(())
    }

    fn install_formed_reference(
        &mut self,
        operation: &Operation,
        prepared: PreparedReference,
        mut identity_cursor: Option<u64>,
    ) -> Result<(), TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        // Formation owns the new permission's lifecycle. Shared type copy
        // permission governs later copies; use the same creation contract
        // as the producer and receiving semantics for this actual operation.
        self.reference_contract(result.structural_type)?;
        let declared = terminal_semantics::StructuralEffectSemanticRow::for_tag(
            terminal_semantics::OperationSemanticTag::for_operation(&operation.kind),
        )
        .and_then(|row| row.schema().required_result_multiplicity())
        .ok_or(malformed())?;
        if result.multiplicity != declared
            || !result.qualifications.is_empty()
            || !result.claims.is_empty()
            || self.structural_values.contains_key(&result.place)
            || self.live_affine_discard_at(result.place).is_some()
        {
            return Err(malformed());
        }
        let mut carrier = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut identity_cursor)?,
            result.structural_type,
            Vec::new(),
        );
        carrier.projected_qualifications = prepared.projected_qualifications;
        let mut ref_row = RuntimeRows::from_rows(
            self.account.as_ref(),
            [(StructuralRuntimePlace::from(&carrier), prepared.referent)],
        )?;
        let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(result.place, carrier)],
        )?;
        self.reference_referents.validate_append(&ref_row)?;
        self.structural_values.validate_append(&value_row)?;
        self.reference_referents.append(&mut ref_row)?;
        self.structural_values.append(&mut value_row)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        // Only an affine carrier is a value a later operation must end.
        if declared == StructuralMultiplicity::Affine {
            self.live_affine_frontier
                .insert(whole_path_discard(result.place, result.structural_type));
        }
        Ok(())
    }

    pub(crate) fn release_reference(
        &mut self,
        operation: &Operation,
        source: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Result<(), TerminalInterpretError> {
        let owner = self.structural_value(source)?;
        let carrier = project_structural_value(&self.structural_types(), owner, path)?;
        let key = StructuralRuntimePlace::from(&carrier);
        if operation.result != OperationResult::Unit {
            return Err(malformed());
        }
        let declaration = self.structural_declaration(carrier.structural_type)?;
        let argument = StructuralArgument {
            place: source,
            path: path.to_vec(),
            access: StructuralAccess::Owned,
        };
        let view = declaration.shape.is_view_descriptor();
        let mut released_cell = None;
        if declaration.shape.is_borrowed_byte_carrier() {
            released_cell = self.released_byte_descriptor_cell(&argument, &carrier)?;
        } else if view {
            self.element_view_argument(&argument, &carrier)?;
        } else {
            self.reference_contract(carrier.structural_type)?;
            if !self.reference_referents.contains_key(&key) {
                return Err(malformed());
            }
        }
        if let Some(ram) = self
            .reference_referents
            .get(&key)
            .and_then(|reference| reference.placed.as_ref())
        {
            self.validate_access_backing(ram)?;
        }
        // A linear record need not carry an affine discard for a
        // copyable shared view. Its concrete field row witnesses a live
        // descriptor in the owned result. The release lookup proved
        // that every remaining claim belongs to an inline sibling.
        let owned_shared_field = released_cell.is_some()
            && matches!(path, [StructuralPathSegment::Field(_)])
            && declaration.shape.is_shared_readable_byte_view()
            && !declaration.owns_linear_claim
            && terminal_semantics::is_copyable_carrier(
                self.structural_types(),
                carrier.structural_type,
            )
            && self.live_claims.values().any(|claim| {
                claim.place == Some(source)
                    && claim.multiplicity == Some(StructuralMultiplicity::Linear)
            })
            && self
                .program
                .machine(self.current_machine)?
                .producing_operation(source)
                .is_some_and(|(producer, ty)| {
                    ty == owner.structural_type
                        && producer.result.structural().is_some_and(|result| {
                            result.place == source
                                && result.structural_type == ty
                                && result.multiplicity == StructuralMultiplicity::Linear
                        })
                });
        enum FrontierUpdate {
            NoChange,
            RemoveExact(terminal_psi::StructuralAffineDiscard),
            Replace(crate::SortedIdSet<terminal_psi::StructuralAffineDiscard>),
        }
        let structural_types = self.structural_types();
        let cases = self.array_initialization.cases(&self.structural_cases);
        crate::boundary::structural_inputs::case_membership::validate_case_projection(
            &structural_types,
            &self.structural_values,
            &cases,
            source,
            path,
        )?;
        let containing = self
            .live_affine_frontier
            .range(crate::engine::custody::frontier_place_start(source)..)
            .take_while(|entry| entry.place == source)
            .find(|entry| path.starts_with(entry.path.as_slice()))
            .cloned();
        let frontier_update = match containing {
            None => {
                // A copied descriptor can end its own loan without an affine claim.
                // Only its checked owner can authorize that unrestricted release.
                if !owned_shared_field
                    && !Self::owns_unrestricted_carrier(
                        self.program.machine(self.current_machine)?,
                        source,
                        owner.structural_type,
                    )
                {
                    return Err(TerminalInterpretError::AffineFrontierMismatch);
                }
                FrontierUpdate::NoChange
            }
            Some(entry) if entry.path == path => {
                if entry.path.is_empty() && entry.structural_type != owner.structural_type {
                    return Err(TerminalInterpretError::AffineFrontierMismatch);
                }
                FrontierUpdate::RemoveExact(entry)
            }
            Some(_) => {
                let mut frontier = self.live_affine_frontier.clone();
                if !consume_affine_projection_if_present(
                    &structural_types,
                    &self.structural_values,
                    &cases,
                    &mut frontier,
                    &argument,
                )? && !owned_shared_field
                    && !Self::owns_unrestricted_carrier(
                        self.program.machine(self.current_machine)?,
                        source,
                        owner.structural_type,
                    )
                {
                    return Err(TerminalInterpretError::AffineFrontierMismatch);
                }
                FrontierUpdate::Replace(frontier)
            }
        };
        // Dispose the exact descriptor home, while retaining the backing
        // and any sibling descriptors in the enclosing value.
        if view {
            let retirement = self.prepare_subtree_retirement(&key)?;
            self.prune_subtree(retirement)?;
            // Inline field rows are indexed by the parent, outside
            // the descriptor subtree. Never prune the parent or backing.
            if let Some(cell) = released_cell {
                self.structural_byte_sequence_fields.remove(&cell);
            }
            if path.is_empty() {
                self.retire_home_companions(source);
            }
        }
        let origin = self.reference_referents.remove(&key);
        self.mark_retired_storage_dirty_if_needed();
        match frontier_update {
            FrontierUpdate::NoChange => {}
            FrontierUpdate::RemoveExact(entry) => {
                self.live_affine_frontier.remove(&entry);
            }
            FrontierUpdate::Replace(frontier) => {
                self.live_affine_frontier = frontier;
            }
        }
        if path.is_empty()
            && let Some(retired) = self.structural_values.remove(&source)
        {
            self.record_retired_structural_home(source, retired, origin);
        }
        Ok(())
    }
}

#[test]
fn capture_argument_preserves_the_source_when_adjusting_paths_and_access() {
    use StructuralPathSegment::{FixedIndex, FixedRange, Referent};
    let source = StructuralArgument {
        place: PlaceId::new(1).unwrap(),
        path: vec![FixedIndex(4), Referent],
        access: StructuralAccess::MutableBorrow,
    };
    let unchanged = capture_argument(&source, 2, None, source.access);
    assert_eq!(unchanged.as_ref(), &source);
    let stripped = capture_argument(&source, 1, None, source.access);
    assert_eq!(stripped.path, [FixedIndex(4)]);
    assert_eq!(stripped.place, source.place);
    let shared = capture_argument(&source, 2, None, StructuralAccess::SharedBorrow);
    assert_eq!(shared.path, source.path);
    assert_eq!(shared.access, StructuralAccess::SharedBorrow);
    let window = FixedRange { start: 2, end: 6 };
    let ranged = capture_argument(&source, 1, Some(window.clone()), source.access);
    assert_eq!(ranged.path, [FixedIndex(4), window]);
    assert_eq!(source.path, [FixedIndex(4), Referent]);
    assert_eq!(source.access, StructuralAccess::MutableBorrow);
}

#[test]
fn resident_array_cell_requires_the_exact_selected_byte_and_loan() {
    use StructuralPathSegment::{FixedIndex, Referent};
    let value = |opaque_identity, ty, path| TerminalStructuralValue {
        opaque_identity,
        structural_type: StructuralTypeId::new(ty).unwrap(),
        path,
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    };
    let backing = value(7, 1, vec![Referent]);
    let referent = value(7, 2, vec![Referent, FixedIndex(4)]);
    let cell = StructuralRuntimePlace::from(&referent);
    assert!(resident_array_cell_matches(&backing, 4, &cell, &referent));
    assert!(!resident_array_cell_matches(&backing, 3, &cell, &referent));
    let other_parent = value(7, 1, vec![FixedIndex(0)]);
    let other_array = value(8, 1, vec![Referent]);
    let other_loan = value(8, 2, referent.path.clone());
    let sibling = value(7, 2, vec![Referent, FixedIndex(5)]);
    assert!(!resident_array_cell_matches(
        &other_parent,
        4,
        &cell,
        &referent
    ));
    assert!(!resident_array_cell_matches(
        &other_array,
        4,
        &cell,
        &referent
    ));
    assert!(!resident_array_cell_matches(
        &backing,
        4,
        &cell,
        &other_loan
    ));
    assert!(!resident_array_cell_matches(&backing, 4, &cell, &sibling));
    let parent = StructuralRuntimePlace::from(&backing);
    assert!(!resident_array_cell_matches(&backing, 4, &parent, &backing));
}

#[test]
fn install_formed_reference_requires_declared_result_and_rolls_back_on_storage_budget() {
    use crate::boundary::values::TerminalStructuralValue;
    use crate::engine::calls::frames::tests::empty_program;
    use crate::engine::execution::TerminalExecution;
    use build_model::accounting::BuildEvaluationSponsor;
    use build_model::contracts::{
        BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity,
        TerminalStorageScheduleIdentity,
    };
    use semantic_vocabulary::{
        IntegerSign, IntegerType, OperationId, PlaceId, ScalarType, StructuralPlaceKind,
        StructuralTypeId,
    };
    use std::sync::Arc;
    use terminal_psi::{
        Operation, OperationKind, OperationResult, StructuralAccess, StructuralMultiplicity,
        StructuralOperationResult, StructuralPlaceDeclaration, StructuralTypeDeclaration,
        StructuralTypeShape,
    };

    let measurement = EvaluationMeasurementIdentity::TerminalPsi {
        work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
        storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
    };
    let scalar_ty = StructuralTypeId::new(1).unwrap();
    let ref_ty = StructuralTypeId::new(2).unwrap();
    let src_place = PlaceId::new(1).unwrap();
    let dst_place = PlaceId::new(2).unwrap();
    let op_id = OperationId::new(1).unwrap();

    let build = |cell_limit: u64| {
        let sponsor = BuildEvaluationSponsor::new_with_measurement(
            BuildEvaluationSponsorLimits::new(100, 8, 2, 2, cell_limit, 100, 100, 100).unwrap(),
            measurement,
        )
        .unwrap();
        let account = sponsor.begin_invocation(measurement, 100).unwrap();
        let mut program = empty_program();
        let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: scalar_ty,
                identity: Default::default(),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                )),
                scalar_restriction: None,
                requires: Vec::new(),
            });
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: ref_ty,
                identity: Default::default(),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Reference {
                    referent: scalar_ty,
                    access: StructuralAccess::SharedBorrow,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        module.machines[0]
            .structural_places
            .push(StructuralPlaceDeclaration {
                id: dst_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: op_id,
                    structural_type: ref_ty,
                },
            });
        let execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            Some(account),
        )
        .unwrap();
        (sponsor, execution)
    };

    let make_op = |multiplicity: StructuralMultiplicity| {
        Operation::unsuspended(
            op_id,
            OperationResult::Structural(std::sync::Arc::new(StructuralOperationResult {
                place: dst_place,
                structural_type: ref_ty,
                multiplicity,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
                qualification_establishments: Vec::new(),
                claims: Vec::new(),
            })),
            OperationKind::EstablishReference {
                source: StructuralArgument::whole(src_place, StructuralAccess::SharedBorrow),
                storage: None,
            },
        )
    };
    let make_prepared = || PreparedReference {
        projected_qualifications: Vec::new(),
        referent: ReferenceReferent::from_view(TerminalStructuralValue::minted(
            77,
            scalar_ty,
            Vec::new(),
        )),
    };

    // Negative 1: wrong result multiplicity is rejected cleanly without mutating tables or cursor.
    let (sponsor, mut execution) = build(16);
    let baseline = sponsor.live_storage_cells();
    let cursor_before = execution.local_structural_identities.cursor();
    assert!(matches!(
        execution.install_formed_reference(
            &make_op(StructuralMultiplicity::Unrestricted),
            make_prepared(),
            cursor_before,
        ),
        Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
    ));
    assert!(execution.reference_referents.is_empty());
    assert!(execution.structural_values.is_empty());
    assert!(execution.live_affine_frontier.is_empty());
    assert_eq!(
        execution.local_structural_identities.cursor(),
        cursor_before
    );
    assert_eq!(sponsor.live_storage_cells(), baseline);

    // Negative 2: storage budget exhausted on the second row rolls back reference_referents,
    // identity cursor, and live_affine_frontier.
    let (sponsor, mut execution) = build(baseline + 1);
    let cursor_before = execution.local_structural_identities.cursor();
    assert!(
        execution
            .install_formed_reference(
                &make_op(StructuralMultiplicity::Affine),
                make_prepared(),
                cursor_before,
            )
            .is_err()
    );
    assert!(execution.reference_referents.is_empty());
    assert!(execution.structural_values.is_empty());
    assert!(execution.live_affine_frontier.is_empty());
    assert_eq!(
        execution.local_structural_identities.cursor(),
        cursor_before
    );
    assert_eq!(sponsor.live_storage_cells(), baseline);

    // Positive: sufficient budget installs both reference_referents, structural_values, and frontier.
    let (sponsor, mut execution) = build(baseline + 2);
    let cursor_before = execution.local_structural_identities.cursor();
    execution
        .install_formed_reference(
            &make_op(StructuralMultiplicity::Affine),
            make_prepared(),
            cursor_before,
        )
        .unwrap();
    assert_eq!(execution.reference_referents.len(), 1);
    assert!(execution.structural_values.contains_key(&dst_place));
    assert!(execution.live_affine_discard_at(dst_place).is_some());
    assert_eq!(sponsor.live_storage_cells(), baseline + 2);
}

#[test]
fn establish_reference_to_representation_element_preserves_byte_region_for_field_reads() {
    use crate::boundary::values::{TerminalScalarValue, TerminalStructuralValue};
    use crate::engine::calls::frames::tests::empty_program;
    use crate::storage::element_views::ElementView;
    use crate::storage::element_views::representation::RepresentationView;
    use crate::storage_providers::{ProviderStorageSlot, backing::ProviderBytes};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, OperationId, PlaceId, ScalarType,
        StructuralFieldId, StructuralTypeId, ValueId,
    };
    use std::sync::Arc;
    use terminal_psi::{
        BindingRelevance, Operation, OperationKind, OperationResult, StructuralAccess,
        StructuralAffineDiscard, StructuralArgument, StructuralFieldDeclaration,
        StructuralMultiplicity, StructuralOperationResult, StructuralPathSegment,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex, ValueDeclaration,
    };

    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_scalar = ScalarType::Integer(u64_ty);
    let record_ty = StructuralTypeId::new(1).unwrap();
    let view_ty = StructuralTypeId::new(2).unwrap();
    let ref_ty = StructuralTypeId::new(3).unwrap();

    let decl = |id, multiplicity, shape| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id,
        identity: TerminalIdentityIndex(id.get() as u32),
        owns_linear_claim: false,
        multiplicity,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
    };
    let field = |id: u64| StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: StructuralFieldId::new(id).unwrap(),
        identity: TerminalIdentityIndex(id as u32),
        relevance: BindingRelevance::Relevant,
        field_type: terminal_psi::StructuralFieldType::Scalar(u64_scalar),
        storage: None,
    };

    let mut program = empty_program();
    let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
    module.types.structural_types = vec![
        decl(
            record_ty,
            StructuralMultiplicity::Unrestricted,
            StructuralTypeShape::Record {
                fields: vec![field(1), field(2)],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        decl(
            view_ty,
            StructuralMultiplicity::Unrestricted,
            StructuralTypeShape::ElementView {
                element: record_ty,
                access: Some(StructuralAccess::SharedBorrow),
            },
        ),
        decl(
            ref_ty,
            StructuralMultiplicity::Affine,
            StructuralTypeShape::Reference {
                referent: record_ty,
                access: StructuralAccess::SharedBorrow,
            },
        ),
    ];

    let mut execution = TerminalExecution::start_with_program(
        program,
        &[],
        crate::TerminalStructuralInputs::default(),
        None,
        None,
    )
    .unwrap();

    let layout = terminal_semantics::representation_element_layout(
        execution.program.catalogs.types.structural_types.iter(),
        record_ty,
    )
    .expect("flat record must have a representation layout");
    let mut raw = Vec::new();
    raw.extend_from_slice(&10u64.to_le_bytes());
    raw.extend_from_slice(&20u64.to_le_bytes());
    raw.extend_from_slice(&30u64.to_le_bytes());
    raw.extend_from_slice(&40u64.to_le_bytes());
    let allocation =
        execution
            .provider_storage
            .allocations
            .insert(ProviderStorageSlot::CoreBacking {
                bytes: ProviderBytes::Owned(raw),
            });
    let rep = RepresentationView::of_provider_bytes(allocation, 0, 32, layout).unwrap();

    let slice_place = PlaceId::new(1).unwrap();
    let slice_id = execution.local_structural_identities.allocate().unwrap();
    let descriptor = TerminalStructuralValue::minted(slice_id, view_ty, Vec::new());
    let view = ElementView::representation(
        rep,
        descriptor.clone(),
        StructuralAccess::SharedBorrow,
        slice_place,
    );
    execution
        .structural_values
        .insert(slice_place, descriptor.clone())
        .unwrap();
    execution
        .live_affine_frontier
        .insert(StructuralAffineDiscard {
            place: slice_place,
            path: Vec::new(),
            structural_type: view_ty,
        });
    execution
        .structural_element_view_fields
        .insert(StructuralRuntimePlace::from(&descriptor), view)
        .unwrap();

    let ref_place = PlaceId::new(2).unwrap();
    let ref_source = StructuralArgument {
        place: slice_place,
        path: vec![StructuralPathSegment::FixedIndex(1)],
        access: StructuralAccess::SharedBorrow,
    };
    let establish = Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Structural(std::sync::Arc::new(StructuralOperationResult {
            place: ref_place,
            structural_type: ref_ty,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: Vec::new(),
        })),
        OperationKind::EstablishReference {
            source: ref_source.clone(),
            storage: None,
        },
    );
    execution
        .establish_reference(&establish, &ref_source, None)
        .unwrap();

    let ref_home = StructuralRuntimePlace::from(execution.structural_value(ref_place).unwrap());
    assert!(
        execution
            .reference_referents
            .get(&ref_home)
            .is_some_and(|captured| captured.byte_region.is_some()),
        "EstablishReference on a Representation ElementView element must capture byte_region"
    );

    let read_value_id = ValueId::new(1).unwrap();
    let read_op = Operation::unsuspended(
        OperationId::new(2).unwrap(),
        OperationResult::Scalar(ValueDeclaration {
            id: read_value_id,
            scalar_type: u64_scalar,
            qualifications: Default::default(),
        }),
        OperationKind::PrimitiveScalarRead {
            source: ref_place,
            path: vec![
                StructuralPathSegment::Referent,
                StructuralPathSegment::Field(TerminalIdentityIndex(2)),
            ],
        },
    );
    execution
        .execute_primitive_read(
            &read_op,
            ref_place,
            &[
                StructuralPathSegment::Referent,
                StructuralPathSegment::Field(TerminalIdentityIndex(2)),
            ],
        )
        .unwrap();
    assert_eq!(
        execution.values.get(&read_value_id),
        Some(&TerminalScalarValue::Integer {
            scalar_type: u64_ty,
            value: IntegerValue::Unsigned(40),
        })
    );
}
