// Resolves structural paths through live places, aggregate views, element views, placed access presentations, and reference hops into a `ResolvedStructuralProjection`.

use super::*;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;

#[derive(Default)]
struct ProjectionStart<'a> {
    view: Option<AggregateViewRegion>,
    placed: Option<AccessReference>,
    array: Option<crate::storage::element_views::ElementView>,
    byte_region: Option<(TerminalStructuralValue, super::ReferenceByteRegion)>,
    capture: Option<&'a ReferenceReferent>,
}

fn find_captured_byte_owner<'a>(
    mut captures: impl Iterator<Item = &'a ReferenceReferent>,
    identity: u64,
    path: &[StructuralPathSegment],
    structural_type: StructuralTypeId,
) -> Option<&'a ByteSequenceBinding> {
    captures.find_map(|capture| {
        let binding = capture.byte_owner.as_ref()?;
        let view = &capture.view;
        (view.opaque_identity == identity
            && view.structural_type == structural_type
            && view.path == path)
            .then_some(binding)
    })
}

impl TerminalExecution<'_> {
    pub(crate) fn captured_byte_owner_binding(
        &self,
        selected: &TerminalStructuralValue,
    ) -> Option<&ByteSequenceBinding> {
        find_captured_byte_owner(
            self.reference_referents.values(),
            selected.opaque_identity,
            &selected.path,
            selected.structural_type,
        )
    }

    pub(crate) fn captured_byte_owner_binding_at(
        &self,
        selected: &StructuralRuntimePlace,
        structural_type: StructuralTypeId,
    ) -> Option<&ByteSequenceBinding> {
        find_captured_byte_owner(
            self.reference_referents.values(),
            selected.opaque_identity,
            &selected.path,
            structural_type,
        )
    }

    pub(crate) fn resolve_reference_call_arguments(
        &self,
        arguments: &[StructuralArgument],
    ) -> Result<Vec<TerminalStructuralValue>, TerminalInterpretError> {
        arguments
            .iter()
            .map(|argument| {
                self.resolve_live_projection(argument.place, &argument.path, argument.access)
            })
            .collect()
    }

    pub(crate) fn resolve_live_access_projection(
        &self,
        argument: &StructuralArgument,
    ) -> Result<(TerminalStructuralValue, Option<AccessReference>), TerminalInterpretError> {
        let projected = self.resolve_live_projection_with_leaf_type(
            argument.place,
            &argument.path,
            argument.access,
            None,
            terminal_psi::StructuralFieldType::canonical_leaf_type,
        )?;
        Ok((projected.value, projected.placed))
    }

    pub(crate) fn resolve_live_projection(
        &self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        access: StructuralAccess,
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        self.resolve_live_view_projection(place, path, access)
            .map(|(value, _)| value)
    }

    pub(crate) fn resolve_live_primitive_projection(
        &self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        access: StructuralAccess,
        expected: StructuralTypeId,
    ) -> Result<
        (
            TerminalStructuralValue,
            Option<crate::storage::primitive_storage::PrimitiveStorage>,
        ),
        TerminalInterpretError,
    > {
        let mut projected = self.resolve_live_projection_with_leaf_type(
            place,
            path,
            access,
            Some(expected),
            self.borrowed_projection_leaf(expected, access)?,
        )?;
        if projected.primitive_storage.is_none()
            && projected.endpoint_field.is_none()
            && let Some(loan) = self.element_view_values.get(&place)
        {
            projected.primitive_storage = Some(
                loan.scalar_storage(self, path, access != StructuralAccess::SharedBorrow)?
                    .0,
            );
        }
        Ok((projected.value, projected.primitive_storage))
    }

    pub(crate) fn present_structural_argument(
        &self,
        argument: &StructuralArgument,
        expected: StructuralTypeId,
    ) -> Result<(TerminalStructuralValue, Option<AggregateBacking>), TerminalInterpretError> {
        let owned_prefix = &argument.path[..argument
            .path
            .iter()
            .position(|step| {
                !matches!(
                    step,
                    StructuralPathSegment::Field(_)
                        | StructuralPathSegment::FixedIndex(_)
                        | StructuralPathSegment::Case(_)
                )
            })
            .unwrap_or(argument.path.len())];
        let (machine, body) = self
            .program
            .verified_machine_with_body(self.current_machine)?;
        let caller_owned_borrow = argument.access != StructuralAccess::Owned
            && body
                .arrival_parameter(machine, argument.place)
                .is_some_and(|parameter| parameter.access != StructuralAccess::Owned);
        if !caller_owned_borrow {
            self.validate_complete_owned_value_claims(
                argument.place,
                self.live_structural_type(argument.place)?,
                owned_prefix,
            )?;
        }
        let projected = self.resolve_live_projection_with_leaf_type(
            argument.place,
            &argument.path,
            argument.access,
            Some(expected),
            self.borrowed_projection_leaf(expected, argument.access)?,
        )?;
        let (mut value, tip) = (projected.value, projected.view_tip);
        let region = if let Some(AggregateViewTip::Aggregate { view, backing }) = tip {
            if argument.access == StructuralAccess::Owned
                || expected != view.structural_type
                || value.structural_type != backing
            {
                return Err(malformed());
            }
            Some(view)
        } else {
            None
        };
        let byte_region = match projected.byte_region {
            Some(region) => Some(region),
            None => self.reference_byte_region(&value)?,
        };
        if byte_region.is_some() && argument.access == StructuralAccess::Owned {
            return Err(malformed());
        }
        let mut placed = projected.placed;
        if let Some(ram) = &mut placed {
            self.validate_access_backing(ram)?;
            if argument.access == StructuralAccess::Owned
                || !access_covers(ram.access, argument.access)
                || ram.presentation != value
            {
                return Err(malformed());
            }
            ram.access = argument.access;
        }
        let backing = (region.is_some() || byte_region.is_some() || placed.is_some()).then(|| {
            AggregateBacking {
                value: value.clone(),
                placed,
                region,
                byte_region,
                collection_home: projected.collection_home,
                array_loan: projected.array_loan,
            }
        });
        if let Some(region) = region {
            value.structural_type = region.structural_type;
        }
        if argument.access != StructuralAccess::Owned
            && self
                .structural_types()
                .get(&expected)
                .is_some_and(|row| matches!(row.shape, StructuralTypeShape::ElementView { .. }))
            && terminal_semantics::borrowed_referent_matches(
                self.structural_types(),
                value.structural_type,
                expected,
            )
        {
            value.structural_type = expected;
        }
        Ok((value, backing))
    }

    pub(crate) fn present_owned_descriptor(
        &self,
        mut value: TerminalStructuralValue,
        expected: StructuralTypeId,
        multiplicity: terminal_psi::StructuralMultiplicity,
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        if value.structural_type == expected {
            return Ok(value);
        }
        if !terminal_semantics::descriptor_value_transfer_matches(
            self.structural_types(),
            value.structural_type,
            expected,
            multiplicity,
        ) {
            return Err(malformed());
        }
        terminal_semantics::present_structural_memberships(
            self.structural_types(),
            self.program.catalogs.types.structural_domains.iter(),
            expected,
            &mut value.qualifications,
            &mut value.projected_qualifications,
        )
        .map_err(|reason| malformed().in_argument_preparation(reason))?;
        value.structural_type = expected;
        Ok(value)
    }

    fn borrowed_projection_leaf(
        &self,
        expected: StructuralTypeId,
        access: StructuralAccess,
    ) -> Result<
        impl Fn(&terminal_psi::StructuralFieldType) -> Option<terminal_psi::StructuralFieldType>
        + Copy
        + use<'_>,
        TerminalInterpretError,
    > {
        let expected = self.structural_declaration(expected)?;
        Ok(move |field: &terminal_psi::StructuralFieldType| {
            if access == StructuralAccess::Owned {
                field.canonical_leaf_type()
            } else {
                terminal_semantics::borrowed_field_presentation(field, access, Some(expected))
            }
        })
    }

    pub(crate) fn resolve_live_view_projection(
        &self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        access: StructuralAccess,
    ) -> Result<(TerminalStructuralValue, Option<AggregateViewTip>), TerminalInterpretError> {
        self.resolve_live_storage_projection(place, path, access)
            .map(|projection| (projection.value, projection.view_tip))
    }

    pub(crate) fn resolve_live_storage_projection(
        &self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        access: StructuralAccess,
    ) -> Result<ResolvedStructuralProjection, TerminalInterpretError> {
        self.resolve_live_projection_with_leaf_type(
            place,
            path,
            access,
            None,
            if access == StructuralAccess::SharedBorrow {
                terminal_psi::StructuralFieldType::shared_observation_type
            } else {
                terminal_psi::StructuralFieldType::canonical_leaf_type
            },
        )
    }

    pub(crate) fn resolve_live_leaf_copy(
        &self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        expected: StructuralTypeId,
    ) -> Result<(TerminalStructuralValue, Option<super::ReferenceByteRegion>), TerminalInterpretError>
    {
        let expected = self.structural_declaration(expected)?;
        let projected = self.resolve_live_projection_with_leaf_type(
            place,
            path,
            StructuralAccess::SharedBorrow,
            Some(expected.id),
            |field| field.leaf_copy_type(Some(expected)),
        )?;
        let byte_region = match projected.byte_region {
            Some(region) => Some(region),
            None => self.reference_byte_region(&projected.value)?,
        };
        Ok((projected.value, byte_region))
    }

    pub(crate) fn resolve_live_projection_with_leaf_type(
        &self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        access: StructuralAccess,
        expected: Option<StructuralTypeId>,
        leaf_type: impl Fn(
            &terminal_psi::StructuralFieldType,
        ) -> Option<terminal_psi::StructuralFieldType>
        + Copy,
    ) -> Result<ResolvedStructuralProjection, TerminalInterpretError> {
        let owner = self.structural_value(place)?;
        self.resolve_storage_projection_with_leaf_type(
            place, owner, path, access, expected, leaf_type,
        )
    }

    pub(crate) fn resolve_storage_projection_with_leaf_type(
        &self,
        place: PlaceId,
        owner: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
        access: StructuralAccess,
        expected: Option<StructuralTypeId>,
        leaf_type: impl Fn(
            &terminal_psi::StructuralFieldType,
        ) -> Option<terminal_psi::StructuralFieldType>
        + Copy,
    ) -> Result<ResolvedStructuralProjection, TerminalInterpretError> {
        if path.contains(&StructuralPathSegment::Referent) {
            let authority = self.reference_carrier_access(place, owner.structural_type, path)?;
            if !access_covers(authority, access) {
                return Err(malformed());
            }
        }
        self.resolve_backed_projection(place, owner, path, Some(access), expected, leaf_type)
    }

    fn resolve_backed_projection(
        &self,
        place: PlaceId,
        owner: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
        access: Option<StructuralAccess>,
        expected: Option<StructuralTypeId>,
        leaf_type: impl Fn(
            &terminal_psi::StructuralFieldType,
        ) -> Option<terminal_psi::StructuralFieldType>
        + Copy,
    ) -> Result<ResolvedStructuralProjection, TerminalInterpretError> {
        let backing = self.aggregate_argument_backings.get(&place);
        let root = backing.map_or(owner, |backing| &backing.value);
        let placed = backing
            .and_then(|backing| backing.placed.clone())
            .or_else(|| {
                self.access_view_occurrences
                    .values()
                    .find(|occurrence| {
                        occurrence.view.opaque_identity == root.opaque_identity
                            && occurrence.view.path == root.path
                    })
                    .and_then(|occurrence| occurrence.ram.clone())
            });
        self.resolve_projection_from(
            root,
            path,
            access,
            expected,
            leaf_type,
            ProjectionStart {
                view: backing.and_then(|backing| backing.region),
                placed,
                array: backing
                    .and_then(|backing| backing.array_loan.clone())
                    .or_else(|| self.element_view_values.get(&place).cloned()),
                byte_region: backing.and_then(|backing| {
                    backing
                        .byte_region
                        .clone()
                        .map(|region| (backing.value.clone(), region))
                }),
                capture: None,
            },
            None,
        )?
        .ok_or(malformed())
    }

    pub(crate) fn resolve_reference_view_path(
        &self,
        owner: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
        access: StructuralAccess,
    ) -> Result<Option<(TerminalStructuralValue, Option<AggregateViewTip>)>, TerminalInterpretError>
    {
        self.resolve_reference_storage_projection(owner, path, access)
            .map(|selected| selected.map(|projection| (projection.value, projection.view_tip)))
    }

    pub(crate) fn resolve_reference_storage_projection(
        &self,
        owner: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
        access: StructuralAccess,
    ) -> Result<Option<ResolvedStructuralProjection>, TerminalInterpretError> {
        self.resolve_reference_view_path_with_leaf_type(
            owner,
            path,
            Some(access),
            None,
            if access == StructuralAccess::SharedBorrow {
                terminal_psi::StructuralFieldType::shared_observation_type
            } else {
                terminal_psi::StructuralFieldType::canonical_leaf_type
            },
            None,
            None,
            None,
            None,
        )
    }

    pub(crate) fn resolve_case_guard_carrier(
        &self,
        place: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        let owner = self.structural_value(place)?;
        self.resolve_backed_projection(
            place,
            owner,
            path,
            None,
            None,
            terminal_psi::StructuralFieldType::canonical_leaf_type,
        )
        .map(|projection| projection.value)
    }

    pub(super) fn resolve_reference_view_path_with_leaf_type(
        &self,
        owner: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
        access: Option<StructuralAccess>,
        expected: Option<StructuralTypeId>,
        leaf_type: impl Fn(
            &terminal_psi::StructuralFieldType,
        ) -> Option<terminal_psi::StructuralFieldType>
        + Copy,
        initial_view: Option<AggregateViewRegion>,
        initial_access: Option<AccessReference>,
        initial_array: Option<crate::storage::element_views::ElementView>,
        package_endpoint: Option<StructuralTypeId>,
    ) -> Result<Option<ResolvedStructuralProjection>, TerminalInterpretError> {
        let placed = initial_access.or_else(|| {
            self.access_view_occurrences
                .values()
                .find(|occurrence| {
                    occurrence.view.opaque_identity == owner.opaque_identity
                        && occurrence.view.path == owner.path
                })
                .and_then(|occurrence| occurrence.ram.clone())
        });
        self.resolve_projection_from(
            owner,
            path,
            access,
            expected,
            leaf_type,
            ProjectionStart {
                view: initial_view,
                placed,
                array: initial_array,
                byte_region: None,
                capture: None,
            },
            package_endpoint,
        )
    }

    /// A live source keeps its tags in the source's case table up to a
    /// reference crossing. Check tags beyond that point on the captured owner.
    pub(crate) fn live_membership_is_active(
        &self,
        owner: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
    ) -> Result<bool, TerminalInterpretError> {
        use crate::boundary::structural_inputs::case_membership::{
            case_projection_in_value_is_active, case_projection_with_checked_membership_is_active,
        };
        let types = self.structural_types();
        if !path.contains(&StructuralPathSegment::Referent) {
            return case_projection_in_value_is_active(
                &types,
                owner,
                &self.array_initialization.cases(&self.structural_cases),
                path,
            );
        }
        case_projection_with_checked_membership_is_active(
            &types,
            owner.structural_type,
            path,
            &|prefix| {
                if !prefix.contains(&StructuralPathSegment::Referent) {
                    return Ok(self.stored_case_at_value(owner, prefix));
                }
                let carrier = self
                    .resolve_reference_view_path_with_leaf_type(
                        owner,
                        prefix,
                        None,
                        None,
                        terminal_psi::StructuralFieldType::canonical_leaf_type,
                        None,
                        None,
                        None,
                        None,
                    )?
                    .ok_or_else(malformed)?;
                Ok(self.stored_case_at_value(&carrier.value, &[]))
            },
        )
    }

    /// Only the descriptor in the constructor is unpublished. Once it is
    /// dereferenced, subsequent hops use the ordinary live reference table.
    pub(crate) fn resolve_staged_case_carrier(
        &self,
        descriptor: &TerminalStructuralValue,
        captured: &ReferenceReferent,
        path: &[StructuralPathSegment],
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        if path.first() != Some(&StructuralPathSegment::Referent) {
            return Err(malformed());
        }
        self.resolve_projection_from(
            descriptor,
            path,
            None,
            None,
            terminal_psi::StructuralFieldType::canonical_leaf_type,
            ProjectionStart {
                capture: Some(captured),
                ..Default::default()
            },
            None,
        )?
        .map(|projection| projection.value)
        .ok_or_else(malformed)
    }

    fn resolve_projection_from(
        &self,
        owner: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
        access: Option<StructuralAccess>,
        expected: Option<StructuralTypeId>,
        leaf_type: impl Fn(
            &terminal_psi::StructuralFieldType,
        ) -> Option<terminal_psi::StructuralFieldType>
        + Copy,
        start: ProjectionStart<'_>,
        package_endpoint: Option<StructuralTypeId>,
    ) -> Result<Option<ResolvedStructuralProjection>, TerminalInterpretError> {
        let types = self.structural_types();
        let mut value = owner.clone();
        let mut remaining = path;
        let mut aggregate_view = start.view;
        let mut primitive_storage = None;
        let mut collection_home: Option<(
            &crate::storage::element_views::ElementView,
            &[StructuralPathSegment],
        )> = None;
        let mut array_loan = start.array;
        let mut placed = start.placed;
        let mut staged_capture = start.capture;
        let mut byte_region = start.byte_region;
        loop {
            if aggregate_view.is_none()
                && placed.is_none()
                && let Some(loan) = &array_loan
                && matches!(
                    remaining.first(),
                    Some(StructuralPathSegment::FixedIndex(_))
                )
                && matches!(
                    types.declaration(&value.structural_type)?.shape,
                    StructuralTypeShape::FixedArray { .. }
                )
                && types
                    .scalar_array_leaf_shape(value.structural_type)
                    .is_none()
            {
                // Aggregate elements keep their original structural identities.
                // Resolve the rest of the path in the loan's backing coordinates.
                let (backing, path) = loan.structural_projection(
                    &types,
                    remaining,
                    access.is_some_and(|access| access != StructuralAccess::SharedBorrow),
                )?;
                return self.resolve_reference_view_path_with_leaf_type(
                    &backing,
                    &path,
                    access,
                    expected,
                    leaf_type,
                    None,
                    None,
                    None,
                    package_endpoint,
                );
            }
            // Split the remaining path at the next hop that changes storage coordinates:
            // either a `Referent` dereference or a `FixedIndex` into an `ElementView`.
            let mut boundary = None;
            for (position, segment) in remaining.iter().enumerate() {
                if *segment == StructuralPathSegment::Referent {
                    boundary = Some(position);
                    break;
                }
                if matches!(segment, StructuralPathSegment::FixedIndex(_)) {
                    let prefix_type = resolve_structural_path_type(
                        &types,
                        aggregate_view.map_or(value.structural_type, |view| view.structural_type),
                        &remaining[..position],
                    )?;
                    if matches!(
                        types.declaration(&prefix_type)?.shape,
                        StructuralTypeShape::ElementView { .. }
                    ) {
                        boundary = Some(position);
                        break;
                    }
                }
            }
            let prefix = &remaining[..boundary.unwrap_or(remaining.len())];
            let logical_prefix = prefix;
            let active_view = match aggregate_view.take() {
                Some(view) => Some(view),
                None if prefix.iter().any(|segment| {
                    matches!(segment, StructuralPathSegment::RepresentationView { .. })
                }) =>
                {
                    Some(
                        AggregateViewRegion::whole(&types, value.structural_type)
                            .ok_or(malformed())?,
                    )
                }
                None => None,
            };
            let translated;
            let mut tip = None;
            let prefix = match active_view {
                Some(view) => {
                    let (path, view_tip) =
                        translate_aggregate_view_path(&types, view, value.structural_type, prefix)
                            .ok_or(malformed())?;
                    translated = path;
                    tip = Some(view_tip);
                    translated.as_slice()
                }
                None => prefix,
            };
            let supplying_array = array_loan.take();
            if !crate::boundary::structural_inputs::case_membership::case_projection_in_value_is_active(
                &types,
                &value,
                &self.array_initialization.cases(&self.structural_cases),
                prefix,
            )? {
                return Ok(None);
            }
            let endpoint_field = boundary
                .is_none()
                .then(|| {
                    crate::engine::custody::inline_structural_field(
                        &types,
                        value.structural_type,
                        prefix,
                    )
                    .map(|field| field.id)
                })
                .flatten();
            value = if let Some(
                AggregateViewTip::Scalar { .. } | AggregateViewTip::ScalarRegion { .. },
            ) = tip
            {
                let view = active_view.ok_or(malformed())?;
                let projection_home = match collection_home {
                    Some((loan, selected)) => loan.captured_storage_home(&types, selected)?,
                    None => match supplying_array.as_ref() {
                        Some(loan) => loan.captured_storage_home(&types, &[])?,
                        None => None,
                    },
                };
                let (storage, _, _) = self.aggregate_view_primitive_access(
                    &value,
                    AggregateViewTip::Aggregate {
                        view,
                        backing: value.structural_type,
                    },
                    logical_prefix,
                    projection_home.as_ref(),
                    access.is_some_and(|access| access != StructuralAccess::SharedBorrow),
                )?;
                // Keep the recast's scalar encoding when the backing home is an array loan.
                primitive_storage = Some(storage);
                let structural_type =
                    crate::engine::custody::resolve_structural_path_type_with_leaf(
                        &types,
                        view.structural_type,
                        logical_prefix,
                        if boundary.is_none() { expected } else { None },
                        leaf_type,
                    )?;
                (value.qualifications, value.projected_qualifications) =
                    terminal_psi::StructuralPathQualification::select(
                        &value.qualifications,
                        &value.projected_qualifications,
                        prefix,
                    );
                value.structural_type = structural_type;
                value.path.extend_from_slice(prefix);
                value
            } else if matches!(tip, Some(AggregateViewTip::Aggregate { .. })) {
                value
            } else if boundary.is_none() {
                crate::engine::custody::project_structural_value_with_leaf(
                    &types, &value, prefix, expected, leaf_type,
                )?
            } else if access == Some(StructuralAccess::SharedBorrow) {
                crate::engine::custody::project_shared_structural_observation(
                    &types, &value, prefix,
                )?
            } else {
                project_structural_value(&types, &value, prefix)?
            };
            if let Some(loan) = supplying_array {
                if matches!(
                    types.get(&value.structural_type).map(|row| &row.shape),
                    Some(StructuralTypeShape::FixedArray { .. })
                ) {
                    array_loan = Some(loan.project_array(&types, prefix, &value)?);
                } else if primitive_storage.is_none()
                    && !prefix.is_empty()
                    && matches!(
                        types.get(&value.structural_type).map(|row| &row.shape),
                        Some(StructuralTypeShape::PrimitiveScalar(_))
                    )
                {
                    primitive_storage = Some(
                        loan.scalar_storage(
                            self,
                            prefix,
                            access
                                .is_some_and(|required| required != StructuralAccess::SharedBorrow),
                        )?
                        .0,
                    );
                }
            }
            if let Some(captured) = &mut placed {
                self.project_access_presentation(captured, prefix, &value)?;
            }
            if let Some(boundary) = boundary {
                if let StructuralPathSegment::FixedIndex(raw_index) = remaining[boundary] {
                    let view = self.element_view_at_resolved_home(&value)?;
                    if access.is_some_and(|required| !access_covers(view.access(), required)) {
                        return Err(malformed());
                    }
                    let element_index = usize::try_from(raw_index).map_err(|_| malformed())?;
                    let mut element_value = view
                        .descriptor_home()
                        .cloned()
                        .unwrap_or_else(|| value.clone());
                    element_value
                        .path
                        .push(StructuralPathSegment::FixedIndex(raw_index));
                    if let StructuralTypeShape::ElementView { element, .. } =
                        types.declaration(&value.structural_type)?.shape
                    {
                        element_value.structural_type = element;
                        (
                            element_value.qualifications,
                            element_value.projected_qualifications,
                        ) = terminal_psi::StructuralPathQualification::select(
                            &value.qualifications,
                            &value.projected_qualifications,
                            &remaining[boundary..boundary + 1],
                        );
                        if let Some(region) = view.representation_element_byte_region(
                            element_index,
                            element_value.clone(),
                        )? {
                            byte_region = Some((element_value.clone(), region));
                            value = element_value;
                            aggregate_view = None;
                            collection_home = Some((view, &remaining[boundary..boundary + 1]));
                            remaining = &remaining[boundary + 1..];
                            continue;
                        }
                    }
                    let (collection, selected) = view.structural_projection(
                        &types,
                        &remaining[boundary..boundary + 1],
                        access.is_some_and(|required| required != StructuralAccess::SharedBorrow),
                    )?;
                    aggregate_view = match tip {
                        Some(AggregateViewTip::Aggregate { view, .. }) => {
                            let StructuralTypeShape::ElementView { element, .. } =
                                types.declaration(&view.structural_type)?.shape
                            else {
                                return Err(malformed());
                            };
                            Some(AggregateViewRegion::whole(&types, element).ok_or(malformed())?)
                        }
                        None => None,
                        Some(
                            AggregateViewTip::Scalar { .. } | AggregateViewTip::ScalarRegion { .. },
                        ) => return Err(malformed()),
                    };
                    value = if access == Some(StructuralAccess::SharedBorrow) {
                        crate::engine::custody::project_shared_structural_observation(
                            &types,
                            &collection,
                            &selected,
                        )?
                    } else {
                        project_structural_value(&types, &collection, &selected)?
                    };
                    // The backing supplies identity and storage. A borrow may
                    // additionally qualify the selected element (including
                    // AllElements paths) without changing other aliases.
                    if value.structural_type == element_value.structural_type {
                        value.absorb_qualifications(&element_value.qualifications);
                        if !element_value.projected_qualifications.is_empty() {
                            value
                                .projected_qualifications
                                .extend(element_value.projected_qualifications);
                            value.projected_qualifications.sort_unstable();
                            value.projected_qualifications.dedup();
                        }
                    }
                    collection_home = Some((view, &remaining[boundary..boundary + 1]));
                    byte_region = None;
                    remaining = &remaining[boundary + 1..];
                    continue;
                }
                let home = StructuralRuntimePlace::from(&value);
                let (declared_referent, authority) =
                    self.reference_contract(value.structural_type)?;
                let captured = staged_capture
                    .take()
                    .or_else(|| self.reference_referents.get(&home))
                    .ok_or_else(malformed)?;
                // A package return origin can name an opaque witness field directly; only at
                // the final `Referent` hop do we unwrap to the captured concrete referent type.
                let referent_type = if package_endpoint == Some(declared_referent)
                    && remaining.len() == boundary + 1
                {
                    captured.placed.as_ref().map_or_else(
                        || {
                            captured
                                .aggregate_view
                                .map_or(captured.view.structural_type, |view| view.structural_type)
                        },
                        |ram| ram.presentation.structural_type,
                    )
                } else {
                    self.opened_call_references
                        .get(&home)
                        .copied()
                        .unwrap_or(declared_referent)
                };
                if access.is_some_and(|required| !access_covers(authority, required)) {
                    return Err(malformed());
                }
                let qualifications = terminal_psi::StructuralPathQualification::select(
                    &value.qualifications,
                    &value.projected_qualifications,
                    &[StructuralPathSegment::Referent],
                );
                primitive_storage = captured
                    .primitive_loan
                    .as_ref()
                    .map(|loan| loan.storage.clone());
                collection_home = captured
                    .collection_loan
                    .as_ref()
                    .map(|loan| (loan, &[][..]));
                array_loan = captured.collection_loan.clone();
                byte_region = captured
                    .byte_region
                    .clone()
                    .map(|region| (captured.view.clone(), region));
                let suffix = &remaining[boundary + 1..];
                // The suffix is spelled in the referent's coordinates. A collection loan
                // reads it directly only when the referent presents the collection as
                // itself; a recast view first translates it through its aggregate view.
                if let Some(loan) = &captured.collection_loan
                    && captured.aggregate_view.is_none()
                    && !suffix.is_empty()
                    && terminal_semantics::primitive_projection_type(types, referent_type, suffix)
                        .is_some()
                {
                    primitive_storage = Some(
                        loan.scalar_storage(
                            self,
                            suffix,
                            access
                                .is_some_and(|required| required != StructuralAccess::SharedBorrow),
                        )?
                        .0,
                    );
                }
                placed = captured.placed.clone();
                if let Some(ram) = &placed {
                    self.validate_access_backing(ram)?;
                    if ram.presentation.structural_type != referent_type
                        || !access_covers(ram.access, authority)
                    {
                        return Err(malformed());
                    }
                    value = ram.presentation.clone();
                    (value.qualifications, value.projected_qualifications) = qualifications;
                    remaining = &remaining[boundary + 1..];
                    continue;
                }
                value = captured.view.clone();
                if let Some(view) = captured.aggregate_view {
                    if view.structural_type != referent_type
                        || !view.fits(&types, value.structural_type)
                    {
                        return Err(malformed());
                    }
                    aggregate_view = Some(view);
                } else {
                    if !terminal_semantics::reference_referent_compatible(
                        types,
                        value.structural_type,
                        referent_type,
                        authority,
                    ) {
                        return Err(malformed());
                    }
                    value.structural_type = referent_type;
                }
                (value.qualifications, value.projected_qualifications) = qualifications;
                remaining = &remaining[boundary + 1..];
            } else {
                if let Some(field_id) = endpoint_field
                    && matches!(
                        types.declaration(&value.structural_type)?.shape,
                        StructuralTypeShape::PrimitiveScalar(_)
                    )
                    && let Some(field_qual) = self
                        .program
                        .catalogs
                        .types
                        .scalar_qualifications
                        .fields
                        .iter()
                        .find(|row| row.field == field_id)
                    && !field_qual.value_type.qualifications.is_empty()
                {
                    let value_declaration = terminal_psi::ValueDeclaration {
                        id: semantic_vocabulary::ValueId::new(1).expect("nonzero"),
                        scalar_type: field_qual.value_type.scalar_type,
                        qualifications: field_qual.value_type.qualifications,
                        secrecy: field_qual.value_type.secrecy,
                    };
                    let Some(mirrored) = terminal_semantics::primitive_scalar_memberships(
                        types,
                        self.program.catalogs.types.structural_domains.iter(),
                        &self.program.catalogs.types.scalar_qualifications,
                        value.structural_type,
                        &value_declaration,
                    ) else {
                        return Err(malformed());
                    };
                    value.qualifications.extend(mirrored);
                    if !value.qualifications.is_sorted() {
                        value.qualifications.sort_unstable();
                    }
                    value.qualifications.dedup();
                }
                let final_byte_region = if let Some((anchor, region)) = byte_region {
                    if prefix.is_empty() {
                        if primitive_storage.is_none()
                            && matches!(
                                types.declaration(&value.structural_type)?.shape,
                                StructuralTypeShape::PrimitiveScalar(_)
                            )
                        {
                            let (storage, _) =
                                self.captured_byte_region_access(&anchor, &region, &[])?;
                            primitive_storage = Some(storage);
                            None
                        } else {
                            Some(region)
                        }
                    } else if let Some(geometry) = terminal_semantics::reference_storage_region(
                        types,
                        anchor.structural_type,
                        prefix,
                    ) {
                        let offset =
                            usize::try_from(geometry.byte_offset).map_err(|_| malformed())?;
                        let length =
                            usize::try_from(geometry.byte_length).map_err(|_| malformed())?;
                        let end = offset.checked_add(length).ok_or(malformed())?;
                        if end > region.byte_length {
                            return Err(malformed());
                        }
                        if primitive_storage.is_none()
                            && matches!(
                                types.declaration(&value.structural_type)?.shape,
                                StructuralTypeShape::PrimitiveScalar(_)
                            )
                        {
                            let (storage, _) =
                                self.captured_byte_region_access(&anchor, &region, prefix)?;
                            primitive_storage = Some(storage);
                            None
                        } else {
                            Some(super::ReferenceByteRegion {
                                endpoint:
                                    crate::storage::primitive_storage::shifted_byte_region_endpoint(
                                        &region.endpoint,
                                        offset,
                                        length,
                                    )?,
                                byte_length: length,
                            })
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };
                if primitive_storage.is_none()
                    && endpoint_field.is_none()
                    && matches!(
                        types.declaration(&value.structural_type)?.shape,
                        StructuralTypeShape::PrimitiveScalar(_)
                    )
                    && let Some((view, selected_prefix)) = collection_home
                {
                    let mut selected = Vec::with_capacity(selected_prefix.len() + prefix.len());
                    selected.extend_from_slice(selected_prefix);
                    selected.extend_from_slice(prefix);
                    primitive_storage = Some(
                        view.scalar_storage(
                            self,
                            &selected,
                            access
                                .is_some_and(|required| required != StructuralAccess::SharedBorrow),
                        )?
                        .0,
                    );
                }
                let tip = tip.or_else(|| {
                    aggregate_view.map(|view| AggregateViewTip::Aggregate {
                        view,
                        backing: value.structural_type,
                    })
                });
                // A representation element can contain a fixed array. Its
                // checked byte subregion already names the storage. The
                // field suffix is not another index into the outer view.
                let collection_home = if final_byte_region.is_none()
                    && matches!(
                        types
                            .get(&value.structural_type)
                            .map(|declaration| &declaration.shape),
                        Some(StructuralTypeShape::FixedArray { .. })
                    ) {
                    let selected = collection_home
                        .map(|(view, selected_prefix)| {
                            let mut selected = selected_prefix.to_vec();
                            selected.extend_from_slice(prefix);
                            view.captured_storage_home(&types, &selected)
                        })
                        .transpose()?
                        .flatten();
                    match selected {
                        Some(home) => Some(home),
                        None => array_loan
                            .as_ref()
                            .map(|loan| loan.captured_storage_home(&types, &[]))
                            .transpose()?
                            .flatten(),
                    }
                } else {
                    None
                };
                return Ok(Some(ResolvedStructuralProjection {
                    array_loan,
                    placed,
                    view_tip: tip,
                    endpoint_field,
                    primitive_storage,
                    collection_home,
                    byte_region: final_byte_region,
                    value,
                }));
            }
        }
    }

    pub(crate) fn observation_storage_root(
        &self,
        source: PlaceId,
    ) -> Result<ResolvedStructuralProjection, TerminalInterpretError> {
        let value =
            crate::engine::custody::verified_structural_place(&self.structural_values, source)?;
        if !matches!(
            self.structural_types()
                .get(&value.structural_type)
                .map(|declaration| &declaration.shape),
            Some(StructuralTypeShape::Reference { .. })
        ) {
            return self.resolve_live_storage_projection(
                source,
                &[],
                StructuralAccess::SharedBorrow,
            );
        }
        self.resolve_live_storage_projection(
            source,
            &[StructuralPathSegment::Referent],
            StructuralAccess::SharedBorrow,
        )
    }
}

#[test]
fn captured_byte_owner_uses_the_first_binding_at_the_exact_typed_path() {
    use crate::storage::byte_sequences::{ByteSequenceView, storage::ByteSequenceStorage};
    use StructuralPathSegment::FixedIndex;
    let capture = |opaque_identity, ty, index, bytes: Option<&[u8]>| {
        let mut capture = ReferenceReferent::from_view(TerminalStructuralValue {
            opaque_identity,
            structural_type: StructuralTypeId::new(ty).unwrap(),
            path: vec![FixedIndex(index)],
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        });
        capture.byte_owner = bytes.map(|bytes| {
            ByteSequenceBinding::Immutable(ByteSequenceView::new(
                ByteSequenceStorage::copy(bytes, None).unwrap(),
            ))
        });
        capture
    };
    let captures = [
        capture(8, 1, 3, Some(b"other identity")),
        capture(7, 2, 3, Some(b"other type")),
        capture(7, 1, 2, Some(b"other path")),
        capture(7, 1, 3, None),
        capture(7, 1, 3, Some(b"first")),
        capture(7, 1, 3, Some(b"later")),
    ];
    let ty = StructuralTypeId::new(1).unwrap();
    let path = [FixedIndex(3)];
    assert!(find_captured_byte_owner(captures[..4].iter(), 7, &path, ty).is_none());
    assert!(find_captured_byte_owner(captures.iter(), 7, &[], ty).is_none());
    let Some(ByteSequenceBinding::Immutable(view)) =
        find_captured_byte_owner(captures.iter(), 7, &path, ty)
    else {
        panic!("expected the first matching byte owner");
    };
    assert_eq!(view.bytes(), b"first");
}
