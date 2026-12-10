use super::*;

impl TerminalExecution<'_> {
    pub(crate) fn bind_reference_return_backings(
        &self,
        parameters: &[StructuralParameterDeclaration],
        signature: &StructuralResultDeclaration,
        arguments: &RuntimeRows<PlaceId, TerminalStructuralValue>,
        aggregate_backings: &RuntimeRows<PlaceId, AggregateBacking>,
        primitive_loans: &RuntimeRows<PlaceId, crate::storage::primitive_storage::PrimitiveLoan>,
        array_loans: &RuntimeRows<PlaceId, crate::storage::element_views::ElementView>,
        byte_bindings: &RuntimeRows<
            PlaceId,
            crate::storage::byte_sequences::binding::ByteSequenceBinding,
        >,
        access_occurrences: &BTreeMap<
            terminal_psi::TerminalAccessViewInput,
            crate::boundary::structural_inputs::access_views::AccessViewOccurrence,
        >,
    ) -> Result<Vec<Vec<ReferenceBacking>>, TerminalInterpretError> {
        signature
            .reference_sources
            .iter()
            .map(|origin| {
                if origin.sources.is_empty() {
                    return Err(malformed());
                }
                let leaf_type = resolve_structural_path_type(
                    &self.structural_types(),
                    signature.structural_type,
                    &origin.path,
                )?;
                let (referent_type, access) = self.reference_contract(leaf_type)?;
                let mut backings = Vec::with_capacity(origin.sources.len());
                for source in &origin.sources {
                    let result_access = source.access();
                    let Some(source) = source.parameter() else {
                        continue;
                    };
                    let parameter = parameters
                        .iter()
                        .find(|parameter| parameter.place == source.place)
                        .ok_or(malformed())?;
                    if !access_covers(parameter.access, source.access)
                        || !access_covers(result_access, access)
                    {
                        return Err(malformed());
                    }
                    let owner = arguments.get(&parameter.place).ok_or(malformed())?;
                    let binding = terminal_semantics::bind_reference_origin(
                        self.structural_types().values(),
                        owner.structural_type,
                        source,
                    )
                    .map_err(TerminalInterpretError::UnsupportedSemanticVariant)?;
                    // The source checker and saved-Psi receiver verify this header against
                    // the body. Capture the physical input it names before entering the call.
                    let exact =
                        binding.extent == semantic_vocabulary::ReferenceOriginExtent::Projected;
                    let is_hidden = |root, path: &[StructuralPathSegment]| {
                        terminal_semantics::packages::hidden_reference_referent(
                            &self.program.catalogs,
                            root,
                            path,
                        ) == Some(referent_type)
                    };
                    let hidden_result = exact && is_hidden(signature.structural_type, &origin.path);
                    let concrete_input = exact && binding.endpoint != referent_type;
                    if concrete_input && !hidden_result {
                        return Err(malformed());
                    }
                    let path = binding.source.path.as_slice();
                    let package_endpoint = if hidden_result
                        && binding.suffix.is_empty()
                        && let Some((StructuralPathSegment::Referent, field_path)) =
                            path.split_last()
                        && is_hidden(owner.structural_type, field_path)
                    {
                        Some(referent_type)
                    } else {
                        None
                    };
                    let (backing, view, placed) = match aggregate_backings.get(&parameter.place) {
                        Some(backing) => (&backing.value, backing.region, backing.placed.clone()),
                        None => (owner, None, None),
                    };
                    let Some(projected) = self.resolve_reference_view_path_with_leaf_type(
                        backing,
                        path,
                        Some(source.access),
                        None,
                        terminal_psi::StructuralFieldType::canonical_leaf_type,
                        view,
                        placed.or_else(|| {
                            access_occurrences
                                .values()
                                .find(|occurrence| {
                                    occurrence.view.opaque_identity == owner.opaque_identity
                                        && occurrence.view.path == owner.path
                                })
                                .and_then(|occurrence| occurrence.ram.clone())
                        }),
                        array_loans.get(&parameter.place).cloned(),
                        package_endpoint,
                    )?
                    else {
                        continue;
                    };
                    let view = match projected.view_tip {
                        Some(AggregateViewTip::Aggregate { view, .. }) => Some(view),
                        _ => None,
                    };
                    let mut placed = projected.placed;
                    if let Some(ram) = &mut placed {
                        self.validate_access_backing(ram)?;
                        if !access_covers(ram.access, access) {
                            return Err(malformed());
                        }
                        ram.access = access;
                    }
                    let logical = projected.value;
                    if binding.extent == semantic_vocabulary::ReferenceOriginExtent::WithinRegion
                        && parameter.access == StructuralAccess::Owned
                        && !self.reference_referents.is_empty()
                    {
                        let mut found_resident = false;
                        let start = StructuralRuntimePlace {
                            opaque_identity: logical.opaque_identity,
                            path: logical.path.clone(),
                        };
                        for (_, referent) in
                            self.reference_referents.as_map().range(start..).take_while(
                                |(key, _)| {
                                    key.opaque_identity == logical.opaque_identity
                                        && key.path.starts_with(&logical.path)
                                },
                            )
                        {
                            found_resident = true;
                            backings.push(ReferenceBacking {
                                package_referent: None,
                                byte_binding: None,
                                element_view: None,
                                array_loan: referent.collection_loan.clone(),
                                placed: referent.placed.clone(),
                                value: referent.view.clone(),
                                aggregate_view: referent.aggregate_view,
                                primitive_storage: referent
                                    .primitive_loan
                                    .as_ref()
                                    .map(|loan| loan.storage.clone()),
                                suffix: Vec::new(),
                                extent: binding.extent,
                                access: source.access,
                            });
                        }
                        if found_resident {
                            continue;
                        }
                    }
                    let presentation =
                        view.map_or(logical.structural_type, |view| view.structural_type);
                    // The admitted source mapping names a particular input and
                    // path. Retain that concrete type alongside the captured
                    // address so return validation compares the actual lender.
                    let package_referent = if concrete_input {
                        Some(binding.endpoint)
                    } else {
                        package_endpoint.map(|_| presentation)
                    };
                    let referent_type = package_referent.unwrap_or(referent_type);
                    let endpoint = terminal_semantics::reference_origin_type(
                        self.structural_types().values(),
                        presentation,
                        binding.suffix,
                    );
                    if endpoint.is_none()
                        || (binding.extent == semantic_vocabulary::ReferenceOriginExtent::Projected
                            && endpoint != Some(referent_type))
                    {
                        return Err(malformed());
                    }
                    if placed.is_some()
                        && (!binding.suffix.is_empty()
                            || binding.extent
                                != semantic_vocabulary::ReferenceOriginExtent::Projected
                            || endpoint != Some(referent_type))
                    {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "placed return requires exact whole-view origin",
                        ));
                    }
                    let primitive_storage = projected.primitive_storage.or_else(|| {
                        path.is_empty()
                            .then(|| {
                                primitive_loans
                                    .get(&parameter.place)
                                    .map(|loan| loan.storage.clone())
                            })
                            .flatten()
                    });
                    let expected = placed.as_ref().map_or(logical, |ram| ram.source.clone());
                    let array_loan = projected.array_loan.or_else(|| {
                        path.is_empty()
                            .then(|| array_loans.get(&parameter.place).cloned())
                            .flatten()
                    });
                    let byte_binding = if self
                        .structural_types()
                        .get(&expected.structural_type)
                        .is_some_and(|declaration| {
                            declaration.shape.is_borrowed_byte_carrier()
                                || declaration.shape.is_bounded_owned_byte_sequence()
                        }) {
                        let binding = match byte_bindings
                            .get(&parameter.place)
                            .filter(|_| path.is_empty())
                        {
                            Some(binding) => binding.clone(),
                            None => self.retained_byte_descriptor_binding(
                                &StructuralArgument {
                                    place: parameter.place,
                                    path: path.to_vec(),
                                    access: source.access,
                                },
                                &expected,
                            )?.ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                                "returned byte reference source has no retained descriptor binding",
                            ))?,
                        };
                        if !access_covers(binding.access(), source.access) {
                            return Err(malformed());
                        }
                        self.byte_descriptor_length(&binding, &expected)?;
                        Some(binding)
                    } else {
                        None
                    };
                    backings.push(ReferenceBacking {
                        package_referent,
                        byte_binding,
                        element_view: if (!binding.suffix.is_empty()
                            || binding.extent
                                == semantic_vocabulary::ReferenceOriginExtent::WithinRegion)
                            && matches!(
                                self.structural_types()
                                    .get(&expected.structural_type)
                                    .map(|declaration| &declaration.shape),
                                Some(StructuralTypeShape::ElementView { .. })
                            ) {
                            let view = match array_loan.as_ref() {
                                Some(view) => view,
                                None => self.element_view_at_resolved_home(&expected)?,
                            };
                            if !view.matches_descriptor_home(&expected)
                                || !access_covers(view.access(), source.access)
                                || !access_covers(view.access(), access)
                            {
                                return Err(malformed().in_argument_preparation(
                                    "capture exact element-view return backing",
                                ));
                            }
                            Some(view.clone())
                        } else {
                            None
                        },
                        array_loan,
                        placed,
                        value: expected,
                        aggregate_view: view,
                        primitive_storage,
                        suffix: binding.suffix.to_vec(),
                        extent: binding.extent,
                        access: source.access,
                    });
                }
                Ok(backings)
            })
            .collect()
    }

    pub(crate) fn validate_reference_return(
        &self,
        signature: &StructuralResultDeclaration,
        carrier: &TerminalStructuralValue,
    ) -> Result<(), TerminalInterpretError> {
        let resident_count = if self.reference_referents.is_empty() {
            0
        } else {
            let start = StructuralRuntimePlace {
                opaque_identity: carrier.opaque_identity,
                path: carrier.path.clone(),
            };
            self.reference_referents
                .as_map()
                .range(start..)
                .take_while(|(key, _)| {
                    key.opaque_identity == carrier.opaque_identity
                        && key.path.starts_with(&carrier.path)
                })
                .count()
        };
        if signature.reference_sources.is_empty() {
            return if resident_count != 0
                || matches!(
                    self.structural_types()
                        .get(&signature.structural_type)
                        .map(|declaration| &declaration.shape),
                    Some(StructuralTypeShape::Reference { .. })
                ) {
                Err(TerminalInterpretError::ContentTransformationMismatch(
                    "returned reference has no declared source association",
                ))
            } else {
                Ok(())
            };
        }
        let owned = self
            .owned_activations
            .result_backings(self.call_stack.current());
        let expected_reference_backings = match (owned, self.call_stack.last()) {
            (Some(backings), _) => backings,
            (
                None,
                Some(SuspendedCall {
                    result:
                        SuspendedCallResult::Structural {
                            expected_reference_backings,
                            ..
                        },
                    ..
                }),
            ) => expected_reference_backings.as_slice(),
            (None, Some(_)) => return Err(malformed()),
            (None, None) => {
                &self
                    .entry_reference_backings
                    .as_ref()
                    .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                        "host reference results require an explicit loan carrier interface",
                    ))?
                    .rows
            }
        };
        if expected_reference_backings.len() != signature.reference_sources.len() {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "returned reference source roster differs from the captured call",
            ));
        }
        let mut active_count = 0usize;
        for (ordinal, origin) in signature.reference_sources.iter().enumerate() {
            if signature.reference_sources[..ordinal]
                .iter()
                .any(|previous| previous.path == origin.path)
            {
                return Err(malformed());
            }
            if !crate::boundary::structural_inputs::case_membership::case_projection_in_value_is_active(
                &self.structural_types(),
                carrier,
                &self.array_initialization.cases(&self.structural_cases),
                &origin.path,
            )? {
                continue;
            }
            active_count += 1;
            let leaf_type = resolve_structural_path_type(
                &self.structural_types(),
                signature.structural_type,
                &origin.path,
            )?;
            let (referent_type, access) = self.reference_contract(leaf_type)?;
            let expected = &expected_reference_backings[ordinal];
            let descriptor =
                project_structural_value(&self.structural_types(), carrier, &origin.path)?;
            let key = StructuralRuntimePlace::from(&descriptor);
            let actual = self.reference_referents.get(&key).ok_or(
                TerminalInterpretError::ContentTransformationMismatch(
                    "returned reference leaf has no captured backing",
                ),
            )?;
            if let Some(ram) = &actual.placed {
                self.validate_access_backing(ram)?;
            }
            if origin.sources.is_empty()
                || origin
                    .sources
                    .iter()
                    .any(|source| !access_covers(source.access(), access))
            {
                return Err(malformed());
            }
            let mut invocation_backings = Vec::new();
            for source in &origin.sources {
                let terminal_psi::StructuralReferenceOrigin::Invocation {
                    carrier_type,
                    path,
                    extent,
                    access: source_access,
                } = source
                else {
                    continue;
                };
                let endpoint = terminal_semantics::reference_origin_type(
                    self.structural_types().values(),
                    *carrier_type,
                    path,
                )
                .ok_or(malformed())?;
                if endpoint != referent_type {
                    return Err(malformed());
                }
                if path.iter().any(|projection| {
                    !matches!(
                        projection,
                        terminal_psi::ReferenceOriginProjection::Exact(_)
                    )
                }) {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "invocation reference origin element window",
                    ));
                }
                let machine = self.program.verified_machine(self.current_machine)?;
                let produced_entries = self
                    .structural_values
                    .iter()
                    .map(|(place, value)| (place, value, None))
                    .chain(
                        self.retired_structural_homes
                            .iter()
                            .map(|(place, value, origin)| (place, value, origin.as_deref())),
                    );
                for (place, value, retired_origin) in produced_entries {
                    if value.structural_type != *carrier_type
                        || machine.producing_operation(*place).is_none()
                    {
                        continue;
                    }
                    let (value, suffix, placed, aggregate_view, primitive_storage) =
                        match retired_origin {
                            Some(origin)
                                if path.first()
                                    == Some(&terminal_psi::ReferenceOriginProjection::Exact(
                                        StructuralPathSegment::Referent,
                                    )) =>
                            {
                                (
                                    &origin.view,
                                    &path[1..],
                                    origin.placed.clone(),
                                    origin.aggregate_view,
                                    origin
                                        .primitive_loan
                                        .as_ref()
                                        .map(|loan| loan.storage.clone()),
                                )
                            }
                            _ => (value, &path[..], None, None, None),
                        };
                    invocation_backings.push(ReferenceBacking {
                        package_referent: None,
                        array_loan: None,
                        placed,
                        value: value.clone(),
                        aggregate_view,
                        primitive_storage,
                        suffix: suffix.to_vec(),
                        extent: *extent,
                        element_view: None,
                        byte_binding: None,
                        access: *source_access,
                    });
                }
                if path.first()
                    == Some(&terminal_psi::ReferenceOriginProjection::Exact(
                        StructuralPathSegment::Referent,
                    ))
                {
                    let types = self.structural_types();
                    let cases = self.array_initialization.cases(&self.structural_cases);
                    for (place, value) in self.structural_values.iter() {
                        if machine.producing_operation(*place).is_none() {
                            continue;
                        }
                        let start = StructuralRuntimePlace {
                            opaque_identity: value.opaque_identity,
                            path: Vec::new(),
                        };
                        for (ref_key, ref_origin) in self
                            .reference_referents
                            .as_map()
                            .range(start..)
                            .take_while(|(key, _)| key.opaque_identity == value.opaque_identity)
                        {
                            if ref_key.path.is_empty() {
                                continue;
                            }
                            let Ok(active) = crate::boundary::structural_inputs::case_membership::case_projection_in_value_is_active(
                                &types,
                                value,
                                &cases,
                                &ref_key.path,
                            ) else {
                                continue;
                            };
                            if !active {
                                continue;
                            }
                            let Ok(projected_ref) =
                                project_structural_value(&types, value, &ref_key.path)
                            else {
                                continue;
                            };
                            if projected_ref.structural_type != *carrier_type {
                                continue;
                            }
                            invocation_backings.push(ReferenceBacking {
                                package_referent: None,
                                array_loan: None,
                                placed: ref_origin.placed.clone(),
                                value: ref_origin.view.clone(),
                                aggregate_view: ref_origin.aggregate_view,
                                primitive_storage: ref_origin
                                    .primitive_loan
                                    .as_ref()
                                    .map(|loan| loan.storage.clone()),
                                suffix: path[1..].to_vec(),
                                extent: *extent,
                                element_view: None,
                                byte_binding: None,
                                access: *source_access,
                            });
                        }
                    }
                }
            }
            let mut matched = false;
            for backing in expected.iter().chain(&invocation_backings) {
                let referent_type = backing.package_referent.unwrap_or(referent_type);
                if let Some(mut projected) =
                    self.resolve_return_origin(backing, actual)
                        .map_err(|error| TerminalInterpretError::ReferenceFormation {
                            stage: "resolve returned reference origin",
                            detail: format!(
                                "source={:?} path={:?} returned={:?}: {error:?}",
                                backing.value, backing.suffix, actual.view
                            ),
                        })?
                {
                    self.retain_returned_access_interpretation(
                        &mut projected,
                        actual,
                        referent_type,
                        access,
                    )?;
                    let view = match projected.view_tip {
                        Some(AggregateViewTip::Aggregate { view, .. }) => Some(view),
                        _ => None,
                    };
                    matched |= view.map_or_else(
                        || {
                            projected
                                .placed
                                .as_ref()
                                .map_or(projected.value.structural_type, |ram| {
                                    ram.presentation.structural_type
                                })
                        },
                        |view| view.structural_type,
                    ) == referent_type
                        && projected.value == actual.view
                        && projected.placed == actual.placed
                        && view == actual.aggregate_view
                        && projected.array_loan.as_ref().is_none_or(|expected| {
                            actual
                                .collection_loan
                                .as_ref()
                                .is_some_and(|actual| expected.lends_same_array_storage(actual))
                        })
                        && projected.primitive_storage.as_ref().is_none_or(|storage| {
                            actual
                                .primitive_loan
                                .as_ref()
                                .is_some_and(|loan| &loan.storage == storage)
                        });
                }
            }
            if !matched {
                return Err(TerminalInterpretError::ContentTransformationMismatch(
                    "returned reference does not match any captured source backing",
                ));
            }
        }
        if active_count != resident_count {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "returned reference carrier has missing or undeclared descriptor leaves",
            ));
        }
        Ok(())
    }
}
