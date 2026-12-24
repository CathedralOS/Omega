// Resolves declared `ReferenceBacking` return origins (exact paths, element wildcards, byte bindings, and within-region subranges) against an actual returned `ReferenceReferent`.

use super::*;
use terminal_psi::ReferenceOriginProjection;
use terminal_semantics::reference_storage_region;

impl ReferenceBacking {
    pub(crate) fn retain_storage(
        &self,
        retained: &mut crate::storage::structural_storage::RetainedStorage,
    ) {
        if let Some(binding) = &self.byte_binding {
            retained.byte_binding(binding);
        }
        if let Some(storage) = &self.primitive_storage {
            retained.primitive_endpoint(&storage.endpoint);
        }
        if let Some(view) = &self.element_view {
            view.retain_projection_storage(retained, &self.suffix);
        } else {
            retained.projection(&self.value, &self.suffix);
            if let Some(view) = &self.array_loan {
                view.retain_projection_storage(retained, &self.suffix);
            }
        }
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn resolve_return_origin(
        &self,
        backing: &ReferenceBacking,
        actual: &ReferenceReferent,
    ) -> Result<Option<ResolvedStructuralProjection>, TerminalInterpretError> {
        let types = self.structural_types();
        let mut selected = ResolvedStructuralProjection {
            array_loan: backing.array_loan.clone(),
            placed: backing.placed.clone(),
            value: backing
                .placed
                .as_ref()
                .map_or_else(|| backing.value.clone(), |ram| ram.presentation.clone()),
            view_tip: backing
                .aggregate_view
                .map(|view| AggregateViewTip::Aggregate {
                    view,
                    backing: backing.value.structural_type,
                }),
            endpoint_field: None,
            primitive_storage: backing.primitive_storage.clone(),
            collection_home: None,
            byte_region: None,
        };
        let mut remaining = backing.suffix.as_slice();
        let mut captured_view = backing.element_view.as_ref();
        let mut captured_bytes = backing.byte_binding.as_ref();
        loop {
            let family = remaining
                .iter()
                .position(|projection| *projection == ReferenceOriginProjection::Element);
            let prefix_length = family.unwrap_or(remaining.len());
            if prefix_length > 0 {
                let prefix = remaining[..prefix_length]
                    .iter()
                    .map(|projection| match projection {
                        ReferenceOriginProjection::Exact(segment) => Ok(segment.clone()),
                        ReferenceOriginProjection::Element => Err(malformed()),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let projected = match (captured_bytes, prefix.as_slice()) {
                    (Some(binding), [StructuralPathSegment::FixedIndex(index)]) => self
                        .resolve_captured_byte_origin(
                            &selected,
                            binding,
                            actual,
                            backing.access,
                            Some(*index),
                        )?,
                    _ => self.resolve_origin_projection(&selected, &prefix, backing.access)?,
                };
                let Some(projected) = projected else {
                    return Ok(None);
                };
                selected = projected;
                captured_view = None;
                captured_bytes = None;
            }
            let Some(position) = family else {
                if backing.extent == semantic_vocabulary::ReferenceOriginExtent::WithinRegion {
                    if let Some(binding) =
                        captured_bytes.filter(|_| actual.primitive_loan.is_some())
                    {
                        return self.resolve_captured_byte_origin(
                            &selected,
                            binding,
                            actual,
                            backing.access,
                            None,
                        );
                    }
                    return self.resolve_region_return(
                        selected,
                        captured_view,
                        actual,
                        backing.access,
                    );
                }
                if let Some(ram) = &selected.placed {
                    self.validate_access_backing(ram)?;
                    selected.value = ram.source.clone();
                }
                return Ok(Some(selected));
            };
            let logical_type = match selected.view_tip {
                Some(AggregateViewTip::Aggregate { view, .. }) => view.structural_type,
                _ => selected.value.structural_type,
            };
            if matches!(
                types
                    .get(&logical_type)
                    .map(|declaration| &declaration.shape),
                Some(StructuralTypeShape::ElementView { .. })
            ) {
                let view = match captured_view {
                    Some(view) => view,
                    None => self.element_view_at_resolved_home(&selected.value)?,
                };
                if !access_covers(view.access(), backing.access) {
                    return Err(malformed());
                }
                let interpretation = match selected.view_tip {
                    Some(AggregateViewTip::Aggregate { view, .. }) => Some(view),
                    _ => None,
                };
                let Some(index) = view.captured_structural_index(&actual.view) else {
                    // When the remaining suffix still crosses a Referent hop, `actual.view`
                    // belongs to the downstream target rather than this view's element array,
                    // so we cannot infer the element index directly from `actual.view`'s path
                    // and must probe each element in the view.
                    if remaining[position + 1..].contains(&ReferenceOriginProjection::Exact(
                        StructuralPathSegment::Referent,
                    )) {
                        for index in 0..view.len() {
                            let index = u64::try_from(index).map_err(|_| malformed())?;
                            let Some(projected) = self.resolve_captured_element_origin(
                                view,
                                index,
                                backing.access,
                                interpretation,
                                selected.placed.clone(),
                            )?
                            else {
                                continue;
                            };
                            let candidate_backing = ReferenceBacking {
                                package_referent: backing.package_referent,
                                array_loan: projected.array_loan,
                                placed: projected.placed,
                                value: projected.value,
                                aggregate_view: match projected.view_tip {
                                    Some(AggregateViewTip::Aggregate { view, .. }) => Some(view),
                                    _ => None,
                                },
                                primitive_storage: projected.primitive_storage,
                                suffix: remaining[position + 1..].to_vec(),
                                extent: backing.extent,
                                element_view: None,
                                byte_binding: None,
                                access: backing.access,
                            };
                            if let Some(resolved) =
                                self.resolve_return_origin(&candidate_backing, actual)?
                                && resolved.value == actual.view
                            {
                                return Ok(Some(resolved));
                            }
                        }
                    }
                    return Ok(None);
                };
                let Some(projected) = self.resolve_captured_element_origin(
                    view,
                    index,
                    backing.access,
                    interpretation,
                    selected.placed.clone(),
                )?
                else {
                    return Ok(None);
                };
                selected = projected;
                captured_view = None;
                captured_bytes = None;
                remaining = &remaining[position + 1..];
                continue;
            }
            if let Some(binding) = captured_bytes {
                let Some(projected) = self.resolve_captured_byte_origin(
                    &selected,
                    binding,
                    actual,
                    backing.access,
                    None,
                )?
                else {
                    return Ok(None);
                };
                selected = projected;
                captured_bytes = None;
                captured_view = None;
                remaining = &remaining[position + 1..];
                continue;
            }
            if selected.value.opaque_identity != actual.view.opaque_identity {
                return Ok(None);
            }
            let Some(suffix) = actual
                .view
                .path
                .strip_prefix(selected.value.path.as_slice())
            else {
                return Ok(None);
            };
            let Some(StructuralPathSegment::FixedIndex(index)) = suffix.first() else {
                return Ok(None);
            };
            let projection = [StructuralPathSegment::FixedIndex(*index)];
            let Some(projected) =
                self.resolve_origin_projection(&selected, &projection, backing.access)?
            else {
                return Ok(None);
            };
            selected = projected;
            captured_view = None;
            remaining = &remaining[position + 1..];
        }
    }

    fn resolve_captured_byte_origin(
        &self,
        source: &ResolvedStructuralProjection,
        binding: &crate::storage::byte_sequences::binding::ByteSequenceBinding,
        actual: &ReferenceReferent,
        access: StructuralAccess,
        expected_index: Option<u64>,
    ) -> Result<Option<ResolvedStructuralProjection>, TerminalInterpretError> {
        if !access_covers(binding.access(), access) {
            return Ok(None);
        }
        let Some(loan) = &actual.primitive_loan else {
            return Ok(None);
        };
        use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
        let index = match &loan.storage.endpoint {
            PrimitiveStorageEndpoint::ViewByte { index, .. } => {
                u64::try_from(*index).map_err(|_| malformed())?
            }
            PrimitiveStorageEndpoint::RepresentationByte(byte) => {
                u64::try_from(byte.index).map_err(|_| malformed())?
            }
            PrimitiveStorageEndpoint::ArrayElement { index, .. } => {
                let crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableArray {
                    offset,
                    ..
                } = binding
                else {
                    return Ok(None);
                };
                let Some(index) = u64::try_from(*index)
                    .ok()
                    .and_then(|index| index.checked_sub(*offset))
                else {
                    return Ok(None);
                };
                index
            }
            PrimitiveStorageEndpoint::CaseTagByte { .. }
            | PrimitiveStorageEndpoint::Projection { .. }
            | PrimitiveStorageEndpoint::Scalar(_)
            | PrimitiveStorageEndpoint::ScalarField(_)
            | PrimitiveStorageEndpoint::OwnedArrayElement { .. } => return Ok(None),
        };
        if expected_index.is_some_and(|expected| expected != index) {
            return Ok(None);
        }
        let path = [StructuralPathSegment::FixedIndex(index)];
        let Some(structural_type) = terminal_semantics::primitive_projection_declaration(
            self.structural_types(),
            source.value.structural_type,
            &path,
        ) else {
            return Ok(None);
        };
        let mut byte = self.bound_byte_element_storage(&source.value, binding, index, access)?;
        if !actual
            .primitive_loan
            .as_ref()
            .is_some_and(|loan| loan.storage == byte.storage)
        {
            return Ok(None);
        }
        byte.referent.structural_type = structural_type;
        Ok(Some(ResolvedStructuralProjection {
            value: byte.referent,
            primitive_storage: Some(byte.storage),
            ..source.clone()
        }))
    }

    fn resolve_origin_projection(
        &self,
        source: &ResolvedStructuralProjection,
        path: &[StructuralPathSegment],
        access: StructuralAccess,
    ) -> Result<Option<ResolvedStructuralProjection>, TerminalInterpretError> {
        if path.is_empty() {
            return Ok(Some(source.clone()));
        }
        let interpretation = match source.view_tip {
            Some(AggregateViewTip::Aggregate { view, .. }) => Some(view),
            _ => None,
        };
        let Some(mut projected) = self.resolve_reference_view_path_with_leaf_type(
            &source.value,
            path,
            Some(access),
            None,
            terminal_psi::StructuralFieldType::canonical_leaf_type,
            interpretation,
            source.placed.clone(),
            source.array_loan.clone(),
            None,
        )?
        else {
            return Ok(None);
        };
        if let Some(home) = &source.collection_home {
            let types = self.structural_types();
            if reference_storage_region(types, source.value.structural_type, path).is_some() {
                let mut selected_home = home.clone();
                selected_home.path.extend_from_slice(path);
                match types
                    .get(&projected.value.structural_type)
                    .map(|declaration| &declaration.shape)
                {
                    Some(StructuralTypeShape::PrimitiveScalar(_))
                        if projected.primitive_storage.is_none() =>
                    {
                        projected.primitive_storage = Some(
                            self.primitive_home_access(
                                selected_home.storage,
                                access != StructuralAccess::SharedBorrow,
                                &selected_home.path,
                            )?
                            .0,
                        );
                    }
                    Some(StructuralTypeShape::FixedArray {
                        length: terminal_psi::ArrayExtent::Literal(length),
                        ..
                    }) if projected.array_loan.is_none() => {
                        projected.array_loan = Some(
                            crate::storage::element_views::ElementView::structural(
                                projected.value.clone(),
                                usize::try_from(*length).map_err(|_| malformed())?,
                                access,
                                Some(selected_home.clone()),
                                selected_home.storage.scalar_array_frame().1,
                            )
                            .with_descriptor_home(projected.value.clone()),
                        );
                    }
                    _ => {}
                }
                projected.collection_home = Some(selected_home);
            }
        }
        Ok(Some(projected))
    }

    fn resolve_captured_element_origin(
        &self,
        view: &crate::storage::element_views::ElementView,
        index: u64,
        access: StructuralAccess,
        interpretation: Option<AggregateViewRegion>,
        placed: Option<AccessReference>,
    ) -> Result<Option<ResolvedStructuralProjection>, TerminalInterpretError> {
        let types = self.structural_types();
        let logical_path = [StructuralPathSegment::FixedIndex(index)];
        let (collection, physical_path) = view.structural_projection(
            &types,
            &logical_path,
            access != StructuralAccess::SharedBorrow,
        )?;
        let Some(mut projected) = self.resolve_reference_view_path_with_leaf_type(
            &collection,
            &physical_path,
            Some(access),
            None,
            terminal_psi::StructuralFieldType::canonical_leaf_type,
            interpretation,
            placed,
            None,
            None,
        )?
        else {
            return Ok(None);
        };
        match types
            .get(&projected.value.structural_type)
            .map(|declaration| &declaration.shape)
        {
            Some(StructuralTypeShape::PrimitiveScalar(_))
                if projected.primitive_storage.is_none() =>
            {
                projected.primitive_storage = Some(
                    view.scalar_storage(
                        self,
                        &logical_path,
                        access != StructuralAccess::SharedBorrow,
                    )?
                    .0,
                );
            }
            Some(StructuralTypeShape::FixedArray { .. }) => {
                projected.array_loan =
                    Some(view.project_array(&types, &logical_path, &projected.value)?);
            }
            _ => {}
        }
        projected.collection_home = view.captured_storage_home(&types, &logical_path)?;
        Ok(Some(projected))
    }

    fn resolve_region_return(
        &self,
        mut region: ResolvedStructuralProjection,
        captured_view: Option<&crate::storage::element_views::ElementView>,
        actual: &ReferenceReferent,
        access: StructuralAccess,
    ) -> Result<Option<ResolvedStructuralProjection>, TerminalInterpretError> {
        if let Some(captured) = &actual.placed {
            self.retain_returned_access_interpretation(
                &mut region,
                actual,
                captured.carrier(),
                access,
            )?;
            if region.placed.as_ref() == Some(captured) && region.value == actual.view {
                return Ok(Some(region));
            }
        }
        if let Some(view) = captured_view {
            if !access_covers(view.access(), access) {
                return Err(malformed());
            }
            let Some(index) = view.captured_structural_index(&actual.view) else {
                return Ok(None);
            };
            let Some(element) = self.resolve_captured_element_origin(
                view,
                index,
                access,
                None,
                region.placed.clone(),
            )?
            else {
                return Ok(None);
            };
            region = element;
        }
        if region.value.opaque_identity != actual.view.opaque_identity {
            return Ok(None);
        }
        let Some(path) = actual.view.path.strip_prefix(region.value.path.as_slice()) else {
            return Ok(None);
        };
        let types = self.structural_types();
        let Some(selected) = reference_storage_region(types, region.value.structural_type, path)
        else {
            return Ok(None);
        };
        let allowed = match region.view_tip {
            Some(AggregateViewTip::Aggregate { view, .. }) => view,
            _ => {
                let Some(whole) = AggregateViewRegion::whole(&types, region.value.structural_type)
                else {
                    return Ok(None);
                };
                whole
            }
        };
        let (offset, length) = match actual.aggregate_view {
            Some(view) if view.fits(&types, actual.view.structural_type) => {
                let Some(offset) = selected.byte_offset.checked_add(view.byte_offset) else {
                    return Ok(None);
                };
                (offset, view.byte_length)
            }
            Some(_) => return Ok(None),
            None => (selected.byte_offset, selected.byte_length),
        };
        if offset < allowed.byte_offset
            || !offset
                .checked_add(length)
                .zip(allowed.byte_offset.checked_add(allowed.byte_length))
                .is_some_and(|(end, allowed_end)| end <= allowed_end)
        {
            return Ok(None);
        }
        if actual.byte_region.is_some() {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "returned input region requires captured byte backing",
            ));
        }
        let Some(mut projected) = self.resolve_origin_projection(&region, path, access)? else {
            return Ok(None);
        };
        if let Some(view) = actual.aggregate_view {
            projected.view_tip = Some(AggregateViewTip::Aggregate {
                view,
                backing: projected.value.structural_type,
            });
        }
        Ok(Some(projected))
    }
}
