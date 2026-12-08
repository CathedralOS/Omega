use super::*;
use crate::descriptors::descriptor_lifetimes::{descriptor_location, descriptor_location_type};
use terminal_psi::{element_view_establish_pair_pattern, find_structural_type};

pub(crate) fn residence_rules(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
) -> Option<crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules> {
    let mut rules = crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules::default();
    for block in &machine.blocks {
        for (ordinal, operation) in block.operations.iter().enumerate() {
            let position = (block.id, u32::try_from(ordinal).ok()?);
            let capture = |source: &StructuralArgument, at| {
                let (location, _, backing) = captured_storage_source_indexed(
                    types,
                    source.place,
                    &source.path,
                    machine.structural_place_type(source.place)?,
                    at,
                )?;
                Some((backing == CapturedBacking::StorageAddress).then_some(location))
            };
            match &operation.kind {
                element_view_establish_pair_pattern!(source, ..)
                | OperationKind::EstablishAccessReference { source, .. }
                | OperationKind::EstablishReference { source, .. } => {
                    if let Some(source) = capture(source, position)? {
                        let destination =
                            DescriptorLocation::whole(operation.result.structural()?.place);
                        rules.captures.insert((position, source, destination));
                    }
                }
                OperationKind::BorrowAt { address } => {
                    let destination =
                        DescriptorLocation::whole(operation.result.structural()?.place);
                    for (at, source) in
                        crate::storage::native_borrows::address_origin(module, machine, *address)
                            .observed_sources()
                    {
                        if let Some(source) = capture(source, at)? {
                            rules
                                .observations
                                .push((position, at, source, destination.clone()));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    Some(rules)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CapturedBacking {
    StorageAddress,
    DescriptorPayload,
    AccessInterpretation,
    ByteWindow,
}

pub(crate) fn captured_storage_source(
    types: &[StructuralTypeDeclaration],
    source: PlaceId,
    path: &[StructuralPathSegment],
    root_type: StructuralTypeId,
    position: DescriptorPosition,
) -> Option<(DescriptorLocation, Option<Projection>, CapturedBacking)> {
    let prefix_length = path
        .iter()
        .position(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
        .unwrap_or(path.len());
    // A recast of a literal fixed-array window lends the array's storage
    // and starts at the window; the window is the capture's projection.
    if prefix_length == path.len()
        && let Some((window @ StructuralPathSegment::FixedRange { .. }, array)) = path.split_last()
    {
        let location = descriptor_location(types, source, root_type, array, None)?;
        let array_type = descriptor_location_type(types, root_type, &location.path)?;
        if !plain_owned_shape(types.iter(), array_type)
            || !matches!(
                find_structural_type(types, array_type)?.shape,
                StructuralTypeShape::FixedArray { .. }
            )
        {
            return None;
        }
        return Some((
            location,
            Some(Projection::new(std::slice::from_ref(window)).at(position)),
            CapturedBacking::StorageAddress,
        ));
    }
    let location = descriptor_location(types, source, root_type, &path[..prefix_length], None)?;
    if prefix_length == path.len() {
        return Some((location, None, CapturedBacking::StorageAddress));
    }
    let prefix_type = descriptor_location_type(types, root_type, &location.path)?;
    let suffix = &path[prefix_length..];
    let prefix_shape = &find_structural_type(types, prefix_type)?.shape;
    let capture = if matches!(prefix_shape, StructuralTypeShape::ByteSequence(_)) {
        CapturedBacking::ByteWindow
    } else if plain_owned_shape(types.iter(), prefix_type) {
        CapturedBacking::StorageAddress
    } else if is_descriptor(types.iter(), prefix_type) {
        CapturedBacking::DescriptorPayload
    } else if crate::access::access_view_plans::is_access_projection_shape(types, prefix_type) {
        CapturedBacking::AccessInterpretation
    } else {
        return None;
    };
    if matches!(capture, CapturedBacking::ByteWindow)
        && suffix.iter().any(|segment| {
            !matches!(
                segment,
                StructuralPathSegment::RuntimeIndex { .. } | StructuralPathSegment::FixedIndex(_)
            )
        })
    {
        return None;
    }
    if crate::runtime_structural_path_tip(types.iter(), prefix_type, suffix).is_none()
        && crate::primitive_projection_type(types.iter(), prefix_type, suffix).is_none()
    {
        return None;
    }
    Some((
        location,
        Some(Projection::new(suffix).at(position)),
        capture,
    ))
}

pub(crate) fn captured_storage_source_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    source: PlaceId,
    path: &[StructuralPathSegment],
    root_type: StructuralTypeId,
    position: DescriptorPosition,
) -> Option<(DescriptorLocation, Option<Projection>, CapturedBacking)> {
    let prefix_length = path
        .iter()
        .position(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
        .unwrap_or(path.len());
    if prefix_length == path.len()
        && let Some((window @ StructuralPathSegment::FixedRange { .. }, array)) = path.split_last()
    {
        let location = types.descriptor_location(source, root_type, array, None)?;
        let array_type = types.descriptor_location_type(root_type, &location.path)?;
        if !plain_owned_shape_indexed(types, array_type)
            || !matches!(
                types.find(array_type)?.shape,
                StructuralTypeShape::FixedArray { .. }
            )
        {
            return None;
        }
        return Some((
            location,
            Some(Projection::new(std::slice::from_ref(window)).at(position)),
            CapturedBacking::StorageAddress,
        ));
    }
    let location = types.descriptor_location(source, root_type, &path[..prefix_length], None)?;
    if prefix_length == path.len() {
        return Some((location, None, CapturedBacking::StorageAddress));
    }
    let prefix_type = types.descriptor_location_type(root_type, &location.path)?;
    let suffix = &path[prefix_length..];
    let prefix_shape = &types.find(prefix_type)?.shape;
    let capture = if matches!(prefix_shape, StructuralTypeShape::ByteSequence(_)) {
        CapturedBacking::ByteWindow
    } else if plain_owned_shape_indexed(types, prefix_type) {
        CapturedBacking::StorageAddress
    } else if types.is_descriptor(prefix_type) {
        CapturedBacking::DescriptorPayload
    } else if crate::access::access_view_plans::is_access_projection_shape_indexed(
        types,
        prefix_type,
    ) {
        CapturedBacking::AccessInterpretation
    } else {
        return None;
    };
    if matches!(capture, CapturedBacking::ByteWindow)
        && suffix.iter().any(|segment| {
            !matches!(
                segment,
                StructuralPathSegment::RuntimeIndex { .. } | StructuralPathSegment::FixedIndex(_)
            )
        })
    {
        return None;
    }
    if crate::runtime_structural_path_tip(types, prefix_type, suffix).is_none()
        && crate::primitive_projection_type(types, prefix_type, suffix).is_none()
    {
        return None;
    }
    Some((
        location,
        Some(Projection::new(suffix).at(position)),
        capture,
    ))
}

impl DescriptorMachine {
    /// Bind a scalar actual using the cut where its address was exposed. Remaining scalar
    /// formals are carried to the enclosing caller until backing becomes known.
    pub fn native_address_actual<'a>(
        &self,
        types: &[StructuralTypeDeclaration],
        _position: DescriptorPosition,
        parameter: ValueId,
        sources: impl IntoIterator<Item = (DescriptorPosition, &'a StructuralArgument)>,
        exact: bool,
        parameters: Vec<ValueId>,
        opaque: bool,
    ) -> Option<NativeAddressActual> {
        Some(NativeAddressActual {
            parameter,
            exact,
            parameters,
            opaque,
            sources: sources
                .into_iter()
                .map(|(at, source)| self.native_observation(types, at, source))
                .collect::<Option<Vec<_>>>()?,
        })
    }

    fn native_observation(
        &self,
        types: &[StructuralTypeDeclaration],
        at: DescriptorPosition,
        source: &StructuralArgument,
    ) -> Option<NativeAddressObservation> {
        let root = *self.place_types.get(&source.place)?;
        let (location, projection, capture) =
            captured_storage_source(types, source.place, &source.path, root, at)?;
        Some(NativeAddressObservation {
            at,
            location,
            projection,
            storage_address: capture == CapturedBacking::StorageAddress,
            pointee: crate::runtime_structural_path_tip(types.iter(), root, &source.path)
                .map(|row| row.id),
        })
    }

    /// A known address follows the storage that produced it. A native address
    /// whose backing the caller asserts has its own formation identity.
    #[allow(clippy::too_many_arguments)]
    pub fn native_address_borrow<'a>(
        &mut self,
        types: &[StructuralTypeDeclaration],
        position: DescriptorPosition,
        step: &mut DescriptorFlowStep,
        operation: semantic_vocabulary::OperationId,
        result: &terminal_psi::StructuralOperationResult,
        sources: impl IntoIterator<Item = (DescriptorPosition, &'a StructuralArgument)>,
        exact: bool,
        parameters: Vec<ValueId>,
        opaque: bool,
    ) -> Option<()> {
        let destination = DescriptorLocation::whole(result.place);
        let StructuralTypeShape::Reference { referent, .. } =
            find_structural_type(types, result.structural_type)?.shape
        else {
            return None;
        };
        let mut known = false;
        let mut needs_native_formation = false;
        let mut reads = Vec::new();
        for (at, source) in sources {
            known = true;
            let mut observed = self.native_observation(types, at, source)?;
            let enclosing = !exact || observed.pointee != Some(referent);
            needs_native_formation |= enclosing;
            if enclosing {
                observed.projection = Some(
                    observed
                        .projection
                        .unwrap_or_else(|| Projection::new(&[]))
                        .into_native_enclosing_storage(),
                );
            }
            reads.push(observed);
        }
        if known {
            step.native_borrow = Some(Box::new((destination.clone(), reads)));
        }
        let origins = self.originations.entry(position).or_default();
        origins.retain(|(location, _)| location != &destination);
        if !known || opaque || needs_native_formation || !parameters.is_empty() {
            origins.push((
                destination,
                DescriptorCallOrigin::NativeAddress {
                    opaque,
                    exact_parameters: exact,
                    parameters,
                    machine: self.id,
                    operation,
                    place: result.place,
                    carrier: result.structural_type,
                    projection: Projection::new(&[]),
                },
            ));
        }
        Some(())
    }

    /// A mutability upgrade derives a new exclusive loan of the same referent.
    /// The receiver's reference retains its bound and its actual input provenance.
    pub fn mutability_upgrade(
        &mut self,
        types: &[StructuralTypeDeclaration],
        position: DescriptorPosition,
        step: &mut DescriptorFlowStep,
        source: &StructuralArgument,
        result: &terminal_psi::StructuralOperationResult,
    ) -> Option<()> {
        let query = descriptor_contents_query(
            types,
            source.place,
            *self.place_types.get(&source.place)?,
            &source.path,
            None,
        )?;
        let source = query.observation();
        let destination = DescriptorLocation::whole(result.place);
        step.replace_value_inputs([source.clone()]);
        step.derivations.push((source.clone(), destination.clone()));
        if let Some(origins) = self.originations.get_mut(&position) {
            origins.retain(|(location, _)| location != &destination);
        }
        self.contents_queries
            .insert((position, source.clone(), destination.clone()), query);
        self.projections
            .insert((position, source, destination), Projection::upgraded());
        Some(())
    }

    pub(crate) fn native_address_actual_indexed<'a>(
        &self,
        types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        _position: DescriptorPosition,
        parameter: ValueId,
        sources: impl IntoIterator<Item = (DescriptorPosition, &'a StructuralArgument)>,
        exact: bool,
        parameters: Vec<ValueId>,
        opaque: bool,
    ) -> Option<NativeAddressActual> {
        Some(NativeAddressActual {
            parameter,
            exact,
            parameters,
            opaque,
            sources: sources
                .into_iter()
                .map(|(at, source)| self.native_observation_indexed(types, at, source))
                .collect::<Option<Vec<_>>>()?,
        })
    }

    fn native_observation_indexed(
        &self,
        types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        at: DescriptorPosition,
        source: &StructuralArgument,
    ) -> Option<NativeAddressObservation> {
        let root = *self.place_types.get(&source.place)?;
        let (location, projection, capture) =
            captured_storage_source_indexed(types, source.place, &source.path, root, at)?;
        Some(NativeAddressObservation {
            at,
            location,
            projection,
            storage_address: capture == CapturedBacking::StorageAddress,
            pointee: crate::runtime_structural_path_tip(types, root, &source.path)
                .map(|row| row.id),
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn native_address_borrow_indexed<'a>(
        &mut self,
        types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        position: DescriptorPosition,
        step: &mut DescriptorFlowStep,
        operation: semantic_vocabulary::OperationId,
        result: &terminal_psi::StructuralOperationResult,
        sources: impl IntoIterator<Item = (DescriptorPosition, &'a StructuralArgument)>,
        exact: bool,
        parameters: Vec<ValueId>,
        opaque: bool,
    ) -> Option<()> {
        let destination = DescriptorLocation::whole(result.place);
        let StructuralTypeShape::Reference { referent, .. } =
            types.find(result.structural_type)?.shape
        else {
            return None;
        };
        let mut known = false;
        let mut needs_native_formation = false;
        let mut reads = Vec::new();
        for (at, source) in sources {
            known = true;
            let mut observed = self.native_observation_indexed(types, at, source)?;
            let enclosing = !exact || observed.pointee != Some(referent);
            needs_native_formation |= enclosing;
            if enclosing {
                observed.projection = Some(
                    observed
                        .projection
                        .unwrap_or_else(|| Projection::new(&[]))
                        .into_native_enclosing_storage(),
                );
            }
            reads.push(observed);
        }
        if known {
            step.native_borrow = Some(Box::new((destination.clone(), reads)));
        }
        let origins = self.originations.entry(position).or_default();
        origins.retain(|(location, _)| location != &destination);
        if !known || opaque || needs_native_formation || !parameters.is_empty() {
            origins.push((
                destination,
                DescriptorCallOrigin::NativeAddress {
                    opaque,
                    exact_parameters: exact,
                    parameters,
                    machine: self.id,
                    operation,
                    place: result.place,
                    carrier: result.structural_type,
                    projection: Projection::new(&[]),
                },
            ));
        }
        Some(())
    }

    pub(crate) fn mutability_upgrade_indexed(
        &mut self,
        types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        position: DescriptorPosition,
        step: &mut DescriptorFlowStep,
        source: &StructuralArgument,
        result: &terminal_psi::StructuralOperationResult,
    ) -> Option<()> {
        let query = super::super::contents::descriptor_contents_query_indexed(
            types,
            source.place,
            *self.place_types.get(&source.place)?,
            &source.path,
            None,
        )?;
        let source = query.observation();
        let destination = DescriptorLocation::whole(result.place);
        step.replace_value_inputs([source.clone()]);
        step.derivations.push((source.clone(), destination.clone()));
        if let Some(origins) = self.originations.get_mut(&position) {
            origins.retain(|(location, _)| location != &destination);
        }
        self.contents_queries
            .insert((position, source.clone(), destination.clone()), query);
        self.projections
            .insert((position, source, destination), Projection::upgraded());
        Some(())
    }
}
