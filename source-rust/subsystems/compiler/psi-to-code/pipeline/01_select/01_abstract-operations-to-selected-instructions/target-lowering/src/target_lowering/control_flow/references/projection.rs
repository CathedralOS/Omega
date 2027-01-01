// Resolves referent and window projections, enumerates reference leaf paths in
// flat CSR storage (`LeafPaths`), and queries live source contracts and
// access-view interpretations.

use super::*;

pub(crate) fn referent_projection(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    carrier: PlaceId,
    path: &[StructuralPathSegment],
    required_access: StructuralAccess,
) -> Option<ReferentProjection> {
    let (root_type, multiplicity, access) =
        if let Some(parameter) = function.arrival_parameter(carrier) {
            if function
                .entry_claim_declarations
                .iter()
                .any(|claim| claim.input == carrier)
            {
                return None;
            }
            (
                parameter.structural_type,
                parameter.multiplicity,
                parameter.access,
            )
        } else {
            let home = live.structural_homes.get(&carrier)?;
            if home.operation_result().is_some_and(|(_, result)| {
                !result.qualification_establishments.is_empty() || !result.claims.is_empty()
            }) {
                return None;
            }
            (home.structural_type(), home.multiplicity(), home.access())
        };
    if multiplicity == StructuralMultiplicity::Linear
        || !terminal_semantics::reference_source_projection_accessible(
            types.declarations(),
            root_type,
            multiplicity,
            access,
            path,
            required_access,
        )
    {
        return None;
    }
    window_projection(function, live, types, carrier, path, required_access)
}

pub(crate) fn window_projection(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    carrier: PlaceId,
    path: &[StructuralPathSegment],
    required_access: StructuralAccess,
) -> Option<ReferentProjection> {
    let crossing = path
        .iter()
        .rposition(|segment| *segment == StructuralPathSegment::Referent)?;
    let carrier_path = &path[..crossing];
    let root_type = source_contract(function, live, carrier)?;
    let descriptor = leaf_type(types, root_type, carrier_path)?;
    let StructuralTypeShape::Reference { referent, access } = types.get(descriptor)?.shape else {
        return None;
    };
    if !required_access.admits_referent(access) {
        return None;
    }
    crate::target_lowering::structural_layout::reference_referent_projection(
        root_type,
        &path[..=crossing],
        required_access,
        crate::target_lowering::structural_layout::ReferenceEndpoint::Storage(None),
        types,
    )
    .ok()?;
    let descriptors = window_descriptors(function, types, live, carrier, path).ok()?;
    if descriptors
        .iter()
        .any(|leaf| leaf.carrier_type != descriptor || leaf.referent != referent)
    {
        return None;
    }
    Some(ReferentProjection {
        carrier_type: root_type,
        carrier_path: carrier_path.to_vec(),
        referent,
        path: path[crossing + 1..].to_vec(),
    })
}

pub(crate) fn reference_call_argument(
    argument: &StructuralArgument,
    declaration: &terminal_psi::StructuralParameterDeclaration,
    destination: &TargetStructuralParameter,
    function: &optimization_unit::PsiOptimizationFunction,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
) -> Result<TargetStructuralArgument, LoweringError> {
    if argument.access == StructuralAccess::Owned
        || argument.access != declaration.access
        || declaration.multiplicity != StructuralMultiplicity::Unrestricted
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    // The descriptor may arrive through a block's borrowed address as well
    // as a function parameter or a local home. Project from the live backing
    // without moving the owner or transferring its qualifications.
    let root = crate::target_lowering::unit::argument_roots::resolve(
        argument.place,
        function,
        prepared.parameters.iter(),
        live,
        types,
    )?;
    if root.declaration.access == StructuralAccess::WriteOnlyBorrow {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let root_type = root.declaration.structural_type;
    let (selected, shape, offset, runs) =
        crate::target_lowering::structural_layout::reference_referent_projection(
            root_type,
            &argument.path,
            argument.access,
            crate::target_lowering::structural_layout::ReferenceEndpoint::BorrowedArgument(
                declaration.structural_type,
            ),
            types,
        )?;
    let indices = super::super::scalar_sources::runtime_indices(
        runs,
        function,
        &super::super::scalar_sources::ScalarSources::from(live),
        types,
    )?;
    if selected != declaration.structural_type
        || crate::target_lowering::structural_signature::StructuralCallSignature::parameter_shape(
            crate::target_lowering::structural_signature::ParameterLane::Internal,
            selected,
            shape,
            declaration.access,
            types,
        ) != destination.shape
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let geometry =
        super::super::borrowed_calls::projected_loan(&root.declaration, argument, selected, types)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    if geometry.pointer_slots.is_empty() || geometry.byte_offset != offset {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    Ok(TargetStructuralArgument {
        derivation: target_operations::StructuralArgumentDerivation::IndirectLoan(
            geometry.pointer_slots.into(),
        ),
        opened_referent: None,
        place: argument.place,
        access: argument.access,
        path: argument.path.clone().into(),
        root_structural_type: root_type,
        structural_type: selected,
        shape: destination.shape,
        source_byte_offset: offset,
        fixed_array_length: None,
        element_stride: None,
        indices: indices.into(),
        source: root.source,
        destination: destination.placement.clone(),
    })
}

#[inline]
pub(crate) fn contains_reference(types: &StructuralTypeLookup<'_>, root: StructuralTypeId) -> bool {
    types.contains_reference(root)
}

/// Flat CSR representation of reference leaf paths under a structural type.
///
/// Replaces `Vec<Vec<StructuralPathSegment>>` so traversing a structural type
/// allocates only flat offset and segment buffers with zero per-leaf heap
/// vectors and zero prefix cloning on the DFS stack.
pub(crate) struct LeafPaths {
    offsets: Vec<u32>, // CSR slice boundaries into `segments`; length is `leaf_count + 1`.
    segments: Vec<StructuralPathSegment>, // Flattened path segments for all discovered reference leaves.
}

impl LeafPaths {
    fn empty() -> Self {
        Self {
            offsets: vec![0],
            segments: Vec::new(),
        }
    }

    fn single_root() -> Self {
        Self {
            offsets: vec![0, 0],
            segments: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    fn push_path(&mut self, path: &[StructuralPathSegment]) -> Option<()> {
        self.segments.extend_from_slice(path);
        let end = u32::try_from(self.segments.len()).ok()?;
        self.offsets.push(end);
        Some(())
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &[StructuralPathSegment]> {
        self.offsets.windows(2).map(|window| {
            let start = window[0] as usize;
            let end = window[1] as usize;
            &self.segments[start..end]
        })
    }
}

struct PendingLeaf {
    ty: StructuralTypeId,                         // Structural type to inspect next.
    parent_depth: u32, // Length of `current_path` to truncate back to before pushing segments.
    first_segment: Option<StructuralPathSegment>, // Field, index, or sum case segment leading into `ty`.
    second_segment: Option<StructuralPathSegment>, // Field segment following a sum `Case` segment, if any.
}

pub(crate) fn leaf_paths(
    types: &StructuralTypeLookup<'_>,
    root: StructuralTypeId,
    maximum_leaves: usize,
) -> Option<LeafPaths> {
    if !types.contains_reference(root) {
        return Some(LeafPaths::empty());
    }
    if let Some(declaration) = types.get(root)
        && matches!(declaration.shape, StructuralTypeShape::Reference { .. })
    {
        return (maximum_leaves > 0).then(LeafPaths::single_root);
    }
    let mut output = LeafPaths::empty();
    let mut current_path = Vec::new();
    let mut pending = vec![PendingLeaf {
        ty: root,
        parent_depth: 0,
        first_segment: None,
        second_segment: None,
    }];
    while let Some(frame) = pending.pop() {
        current_path.truncate(frame.parent_depth as usize);
        if let Some(segment) = frame.first_segment {
            current_path.push(segment);
        }
        if let Some(segment) = frame.second_segment {
            current_path.push(segment);
        }
        let Some(declaration) = types.get(frame.ty) else {
            continue;
        };
        match &declaration.shape {
            StructuralTypeShape::Reference { .. } => {
                if output.len() == maximum_leaves {
                    return None;
                }
                output.push_path(&current_path)?;
            }
            StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. } => {
                let parent_depth = u32::try_from(current_path.len()).ok()?;
                let fields = declaration
                    .shape
                    .direct_fields()
                    .into_iter()
                    .flatten()
                    .map(|field| (None, field))
                    .chain(
                        declaration
                            .shape
                            .sum_cases()
                            .into_iter()
                            .flatten()
                            .flat_map(|case| {
                                case.fields.iter().map(move |field| (Some(case.id), field))
                            }),
                    );
                for (case, field) in fields.rev() {
                    if field.relevance.is_erased() {
                        continue;
                    }
                    if let Some(child) = field.field_type.as_structural() {
                        if !contains_reference(types, child) {
                            continue;
                        }
                        if pending.len().checked_add(output.len())? >= maximum_leaves {
                            return None;
                        }
                        let (first_segment, second_segment) = match case {
                            Some(case) => (
                                Some(StructuralPathSegment::Case(case)),
                                Some(StructuralPathSegment::Field(field.identity)),
                            ),
                            None => (Some(StructuralPathSegment::Field(field.identity)), None),
                        };
                        pending.push(PendingLeaf {
                            ty: child,
                            parent_depth,
                            first_segment,
                            second_segment,
                        });
                    }
                }
            }
            StructuralTypeShape::FixedArray { element, length } => {
                if !contains_reference(types, *element) {
                    continue;
                }
                let length = length.literal()?;
                let count = usize::try_from(length).ok()?;
                if pending
                    .len()
                    .checked_add(output.len())?
                    .checked_add(count)?
                    > maximum_leaves
                {
                    return None;
                }
                let parent_depth = u32::try_from(current_path.len()).ok()?;
                for index in (0..length).rev() {
                    pending.push(PendingLeaf {
                        ty: *element,
                        parent_depth,
                        first_segment: Some(StructuralPathSegment::FixedIndex(index)),
                        second_segment: None,
                    });
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {}
        }
    }
    Some(output)
}

pub(crate) fn referent(
    types: &StructuralTypeLookup<'_>,
    structural_type: StructuralTypeId,
) -> Option<StructuralTypeId> {
    match types.get(structural_type)?.shape {
        StructuralTypeShape::Reference {
            referent,
            access:
                StructuralAccess::SharedBorrow
                | StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow,
        } => Some(referent),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => None,
    }
}

pub(crate) fn leaf_referent(
    types: &StructuralTypeLookup<'_>,
    current: StructuralTypeId,
    fields: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    let leaf = leaf_type(types, current, fields)?;
    match &types.get(leaf)?.shape {
        StructuralTypeShape::Reference { .. } => referent(types, leaf),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => Some(leaf),
    }
}

pub(crate) fn leaf_type(
    types: &StructuralTypeLookup<'_>,
    current: StructuralTypeId,
    fields: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    terminal_semantics::runtime_structural_path_tip(types.declarations(), current, fields)
        .map(|declaration| declaration.id)
        .or_else(|| primitive_projection_declaration(types.declarations(), current, fields))
}

pub(super) fn source_contract(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    place: PlaceId,
) -> Option<StructuralTypeId> {
    if let Some(parameter) = function.arrival_parameter(place) {
        return Some(parameter.structural_type);
    }
    if let Some(home) = live.structural_homes.get(&place) {
        return Some(home.structural_type());
    }
    if let Some((_, view)) = live.views.get(&place) {
        return Some(*view);
    }
    live.references
        .get(&(place, Vec::new()))
        .map(|leaf| leaf.carrier_type)
}

pub(crate) fn direct_storage_type(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    source: &StructuralArgument,
) -> Option<StructuralTypeId> {
    let (structural_type, access) =
        if let Some(parameter) = function.arrival_parameter(source.place) {
            (parameter.structural_type, parameter.access)
        } else if let Some(home) = live.structural_homes.get(&source.place) {
            (home.structural_type(), home.access())
        } else {
            let result = live.view_result(function, source.place)?;
            (result.structural_type, StructuralAccess::Owned)
        };
    // A direct value can be transferred from an owned home or borrowed
    // with the access its home grants. This query also serves owned operands.
    if !terminal_psi::structural_access_covers(access, source.access) {
        return None;
    }
    if source.access == StructuralAccess::SharedBorrow
        && let Some(observed) = terminal_semantics::borrowed_primitive_projection_declaration(
            types.declarations(),
            structural_type,
            &source.path,
            None,
        )
    {
        return Some(observed);
    }
    leaf_type(types, structural_type, &source.path)
}

pub(crate) fn reference_source_type(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    source: &StructuralArgument,
) -> Option<StructuralTypeId> {
    if !matches!(
        source.access,
        StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
    ) {
        return None;
    }
    if source.path.contains(&StructuralPathSegment::Referent) {
        let mut current = source_contract(function, live, source.place)?;
        let mut start = 0;
        for (position, segment) in source.path.iter().enumerate() {
            if *segment != StructuralPathSegment::Referent {
                continue;
            }
            current = leaf_type(types, current, &source.path[start..position])?;
            let StructuralTypeShape::Reference { referent, access } = &types.get(current)?.shape
            else {
                return (position + 1 == source.path.len()).then_some(current);
            };
            let compatible = source.access.admits_referent(*access);
            if !compatible {
                return None;
            }
            current = *referent;
            start = position + 1;
        }
        return leaf_type(types, current, &source.path[start..]);
    }
    direct_storage_type(function, live, types, source)
}

pub(super) fn storage_projection(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    source: &StructuralArgument,
) -> Option<optimization_unit_semantics::StructuralStorageProjection> {
    storage_projection_expected(function, live, types, source, None)
}

pub(super) fn storage_projection_expected(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    source: &StructuralArgument,
    expected: Option<StructuralTypeId>,
) -> Option<optimization_unit_semantics::StructuralStorageProjection> {
    let (carrier, path) = if let Some(crossing) = source
        .path
        .iter()
        .rposition(|segment| *segment == StructuralPathSegment::Referent)
    {
        let leaf = reference_leaf(
            function,
            live,
            types,
            source.place,
            &source.path[..crossing],
        )?;
        let StructuralTypeShape::Reference { referent, access } =
            types.get(leaf.carrier_type)?.shape
        else {
            return None;
        };
        if referent != leaf.referent || !access_covers(access, source.access) {
            return None;
        }
        (referent, &source.path[crossing + 1..])
    } else {
        (
            source_contract(function, live, source.place)?,
            source.path.as_slice(),
        )
    };
    structural_borrowed_storage_projection_expected(
        types.declarations(),
        carrier,
        path,
        source.access,
        expected,
    )
}

pub(super) fn reference_leaf<'live>(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &'live LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Option<std::borrow::Cow<'live, ReferenceStorage>> {
    reference_leaf_following(function, live, types, place, path, &mut Vec::new())
}

pub(super) fn reference_leaf_following<'live>(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &'live LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    place: PlaceId,
    path: &[StructuralPathSegment],
    active: &mut Vec<(PlaceId, Vec<StructuralPathSegment>)>,
) -> Option<std::borrow::Cow<'live, ReferenceStorage>> {
    let coordinate = (place, path.to_vec());
    if let Some(resident) = live.references.get(&coordinate) {
        return Some(std::borrow::Cow::Borrowed(resident));
    }
    // `active` records coordinates currently on the dereference stack so a
    // cyclic reference chain fails closed instead of recursing infinitely.
    if active.contains(&coordinate) {
        return None;
    }
    active.push(coordinate);
    let observed = observations::observe(function, live, types, place, path)
        .or_else(|| observations::through_resident(function, live, types, place, path, active));
    active.pop();
    observed.map(std::borrow::Cow::Owned)
}

pub(crate) fn access_source(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    source: &StructuralArgument,
) -> Option<target_operations::TargetAccessInterpretation> {
    if source.path.is_empty() {
        if let Some(origins) = live.borrowed_reference_sources.get(&source.place) {
            return agree(origins.as_ref()?.iter().map(|origin| origin.placed.clone()));
        }
        return live
            .access_formals
            .iter()
            .find(|(place, _)| *place == source.place)
            .map(|(_, input)| input.clone())
            .map(target_operations::TargetAccessInterpretation::Formal);
    }
    let (StructuralPathSegment::Referent, path) = source.path.split_last()? else {
        return None;
    };
    reference_leaf(function, live, types, source.place, path)?
        .placed
        .clone()
}
