// Lowers borrowed structural, storage-projected, address-join window, and byte/element-view call arguments into `TargetStructuralArgument` records.

use super::LiveDefinitions;
use crate::target_lowering::LoweringError;
use crate::target_lowering::function_signature::PreparedFunctionSignature;
use crate::target_lowering::scalar::element_views::is_element_view_parameter;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use calling_conventions::ValueShape;
use legalized_operations::structural_inputs::structural_reference_input::{
    ReferenceSourceGeometry, borrowed_projection_geometry_at, internal_borrow_shape,
};
use target_operations::StructuralArgumentDerivation as Derivation;
use target_operations::{
    TargetStructuralArgument, TargetStructuralArgumentSource, TargetStructuralParameter,
};
use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralPathSegment};
use terminal_semantics::borrowed_referent_matches;

pub(super) fn direct_referent(
    argument: &terminal_psi::StructuralArgument,
    declaration: &terminal_psi::StructuralParameterDeclaration,
    destination: &TargetStructuralParameter,
    identity: semantic_vocabulary::StructuralTypeId,
    source: TargetStructuralArgumentSource,
    types: &StructuralTypeLookup<'_>,
) -> Option<TargetStructuralArgument> {
    borrowed_referent_matches(types.declarations(), identity, declaration.structural_type).then(
        || TargetStructuralArgument {
            derivation: if matches!(
                source,
                TargetStructuralArgumentSource::EstablishedPrimitiveLocal { .. }
            ) {
                Derivation::PrimitiveLocal
            } else {
                Derivation::whole(argument.access)
            },
            opened_referent: None,
            place: argument.place,
            access: argument.access,
            path: Vec::new().into(),
            root_structural_type: identity,
            structural_type: declaration.structural_type,
            shape: destination.shape,
            source_byte_offset: 0,
            fixed_array_length: None,
            element_stride: None,
            indices: Vec::new().into(),
            source,
            destination: destination.placement.clone(),
        },
    )
}

pub(crate) fn argument(
    argument: &terminal_psi::StructuralArgument,
    declaration: &terminal_psi::StructuralParameterDeclaration,
    destination: &TargetStructuralParameter,
    function: &optimization_unit::PsiOptimizationFunction,
    prepared: &PreparedFunctionSignature,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
) -> Result<TargetStructuralArgument, LoweringError> {
    if argument.path.contains(&StructuralPathSegment::Referent) {
        return super::references::reference_call_argument(
            argument,
            declaration,
            destination,
            function,
            prepared,
            live,
            types,
        );
    }
    if live.address_joins.contains(argument.place)
        || live.block_views.contains(argument.place)
        || prepared.parameters.iter().any(|source| {
            source.place == argument.place
                && (!argument.path.is_empty()
                    || source.access == StructuralAccess::Owned
                        && live.owned_arrivals.contains(argument.place))
        })
    {
        return storage_argument(
            argument,
            declaration,
            destination,
            function,
            prepared,
            live,
            types,
        );
    }
    // A primitive local lends its scalar slot directly, also to a formal
    // that names domains: the checker already proved the argument delivers
    // them, and they add no representation.
    let primitive_local = argument.path.is_empty()
        && live
            .structural_homes
            .get(&argument.place)
            .is_some_and(|home| home.primitive_local);
    let primitive = super::primitive_storage::is_primitive_reference(declaration, types)
        || primitive_local && super::primitive_storage::is_primitive_referent(declaration, types);
    if live.structural_homes.contains_key(&argument.place)
        && (!argument.path.is_empty() || !primitive)
    {
        return storage_argument(
            argument,
            declaration,
            destination,
            function,
            prepared,
            live,
            types,
        );
    }
    if !argument.path.is_empty() || argument.access != declaration.access || !primitive {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let (identity, source) = if let Some(home) = live.structural_homes.get(&argument.place) {
        let (defining_operation, _home_result) = home
            .operation_result()
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        if !home.primitive_local {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        (
            home.structural_type(),
            TargetStructuralArgumentSource::EstablishedPrimitiveLocal {
                psi_operation: defining_operation,
            },
        )
    } else {
        let source = prepared
            .parameter(argument.place)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        let allowed = match source.access {
            StructuralAccess::MutableBorrow => argument.access != StructuralAccess::Owned,
            StructuralAccess::SharedBorrow => argument.access == StructuralAccess::SharedBorrow,
            StructuralAccess::WriteOnlyBorrow => {
                argument.access == StructuralAccess::WriteOnlyBorrow
            }
            StructuralAccess::Owned => false,
        };
        if !allowed {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        (source.structural_type, source.placement.clone().into())
    };
    direct_referent(argument, declaration, destination, identity, source, types)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))
}

pub(crate) fn storage_argument(
    argument: &terminal_psi::StructuralArgument,
    declaration: &terminal_psi::StructuralParameterDeclaration,
    destination: &TargetStructuralParameter,
    function: &optimization_unit::PsiOptimizationFunction,
    prepared: &PreparedFunctionSignature,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
) -> Result<TargetStructuralArgument, LoweringError> {
    if !matches!(
        argument.access,
        StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
    ) || declaration.access != argument.access
        || declaration.multiplicity != StructuralMultiplicity::Unrestricted
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let root = crate::target_lowering::unit::argument_roots::resolve(
        argument.place,
        function,
        prepared.parameters.iter(),
        live,
        types,
    )?;
    let root_type = root.declaration.structural_type;
    let invalid = || LoweringError::unsupported_control_flow(function.machine);
    let geometry = projected_loan(
        &root.declaration,
        argument,
        declaration.structural_type,
        types,
    )
    .ok_or_else(invalid)?;
    let selected = geometry.selected;
    if selected != declaration.structural_type
        || internal_borrow_shape(declaration.structural_type, types.projections())
            != Some(destination.shape)
    {
        return Err(invalid());
    }
    Ok(TargetStructuralArgument {
        derivation: loan_derivation(argument, geometry.pointer_slots),
        opened_referent: None,
        place: argument.place,
        access: argument.access,
        path: argument.path.clone().into(),
        root_structural_type: root_type,
        structural_type: declaration.structural_type,
        shape: destination.shape,
        source_byte_offset: geometry.byte_offset,
        fixed_array_length: None,
        element_stride: None,
        indices: super::scalar_sources::runtime_indices(
            geometry.elements,
            function,
            &super::scalar_sources::ScalarSources::from(live),
            types,
        )?
        .into(),
        source: root.source,
        destination: destination.placement.clone(),
    })
}

pub(crate) fn loan_derivation(
    argument: &terminal_psi::StructuralArgument,
    slots: Vec<target_operations::PointerSlot>,
) -> Derivation {
    if !slots.is_empty() {
        Derivation::IndirectLoan(slots.into())
    } else if argument.path.is_empty() {
        Derivation::WholeBorrow
    } else {
        Derivation::InlineLoan
    }
}

pub(crate) fn projected_loan(
    root: &terminal_psi::StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    expected: semantic_vocabulary::StructuralTypeId,
    types: &StructuralTypeLookup<'_>,
) -> Option<ReferenceSourceGeometry> {
    if !terminal_semantics::descriptor_source_projection_accessible(
        types.declarations(),
        root.structural_type,
        root.multiplicity,
        root.access,
        &argument.path,
        argument.access,
    ) {
        return None;
    }
    let geometry = borrowed_projection_geometry_at(
        root.structural_type,
        Some(root),
        &argument.path,
        argument.access,
        Some(expected),
        types.projections(),
    )?;
    (geometry.pointer_slots.is_empty() || root.access != StructuralAccess::WriteOnlyBorrow)
        .then_some(geometry)
}

pub(crate) fn address_join_window_argument(
    argument: &terminal_psi::StructuralArgument,
    declaration: &terminal_psi::StructuralParameterDeclaration,
    destination: &TargetStructuralParameter,
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
) -> Result<TargetStructuralArgument, LoweringError> {
    if !live.address_joins.contains(argument.place) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let root = crate::target_lowering::unit::argument_roots::resolve(
        argument.place,
        function,
        std::iter::empty::<&TargetStructuralParameter>(),
        live,
        types,
    )?;
    stored_descriptor_argument(
        argument,
        declaration,
        destination,
        &root,
        function,
        live,
        types,
    )
}

fn stored_descriptor_argument(
    argument: &terminal_psi::StructuralArgument,
    declaration: &terminal_psi::StructuralParameterDeclaration,
    destination: &TargetStructuralParameter,
    root: &crate::target_lowering::unit::argument_roots::StructuralArgumentRoot,
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
) -> Result<TargetStructuralArgument, LoweringError> {
    let unsupported = || {
        if std::env::var_os("OMEGA_COMPILER_CHECK_SITES").is_some() {
            eprintln!(
                "descriptor call storage refusal machine={:?} argument={argument:?} formal={declaration:?} source={:?}",
                function.machine, root.declaration,
            );
        }
        LoweringError::unsupported_control_flow(function.machine)
    };
    if argument.access != declaration.access
        || declaration.access == StructuralAccess::Owned
        || !matches!(
            declaration.multiplicity,
            terminal_psi::nonlinear_multiplicity_pair_pattern!()
        )
    {
        return Err(unsupported());
    }
    let geometry = projected_loan(
        &root.declaration,
        argument,
        declaration.structural_type,
        types,
    )
    .ok_or_else(unsupported)?;
    let selected = types.get(geometry.selected).ok_or_else(unsupported)?;
    let destination_type = types
        .get(declaration.structural_type)
        .ok_or_else(unsupported)?;
    // Match signature planning. A borrowed slice field carries a descriptor,
    // even when the corresponding owned sequence has no fixed extent.
    let shape = types
        .formal_storage_shape(declaration.structural_type, declaration.access)
        .map_err(crate::target_lowering::structural_layout::geometry_error)?;
    let offset = geometry.byte_offset;
    if !terminal_semantics::descriptor_geometry_matches(&selected.shape, &destination_type.shape)
        || destination.shape != ValueShape::borrowed_reference(shape.byte_size, shape.alignment)
        || geometry.pointer_slots.is_empty()
            && offset
                .checked_add(shape.byte_size)
                .is_none_or(|end| end > root.backing_shape.byte_size)
    {
        return Err(unsupported());
    }
    let derivation = loan_derivation(argument, geometry.pointer_slots);
    let runs = geometry.elements;
    let indices = super::scalar_sources::runtime_indices(
        runs,
        function,
        &super::scalar_sources::ScalarSources::from(live),
        types,
    )?;
    Ok(TargetStructuralArgument {
        derivation,
        opened_referent: None,
        place: argument.place,
        access: argument.access,
        path: argument.path.clone().into(),
        root_structural_type: root.declaration.structural_type,
        structural_type: declaration.structural_type,
        shape: destination.shape,
        source_byte_offset: offset,
        fixed_array_length: None,
        element_stride: None,
        indices: indices.into(),
        source: root.source.clone(),
        destination: destination.placement.clone(),
    })
}

pub(crate) fn established_view_source(
    argument: &terminal_psi::StructuralArgument,
    function: &optimization_unit::PsiOptimizationFunction,
    prepared: &PreparedFunctionSignature,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
) -> Result<
    Option<(
        semantic_vocabulary::StructuralTypeId,
        TargetStructuralArgumentSource,
    )>,
    LoweringError,
> {
    let Some((producer, structural_type)) = live.views.get(&argument.place) else {
        return Ok(None);
    };
    if live.structural_homes.contains_key(&argument.place)
        || !types
            .get(*structural_type)
            .is_some_and(|row| row.shape.is_view_descriptor())
    {
        return Ok(None);
    }
    if !argument.path.is_empty()
        || !matches!(
            argument.access,
            terminal_psi::reading_borrow_pair_pattern!()
        )
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let values = super::observations::scalar_values(live, &prepared.scalar_parameters, types)?;
    let (source, access) = if types.get(*structural_type).is_some_and(|row| {
        matches!(
            row.shape,
            terminal_psi::StructuralTypeShape::ElementView { .. }
        )
    }) {
        let (_, identity, access) =
            crate::target_lowering::scalar::element_views::resolve_element_view(
                function,
                types,
                &prepared.parameters,
                live.element_view_backings(),
                &values,
                &live.lengths,
                argument.place,
                &mut Vec::new(),
            )?;
        if identity != *structural_type {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        (
            TargetStructuralArgumentSource::EstablishedElementView {
                psi_operation: *producer,
            },
            access,
        )
    } else {
        let (_, access) = crate::target_lowering::scalar::byte_views::resolve_byte_view(
            function,
            types,
            &prepared.parameters,
            live.element_view_backings(),
            &values,
            &live.lengths,
            argument.place,
            &mut Vec::new(),
        )?;
        (
            TargetStructuralArgumentSource::EstablishedByteView {
                psi_operation: *producer,
            },
            access,
        )
    };
    if !argument.access.admits_referent(access) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    Ok(Some((*structural_type, source)))
}

pub(crate) fn byte_argument(
    argument: &terminal_psi::StructuralArgument,
    declaration: &terminal_psi::StructuralParameterDeclaration,
    destination: &TargetStructuralParameter,
    function: &optimization_unit::PsiOptimizationFunction,
    prepared: &PreparedFunctionSignature,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
) -> Result<TargetStructuralArgument, LoweringError> {
    if !argument.path.is_empty() {
        return self::argument(
            argument,
            declaration,
            destination,
            function,
            prepared,
            live,
            types,
        );
    }
    // Bounded byte views carry only an 8-byte pointer because their length is static;
    // general borrowed byte and element views carry a 16-byte `(pointer, length)` descriptor.
    let carrier_size = match types.get(declaration.structural_type).map(|row| &row.shape) {
        Some(terminal_psi::StructuralTypeShape::ByteSequence(
            terminal_psi::ByteSequenceCarrier::BoundedView { .. },
        )) => 8,
        _ => 16,
    };
    if argument.access != declaration.access
        || (!crate::target_lowering::scalar::byte_views::is_byte_parameter(declaration, types)
            && !is_element_view_parameter(declaration, types))
        || destination.shape != ValueShape::borrowed_reference(carrier_size, 8)
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let (identity, source) = if let Some((producer, result)) =
        crate::target_lowering::scalar::byte_views::completed_descriptor(
            function,
            argument.place,
            types,
            &live.structural_homes,
        ) {
        let access = terminal_semantics::descriptor_results::descriptor_value_access_in(
            types.declarations(),
            result.structural_type,
            result.multiplicity,
        )
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        if !(argument.access == access
            || access == StructuralAccess::MutableBorrow
                && argument.access == StructuralAccess::SharedBorrow)
            || live
                .structural_homes
                .get(&argument.place)
                .and_then(|home| home.operation_result())
                != Some((producer, result))
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        (
            result.structural_type,
            TargetStructuralArgumentSource::StructuralHome {
                psi_operation: producer,
            },
        )
    } else if let Some(established) =
        established_view_source(argument, function, prepared, live, types)?
    {
        established
    } else if live.block_views.contains(argument.place)
        || live.owned_arrivals.contains(argument.place)
    {
        let (entry, parameter) = function
            .blocks
            .iter()
            .find_map(|entry| {
                entry
                    .structural_parameter(argument.place)
                    .map(|parameter| (entry, parameter))
            })
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        let access =
            terminal_semantics::descriptor_parameter_access(parameter, types.declarations())
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        let allowed = match access {
            StructuralAccess::MutableBorrow => argument.access != StructuralAccess::Owned,
            StructuralAccess::SharedBorrow => argument.access == StructuralAccess::SharedBorrow,
            StructuralAccess::WriteOnlyBorrow => {
                argument.access == StructuralAccess::WriteOnlyBorrow
            }
            StructuralAccess::Owned => false,
        };
        let owned_transfer = argument.access == StructuralAccess::Owned
            && parameter.access == StructuralAccess::Owned
            && parameter.multiplicity == declaration.multiplicity
            && terminal_semantics::descriptor_value_transfer_matches(
                types.declarations(),
                parameter.structural_type,
                declaration.structural_type,
                parameter.multiplicity,
            );
        if !allowed && !owned_transfer {
            return Err(LoweringError::StructuralStateBindingMismatch {
                machine: function.machine,
                reason: format!(
                    "descriptor argument={argument:?}; source={parameter:?}; destination={declaration:?}",
                )
                .into(),
            });
        }
        (
            parameter.structural_type,
            target_operations::TargetStructuralArgumentSource::BlockParameter {
                block: entry.id,
                place: parameter.place,
            },
        )
    } else {
        let source = prepared
            .parameter(argument.place)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        if source.access != argument.access
            || source.multiplicity != declaration.multiplicity
            || !terminal_semantics::view_descriptor_projected_qualifications(
                types.declarations(),
                source.structural_type,
                &source.projected_qualifications,
            )
            || source.shape != destination.shape
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        (source.structural_type, source.placement.clone().into())
    };
    direct_referent(argument, declaration, destination, identity, source, types)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))
}
