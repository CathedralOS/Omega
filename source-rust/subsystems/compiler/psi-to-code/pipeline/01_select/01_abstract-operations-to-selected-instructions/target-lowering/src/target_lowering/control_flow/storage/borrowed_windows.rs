// Lowers structural field moves and stores through owned or borrowed window
// projections while validating loan authority and relocating reference custody.

use super::references::{window_projection, window_storage};
use super::{LiveDefinitions, RowSite};
use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::AbstractOperation;
use semantic_vocabulary::StructuralFieldId;
use target_operations::TargetUnitOperation;
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralPathSegment,
};

pub(crate) fn move_field(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
) -> Result<(), LoweringError> {
    let (function, types) = (site.function, site.types);
    let AbstractOperation::MoveStructuralField {
        psi_operation,
        result,
        source,
        path,
        field,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let referent = window_referent(
        function,
        site.live,
        types,
        source,
        path,
        StructuralAccess::MutableBorrow,
    )?;
    if !window_root(
        function,
        prepared,
        site.live,
        source,
        StructuralAccess::MutableBorrow,
    ) || !root_window_loan(
        function,
        site.live,
        types,
        source,
        path,
        *field,
        StructuralAccess::MutableBorrow,
        None,
    ) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let (geometry_type, geometry_path) = referent
        .as_ref()
        .map_or((source.structural_type(), path.as_slice()), |referent| {
            (referent.referent, referent.path.as_slice())
        });
    let mut path = field_path(types, geometry_type, geometry_path, *field)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    if let Some(referent) = &referent {
        let mut full = referent.carrier_path.clone();
        full.push(StructuralPathSegment::Referent);
        full.extend(path);
        path = full;
    }
    if site
        .live
        .references
        .keys()
        .any(|(carrier, _)| *carrier == result.place)
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let mut relocations = Vec::new();
    let mut moved_leaves = Vec::new();
    let (storage, storage_path) =
        if super::references::contains_reference(types, result.structural_type) {
            super::references::window_storage(function, types, site.live, source.place(), &path)?
        } else {
            (source.place(), path.clone())
        };
    super::references::subtree_leaves(
        function,
        types,
        site.live,
        &[],
        result.structural_type,
        &StructuralArgument {
            place: storage,
            path: storage_path,
            access: StructuralAccess::Owned,
        },
        true,
        &mut relocations,
        &mut moved_leaves,
    )?;
    super::leaf_copy::copy_extent(
        *psi_operation,
        result,
        source.place(),
        &path.into(),
        source.structural_type(),
        None,
        site,
    )?;
    super::references::relocate_leaves(site.live, Some(result.place), relocations, moved_leaves);
    Ok(())
}

pub(crate) fn store_field(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::StoreStructuralField {
        streaming,
        disposition,
        psi_operation,
        destination,
        path,
        field,
        value,
        opened_value_type,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let referent = window_referent(
        function,
        live,
        types,
        destination,
        path,
        disposition.required_access(),
    )?;
    // Whole-record assignment replaces an owned local's discardable contents
    // just as construction fills its vacancy, so we bypass the sub-field loan
    // check when writing the entire owned place.
    let whole_owned_store = path.is_empty() && field.is_none() && destination.parameter().is_none();
    if !window_root(
        function,
        prepared,
        live,
        destination,
        disposition.required_access(),
    ) || (!whole_owned_store
        && !root_window_loan(
            function,
            live,
            types,
            destination,
            path,
            *field,
            disposition.required_access(),
            Some(*disposition),
        ))
        || value.access != StructuralAccess::Owned
        || !value.path.is_empty()
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let (geometry_type, geometry_path) = referent.as_ref().map_or(
        (destination.structural_type(), path.as_slice()),
        |referent| (referent.referent, referent.path.as_slice()),
    );
    let full_path = field_path(types, geometry_type, geometry_path, *field)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let (field_type, shape, byte_offset, indices) = if referent.is_none()
        && let Some(parameter) = function.arrival_parameter(destination.place())
    {
        // Incoming slice descriptors carry their access on the parameter.
        // Use the runtime selector and stride of the borrowed backing.
        crate::target_lowering::structural_layout::runtime_borrowed_projection_at(
            destination.structural_type(),
            parameter.access,
            &full_path,
            disposition.required_access(),
            None,
            types,
        )?
    } else {
        crate::target_lowering::structural_layout::reference_referent_projection(
            destination.structural_type(),
            &{
                let mut full = path.clone();
                full.extend_from_slice(&full_path[geometry_path.len()..]);
                full
            },
            disposition.required_access(),
            crate::target_lowering::structural_layout::ReferenceEndpoint::Storage(None),
            types,
        )?
    };
    let indices = super::scalar_sources::runtime_indices(
        indices,
        function,
        &super::scalar_sources::ScalarSources::from(&*live),
        types,
    )?;
    let (value_type, multiplicity) =
        super::aggregate_results::value_input(function, types, live, value)?;
    let package = opened_value_type
        .map(|opened| {
            super::references::OpenedReferenceField::new(types, field_type, opened)
                .ok_or(LoweringError::unsupported_control_flow(function.machine))
        })
        .transpose()?;
    if value_type != opened_value_type.unwrap_or(field_type)
        || super::aggregate_results::value_home_layout(value_type, types)?.shape() != shape
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let mut custody_path = full_path;
    if let Some(referent) = &referent {
        let mut full = referent.carrier_path.clone();
        full.push(StructuralPathSegment::Referent);
        full.extend(custody_path);
        custody_path = full;
    }
    let (storage, custody_path) = if !super::references::contains_reference(types, field_type) {
        (Some(destination.place()), custody_path)
    } else if super::references::is_native_window(
        function,
        types,
        live,
        destination.place(),
        &custody_path,
    ) {
        // Moving a descriptor into native storage consumes the input.
        // There is no Omega-owned destination to register in the local map.
        (None, Vec::new())
    } else {
        let (place, path) =
            window_storage(function, types, live, destination.place(), &custody_path)?;
        (Some(place), path)
    };
    if let Some(storage) = storage {
        if *disposition == terminal_psi::StructuralStoreDisposition::ReplaceDiscardable {
            super::references::discard_subtree(function, types, live, storage, &custody_path)?;
        }
        if live
            .references
            .entries_for_first_key(&storage)
            .iter()
            .any(|((_, path), _)| {
                path.strip_prefix(custody_path.as_slice())
                    .is_some_and(|relative| !relative.contains(&StructuralPathSegment::Referent))
            })
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
    }
    let mut relocations = Vec::new();
    let mut moved_leaves = Vec::new();
    super::references::subtree_leaves(
        function,
        types,
        live,
        &custody_path,
        value_type,
        value,
        multiplicity != StructuralMultiplicity::Unrestricted,
        &mut relocations,
        &mut moved_leaves,
    )?;
    if let Some(package) = package {
        for (reference, path) in &mut relocations {
            if path != &custody_path || !package.seal(reference) {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
        }
    }
    super::references::relocate_leaves(live, storage, relocations, moved_leaves);
    operations.push(TargetUnitOperation::StoreStructuralField {
        streaming: *streaming,
        psi_operation: *psi_operation,
        destination: destination.clone(),
        path: path.clone(),
        field: *field,
        value: value.place,
        value_type,
        byte_offset,
        indices,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn window_referent(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
    root: &abstract_operations::StructuralWindowRoot,
    path: &[StructuralPathSegment],
    required_access: StructuralAccess,
) -> Result<Option<super::references::ReferentProjection>, LoweringError> {
    if !path.contains(&StructuralPathSegment::Referent) {
        return Ok(None);
    }
    let referent = window_projection(function, live, types, root.place(), path, required_access)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    if referent.carrier_type != root.structural_type() {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    Ok(Some(referent))
}

fn root_window_loan(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
    root: &abstract_operations::StructuralWindowRoot,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
    required_access: StructuralAccess,
    replacement: Option<terminal_psi::StructuralStoreDisposition>,
) -> bool {
    if terminal_semantics::structural_window_selects_child(path, field) {
        return true;
    }
    if path.is_empty() {
        return root.parameter().is_some();
    }
    if !path.contains(&StructuralPathSegment::Referent) {
        return false;
    }
    let Ok(descriptors) =
        super::references::window_descriptors(function, types, live, root.place(), path)
    else {
        return false;
    };
    let mut places = Vec::new();
    let mut native_backing = false;
    for leaf in descriptors {
        let origins = leaf.root.origins();
        if origins.is_empty() {
            return false;
        }
        for origin in origins {
            if let Some(place) = origin.base.root_place() {
                places.push(place);
                continue;
            }
            // A native loan has no Omega-owned root. Whole replacement
            // can discard the initialized pointee only under the same
            // type and custody rules as a replacement in local storage.
            if replacement != Some(terminal_psi::StructuralStoreDisposition::ReplaceDiscardable)
                || !matches!(
                    origin.base,
                    target_operations::TargetReferenceOriginBase::NativeAddress { .. }
                )
                || !types.get(leaf.referent).is_some_and(|ty| {
                    terminal_semantics::discardable_store_value(
                        types.declarations(),
                        ty.id,
                        ty.multiplicity,
                        ty.owns_linear_claim,
                    )
                })
            {
                return false;
            }
            native_backing = true;
        }
    }
    if places.is_empty() {
        return native_backing;
    }
    terminal_semantics::structural_window_origins(
        function.structural_parameters.iter().chain(
            function
                .blocks
                .iter()
                .flat_map(|block| &block.structural_parameters),
        ),
        places,
        required_access,
        |place| {
            live.structural_homes.get(&place).is_some_and(|home| {
                home.access() == StructuralAccess::Owned
                    && home.multiplicity() != StructuralMultiplicity::Linear
                    && match &home.origin {
                        target_operations::TargetStructuralHomeOrigin::OperationResult {
                            result,
                            ..
                        } => result.claims.is_empty(),
                        target_operations::TargetStructuralHomeOrigin::BlockParameter {
                            ..
                        } => true,
                    }
            }) || (live.owned_arrivals.contains(place)
                && function
                    .structural_parameter(place)
                    .is_some_and(|parameter| {
                        parameter.access == StructuralAccess::Owned
                            && parameter.multiplicity != StructuralMultiplicity::Linear
                            && !function
                                .entry_claim_declarations
                                .iter()
                                .any(|claim| claim.input == place)
                    }))
        },
    )
}

fn window_root(
    function: &optimization_unit::PsiOptimizationFunction,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &LiveDefinitions,
    root: &abstract_operations::StructuralWindowRoot,
    required_access: StructuralAccess,
) -> bool {
    match root {
        abstract_operations::StructuralWindowRoot::OwnedBlockParameter { block, parameter } => live
            .structural_homes
            .get(&parameter.place)
            .is_some_and(|home| {
                home.origin
                    == target_operations::TargetStructuralHomeOrigin::BlockParameter {
                        block: *block,
                        declaration: parameter.clone(),
                    }
                    && parameter.access == StructuralAccess::Owned
            }),
        abstract_operations::StructuralWindowRoot::Parameter(root) => {
            required_access.admits(root.access)
                && ((function.structural_parameters.contains(root)
                    && prepared.parameter(root.place).is_some_and(|parameter| {
                        parameter.access == root.access
                            && parameter.structural_type == root.structural_type
                    }))
                    || super::transfers::address_parameter(function, live, root.place)
                        == Some(root)
                    || (live.block_views.contains(root.place)
                        && matches!(root.access, terminal_psi::exclusive_borrow_pair_pattern!())
                        && function.block_structural_parameter(root.place) == Some(root)))
        }
        abstract_operations::StructuralWindowRoot::OwnedResult { producer, result } => live
            .structural_homes
            .get(&result.place)
            .is_some_and(|home| home.operation_result() == Some((*producer, result))),
    }
}

fn field_path(
    types: &StructuralTypeLookup<'_>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
) -> Option<Vec<StructuralPathSegment>> {
    terminal_semantics::structural_window_projection(types.declarations(), root, path, field)
        .map(|projection| projection.path)
}
