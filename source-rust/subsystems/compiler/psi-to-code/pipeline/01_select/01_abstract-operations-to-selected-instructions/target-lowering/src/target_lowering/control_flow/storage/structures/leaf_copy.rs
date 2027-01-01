// Lowers structural leaf copies, value moves, and content transforms while
// checking claim overlap and relocating or copying reference custody leaves.

use super::RowSite;
use super::aggregate_results::established_home;
use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_layout::structural_shape;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::AbstractOperation;
use semantic_vocabulary::{
    IntegerSign, IntegerType, OperationId, PlaceId, ScalarType, StructuralTypeId,
};
use target_operations::TargetUnitOperation;
use terminal_psi::{StructuralOperationResult, StructuralPathSegment, StructuralTypeShape};

pub(crate) fn transport<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
) -> Result<(), LoweringError> {
    let (function, types) = (site.function, site.types);
    let owned_path;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 100+ variant operation catalog"
    )]
    let (psi_operation, result, source, path, package_storage_type, transfer, reclassify_storage) =
        match operation {
            AbstractOperation::StructuralLeafCopy {
                psi_operation,
                result,
                source,
                path,
                package_storage_type,
            } => (
                *psi_operation,
                result,
                *source,
                path,
                *package_storage_type,
                None,
                false,
            ),
            AbstractOperation::MoveStructuralValue {
                psi_operation,
                result,
                source,
                package_storage_type,
                reclassify_storage,
            } => {
                owned_path = source.path.to_vec().into();
                (
                    *psi_operation,
                    result,
                    source.place,
                    &owned_path,
                    *package_storage_type,
                    Some(source),
                    *reclassify_storage,
                )
            }
            AbstractOperation::TransformContent {
                psi_operation,
                result,
                source,
                ..
            } => {
                owned_path = source.path.to_vec().into();
                (
                    *psi_operation,
                    result,
                    source.place,
                    &owned_path,
                    None,
                    Some(source),
                    false,
                )
            }
            _ => return Err(LoweringError::unsupported_control_flow(function.machine)),
        };
    let root_type = site
        .live
        .structural_observation_type(function, source)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    if transfer.is_none()
        && let Some((_, origin)) = site
            .live
            .structural_homes
            .get(&source)
            .and_then(|home| home.operation_result())
        && !origin.claims.is_empty()
    {
        // A case can carry a copyable reply beside an owned permit, so we
        // reject the copy only when a claim path may overlap the copied slice
        // and duplicate custody.
        let storage_path;
        let path = match path {
            abstract_operations::StructuralCopyPath::Ordinary(path) => path.as_slice(),
            abstract_operations::StructuralCopyPath::Case(path) => {
                storage_path = terminal_semantics::canonical_structural_storage_path(
                    types.declarations(),
                    root_type,
                    path,
                )
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
                &storage_path
            }
        };
        for claim in &origin.claims {
            if terminal_semantics::structural_claim_paths_may_overlap(
                types.declarations(),
                root_type,
                &claim.path,
                path,
            ) != Some(false)
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
        }
    }
    let mut relocations = Vec::new();
    let mut moved_leaves = Vec::new();
    let (package_field, copied) = if let Some(argument) = transfer {
        let storage_type = package_storage_type.unwrap_or(result.structural_type);
        super::references::subtree_leaves(
            function,
            types,
            site.live,
            &[],
            storage_type,
            argument,
            true,
            &mut relocations,
            &mut moved_leaves,
        )?;
        (
            package_storage_type,
            super::references::ReferenceStorageMap::new(),
        )
    } else {
        let package = package_storage_type
            .map(|storage| {
                super::references::OpenedReferenceField::new(types, storage, result.structural_type)
                    .ok_or(LoweringError::unsupported_control_flow(function.machine))
            })
            .transpose()?;
        let copied = super::references::copied_leaves(
            function, types, site.live, result, source, path, package,
        )?;
        (package.map(|field| field.storage_type), copied)
    };
    copy_extent(
        psi_operation,
        result,
        source,
        path,
        root_type,
        package_field,
        reclassify_storage,
        site,
    )?;
    site.live.references.extend(copied);
    super::references::relocate_leaves(site.live, Some(result.place), relocations, moved_leaves);
    Ok(())
}

pub(crate) fn copy_extent<'a>(
    psi_operation: OperationId,
    result: &'a StructuralOperationResult,
    source: PlaceId,
    path: &abstract_operations::StructuralCopyPath,
    root_type: StructuralTypeId,
    package_storage_type: Option<StructuralTypeId>,
    reclassify_storage: bool,
    site: &mut RowSite<'_, 'a>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let occurrence_access = match path {
        abstract_operations::StructuralCopyPath::Ordinary(path) if path.is_empty() => function
            .arrival_parameter(source)
            .map(|parameter| parameter.access)
            .or_else(|| {
                function.operations().find_map(|operation| {
                    let declaration = operation.structural_storage()?;
                    (declaration.place == source).then(|| {
                        terminal_semantics::descriptor_results::descriptor_value_access_in(
                            types.declarations(),
                            declaration.structural_type,
                            declaration.multiplicity,
                        )
                        .unwrap_or(declaration.access)
                    })
                })
            }),
        abstract_operations::StructuralCopyPath::Ordinary(_)
        | abstract_operations::StructuralCopyPath::Case(_) => None,
    };
    let (endpoint, shape, byte_offset, indices) = match path {
        abstract_operations::StructuralCopyPath::Case(path) => {
            let (endpoint, shape, offset) =
                crate::target_lowering::structural_layout::case_projection(root_type, path, types)?;
            (endpoint, shape, offset, Vec::new())
        }
        abstract_operations::StructuralCopyPath::Ordinary(path) if path.is_empty() => {
            // Only arrival parameters use `formal_storage_shape` to distinguish
            // borrowed `ElementView { access: None }` formals (16-byte views)
            // from owned inline sequences (`OwnedSequenceLayout`). Operation
            // results always live in their own `structural_shape` home.
            let root_shape = if let Some(parameter) = function.arrival_parameter(source)
                && types
                    .get(root_type)
                    .is_some_and(|decl| decl.shape.is_view_descriptor())
            {
                types
                    .formal_storage_shape(root_type, parameter.access)
                    .map_err(LoweringError::NativeStructuralLayout)?
            } else {
                structural_shape(root_type, types)?
            };
            (root_type, root_shape, 0, Vec::new())
        }
        abstract_operations::StructuralCopyPath::Ordinary(path) => {
            crate::target_lowering::structural_layout::runtime_leaf_copy_projection_at(
                root_type,
                function.arrival_parameter(source),
                path,
                package_storage_type.unwrap_or(result.structural_type),
                types,
            )?
        }
    };
    let byte_carrier = endpoint != result.structural_type
        && byte_carrier_leaf_copy(types, root_type, path, result.structural_type);
    let shape = if byte_carrier {
        crate::target_lowering::structural_layout::structural_shape(result.structural_type, types)?
    } else {
        shape
    };
    if package_storage_type.is_some_and(|storage| storage != endpoint) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    if endpoint != result.structural_type && package_storage_type.is_none() && !byte_carrier {
        let quotient = matches!(path, abstract_operations::StructuralCopyPath::Ordinary(path) if path.is_empty())
            && abstract_operations::quotients::licensed_copy(
                types.catalog(),
                function.machine,
                psi_operation,
                source,
                root_type,
                result,
                function.operations(),
            );
        let storage_reclassification = reclassify_storage
            && matches!(path, abstract_operations::StructuralCopyPath::Ordinary(path) if path.is_empty())
            && storage_reclassification_shape_matches(types, endpoint, result.structural_type);
        if !quotient
            && !storage_reclassification
            && !terminal_semantics::descriptor_copy_matches(
                types.declarations(),
                endpoint,
                occurrence_access,
                result.structural_type,
                result.multiplicity,
            )
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
    }
    let indices = super::scalar_sources::runtime_indices(
        indices,
        function,
        &super::scalar_sources::ScalarSources::from(&*live),
        types,
    )?;
    let result_home = established_home(live, psi_operation, result, types, function.machine)?;
    if result_home.layout.shape() != shape {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    operations.push(TargetUnitOperation::StructuralLeafCopy {
        psi_operation,
        result_home,
        source,
        path: path.clone(),
        byte_offset,
        indices: indices.into(),
    });
    provenance.operations.push(psi_operation);
    Ok(())
}

fn storage_reclassification_shape_matches(
    types: &StructuralTypeLookup<'_>,
    source: StructuralTypeId,
    destination: StructuralTypeId,
) -> bool {
    let (Some(src), Some(dst)) = (types.get(source), types.get(destination)) else {
        return false;
    };
    let same_primitive = |a: StructuralTypeId, b: StructuralTypeId| {
        matches!(
            (
                types.get(a).map(|d| &d.shape),
                types.get(b).map(|d| &d.shape),
            ),
            (
                Some(StructuralTypeShape::PrimitiveScalar(sa)),
                Some(StructuralTypeShape::PrimitiveScalar(sb)),
            ) if sa == sb
        )
    };
    match (&src.shape, &dst.shape) {
        (
            StructuralTypeShape::ElementView {
                element: src_elem,
                access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
            },
            StructuralTypeShape::ElementView {
                element: dst_elem,
                access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
            },
        ) => same_primitive(*src_elem, *dst_elem),
        (
            StructuralTypeShape::ByteSequence(carrier),
            StructuralTypeShape::ElementView {
                element: dst_elem,
                access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
            },
        ) if carrier.is_shared_readable_view() => {
            let u8_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
            types
                .get(*dst_elem)
                .is_some_and(|decl| decl.shape == StructuralTypeShape::PrimitiveScalar(u8_type))
        }
        (
            StructuralTypeShape::FixedArray {
                element: src_elem,
                length: src_len,
            },
            StructuralTypeShape::FixedArray {
                element: dst_elem,
                length: dst_len,
            },
        ) => src_len == dst_len && same_primitive(*src_elem, *dst_elem),
        _ => false,
    }
}

fn byte_carrier_leaf_copy(
    types: &StructuralTypeLookup<'_>,
    root: StructuralTypeId,
    path: &abstract_operations::StructuralCopyPath,
    expected: StructuralTypeId,
) -> bool {
    let abstract_operations::StructuralCopyPath::Ordinary(path) = path else {
        return false;
    };
    let Some((StructuralPathSegment::FixedIndex(index), prefix)) = path.split_last() else {
        return false;
    };
    let Some(parent) = types.subtree(root, prefix) else {
        return false;
    };
    let Some(declaration) = types.get(parent) else {
        return false;
    };
    let StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(length),
    } = &declaration.shape
    else {
        return false;
    };
    let byte_type =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid"));
    if !types
        .get(*element)
        .is_some_and(|candidate| candidate.shape == StructuralTypeShape::PrimitiveScalar(byte_type))
    {
        return false;
    };
    let Some(layout) =
        terminal_semantics::byte_carrier_scalar_layout(types.declarations(), expected)
    else {
        return false;
    };
    layout.fits_at(*index, *length)
}
