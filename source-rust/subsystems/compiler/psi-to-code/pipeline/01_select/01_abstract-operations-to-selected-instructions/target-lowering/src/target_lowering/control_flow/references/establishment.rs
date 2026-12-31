// Lowers trusted (`BorrowAt`, `UpgradeMutability`), ordinary
// (`EstablishReference`), fixed-array-view (`ElementViewFixedArray`), and
// access-view (`EstablishAccessReference`) descriptor establishment into
// `LiveDefinitions<'_>` and `TargetUnitOperation`s.

use super::*;

fn formation_indices(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    source: &StructuralArgument,
) -> Result<Vec<target_operations::TargetStructuralRuntimeIndex>, LoweringError> {
    let root = source_contract(function, live, source.place)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    let runs = crate::target_lowering::structural_layout::reference_formation_indices(
        root,
        function.arrival_parameter(source.place),
        &source.path,
        types,
    )?;
    super::super::scalar_sources::runtime_indices(
        runs,
        function,
        &super::super::scalar_sources::ScalarSources::from(live),
        types,
    )
}

/// Create the descriptor in the same home used by checked RAM borrows. A raw
/// address supplies an external origin. An upgrade inherits the source loan.
pub(crate) fn establish_trusted<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let invalid = || LoweringError::unsupported_control_flow(function.machine);
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 100+ variant operation catalog"
    )]
    let (psi_operation, result) = match operation {
        AbstractOperation::BorrowAt {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::UpgradeMutability {
            psi_operation,
            result,
            ..
        } => (*psi_operation, result),
        _ => return Err(invalid()),
    };
    let result_shape = &types.get(result.structural_type).ok_or_else(invalid)?.shape;
    if result.multiplicity != StructuralMultiplicity::Affine
        || !result.claims.is_empty()
        || !result.qualification_establishments.is_empty()
        || live.structural_homes.contains_key(&result.place)
        || live.references.contains_key(&(result.place, Vec::new()))
    {
        return Err(invalid());
    }
    let result_home = super::super::aggregate_results::home(psi_operation, result, types)?;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 100+ variant operation catalog"
    )]
    let targeted = match operation {
        AbstractOperation::UpgradeMutability { source, .. }
            if result_shape.is_view_descriptor() =>
        {
            let (selected, indices) =
                crate::target_lowering::scalar::descriptor_operands::descriptor_projection(
                    function,
                    types,
                    live.element_view_backings(),
                    source,
                )?;
            let formal = function.arrival_parameter(source.place);
            let formal_access = formal
                .filter(|_| source.path.is_empty())
                .map(|param| param.access);
            let from = &types.get(selected).ok_or_else(invalid)?.shape;
            let occurrence = formal_access
                .filter(|access| *access != StructuralAccess::Owned)
                .or_else(|| {
                    let multiplicity = formal
                        .map(|param| param.multiplicity)
                        .or_else(|| {
                            live.structural_homes
                                .get(&source.place)
                                .map(|home| home.multiplicity())
                        })
                        .or_else(|| {
                            live.view_result(function, source.place)
                                .map(|result| result.multiplicity)
                        })?;
                    terminal_semantics::descriptor_results::descriptor_value_access_in(
                        types.declarations(),
                        selected,
                        multiplicity,
                    )
                });
            if source.access != StructuralAccess::SharedBorrow
                || !calling_conventions::terminal_layout::is_native_view_descriptor_at(
                    from,
                    formal_access,
                )
                || !calling_conventions::terminal_layout::is_native_view_descriptor(result_shape)
                || !terminal_semantics::mutability_upgrade_shapes_match(
                    from,
                    occurrence,
                    result_shape,
                )
            {
                return Err(invalid());
            }
            TargetUnitOperation::UpgradeMutability {
                psi_operation,
                result_home: result_home.clone(),
                source: source.clone(),
                indices: indices.into(),
            }
        }
        AbstractOperation::BorrowAt {
            address,
            element_count: Some(element_count),
            ..
        } => {
            if result_shape.native_slice_access().is_none() {
                return Err(invalid());
            }
            live.views
                .insert(result.place, (psi_operation, result.structural_type));
            TargetUnitOperation::BorrowAt {
                psi_operation,
                result_home: result_home.clone(),
                address: *address,
                element_count: Some(*element_count),
            }
        }
        AbstractOperation::BorrowAt {
            address,
            element_count: None,
            ..
        } => {
            let StructuralTypeShape::Reference { access, referent } = *result_shape else {
                return Err(invalid());
            };
            if !matches!(
                access,
                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
            ) {
                return Err(invalid());
            }
            let scalar =
                super::super::scalar_sources::source(*address, function, live)?.scalar_type();
            if !terminal_psi::StorageLocationQuery::Address.admits_result(scalar) {
                return Err(invalid());
            }
            let origins = live
                .stored_reference_effects
                .native_roots
                .get(&(function.machine, psi_operation))
                .cloned()
                .ok_or_else(invalid)?;
            live.references.insert(
                (result.place, Vec::new()),
                ReferenceStorage {
                    root: ReferenceRoot::Alternatives(origins.into()),
                    carrier_type: result.structural_type,
                    referent,
                    placed: None,
                },
            );
            TargetUnitOperation::BorrowAt {
                psi_operation,
                result_home: result_home.clone(),
                address: *address,
                element_count: None,
            }
        }
        AbstractOperation::UpgradeMutability { source, .. } => {
            let StructuralTypeShape::Reference { referent, .. } = *result_shape else {
                return Err(invalid());
            };
            if source.access != StructuralAccess::SharedBorrow {
                return Err(invalid());
            }
            let from = source_contract(function, live, source.place)
                .and_then(|root| leaf_type(types, root, &source.path))
                .ok_or_else(invalid)?;
            if !terminal_semantics::mutability_upgrade_shapes_match(
                &types.get(from).ok_or_else(invalid)?.shape,
                None,
                result_shape,
            ) {
                return Err(invalid());
            }
            // Retain the descriptor's actual backing and storage codec. The
            // final dereference selects its pointee, including projected loans.
            let mut pointee = source.clone();
            pointee.path.push(StructuralPathSegment::Referent);
            let root = normalized_source(function, live, types, &pointee)?;
            let placed = access_source(function, live, types, &pointee);
            let indices = formation_indices(function, live, types, &pointee)?;
            live.references.insert(
                (result.place, Vec::new()),
                ReferenceStorage {
                    root,
                    carrier_type: result.structural_type,
                    referent,
                    placed,
                },
            );
            TargetUnitOperation::UpgradeMutability {
                psi_operation,
                result_home: result_home.clone(),
                source: pointee,
                indices: indices.into(),
            }
        }
        _ => return Err(invalid()),
    };
    live.structural_homes.insert(
        result.place,
        super::super::LiveStructuralHome::operation(
            psi_operation,
            result,
            result_home.layout.shape(),
        ),
    );
    operations.push(targeted);
    provenance.operations.push(psi_operation);
    Ok(())
}

pub(crate) fn establish<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::EstablishReference {
        psi_operation,
        result,
        source,
        storage,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let referent = referent(types, result.structural_type)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    if result.multiplicity != StructuralMultiplicity::Affine
        || live.structural_homes.contains_key(&result.place)
        || live
            .references
            .keys()
            .any(|(carrier, _)| *carrier == result.place)
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let compatible = match storage {
        Some(storage) if storage.stored_scalar.is_none() => {
            source_contract(function, live, source.place).is_some_and(|root| {
                types.storage_reference_compatible(
                    root,
                    &source.path,
                    result.structural_type,
                    storage.stored_scalar,
                    storage.window_end.is_some(),
                )
            })
        }
        Some(storage) => {
            reference_source_type(function, live, types, source).is_some_and(|actual| {
                terminal_semantics::reference_storage_source_compatible(
                    types.declarations(),
                    actual,
                    result.structural_type,
                    storage.stored_scalar,
                )
            }) || source_contract(function, live, source.place).is_some_and(|root| {
                types.storage_region_source_compatible(
                    root,
                    &source.path,
                    result.structural_type,
                    storage.stored_scalar,
                )
            })
        }
        None => source_contract(function, live, source.place).is_some_and(|root| {
            terminal_semantics::reference_source_projection_compatible(
                types.declarations(),
                root,
                &source.path,
                result.structural_type,
            )
        }),
    };
    if !compatible {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let indices = formation_indices(function, live, types, source)?;
    let mut root = normalized_source(function, live, types, source)?;
    if let Some(storage) = storage {
        root = root.projected(&[StructuralPathSegment::RepresentationView {
            structural_type: referent,
            stored_scalar: storage.projection_scalar(
                &types
                    .get(referent)
                    .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?
                    .shape,
            ),
        }]);
    }
    live.references.insert(
        (result.place, Vec::new()),
        ReferenceStorage {
            root,
            carrier_type: result.structural_type,
            referent,
            placed: access_source(function, live, types, source),
        },
    );
    let result_home = super::super::aggregate_results::home(*psi_operation, result, types)?;
    live.structural_homes.insert(
        result.place,
        super::super::LiveStructuralHome::operation(
            *psi_operation,
            result,
            result_home.layout.shape(),
        ),
    );
    operations.push(TargetUnitOperation::EstablishReference {
        psi_operation: *psi_operation,
        result_home,
        source: source.clone(),
        storage: *storage,
        indices: indices.into(),
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

/// `view as @[T; N]` forms a shared or mutable reference whose native value
/// addresses the view's payload, so a write through it lands in that payload.
/// The reference borrows the view, so the view stays the root of its custody.
pub(crate) fn establish_fixed_array_view<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::ElementViewFixedArray {
        psi_operation,
        result,
        source,
        length,
        extent,
        obligation,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let refuse = || LoweringError::UnsupportedFixedArrayViewReference {
        machine: function.machine,
        operation: *psi_operation,
    };
    let referent = referent(types, result.structural_type).ok_or_else(refuse)?;
    let fixed = matches!(
        types.get(referent).map(|declaration| &declaration.shape),
        Some(StructuralTypeShape::FixedArray {
            length: terminal_psi::ArrayExtent::Literal(length),
            ..
        }) if length == extent
    );
    let view = source_contract(function, live, source.place)
        .and_then(|root| leaf_type(types, root, &source.path))
        .and_then(|leaf| types.get(leaf))
        .is_some_and(|leaf| leaf.shape.is_view_descriptor());
    if !fixed
        || !view
        || !matches!(
            source.access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        )
        || result.multiplicity != StructuralMultiplicity::Affine
        || live.structural_homes.contains_key(&result.place)
        || live
            .references
            .keys()
            .any(|(carrier, _)| *carrier == result.place)
    {
        return Err(refuse());
    }
    let indices = formation_indices(function, live, types, source)?;
    let root = normalized_source(function, live, types, source)?;
    live.references.insert(
        (result.place, Vec::new()),
        ReferenceStorage {
            root,
            carrier_type: result.structural_type,
            referent,
            placed: None,
        },
    );
    let result_home = super::super::aggregate_results::home(*psi_operation, result, types)?;
    live.structural_homes.insert(
        result.place,
        super::super::LiveStructuralHome::operation(
            *psi_operation,
            result,
            result_home.layout.shape(),
        ),
    );
    operations.push(TargetUnitOperation::ElementViewFixedArray {
        psi_operation: *psi_operation,
        result_home,
        source: source.clone(),
        indices: indices.into(),
        length: *length,
        extent: *extent,
        obligation: *obligation,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn establish_access<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let invalid = || LoweringError::unsupported_control_flow(function.machine);
    let AbstractOperation::EstablishAccessReference {
        psi_operation,
        result,
        source,
        correspondence: expected,
    } = operation
    else {
        return Err(invalid());
    };
    let StructuralTypeShape::Reference {
        referent: carrier,
        access,
    } = types.get(result.structural_type).ok_or_else(invalid)?.shape
    else {
        return Err(invalid());
    };
    if !result.is_affine_plain()
        || !matches!(
            access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        )
        || !matches!(
            source.access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        )
        || !access.admits(source.access)
        || live.structural_homes.contains_key(&result.place)
        || live
            .references
            .keys()
            .any(|(place, _)| *place == result.place)
    {
        return Err(invalid());
    }
    let schema = reference_source_type(function, live, types, source).ok_or_else(invalid)?;
    let catalog = types.catalog();
    let mut selected = catalog
        .access_views()
        .iter()
        .filter(|plan| plan.carrier == carrier);
    let (Some(plan), None) = (selected.next(), selected.next()) else {
        return Err(invalid());
    };
    validate_backing(
        catalog.as_slice(),
        catalog.access_views(),
        plan,
        schema,
        expected,
    )
    .map_err(|_| invalid())?;
    let correspondence = expected.clone();
    let indices = formation_indices(function, live, types, source)?;
    let root = normalized_source(function, live, types, source)?;
    for origin in root.origins() {
        for (index, segment) in origin.path.iter().enumerate() {
            if let terminal_psi::ReferenceOriginProjection::Exact(
                StructuralPathSegment::RepresentationView {
                    structural_type,
                    stored_scalar,
                },
            ) = segment
                && (index + 1 != origin.path.len()
                    || *structural_type != schema
                    || stored_scalar.is_some()
                    || !matches!(&correspondence, abstract_operations::AccessReferenceBacking::OrdinaryRam(ram) if ram.whole_scalar().is_some()))
            {
                return Err(invalid());
            }
        }
    }
    let result_home = super::super::aggregate_results::home(*psi_operation, result, types)?;
    live.references.insert(
        (result.place, Vec::new()),
        ReferenceStorage {
            root,
            carrier_type: result.structural_type,
            referent: carrier,
            placed: Some(TargetAccessInterpretation::Captured(correspondence.clone())),
        },
    );
    live.structural_homes.insert(
        result.place,
        super::super::LiveStructuralHome::operation(
            *psi_operation,
            result,
            result_home.layout.shape(),
        ),
    );
    operations.push(TargetUnitOperation::EstablishAccessReference {
        psi_operation: *psi_operation,
        result_home,
        source: source.clone(),
        correspondence,
        indices: indices.into(),
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn retain_access_result(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    live: &mut LiveDefinitions<'_>,
    result: &StructuralOperationResult,
    source: &StructuralArgument,
    path: Vec<StructuralPathSegment>,
    backing: abstract_operations::AccessReferenceBacking,
) -> Result<(), LoweringError> {
    let root = normalized_source(function, live, types, source)?;
    let carrier_type = leaf_type(types, result.structural_type, &path)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    if live
        .references
        .insert(
            (result.place, path),
            ReferenceStorage {
                root,
                carrier_type,
                referent: backing.carrier(),
                placed: Some(TargetAccessInterpretation::Captured(backing)),
            },
        )
        .is_some()
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    Ok(())
}
