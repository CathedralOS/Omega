//! Project the calling application already validated by the target planner.
//! Review carries its exact public telescope and physical geometry as inert data.

mod physical;

use super::super::declarations::unavailable;
use super::super::representations::SelectedOpaqueRecord;
use calling_conventions::{
    BoundaryCallingApplication, BoundaryNativeParameterOrigin, BoundaryNativeParameterShape,
    BoundaryValueClass,
};
use diagnostics::Diagnostic;
use review_evidence::record::{
    PackagePolicyCallbackBinder, PackagePolicyCallbackDemand, PackagePolicyCallbackDestination,
    PackagePolicyCallbackMaterialization, PackagePolicyCallbacks, PackagePolicyCallingOpaqueUse,
    PackagePolicyCallingParameter, PackagePolicyCallingPlan, PackagePolicyMachineParameterContract,
    PackagePolicyNativeParameter, PackagePolicyNativeParameterOrigin,
    PackagePolicyPhysicalCallingContract, PackagePolicyServiceMethod,
    PackagePolicyTypeParameterKind, PackageReviewBoundaryShape, PackageReviewBoundaryShapeField,
    PackageReviewBoundaryShapeGraph, PackageReviewBoundaryValuePlacement,
    PackageReviewNativeCallbackParameter, PackageReviewNominalIdentity,
    PackageReviewOpaqueRepresentationCopyDisposition,
    PackageReviewOpaqueRepresentationMovementRole, PackageReviewOpaqueRepresentationOccurrence,
    PackageReviewOpaqueRepresentationPathElement,
};
use target::TargetProfile;

pub(in crate::planning::package_review) fn project(
    application: &BoundaryCallingApplication,
    method: &PackagePolicyServiceMethod,
    target: TargetProfile,
    opaque_selections: &[SelectedOpaqueRecord],
    native_callbacks: &[PackageReviewNativeCallbackParameter],
) -> Result<PackagePolicyCallingPlan, Vec<Diagnostic>> {
    let signature = &application.signature;
    let result_type = method.calling_result_type();
    if application.target != target.native_target()
        || application
            .recomputed_commitment()
            .map_err(|reason| unavailable(&reason))?
            != application.commitment
        || signature.parameters.len() != method.signature.parameters.len()
        || signature.result.is_some() != result_type.is_some()
    {
        return Err(unavailable(
            "the exact validated boundary calling application",
        ));
    }
    // Field-embedded callbacks need their layout catalog; whole-parameter
    // native callbacks are projected from the validated callback bindings and
    // authored native callback parameters.
    if !signature.callback_layout_rows.is_empty() {
        return Err(unavailable(
            "the calling application's complete callback custody",
        ));
    }
    let semantic_parameters = method
        .signature
        .parameters
        .iter()
        .zip(&signature.parameters)
        .map(|(parameter, &shape_root)| PackagePolicyCallingParameter {
            name: parameter.name.clone(),
            value_type: parameter.type_identity.clone(),
            is_mutable: parameter.is_mutable,
            is_const: parameter.is_const,
            shape_root,
        })
        .collect::<Vec<_>>();
    let projection = application
        .call_projection()
        .map_err(|reason| unavailable(&reason))?;
    let binding_rows = signature
        .callback_bindings
        .span(signature.callback_binding_rows)
        .ok_or_else(|| unavailable("the calling application's callback binding storage"))?;
    let mut binder_entries = Vec::with_capacity(binding_rows.len());
    for row in binding_rows {
        let mut machine_index = 0u32;
        let mut matched = None;
        for (static_ordinal, static_param) in method.signature.static_parameters.iter().enumerate()
        {
            let PackagePolicyTypeParameterKind::Machine(contract) = &static_param.kind else {
                continue;
            };
            if machine_index == row.static_machine_ordinal {
                let PackagePolicyMachineParameterContract::Nominal {
                    requirement_identity,
                    ..
                } = contract
                else {
                    return Err(unavailable(
                        "the calling application's named callback binder contract",
                    ));
                };
                matched = Some((
                    u32::try_from(static_ordinal)
                        .map_err(|_| unavailable("callback binder ordinal overflow"))?,
                    requirement_identity.clone(),
                ));
                break;
            }
            machine_index = machine_index
                .checked_add(1)
                .ok_or_else(|| unavailable("callback machine ordinal overflow"))?;
        }
        let (static_parameter_ordinal, requirement) = matched
            .ok_or_else(|| unavailable("the calling application's callback binder telescope"))?;
        let binder_name = native_callbacks
            .iter()
            .find(|callback| {
                projection.parameters().any(|param| {
                    param.native_ordinal == callback.native_ordinal
                        && matches!(
                            param.origin,
                            BoundaryNativeParameterOrigin::PrivateCallback { binder, .. }
                                if binder == row.binder
                        )
                })
            })
            .map(|callback| callback.binder.as_str())
            .ok_or_else(|| unavailable("the calling application's callback binder name"))?;
        let parameter = PackageReviewNominalIdentity {
            owner: method.requirement.owner,
            path: format!("{}::{binder_name}", method.requirement.path()),
        };
        binder_entries.push((
            row.binder,
            row.requirement,
            PackagePolicyCallbackBinder {
                parameter,
                static_parameter_ordinal,
                static_machine_ordinal: row.static_machine_ordinal,
                requirement,
            },
        ));
    }
    binder_entries.sort_by_key(|(_, _, binder)| binder.static_machine_ordinal);
    let mut binder_indices = Vec::with_capacity(binder_entries.len());
    let mut requirement_identities = Vec::with_capacity(binder_entries.len());
    let mut binders = Vec::with_capacity(binder_entries.len());
    for (index, (binder_id, req_id, binder)) in binder_entries.into_iter().enumerate() {
        let index =
            u32::try_from(index).map_err(|_| unavailable("callback binder index overflow"))?;
        binder_indices.push((binder_id, index));
        requirement_identities.push((req_id, binder.requirement.clone()));
        binders.push(binder);
    }
    sort_keep_last_by_key(&mut binder_indices);
    sort_keep_last_by_key(&mut requirement_identities);
    let mut parameter_ordinals = Vec::new();
    let native_parameters = projection
        .parameters()
        .enumerate()
        .map(|(ordinal, parameter)| {
            let ordinal = u32::try_from(ordinal)
                .map_err(|_| unavailable("native parameter ordinal overflow"))?;
            parameter_ordinals.push((parameter.identity, ordinal));
            match (parameter.origin, parameter.shape) {
                (
                    BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal },
                    BoundaryNativeParameterShape::Semantic(shape_root),
                ) => {
                    let formal = semantic_parameters
                        .get(formal_ordinal as usize)
                        .filter(|formal| formal.shape_root == shape_root)
                        .ok_or_else(|| {
                            unavailable("the reviewed native parameter's semantic formal")
                        })?;
                    if calling_conventions::nominal_callback_native_parameter_id(
                        &application.requirement_identity,
                        &formal.name,
                    ) != parameter.identity
                    {
                        return Err(unavailable("the reviewed native parameter's declared name"));
                    }
                    Ok(PackagePolicyNativeParameter {
                        name: formal.name.clone(),
                        origin: PackagePolicyNativeParameterOrigin::SemanticFormal {
                            formal_ordinal,
                            shape_root,
                        },
                    })
                }
                (
                    BoundaryNativeParameterOrigin::PrivateCallback {
                        binder,
                        requirement,
                    },
                    BoundaryNativeParameterShape::TargetFunctionPointer {
                        byte_size,
                        alignment,
                    },
                ) => {
                    let binder_index =
                        lookup_sorted_by_key(&binder_indices, &binder, |&(id, _)| id)
                            .map(|slot| binder_indices[slot].1)
                            .map_err(|_| {
                                unavailable("the reviewed native callback's static binder")
                            })?;
                    if lookup_sorted_by_key(&requirement_identities, &requirement, |&(id, _)| id)
                        .is_err()
                    {
                        return Err(unavailable(
                            "the reviewed native callback's inbound requirement",
                        ));
                    }
                    let callback = native_callbacks
                        .iter()
                        .find(|cb| cb.native_ordinal == parameter.native_ordinal)
                        .ok_or_else(|| {
                            unavailable("the reviewed native callback's declared parameter")
                        })?;
                    if calling_conventions::nominal_callback_native_parameter_id(
                        &application.requirement_identity,
                        &callback.name,
                    ) != parameter.identity
                    {
                        return Err(unavailable("the reviewed native callback's declared name"));
                    }
                    Ok(PackagePolicyNativeParameter {
                        name: callback.name.clone(),
                        origin: PackagePolicyNativeParameterOrigin::PrivateCallback {
                            binder_index,
                            byte_size,
                            alignment,
                        },
                    })
                }
                _ => Err(unavailable("the reviewed native parameter's source origin")),
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    sort_keep_last_by_key(&mut parameter_ordinals);
    let mut demands = Vec::with_capacity(application.callback_context.demands.len());
    for demand in &application.callback_context.demands {
        let calling_conventions::NativePlace::Parameter(param_id) = demand.destination else {
            return Err(unavailable(
                "the calling application's complete callback custody",
            ));
        };
        let native_ordinal = lookup_sorted_by_key(&parameter_ordinals, &param_id, |&(id, _)| id)
            .map(|slot| parameter_ordinals[slot].1)
            .map_err(|_| unavailable("the callback demand's native parameter"))?;
        let requirement =
            lookup_sorted_by_key(&requirement_identities, &demand.requirement, |&(id, _)| id)
                .map(|slot| requirement_identities[slot].1.clone())
                .map_err(|_| unavailable("the callback demand's inbound requirement"))?;
        demands.push(PackagePolicyCallbackDemand {
            destination: PackagePolicyCallbackDestination::Parameter { native_ordinal },
            requirement,
        });
    }
    demands.sort();
    let mut materializations =
        Vec::with_capacity(application.plan.plan().call.callback_materializations.len());
    for row in &application.plan.plan().call.callback_materializations {
        let calling_conventions::NativePlace::Parameter(param_id) = row.destination else {
            return Err(unavailable(
                "the calling application's complete callback custody",
            ));
        };
        let native_ordinal = lookup_sorted_by_key(&parameter_ordinals, &param_id, |&(id, _)| id)
            .map(|slot| parameter_ordinals[slot].1)
            .map_err(|_| unavailable("the callback materialization's native parameter"))?;
        let binder_index = lookup_sorted_by_key(&binder_indices, &row.binder, |&(id, _)| id)
            .map(|slot| binder_indices[slot].1)
            .map_err(|_| unavailable("the callback materialization's static binder"))?;
        materializations.push(PackagePolicyCallbackMaterialization {
            binder_index,
            destination: PackagePolicyCallbackDestination::Parameter { native_ordinal },
        });
    }
    materializations.sort();
    let callbacks = PackagePolicyCallbacks::whole_parameter(binders, demands, materializations);
    let shape_graph = PackageReviewBoundaryShapeGraph {
        shapes: signature
            .shapes
            .iter()
            .map(|shape| PackageReviewBoundaryShape {
                class: shape.class(),
                byte_size: shape.byte_size(),
                alignment: shape.alignment(),
            })
            .collect(),
        fields: signature
            .fields
            .iter()
            .map(|field| PackageReviewBoundaryShapeField {
                shape: field.shape(),
                byte_offset: field.byte_offset(),
            })
            .collect(),
        parameters: signature.parameters.clone(),
        result: signature.result,
    };
    let physical = physical::project(&application.plan);
    let opaque_uses = project_opaque_uses(
        application,
        &shape_graph,
        &native_parameters,
        &physical,
        opaque_selections,
    )?;
    Ok(PackagePolicyCallingPlan {
        abi: application.abi.clone(),
        boundary_trait: method.requirement_owner.clone(),
        boundary_arguments: method.signature.schema_arguments.clone(),
        boundary_lifetime_parameter_count: method.signature.schema_lifetime_parameter_count,
        boundary_lifetime_arguments: method.signature.schema_lifetime_arguments.clone(),
        application_lifetime_parameter_count: method.signature.application_lifetime_parameter_count,
        requirement: method.requirement.clone(),
        requirement_trait: method.requirement_owner.clone(),
        requirement_arguments: method.signature.requirement_arguments.clone(),
        requirement_lifetime_arguments: method.signature.requirement_lifetime_arguments.clone(),
        requirement_lifetime_parameter_count: method.signature.requirement_lifetime_parameter_count,
        static_parameters: method.signature.static_parameters.clone(),
        target: super::super::policy::representation_target(target)?,
        shape_graph,
        semantic_parameters,
        semantic_result: result_type.cloned(),
        dispatch_only_formal: application.dispatch_only_formal,
        native_parameters,
        callbacks,
        opaque_uses,
        physical,
    })
}

fn project_opaque_uses(
    application: &BoundaryCallingApplication,
    shape_graph: &PackageReviewBoundaryShapeGraph,
    native_parameters: &[PackagePolicyNativeParameter],
    physical: &PackagePolicyPhysicalCallingContract,
    opaque_selections: &[SelectedOpaqueRecord],
) -> Result<Vec<PackagePolicyCallingOpaqueUse>, Vec<Diagnostic>> {
    if application.opaque_applications.is_empty() {
        return Ok(Vec::new());
    }
    let mut grouped: Vec<(
        &review_evidence::record::PackageReviewNominalIdentity,
        &SelectedOpaqueRecord,
        Vec<PackageReviewOpaqueRepresentationOccurrence>,
    )> = Vec::new();
    for opaque_app in &application.opaque_applications {
        let mut matches = opaque_selections.iter().filter(|record| {
            record.selected_application_commitment == opaque_app.selected_application_commitment
                && record.conformance_application_commitment
                    == opaque_app.conformance_application_commitment
                && record.report_fingerprint == opaque_app.application_report_fingerprint
                && record.schema_version == opaque_app.representation_schema_version
                && matches!(
                    record.selection.copy_disposition,
                    PackageReviewOpaqueRepresentationCopyDisposition::CheckedSemanticCopy
                ) == opaque_app.checked_semantic_copy
        });
        let (Some(record), None) = (matches.next(), matches.next()) else {
            return Err(unavailable(
                "the calling application's exact selected opaque representation",
            ));
        };
        let slot = match lookup_sorted_tail_first_by(&grouped, |entry| {
            entry.0.cmp(&record.selection.opaque)
        }) {
            Ok(slot) => slot,
            Err(slot) if slot == grouped.len() => {
                grouped.push((&record.selection.opaque, record, Vec::new()));
                slot
            }
            Err(slot) => {
                grouped.insert(slot, (&record.selection.opaque, record, Vec::new()));
                slot
            }
        };
        if grouped[slot].1.selected_application_commitment != record.selected_application_commitment
        {
            return Err(unavailable(
                "one selected opaque representation per opaque declaration",
            ));
        }
        let group_occurrences = &mut grouped[slot].2;
        let initial_occurrence_count = group_occurrences.len();
        let mut path = Vec::new();
        for (native_ordinal, native) in native_parameters.iter().enumerate() {
            let PackagePolicyNativeParameterOrigin::SemanticFormal {
                formal_ordinal,
                shape_root,
            } = native.origin
            else {
                continue;
            };
            let native_ordinal_u32 = u32::try_from(native_ordinal)
                .map_err(|_| unavailable("calling native parameter ordinal"))?;
            let placement = physical
                .parameters
                .get(native_ordinal)
                .ok_or_else(|| unavailable("calling opaque parameter placement"))?;
            path.clear();
            collect_opaque_occurrences(
                shape_graph,
                shape_root,
                opaque_app.shape_root,
                PackageReviewOpaqueRepresentationMovementRole::Parameter {
                    formal_ordinal,
                    native_ordinal: native_ordinal_u32,
                },
                placement,
                &mut path,
                group_occurrences,
            )?;
        }
        if let Some(result_root) = shape_graph.result {
            let placement = physical
                .result
                .as_ref()
                .ok_or_else(|| unavailable("calling opaque result placement"))?;
            path.clear();
            collect_opaque_occurrences(
                shape_graph,
                result_root,
                opaque_app.shape_root,
                PackageReviewOpaqueRepresentationMovementRole::Result,
                placement,
                &mut path,
                group_occurrences,
            )?;
        }
        if group_occurrences.len() == initial_occurrence_count {
            return Err(unavailable(
                "the calling application's opaque representation shape occurrence",
            ));
        }
    }
    let mut uses = Vec::with_capacity(grouped.len());
    for (_, record, mut occurrences) in grouped {
        occurrences.sort();
        occurrences.dedup();
        let selection = &record.selection;
        uses.push(PackagePolicyCallingOpaqueUse {
            opaque: selection.opaque.clone(),
            carrier: selection.carrier.clone(),
            selection_owner: selection.selection_owner,
            application: selection.application.clone(),
            origin: selection.origin,
            lifecycle: selection.lifecycle,
            copy_disposition: selection.copy_disposition,
            occurrences,
        });
    }
    uses.sort();
    Ok(uses)
}

fn collect_opaque_occurrences(
    graph: &PackageReviewBoundaryShapeGraph,
    current: u16,
    target_shape: u16,
    role: PackageReviewOpaqueRepresentationMovementRole,
    placement: &PackageReviewBoundaryValuePlacement,
    path: &mut Vec<PackageReviewOpaqueRepresentationPathElement>,
    out: &mut Vec<PackageReviewOpaqueRepresentationOccurrence>,
) -> Result<(), Vec<Diagnostic>> {
    if current == target_shape {
        out.push(PackageReviewOpaqueRepresentationOccurrence {
            carrier_shape_root: target_shape,
            role,
            path: path.clone(),
            placement: placement.clone(),
        });
        return Ok(());
    }
    let shape = graph
        .shapes
        .get(usize::from(current))
        .ok_or_else(|| unavailable("calling shape graph node"))?;
    match shape.class {
        BoundaryValueClass::FixedArray { element, .. } => {
            path.push(PackageReviewOpaqueRepresentationPathElement::FixedArrayElement);
            collect_opaque_occurrences(graph, element, target_shape, role, placement, path, out)?;
            path.pop();
        }
        BoundaryValueClass::Record {
            first_field,
            field_count,
        } => {
            let fields = graph
                .fields
                .get(usize::from(first_field)..usize::from(first_field) + usize::from(field_count))
                .ok_or_else(|| unavailable("calling shape graph record fields"))?;
            for (ordinal, field) in fields.iter().enumerate() {
                let ordinal = u16::try_from(ordinal)
                    .map_err(|_| unavailable("calling shape graph record field ordinal"))?;
                path.push(PackageReviewOpaqueRepresentationPathElement::RecordField { ordinal });
                collect_opaque_occurrences(
                    graph,
                    field.shape,
                    target_shape,
                    role,
                    placement,
                    path,
                    out,
                )?;
                path.pop();
            }
        }
        BoundaryValueClass::Integer | BoundaryValueClass::Float | BoundaryValueClass::Reference => {
        }
    }
    Ok(())
}

fn sort_keep_last_by_key<K: Ord, V>(entries: &mut Vec<(K, V)>) {
    if entries.len() <= 1 {
        return;
    }
    entries.sort_by(|left, right| left.0.cmp(&right.0));
    let mut write_index = 0usize;
    let total = entries.len();
    for read_index in 0..total {
        if read_index + 1 == total || entries[read_index].0 != entries[read_index + 1].0 {
            if write_index != read_index {
                entries.swap(write_index, read_index);
            }
            write_index += 1;
        }
    }
    entries.truncate(write_index);
}

fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match key(first).cmp(target) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match key(&slice[last_index]).cmp(target) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by_key(target, key) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

fn lookup_sorted_tail_first_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(last) = slice.last() else {
        return Err(0);
    };
    let last_index = slice.len() - 1;
    match compare(last) {
        std::cmp::Ordering::Less => return Err(slice.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match compare(&slice[0]) {
        std::cmp::Ordering::Greater => Err(0),
        std::cmp::Ordering::Equal => Ok(0),
        std::cmp::Ordering::Less => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by(compare) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::sort_keep_last_by_key;

    #[test]
    fn sort_keep_last_by_key_sorts_and_retains_final_value_per_key() {
        let mut entries = vec![(3u32, "a"), (1, "x"), (3, "b"), (2, "m"), (1, "y")];
        sort_keep_last_by_key(&mut entries);
        assert_eq!(entries, vec![(1, "y"), (2, "m"), (3, "b")]);
    }
}
