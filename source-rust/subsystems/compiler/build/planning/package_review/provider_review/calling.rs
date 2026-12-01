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
    PackagePolicyCallbacks, PackagePolicyCallingOpaqueUse, PackagePolicyCallingParameter,
    PackagePolicyCallingPlan, PackagePolicyNativeParameter, PackagePolicyNativeParameterOrigin,
    PackagePolicyPhysicalCallingContract, PackagePolicyServiceMethod, PackageReviewBoundaryShape,
    PackageReviewBoundaryShapeField, PackageReviewBoundaryShapeGraph,
    PackageReviewBoundaryValuePlacement, PackageReviewOpaqueRepresentationCopyDisposition,
    PackageReviewOpaqueRepresentationMovementRole, PackageReviewOpaqueRepresentationOccurrence,
    PackageReviewOpaqueRepresentationPathElement,
};
use target::TargetProfile;

pub(in crate::planning::package_review) fn project(
    application: &BoundaryCallingApplication,
    method: &PackagePolicyServiceMethod,
    target: TargetProfile,
    opaque_selections: &[SelectedOpaqueRecord],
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
    // These associations need their authored telescope. Disclose an empty
    // inventory only when the validated application also has none.
    if !application.callback_context.binders.is_empty()
        || !application.callback_context.demands.is_empty()
        || !signature.callback_binding_rows.is_empty()
        || !signature.callback_layout_rows.is_empty()
        || !application
            .plan
            .plan()
            .call
            .callback_materializations
            .is_empty()
    {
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
    let native_parameters = projection
        .parameters()
        .map(|parameter| {
            let (
                BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal },
                BoundaryNativeParameterShape::Semantic(shape_root),
            ) = (parameter.origin, parameter.shape)
            else {
                return Err(unavailable(
                    "the reviewed native parameter's authored origin",
                ));
            };
            let formal = semantic_parameters
                .get(formal_ordinal as usize)
                .filter(|formal| formal.shape_root == shape_root)
                .ok_or_else(|| unavailable("the reviewed native parameter's semantic formal"))?;
            if calling_conventions::nominal_callback_native_parameter_id(
                &application.requirement_identity,
                &formal.name,
            ) != parameter.identity
            {
                return Err(unavailable(
                    "the reviewed native parameter's exact authored name",
                ));
            }
            Ok(PackagePolicyNativeParameter {
                name: formal.name.clone(),
                origin: PackagePolicyNativeParameterOrigin::SemanticFormal {
                    formal_ordinal,
                    shape_root,
                },
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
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
        callbacks: PackagePolicyCallbacks::default(),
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
    let mut grouped = std::collections::BTreeMap::<
        _,
        (
            &SelectedOpaqueRecord,
            Vec<PackageReviewOpaqueRepresentationOccurrence>,
        ),
    >::new();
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
        let entry = grouped
            .entry(&record.selection.opaque)
            .or_insert_with(|| (record, Vec::new()));
        if entry.0.selected_application_commitment != record.selected_application_commitment {
            return Err(unavailable(
                "one selected opaque representation per opaque declaration",
            ));
        }
        let mut occurrences = Vec::new();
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
            let mut path = Vec::new();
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
                &mut occurrences,
            )?;
        }
        if let Some(result_root) = shape_graph.result {
            let placement = physical
                .result
                .as_ref()
                .ok_or_else(|| unavailable("calling opaque result placement"))?;
            let mut path = Vec::new();
            collect_opaque_occurrences(
                shape_graph,
                result_root,
                opaque_app.shape_root,
                PackageReviewOpaqueRepresentationMovementRole::Result,
                placement,
                &mut path,
                &mut occurrences,
            )?;
        }
        if occurrences.is_empty() {
            return Err(unavailable(
                "the calling application's opaque representation shape occurrence",
            ));
        }
        entry.1.extend(occurrences);
    }
    let mut uses = Vec::with_capacity(grouped.len());
    for (_, (record, mut occurrences)) in grouped {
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
