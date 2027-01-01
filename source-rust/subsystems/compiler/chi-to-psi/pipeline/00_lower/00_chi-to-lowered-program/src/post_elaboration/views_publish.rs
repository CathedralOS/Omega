// Publishes access-view storage, plans, lifecycles, and inputs onto `TerminalModule`.

use crate::StorageShape;
use crate::body::Signature;
use crate::read::access_views::publication;
use chi_internal::handoff::{DetachedSideTableContext, PreExtractedViews};
use semantic_vocabulary::MachineId;
use terminal_check_tables::Checked;

pub(super) fn publish(
    detached: &DetachedSideTableContext,
    pre: &PreExtractedViews,
    entry: MachineId,
    signatures: &arena::IdTable<MachineId, Signature>,
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    if detached.views.is_empty() && detached.access_lifecycles.is_empty() {
        return Ok(());
    }
    if !detached.views.is_empty() {
        publication::publish_access_view_storage(&detached.views, entry, module)?;
        publication::publish_access_view_plans(&detached.views, module);
    }
    publish_access_lifecycles(detached, pre, entry, module)?;
    publication::publish_access_view_inputs(
        signatures,
        |machine, position| {
            let (name, is_const, is_mutable) =
                pre.machine_parameters.get(machine)?.get(position)?;
            Some((name.to_string(), *is_const, *is_mutable))
        },
        entry,
        module,
    )
}

fn boundary_reachable_from_entry(
    module: &terminal_psi::TerminalModule,
    entry: MachineId,
    target: semantic_vocabulary::BoundaryMachineId,
) -> bool {
    let mut visited = Vec::new();
    let mut pending = vec![entry];
    while let Some(machine_id) = pending.pop() {
        if visited.contains(&machine_id) {
            continue;
        }
        visited.push(machine_id);
        let Some(machine) = module.machine(machine_id) else {
            continue;
        };
        if machine
            .boundary_invocations()
            .any(|call| call.boundary == target)
        {
            return true;
        }
        for call in machine.module_invocations() {
            pending.push(call.inputs.callee);
        }
    }
    false
}

fn publish_access_lifecycles(
    detached: &DetachedSideTableContext,
    pre: &PreExtractedViews,
    entry: MachineId,
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    use terminal_psi::{
        StructuralPathQualification, StructuralPathSegment, StructuralTypeShape,
        TerminalAccessLifecycleExecution, TerminalAccessLifecycleOperation,
        TerminalAccessLifecyclePlan, TerminalAccessOwner, TerminalAccessProfileRequirement,
        TerminalAccessStorage,
    };

    if detached.access_lifecycles.is_empty() {
        return Ok(());
    }
    let malformed = |detail: &'static str| crate::publication::identity(entry, detail);
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    let result = (|| -> Checked<()> {
        let mut plans = Vec::with_capacity(detached.access_lifecycles.len());
        for (lifecycle_index, lifecycle) in detached.access_lifecycles.iter().enumerate() {
            let boundary_decl = module
                .boundary_machine(lifecycle.boundary)
                .ok_or_else(|| malformed("access lifecycle boundary was not published"))?;
            let crate::read::access_views::ReadAccessLifecycleTarget::Resident {
                extent_carrier,
                schema,
            } = lifecycle.target;
            let supply_ids = match &pre.lifecycle_profile_supplies[lifecycle_index] {
                Ok(ids) => ids,
                Err(message) => return Err(malformed(message)),
            };
            let mut profile_requirements = Vec::with_capacity(supply_ids.len());
            for &supply_id in supply_ids {
                let supply_declaration = module
                    .boundary_machine(supply_id)
                    .ok_or_else(|| malformed("profile supply boundary was not published"))?;
                profile_requirements.push(TerminalAccessProfileRequirement {
                    boundary: supply_id,
                    owner: supply_declaration.owner.clone(),
                    callable: supply_declaration.identity,
                });
            }
            if lifecycle.operation != TerminalAccessLifecycleOperation::View {
                return Err(malformed(
                    "only borrowed view lifecycles are supported on backing ranges",
                ));
            }
            let matched_view = detached
                .views
                .iter()
                .find(|view| view.schema == schema || view.carrier == schema);
            let storage_parameter = boundary_decl
                .structural_parameters
                .first()
                .ok_or_else(|| malformed("access lifecycle lost its backing parameter"))?;
            let extent_record = detached
                .records
                .get(extent_carrier)
                .ok_or_else(|| malformed("access lifecycle backing carrier is absent"))?;
            let StorageShape::Record(extent_fields) = &extent_record.shape else {
                return Err(malformed("access lifecycle backing is not a record"));
            };
            let granted = if let [granted] = storage_parameter.qualifications.as_slice() {
                *granted
            } else if let Some(region_field) = extent_fields
                .iter()
                .find(|field| field.identity.as_ref() == "region")
                && let Some(region_identity) =
                    module.structural_type(extent_carrier).and_then(|decl| {
                        let StructuralTypeShape::Record { fields, .. } = &decl.shape else {
                            return None;
                        };
                        fields
                            .iter()
                            .find(|field| field.id == region_field.id)
                            .map(|field| field.identity)
                    })
            {
                let (region_domains, _) = StructuralPathQualification::select(
                    &storage_parameter.qualifications,
                    &storage_parameter.projected_qualifications,
                    &[StructuralPathSegment::Field(region_identity)],
                );
                let [granted] = region_domains.as_slice() else {
                    return Err(malformed(
                        "view lifecycle backing lost its unique Backed domain",
                    ));
                };
                *granted
            } else {
                return Err(malformed(
                    "view lifecycle backing lost its unique Backed domain",
                ));
            };
            let base = extent_fields
                .iter()
                .find(|field| field.identity.as_ref() == "base")
                .ok_or_else(|| malformed("access lifecycle extent has no base field"))?
                .id;
            let length = extent_fields
                .iter()
                .find(|field| field.identity.as_ref() == "length")
                .ok_or_else(|| malformed("access lifecycle extent has no length field"))?
                .id;
            if let Some(view) = matched_view {
                let policy_identity = identities.intern(&view.policy_identity);
                let policy_plan_machine_identity =
                    identities.intern(&view.policy_plan_machine_identity);
                let schema_identity = identities.intern(&view.schema_identity);
                plans.push(TerminalAccessLifecyclePlan {
                    boundary: lifecycle.boundary,
                    target: None,
                    operation: lifecycle.operation,
                    execution: TerminalAccessLifecycleExecution::CompilerPrimitive {
                        profile_type: Some(lifecycle.profile_carrier),
                        profile_requirements,
                    },
                    storage: TerminalAccessStorage {
                        carrier: extent_carrier,
                        owner: TerminalAccessOwner::Extent,
                        base,
                        length,
                        granted,
                    },
                    schema: view.schema,
                    image_fields: view.image_fields.clone(),
                    policy_identity,
                    policy_plan_machine_identity,
                    schema_identity,
                    placement: view.placement.clone(),
                });
            } else if lifecycle.operation == TerminalAccessLifecycleOperation::View
                && let Some(layout_row) = detached
                    .layout_storage_records
                    .iter()
                    .find(|row| row.record_id == schema)
            {
                let matching_entries = &pre.lifecycle_fixed_layouts[lifecycle_index];
                if matching_entries.is_empty() {
                    if !boundary_reachable_from_entry(module, entry, lifecycle.boundary) {
                        continue;
                    }
                    return Err(malformed(
                        "access lifecycle has no fixed layout realization",
                    ));
                }
                let schema_meta = detached.record_metadata.get(schema);
                let schema_identity_text = detached
                    .records
                    .get(schema)
                    .map(|rec| rec.identity.as_ref())
                    .unwrap_or("");
                let schema_identity = identities.intern(schema_identity_text);
                let image_fields: Vec<_> = layout_row
                    .field_pairs
                    .iter()
                    .map(|&(record_field, _)| record_field)
                    .collect();
                for layout_entry in matching_entries {
                    let mut entries = Vec::with_capacity(layout_entry.field_storages.len());
                    let mut offsets = Vec::with_capacity(layout_entry.field_storages.len());
                    for (declaration_position, field_storage) in &layout_entry.field_storages {
                        let offset = match field_storage {
                            semantic_vocabulary::AuthoredFieldStorage::Scalar {
                                byte_offset,
                                ..
                            }
                            | semantic_vocabulary::AuthoredFieldStorage::Repeated {
                                byte_offset,
                                ..
                            }
                            | semantic_vocabulary::AuthoredFieldStorage::Direct { byte_offset } => {
                                *byte_offset
                            }
                            semantic_vocabulary::AuthoredFieldStorage::Fragmented(_) => {
                                return Err(malformed(
                                    "fragmented field storage is unsupported in View lifecycle",
                                ));
                            }
                        };
                        let field_name: std::sync::Arc<str> = schema_meta
                            .and_then(|meta| meta.field_names.get(*declaration_position as usize))
                            .map(std::sync::Arc::clone)
                            .unwrap_or_else(|| format!("field_{declaration_position}").into());
                        offsets.push(offset);
                        entries.push(layout_plans::LayoutFieldEntryReport {
                            field: field_name,
                            member_identity: None,
                            placement: layout_plans::LayoutPlacementReport::At { offset },
                        });
                    }
                    let report = layout_plans::LayoutPlanReport {
                        schema_report_fingerprint: 0,
                        entries,
                        offsets: Some(offsets),
                        size: Some(layout_entry.byte_size),
                        align: layout_entry.byte_alignment,
                    };
                    let decisions = access_admission::AccessFields::inaccessible(&report)
                        .map_err(|_| malformed("fixed layout view access plan is invalid"))?;
                    let placement = access_admission::validate_placement(
                        report,
                        decisions,
                        access_vocabulary::BoundaryReach::from_services([]),
                    )
                    .map_err(|_| malformed("fixed layout view placement failed admission"))?;
                    let policy_identity = identities.intern(&layout_entry.policy_identity);
                    let policy_plan_machine_identity =
                        identities.intern(&layout_entry.plan_identity);
                    plans.push(TerminalAccessLifecyclePlan {
                        boundary: lifecycle.boundary,
                        target: Some(layout_entry.target.clone()),
                        operation: lifecycle.operation,
                        execution: TerminalAccessLifecycleExecution::CompilerPrimitive {
                            profile_type: Some(lifecycle.profile_carrier),
                            profile_requirements: profile_requirements.clone(),
                        },
                        storage: TerminalAccessStorage {
                            carrier: extent_carrier,
                            owner: TerminalAccessOwner::Extent,
                            base,
                            length,
                            granted,
                        },
                        schema,
                        image_fields: image_fields.clone(),
                        policy_identity,
                        policy_plan_machine_identity,
                        schema_identity,
                        placement,
                    });
                }
            } else {
                return Err(malformed("access lifecycle has no placed access view"));
            }
        }
        plans.sort_by(|left, right| {
            (
                left.boundary,
                left.target.as_ref().map(|target| target.target.as_ref()),
            )
                .cmp(&(
                    right.boundary,
                    right.target.as_ref().map(|target| target.target.as_ref()),
                ))
        });
        module.access.access_lifecycle_plans = plans;
        Ok(())
    })();
    module.identities = identities.build();
    result
}
