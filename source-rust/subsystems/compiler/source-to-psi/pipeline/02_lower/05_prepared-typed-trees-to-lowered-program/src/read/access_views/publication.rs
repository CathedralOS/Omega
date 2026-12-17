use super::*;

fn structural_type_index(
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<usize> {
    if let Some(probe) = usize::try_from(id.get())
        .ok()
        .and_then(|raw| raw.checked_sub(1))
        && structural_types
            .get(probe)
            .is_some_and(|decl| decl.id == id)
    {
        return Some(probe);
    }
    structural_types.iter().position(|decl| decl.id == id)
}

/// Patch `StructuralRecordStorage::AccessView` / `Accessor` and field direct byte offsets
/// onto `module.types.structural_types`.
pub(crate) fn publish_access_view_storage(
    access_views: &[ReadAccessView],
    diagnostic: MachineId,
    module: &mut TerminalModule,
) -> Checked<()> {
    if access_views.is_empty() {
        return Ok(());
    }
    let malformed = |detail| foreign(diagnostic, detail);
    for view in access_views {
        let layout_size = view
            .placement
            .layout()
            .size
            .ok_or_else(|| malformed("access view placement lost its fixed byte size"))?;
        let layout_align = view.placement.layout().align;
        let carrier_index = structural_type_index(&module.types.structural_types, view.carrier)
            .ok_or_else(|| malformed("access view carrier is absent from structural types"))?;
        let carrier_decl = &mut module.types.structural_types[carrier_index];
        let StructuralTypeShape::Record { fields, storage } = &mut carrier_decl.shape else {
            return Err(malformed("access view carrier is not a record"));
        };
        *storage = StructuralRecordStorage::AccessView(AuthoredRecordStorage {
            byte_size: layout_size,
            byte_alignment: layout_align,
        });
        if fields.len() > 16 && view.fields.len() > 2 {
            const EMPTY_SLOT: u32 = u32::MAX;
            let capacity = fields.len().saturating_mul(2).max(32).next_power_of_two();
            let mask = capacity - 1;
            let mut field_slots: Vec<u32> = vec![EMPTY_SLOT; capacity];
            let hasher = arena::BuildIndexHasher;
            for (field_index, row) in fields.iter().enumerate() {
                use std::hash::BuildHasher;
                let field_slot =
                    u32::try_from(field_index).expect("access view field table exceeded u32 limit");
                assert!(
                    field_slot != EMPTY_SLOT,
                    "access view field table exceeded u32 limit"
                );
                let mut slot_position = (hasher.hash_one(row.id) as usize) & mask;
                loop {
                    let existing_slot = field_slots[slot_position];
                    if existing_slot == EMPTY_SLOT {
                        field_slots[slot_position] = field_slot;
                        break;
                    }
                    if fields[existing_slot as usize].id == row.id {
                        break;
                    }
                    slot_position = (slot_position + 1) & mask;
                }
            }
            for field in &view.fields {
                use std::hash::BuildHasher;
                let mut slot_position = (hasher.hash_one(field.view_field_id) as usize) & mask;
                let mut found_index = None;
                loop {
                    let field_slot = field_slots[slot_position];
                    if field_slot == EMPTY_SLOT {
                        break;
                    }
                    let field_index = field_slot as usize;
                    if fields[field_index].id == field.view_field_id {
                        found_index = Some(field_index);
                        break;
                    }
                    slot_position = (slot_position + 1) & mask;
                }
                let field_index = found_index
                    .ok_or_else(|| malformed("access view field is absent from carrier"))?;
                fields[field_index].storage = Some(AuthoredFieldStorage::Direct {
                    byte_offset: field.byte_offset,
                });
            }
        } else {
            for field in &view.fields {
                let target = fields
                    .iter_mut()
                    .find(|row| row.id == field.view_field_id)
                    .ok_or_else(|| malformed("access view field is absent from carrier"))?;
                target.storage = Some(AuthoredFieldStorage::Direct {
                    byte_offset: field.byte_offset,
                });
            }
        }
        for field in &view.fields {
            let accessor_index =
                structural_type_index(&module.types.structural_types, field.accessor_leaf)
                    .ok_or_else(|| malformed("accessor leaf is absent from structural types"))?;
            let accessor_decl = &mut module.types.structural_types[accessor_index];
            let StructuralTypeShape::Record { storage, .. } = &mut accessor_decl.shape else {
                return Err(malformed("accessor leaf is not a record"));
            };
            *storage = StructuralRecordStorage::Accessor(AuthoredRecordStorage {
                byte_size: field.leaf_byte_size,
                byte_alignment: 1,
            });
        }
    }
    Ok(())
}

/// Publish `TerminalAccessViewPlan` rows onto `module` before machine declarations
/// derive static-reach operational contracts.
pub(crate) fn publish_access_view_plans(
    access_views: &[ReadAccessView],
    module: &mut TerminalModule,
) {
    if access_views.is_empty() {
        return;
    }
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    for view in access_views {
        let policy_identity = identities.intern(&view.policy_identity);
        let policy_plan_machine_identity = identities.intern(&view.policy_plan_machine_identity);
        let schema_identity = identities.intern(&view.schema_identity);
        let view_identity = identities.intern(&view.view_identity);
        let mut fields = Vec::with_capacity(view.fields.len());
        for field in &view.fields {
            let schema_field = identities.intern(&field.schema_field_identity);
            let view_field = identities.intern(&field.view_field_identity);
            fields.push(TerminalAccessFieldPlan {
                access_slot: field.access_slot,
                schema_field,
                view_field,
                accessor: field.accessor,
                operations: field.operations.clone(),
            });
        }
        module
            .access
            .access_view_plans
            .push(TerminalAccessViewPlan {
                carrier: view.carrier,
                schema: view.schema,
                view_identity,
                policy_identity,
                policy_plan_machine_identity,
                schema_identity,
                placement: view.placement.clone(),
                fields,
            });
    }
    module.identities = identities.build();
}

/// Publish sorted `TerminalAccessViewInput` rows onto `module` after machine declarations
/// are attached.
pub(crate) fn publish_access_view_inputs(
    signatures: &arena::IdTable<MachineId, Signature>,
    lookup: impl Fn(MachineId, usize) -> Option<(String, bool, bool)>,
    diagnostic: MachineId,
    module: &mut TerminalModule,
) -> Checked<()> {
    if module.access.access_view_plans.is_empty() {
        return Ok(());
    }
    let malformed = |detail| foreign(diagnostic, detail);
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    let result = (|| {
        // Collect TerminalAccessViewInput rows for every machine formal borrowing an AccessView.
        let mut inputs = Vec::new();
        for machine in &module.machines {
            let Some(declaration) = &machine.declaration else {
                continue;
            };
            if !machine.structural_parameters.iter().any(|parameter| {
                parameter.access != StructuralAccess::Owned
                    && module
                        .access
                        .access_view_plans
                        .iter()
                        .any(|plan| plan.carrier == parameter.structural_type)
            }) {
                continue;
            }
            // Map runtime structural parameter position back to source formal position.
            let sig_borrowed: Vec<_> = signatures
                .get(machine.id)
                .map(|sig| {
                    sig.parameters
                        .iter()
                        .enumerate()
                        .filter(|(pos, ty)| {
                            !sig.erased.contains(pos)
                                && (matches!(ty, ValueType::Record(..))
                                    || sig.borrowed.iter().any(|b| b.position == *pos))
                        })
                        .map(|(pos, _)| pos)
                        .collect()
                })
                .unwrap_or_default();

            for (runtime_position, parameter) in machine.structural_parameters.iter().enumerate() {
                if parameter.access == StructuralAccess::Owned {
                    continue;
                }
                let Some(plan) = module
                    .access
                    .access_view_plans
                    .iter()
                    .find(|plan| plan.carrier == parameter.structural_type)
                else {
                    continue;
                };
                let carrier_index = structural_type_index(
                    &module.types.structural_types,
                    parameter.structural_type,
                )
                .ok_or_else(|| malformed("access view input carrier is missing"))?;
                let carrier_decl = &module.types.structural_types[carrier_index];
                let source_pos = sig_borrowed
                    .get(runtime_position)
                    .copied()
                    .unwrap_or(runtime_position);
                let (source_param_text, binding_is_const, binding_is_mutable) =
                    lookup(machine.id, source_pos)
                        .unwrap_or_else(|| (format!("param#{source_pos}"), false, false));
                let source_parameter_identity = identities.intern(&source_param_text);
                inputs.push(TerminalAccessViewInput {
                    machine: machine.id,
                    position: u32::try_from(source_pos)
                        .map_err(|_| malformed("access view input position overflow"))?,
                    runtime_position: u32::try_from(runtime_position)
                        .map_err(|_| malformed("access view runtime position overflow"))?,
                    carrier_identity: carrier_decl.identity,
                    source_machine_identity: declaration.machine.identity(),
                    source_state_identity: declaration.state.identity(),
                    source_parameter_identity,
                    access: parameter.access,
                    binding_is_const,
                    binding_is_mutable,
                    view_identity: plan.view_identity,
                    policy_identity: plan.policy_identity,
                    policy_plan_machine_identity: plan.policy_plan_machine_identity,
                    schema_identity: plan.schema_identity,
                    placement_report_fingerprint: plan
                        .placement
                        .identity()
                        .compatibility_fingerprint(),
                    placement_commitment: plan.placement.content_interpretation().commitment(),
                });
            }
        }
        if inputs.len() > 1 {
            inputs.sort_unstable_by_key(|row| (row.machine, row.runtime_position));
        }
        module.access.access_view_inputs = inputs;
        Ok(())
    })();
    module.identities = identities.build();
    result
}

fn run_record_field_ids(
    module: &TerminalModule,
    run_carrier: StructuralTypeId,
    extent_carrier: StructuralTypeId,
) -> Option<(StructuralFieldId, StructuralFieldId)> {
    let StructuralTypeShape::Record { fields, .. } = &module.structural_type(run_carrier)?.shape
    else {
        return None;
    };
    let storage = fields.iter().find(|field| {
        !field.relevance.is_erased() && field.field_type.as_structural() == Some(extent_carrier)
    })?;
    let count = fields.iter().find(|field| {
        !field.relevance.is_erased()
            && field
                .field_type
                .scalar_type()
                .and_then(|scalar| scalar.as_integer())
                .is_some_and(|integer| {
                    !integer.is_address()
                        && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && integer.bits() == Some(64)
                })
    })?;
    Some((storage.id, count.id))
}

fn run_record_field_identities(
    module: &TerminalModule,
    run_carrier: StructuralTypeId,
    extent_carrier: StructuralTypeId,
) -> Option<(
    terminal_psi::TerminalIdentityIndex,
    terminal_psi::TerminalIdentityIndex,
)> {
    let StructuralTypeShape::Record { fields, .. } = &module.structural_type(run_carrier)?.shape
    else {
        return None;
    };
    let storage = fields.iter().find(|field| {
        !field.relevance.is_erased() && field.field_type.as_structural() == Some(extent_carrier)
    })?;
    let count = fields.iter().find(|field| {
        !field.relevance.is_erased()
            && field
                .field_type
                .scalar_type()
                .and_then(|scalar| scalar.as_integer())
                .is_some_and(|integer| {
                    !integer.is_address()
                        && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && integer.bits() == Some(64)
                })
    })?;
    Some((storage.identity, count.identity))
}

fn classify_run_init_domains(
    module: &TerminalModule,
    run_carrier: StructuralTypeId,
    domains: &[semantic_vocabulary::StructuralDomainId],
) -> Option<(
    semantic_vocabulary::StructuralDomainId,
    semantic_vocabulary::StructuralDomainId,
)> {
    let [first, second] = domains else {
        return None;
    };
    let is_singleton = |id: semantic_vocabulary::StructuralDomainId| {
        module
            .types
            .structural_domains
            .iter()
            .find(|domain| domain.id == id && domain.carrier == run_carrier)
            .is_some_and(|domain| {
                domain.establishment_routes.is_none() && domain.predicate.is_some()
            })
    };
    match (is_singleton(*first), is_singleton(*second)) {
        (false, true) => Some((*first, *second)),
        (true, false) => Some((*second, *first)),
        _ => None,
    }
}

pub(super) enum NativeRunError {
    Unsupported(&'static str),
    Malformed(&'static str),
}

pub(super) fn build_native_run_placements(
    module: &TerminalModule,
    identities: &terminal_psi::TerminalIdentityTableBuilder,
    schema: StructuralTypeId,
) -> Result<
    Vec<(
        Option<terminal_psi::TargetLayoutInput>,
        Vec<StructuralFieldId>,
        ValidatedPlacement,
    )>,
    NativeRunError,
> {
    match build_native_run_placement_for_target(module, identities, schema, None) {
        Ok((image_fields, placement)) => Ok(vec![(None, image_fields, placement)]),
        Err(NativeAccessError::NeedsTarget) => {
            const HOSTED_TARGETS: [&str; 7] = [
                "linux_arm64",
                "linux_x86_64",
                "macos_arm64",
                "macos_x86_64",
                "uefi_x86_64",
                "windows_arm64",
                "windows_x86_64",
            ];
            let mut results = Vec::with_capacity(HOSTED_TARGETS.len());
            for target_name in HOSTED_TARGETS {
                let input = terminal_psi::TargetLayoutInput {
                    target: target_name.to_owned(),
                    pointer_size: 8,
                    pointer_alignment: 8,
                    case_tag_size: 4,
                    case_tag_alignment: 4,
                    little_endian: true,
                };
                let (image_fields, placement) =
                    build_native_run_placement_for_target(module, identities, schema, Some(&input))
                        .map_err(|error| match error {
                            NativeAccessError::Unsupported(detail) => {
                                NativeRunError::Unsupported(detail)
                            }
                            NativeAccessError::Malformed(detail) => {
                                NativeRunError::Malformed(detail)
                            }
                            NativeAccessError::NeedsTarget => NativeRunError::Malformed(
                                "run placement could not derive target layout",
                            ),
                        })?;
                results.push((Some(input), image_fields, placement));
            }
            Ok(results)
        }
        Err(NativeAccessError::Unsupported(detail)) => Err(NativeRunError::Unsupported(detail)),
        Err(NativeAccessError::Malformed(detail)) => Err(NativeRunError::Malformed(detail)),
    }
}

enum NativeAccessError {
    NeedsTarget,
    Unsupported(&'static str),
    Malformed(&'static str),
}

fn build_native_run_placement_for_target(
    module: &TerminalModule,
    identities: &terminal_psi::TerminalIdentityTableBuilder,
    schema: StructuralTypeId,
    target_input: Option<&terminal_psi::TargetLayoutInput>,
) -> Result<(Vec<StructuralFieldId>, ValidatedPlacement), NativeAccessError> {
    use layout_plans::{LayoutFieldEntryReport, LayoutPlacementReport, LayoutPlanReport};

    let carriers = target_input
        .map(|target| {
            let descriptor_byte_size =
                target
                    .pointer_size
                    .checked_mul(2)
                    .ok_or(NativeAccessError::Malformed(
                        "run placement target carrier geometry overflowed",
                    ))?;
            Ok(semantic_vocabulary::TargetCarrierLayout {
                pointer_byte_size: target.pointer_size,
                pointer_byte_alignment: target.pointer_alignment,
                descriptor_byte_size,
                descriptor_byte_alignment: target.pointer_alignment,
                case_tag_byte_size: target.case_tag_size,
                case_tag_byte_alignment: target.case_tag_alignment,
            })
        })
        .transpose()?;
    let mut geometry = terminal_semantics::ReferenceStorageGeometry::new(
        module.types.structural_types.iter(),
        |application| {
            Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
                application,
            ))
        },
    )
    .with_target_carriers(carriers);
    let map_geometry_error = |error: terminal_semantics::StorageGeometryError| match error {
        terminal_semantics::StorageGeometryError::MissingCarrierLayout => {
            NativeAccessError::NeedsTarget
        }
        terminal_semantics::StorageGeometryError::UnsupportedType(_)
        | terminal_semantics::StorageGeometryError::UnsupportedScalar(_)
        | terminal_semantics::StorageGeometryError::UnsupportedField
        | terminal_semantics::StorageGeometryError::UnsupportedByteSequence(_)
        | terminal_semantics::StorageGeometryError::UnresolvedExtent(_)
        | terminal_semantics::StorageGeometryError::UnresolvedLayout(_) => {
            NativeAccessError::Unsupported("run placement could not compute record layout")
        }
        _ => NativeAccessError::Malformed("run placement encountered malformed record geometry"),
    };
    let (total_size, total_align) = geometry.layout(schema).map_err(map_geometry_error)?;
    let record_fields = geometry.record_fields(schema).map_err(map_geometry_error)?;

    let mut entries = Vec::new();
    let mut offsets = Vec::new();
    let mut image_fields = Vec::new();
    let mut field_accesses = Vec::new();
    for (index, field) in record_fields.iter().enumerate() {
        if field.byte_size == 0 {
            continue;
        }
        let offset = field.byte_offset.ok_or(NativeAccessError::Malformed(
            "run placement field has no fixed byte offset",
        ))?;
        let name = identities
            .text(field.declaration.identity)
            .map(str::to_owned)
            .unwrap_or_else(|| format!("field_{index}"));
        entries.push(LayoutFieldEntryReport {
            field: name,
            member_identity: None,
            placement: LayoutPlacementReport::At { offset },
        });
        offsets.push(offset);
        image_fields.push(field.declaration.id);
        let access = if field.declaration.field_type.scalar_type().is_some() {
            let transfer_width_bits =
                u16::try_from(field.byte_size.saturating_mul(8)).map_err(|_| {
                    NativeAccessError::Malformed("run placement scalar field width overflowed")
                })?;
            FieldAccess::Stable {
                transfer_width_bits,
                operations: StablePermissions {
                    read: true,
                    write: true,
                    ..Default::default()
                },
                exposure: AccessExposure::Exported,
            }
        } else {
            let transfer_bytes = field.byte_alignment.clamp(1, 8);
            let transfer_width_bits = u16::try_from(transfer_bytes * 8).map_err(|_| {
                NativeAccessError::Malformed("run placement region transfer width overflowed")
            })?;
            FieldAccess::Region {
                byte_length: field.byte_size,
                byte_alignment: field.byte_alignment,
                transfer_width_bits,
                observation: ObservationModel::Stable,
                permissions: AccessPermissions {
                    read: true,
                    take: false,
                    swap: false,
                    write: true,
                    atomic: Default::default(),
                },
                exposure: AccessExposure::Exported,
            }
        };
        field_accesses.push(access);
    }

    let layout_report = LayoutPlanReport {
        schema_report_fingerprint: 0,
        entries,
        offsets: Some(offsets),
        size: Some(total_size),
        align: total_align,
    };
    let mut access_fields = AccessFields::inaccessible(&layout_report)
        .map_err(|_| NativeAccessError::Malformed("run placement failed to build access fields"))?;
    for (slot_index, access) in field_accesses.into_iter().enumerate() {
        let key = access_fields
            .key_at(slot_index)
            .ok_or(NativeAccessError::Malformed(
                "run placement lost its access field slot key",
            ))?;
        access_fields
            .set(key, access)
            .map_err(|_| NativeAccessError::Malformed("run placement rejected field access"))?;
    }
    let placement = validate_placement(
        layout_report,
        access_fields,
        access_vocabulary::BoundaryReach::default(),
    )
    .map_err(|_| NativeAccessError::Malformed("run placement failed validation"))?;
    Ok((image_fields, placement))
}
