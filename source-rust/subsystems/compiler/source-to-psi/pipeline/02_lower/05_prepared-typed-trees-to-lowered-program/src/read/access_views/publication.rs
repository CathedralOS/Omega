// Patches AccessView and Accessor storage layouts, TerminalAccessViewPlan rows,
// and sorted TerminalAccessViewInput rows onto TerminalModule.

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
        // Build a temporary open-addressed field-ID index only when the record
        // has enough fields to beat linear scans.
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
