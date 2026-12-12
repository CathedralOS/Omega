use super::*;

/// Derive callee-save storage. Only a body that retains its stage inputs
/// (`audit`) replays the derivation through frame admission; every build keeps
/// the root, budget and coverage checks the derivation itself enforces.
pub(crate) fn stage_non_authoritative_callee_save_storage(
    source: &AllocatedCalleeSavedRequirements,
    environment: &ValidatedTargetRegisterEnvironment,
    policy: NonAuthoritativeCalleeSaveStoragePolicy,
    budget: OptimizationWorkBudget,
    audit: bool,
) -> Result<ValidatedNonAuthoritativeCalleeSaveStorage, NonAuthoritativeCalleeSaveStorageError> {
    let plan = admit_storage_plan(
        source,
        environment,
        policy,
        budget,
        derive_storage_functions,
    )?;
    if audit {
        validate_non_authoritative_callee_save_storage(source, environment, plan)
    } else {
        Ok(seal_admitted_callee_save_storage(plan))
    }
}

fn derive_storage_functions(
    source: &AllocatedCalleeSavedRequirementPlan,
    catalog: &ValidatedPreservationStorageCatalog,
) -> Result<Vec<FunctionNonAuthoritativeCalleeSaveStorage>, NonAuthoritativeCalleeSaveStorageError>
{
    let mut functions = Vec::with_capacity(source.functions.len());
    for function in &source.functions {
        functions.push(derive_storage_function(function, catalog)?);
    }
    Ok(functions)
}

fn derive_storage_function(
    source: &FunctionAllocatedCalleeSavedRequirements,
    catalog: &ValidatedPreservationStorageCatalog,
) -> Result<FunctionNonAuthoritativeCalleeSaveStorage, NonAuthoritativeCalleeSaveStorageError> {
    if source.modified_units.is_empty() {
        return Ok(FunctionNonAuthoritativeCalleeSaveStorage {
            machine: source.machine,
            abstract_area_bytes: 0,
            abstract_area_alignment: 1,
            slots: Vec::new(),
        });
    }
    let mut modified_mask = 0u128;
    let mut all_below_128 = true;
    for requirement in &source.modified_units {
        if usize::from(requirement.unit.0) < 128 {
            modified_mask |= 1u128 << requirement.unit.0;
        } else {
            all_below_128 = false;
            break;
        }
    }
    let mut slots = Vec::new();
    let mut extent = 0_u64;
    let mut max_alignment = 1_u64;
    let mut matched_count = 0_usize;
    for group in &catalog.catalog().groups {
        if all_below_128
            && !group
                .preserved_units
                .iter()
                .any(|unit| usize::from(unit.0) < 128 && (modified_mask & (1u128 << unit.0)) != 0)
        {
            continue;
        }
        let modified_units = source
            .modified_units
            .iter()
            .filter(|requirement| group.preserved_units.contains(&requirement.unit))
            .cloned()
            .collect::<Vec<_>>();
        if modified_units.is_empty() {
            continue;
        }
        matched_count += modified_units.len();
        let alignment = group.alignment_bytes;
        let offset = align_up_storage(extent, alignment)?;
        extent = offset
            .checked_add(group.size_bytes)
            .ok_or(NonAuthoritativeCalleeSaveStorageError::StorageGeometryOverflow)?;
        max_alignment = max_alignment.max(group.alignment_bytes);
        slots.push(NonAuthoritativeCalleeSaveSlot {
            id: NonAuthoritativeCalleeSaveSlotId(
                u16::try_from(slots.len())
                    .map_err(|_| NonAuthoritativeCalleeSaveStorageError::StorageGeometryOverflow)?,
            ),
            storage_group: group.id,
            storage_view: group.storage_view,
            preserved_units: group.preserved_units.clone(),
            modified_units,
            abstract_offset_bytes: offset,
            size_bytes: group.size_bytes,
            alignment_bytes: group.alignment_bytes,
        });
    }
    if matched_count != source.modified_units.len() {
        let missing = source
            .modified_units
            .iter()
            .find(|requirement| {
                !slots
                    .iter()
                    .any(|slot| slot.modified_units.contains(requirement))
            })
            .map(|requirement| requirement.unit)
            .unwrap_or(RegisterUnitId(u16::MAX));
        return Err(NonAuthoritativeCalleeSaveStorageError::UnknownPreservedUnit(missing));
    }
    Ok(FunctionNonAuthoritativeCalleeSaveStorage {
        machine: source.machine,
        abstract_area_bytes: extent,
        abstract_area_alignment: max_alignment,
        slots,
    })
}

fn align_up_storage(
    value: u64,
    alignment: u64,
) -> Result<u64, NonAuthoritativeCalleeSaveStorageError> {
    let mask = alignment
        .checked_sub(1)
        .ok_or(NonAuthoritativeCalleeSaveStorageError::StorageGeometryOverflow)?;
    value
        .checked_add(mask)
        .map(|rounded| rounded & !mask)
        .ok_or(NonAuthoritativeCalleeSaveStorageError::StorageGeometryOverflow)
}
