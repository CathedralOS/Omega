// Derives abstract callee-save storage slots from allocated preservation requirements and the target storage catalog.

use super::*;
use crate::register_mask::RegisterMask;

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
    if source.functions.len() >= 64 && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        return source
            .functions
            .par_iter()
            .map(|function| derive_storage_function(function, catalog))
            .collect();
    }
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
    // Fast-path bitmask over unit ids < 256 so we skip untouched catalog groups
    // without scanning `modified_units` per group; wider unit ids fall back to
    // the linear containment check below.
    let mut modified_mask = RegisterMask::EMPTY;
    let mut all_inline = true;
    for requirement in &source.modified_units {
        if usize::from(requirement.unit.0) < RegisterMask::CAPACITY {
            modified_mask.set(usize::from(requirement.unit.0));
        } else {
            all_inline = false;
            break;
        }
    }
    let mut slots = Vec::new();
    let mut area = FrameArea::empty();
    let mut matched_count = 0_usize;
    for group in &catalog.catalog().groups {
        if all_inline
            && !group.preserved_units.iter().any(|unit| {
                usize::from(unit.0) < RegisterMask::CAPACITY
                    && modified_mask.contains(usize::from(unit.0))
            })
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
        let offset = area
            .reserve(group.size_bytes, group.alignment_bytes)
            .map_err(|_| NonAuthoritativeCalleeSaveStorageError::StorageGeometryOverflow)?;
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
        abstract_area_bytes: area.bytes,
        abstract_area_alignment: area.alignment,
        slots,
    })
}
