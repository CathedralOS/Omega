//! Assign callee-save slots and stack coordinates before encoding.
use frame_admission::frame_layout::*;
use optimization_core::OptimizationWorkBudget;
use post_allocation_machine::PostAllocationMachinePlan;
use register_environment::{ValidatedTargetRegisterEnvironment, selected_abi_preservation};
use register_homes::{
    AllocatedCalleeSavedRequirementPlan, AllocatedCalleeSavedRequirements,
    FunctionAllocatedCalleeSavedRequirements,
};
use register_model::{RegisterUnitId, ValidatedPreservationStorageCatalog};
use std::sync::Arc;
use target::NativeTarget;

mod callee_save_storage;
pub(crate) use callee_save_storage::stage_non_authoritative_callee_save_storage;

/// Derive the frame layout. `function_layout` enforces the slot, alignment,
/// overflow and frame-size rules while it places each function, so only a body
/// that retains its stage inputs (`audit`) replays them through frame admission.
pub(crate) fn stage_target_frame_layout(
    machine: &Arc<PostAllocationMachinePlan>,
    requirements: &AllocatedCalleeSavedRequirements,
    storage: &ValidatedNonAuthoritativeCalleeSaveStorage,
    environment: &ValidatedTargetRegisterEnvironment,
    policy: TargetFrameLayoutPolicy,
    audit: bool,
) -> Result<ValidatedTargetFrameLayout, TargetFrameLayoutError> {
    let demands = Arc::new(prepare_frame_demands(machine, environment)?);
    let plan = derive_frame_layout(
        machine,
        &demands,
        requirements,
        storage,
        environment,
        policy,
    )?;
    if audit {
        validate_target_frame_demands(demands, requirements, storage, environment, plan)
    } else {
        seal_derived_target_frame_layout(demands, requirements, storage, environment, plan)
    }
}

fn derive_frame_layout(
    machine: &Arc<PostAllocationMachinePlan>,
    demands: &machine_code::frame_demands::MachineFrameDemands,
    requirements: &AllocatedCalleeSavedRequirements,
    storage: &ValidatedNonAuthoritativeCalleeSaveStorage,
    environment: &ValidatedTargetRegisterEnvironment,
    policy: TargetFrameLayoutPolicy,
) -> Result<TargetFrameLayoutPlan, TargetFrameLayoutError> {
    fn eq_arc<T: PartialEq>(a: &Arc<T>, b: &Arc<T>) -> bool {
        Arc::ptr_eq(a, b) || **a == **b
    }
    let machine_plan = machine;
    let requirement_plan: &register_homes::AllocatedCalleeSavedRequirementPlan = requirements;
    let storage_plan = storage.plan();
    if machine_plan.target != environment.target()
        || machine_plan.register_environment != environment.identity()
        || machine_plan.physical_register_model != environment.physical().identity()
        || !requirement_plan.selected.names(&machine_plan.selected)
        || requirement_plan.homes != machine_plan.homes
        || !eq_arc(
            &requirement_plan.post_allocation_manifest,
            &machine_plan.post_allocation_manifest,
        )
        || requirement_plan.register_environment != environment.identity()
        || requirement_plan.physical_register_model != environment.physical().identity()
        || requirement_plan.target != environment.target()
        || !eq_arc(&storage_plan.callee_saved_requirements, requirements)
        || storage_plan.register_environment != environment.identity()
        || storage_plan.physical_register_model != environment.physical().identity()
        || storage_plan.target != environment.target()
        || storage_plan.abi != requirement_plan.abi
    {
        return Err(TargetFrameLayoutError::RootMismatch);
    }

    if machine_plan.functions.len() != requirement_plan.functions.len()
        || machine_plan.functions.len() != storage_plan.functions.len()
    {
        return Err(TargetFrameLayoutError::FunctionRosterMismatch);
    }

    let layout_one = |(index, ((machine_function, requirement_function), storage_function)): (
        usize,
        (
            (
                &post_allocation_machine::PostAllocationMachineFunction,
                &FunctionAllocatedCalleeSavedRequirements,
            ),
            &FunctionNonAuthoritativeCalleeSaveStorage,
        ),
    )| {
        if machine_function.machine != requirement_function.machine
            || machine_function.machine != storage_function.machine
        {
            return Err(TargetFrameLayoutError::FunctionRosterMismatch);
        }
        let demand = &demands.functions[index];
        let callee_save_slots = storage_function
            .slots
            .iter()
            .map(|slot| CalleeSaveFrameSlot {
                abstract_slot: slot.id,
                storage_view: slot.storage_view,
                frame_offset_bytes: slot.abstract_offset_bytes,
                size_bytes: slot.size_bytes,
                alignment_bytes: slot.alignment_bytes,
            })
            .collect::<Vec<_>>();
        function_layout(
            environment,
            requirement_plan.abi,
            policy,
            machine_function.machine,
            demand.contains_call,
            demand.writes_link_register,
            &machine_function.outgoing_arguments,
            &machine_function.local_storage_slots,
            &demand.local_overlays,
            demand.stable_address_loans.clone(),
            storage_function.abstract_area_bytes,
            callee_save_slots,
        )
    };
    let functions = if worker_budget::current_workers() > 1 && machine_plan.functions.len() >= 2 {
        use worker_budget::prelude::*;
        machine_plan
            .functions
            .par_iter()
            .zip(requirement_plan.functions.par_iter())
            .zip(storage_plan.functions.par_iter())
            .enumerate()
            .map(layout_one)
            .collect::<Result<Vec<_>, _>>()?
    } else {
        machine_plan
            .functions
            .iter()
            .zip(&requirement_plan.functions)
            .zip(&storage_plan.functions)
            .enumerate()
            .map(layout_one)
            .collect::<Result<Vec<_>, _>>()?
    };

    Ok(TargetFrameLayoutPlan {
        post_allocation_machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(
            machine,
        ),
        callee_saved_requirements: Arc::clone(requirements),
        callee_save_storage: storage.shared_plan(),
        register_environment: environment.identity(),
        physical_register_model: environment.physical().identity(),
        target: environment.target(),
        abi: requirement_plan.abi,
        policy,
        functions,
    })
}

#[allow(clippy::too_many_arguments)]
fn function_layout(
    environment: &ValidatedTargetRegisterEnvironment,
    abi: FrameAbiPreservationConvention,
    policy: TargetFrameLayoutPolicy,
    machine: semantic_vocabulary::MachineId,
    contains_call: bool,
    writes_link_register: bool,
    outgoing_arguments: &[selected_instructions::SelectedOutgoingArgumentSlot],
    local_storage: &[selected_instructions::SelectedLocalStorageSlot],
    local_overlays: &[Option<usize>],
    stable_address_loans: Vec<selected_instructions::LocalStorageSlotId>,
    callee_save_area_bytes: u64,
    mut callee_save_slots: Vec<CalleeSaveFrameSlot>,
) -> Result<FunctionTargetFrameLayout, TargetFrameLayoutError> {
    let call_site = call_site_stack_contract(environment, abi)
        .ok_or(TargetFrameLayoutError::UnsupportedTarget)?;
    let shadow_bytes = if contains_call && abi == FrameAbiPreservationConvention::MicrosoftX64 {
        32
    } else {
        0
    };
    let mut outgoing_extent = u64::from(shadow_bytes);
    for (index, slot) in outgoing_arguments.iter().enumerate() {
        // Each call's own calling policy validates its stack offsets against its
        // own `shadow_bytes`; an authored policy on Windows x86-64 may use
        // `shadow_bytes = 0` and place an outgoing argument below 32 while
        // `outgoing_extent` still reserves at least the caller ABI's shadow area.
        if !contains_call
            || slot.byte_size == 0
            || !slot.alignment.is_power_of_two()
            || !slot.abi_stack_byte_offset.is_multiple_of(u32::from(
                slot.reservation_alignment(call_site.stack_alignment_bytes),
            ))
            || (slot.alignment > call_site.stack_alignment_bytes
                && slot.id.role != selected_instructions::OutgoingArgumentSlotRole::ValueCopy)
        {
            return Err(TargetFrameLayoutError::NonCanonicalLayout);
        }
        let end = slot
            .abi_stack_byte_offset
            .checked_add(
                slot.reserved_byte_size(call_site.stack_alignment_bytes)
                    .ok_or(TargetFrameLayoutError::GeometryOverflow)?,
            )
            .ok_or(TargetFrameLayoutError::GeometryOverflow)?;
        // A slot id names one argument, and the arguments of one call must not
        // share stack bytes.
        let overlaps_earlier = outgoing_arguments[..index].iter().any(|earlier| {
            earlier.id == slot.id
                || (earlier.id.invocation_site == slot.id.invocation_site
                    && earlier.abi_stack_byte_offset < end
                    && u64::from(slot.abi_stack_byte_offset)
                        < u64::from(earlier.abi_stack_byte_offset)
                            + u64::from(
                                earlier
                                    .reserved_byte_size(call_site.stack_alignment_bytes)
                                    .unwrap_or(u32::MAX),
                            ))
        });
        if overlaps_earlier {
            return Err(TargetFrameLayoutError::NonCanonicalLayout);
        }
        outgoing_extent = outgoing_extent.max(u64::from(end));
    }
    let outgoing_abi_area = machine_code::OutgoingAbiFrameArea {
        byte_size: outgoing_extent,
        shadow_bytes,
    };
    let unwind = frame_unwind_policy(environment.target())
        .ok_or(TargetFrameLayoutError::UnsupportedTarget)?;
    if unwind.abi != abi {
        return Err(TargetFrameLayoutError::UnsupportedTarget);
    }
    let preservation_alignment = callee_save_slots
        .iter()
        .map(|slot| slot.alignment_bytes)
        .max()
        .unwrap_or(8)
        .max(8);
    if !preservation_alignment.is_power_of_two() {
        return Err(TargetFrameLayoutError::NonCanonicalLayout);
    }
    let saved_link_bytes = match unwind.continuation {
        FrameContinuationCustody::LinkRegister {
            saved_size_bytes, ..
        } if contains_call
            || writes_link_register
            || policy == TargetFrameLayoutPolicy::CanonicalSavedReturnAddressFrameV1 =>
        {
            Some(u64::from(saved_size_bytes))
        }
        _ => None,
    };
    let low_preservation = match unwind.preservation {
        FramePreservationPlacement::AboveLocals => None,
        FramePreservationPlacement::BelowLocals => Some(low_preservation_area(
            outgoing_extent,
            preservation_alignment,
            callee_save_slots.is_empty(),
            callee_save_area_bytes,
            saved_link_bytes,
        )?),
    };
    let mut local_extent = low_preservation.map_or(outgoing_extent, |area| area.locals_offset);
    let mut padding = LocalFramePadding::default();
    let mut local_storage_slots: Vec<machine_code::LocalStorageFrameSlot> =
        Vec::with_capacity(local_storage.len());
    for (index, slot) in local_storage.iter().enumerate() {
        if slot.byte_size == 0
            || !slot.alignment.is_power_of_two()
            || local_storage[..index]
                .iter()
                .any(|earlier| earlier.id == slot.id)
        {
            return Err(TargetFrameLayoutError::NonCanonicalLayout);
        }
        let mut placed = machine_code::LocalStorageFrameSlot {
            id: slot.id,
            // Overlay owners may occur later in the logical roster.
            frame_offset_bytes: 0,
            size_bytes: slot.byte_size,
            alignment_bytes: slot.alignment,
        };
        if local_overlays.get(index).copied().flatten().is_none() {
            if let Some(offset) = padding.take(&placed, call_site.stack_alignment_bytes) {
                placed.frame_offset_bytes = offset;
            } else {
                let offset = align_up_frame(
                    local_extent,
                    u64::from(slot.alignment.min(call_site.stack_alignment_bytes)),
                )?;
                padding.record(local_extent, offset);
                placed.frame_offset_bytes = offset;
                local_extent = offset
                    .checked_add(placed.reserved_size_bytes(call_site.stack_alignment_bytes))
                    .ok_or(TargetFrameLayoutError::GeometryOverflow)?;
            }
        }
        local_storage_slots.push(placed);
    }
    for (i, owner) in local_overlays.iter().enumerate() {
        let Some(owner) = *owner else {
            continue;
        };
        let home = local_storage_slots
            .get(owner)
            .ok_or(TargetFrameLayoutError::NonCanonicalLayout)?;
        let member = local_storage
            .get(i)
            .ok_or(TargetFrameLayoutError::NonCanonicalLayout)?;
        if local_overlays.get(owner).copied().flatten().is_some()
            || home.size_bytes < member.byte_size
            || home.alignment_bytes < member.alignment
        {
            return Err(TargetFrameLayoutError::NonCanonicalLayout);
        }
        local_storage_slots[i].frame_offset_bytes = home.frame_offset_bytes;
    }
    if stable_address_loans
        .iter()
        .any(|loan| !local_storage_slots.iter().any(|slot| slot.id == *loan))
    {
        return Err(TargetFrameLayoutError::NonCanonicalLayout);
    }
    let base_preservation_offset = if let Some(area) = low_preservation {
        area.preservation_offset
    } else if local_storage_slots.is_empty() && callee_save_slots.is_empty() {
        outgoing_extent
    } else {
        align_up_frame(local_extent, preservation_alignment)?
    };
    let used_area_bytes = if low_preservation.is_some() {
        local_extent
    } else {
        callee_save_area_bytes
            .checked_add(base_preservation_offset)
            .ok_or(TargetFrameLayoutError::GeometryOverflow)?
    };
    let locals_need_aligned_activation = local_storage.iter().any(|slot| {
        !call_site
            .entry_residue_bytes
            .is_multiple_of(u64::from(slot.alignment))
    });
    let stack_pointer = environment
        .physical()
        .model()
        .view_named(unwind.stack_pointer_view)
        .ok_or(TargetFrameLayoutError::MissingStackPointerView)?
        .id;
    let (frame_size_bytes, red_zone_resident_bytes, return_address) = match unwind.continuation {
        FrameContinuationCustody::CallerActivationStack {
            return_address_size_bytes,
        } => {
            let frame_size = if contains_call
                || locals_need_aligned_activation
                || (unwind.abi == FrameAbiPreservationConvention::MicrosoftX64
                    && used_area_bytes != 0)
            {
                align_to_residue(
                    used_area_bytes,
                    u64::from(call_site.stack_alignment_bytes),
                    call_site.entry_residue_bytes,
                )?
            } else {
                align_up_frame(used_area_bytes, 8)?
            };
            let red_zone_capacity = u64::from(
                selected_abi_preservation(environment)
                    .map_err(|_| TargetFrameLayoutError::UnsupportedTarget)?
                    .convention
                    .red_zone_bytes,
            );
            let red_zone_resident = if unwind.abi == FrameAbiPreservationConvention::SystemVAMD64
                && !contains_call
                && callee_save_slots.is_empty()
                && frame_size != 0
                && frame_size <= red_zone_capacity
                && local_storage.iter().all(|slot| {
                    matches!(
                        slot.id,
                        selected_instructions::LocalStorageSlotId::Spill { .. }
                    )
                }) {
                frame_size
            } else {
                0
            };
            (
                frame_size,
                red_zone_resident,
                ReturnAddressFrameCustody::CallerActivationStack {
                    post_prologue_offset_bytes: frame_size - red_zone_resident,
                    size_bytes: return_address_size_bytes,
                },
            )
        }
        FrameContinuationCustody::LinkRegister {
            view,
            saved_size_bytes,
        } => {
            let link = environment
                .physical()
                .model()
                .view_named(view)
                .ok_or(TargetFrameLayoutError::MissingLinkRegisterView)?
                .id;
            let saved_size = u64::from(saved_size_bytes);
            if saved_link_bytes.is_some() {
                let (link_offset, used) = match low_preservation {
                    // The link slot already sits below the locals.
                    Some(area) => (
                        area.link_offset
                            .ok_or(TargetFrameLayoutError::NonCanonicalLayout)?,
                        used_area_bytes,
                    ),
                    None => {
                        let link_offset = align_up_frame(used_area_bytes, saved_size)?;
                        (
                            link_offset,
                            link_offset
                                .checked_add(saved_size)
                                .ok_or(TargetFrameLayoutError::GeometryOverflow)?,
                        )
                    }
                };
                (
                    align_up_frame(used, u64::from(call_site.stack_alignment_bytes))?,
                    0,
                    ReturnAddressFrameCustody::SavedLinkRegister {
                        view: link,
                        frame_offset_bytes: link_offset,
                        size_bytes: saved_size_bytes,
                    },
                )
            } else {
                (
                    align_up_frame(used_area_bytes, u64::from(call_site.stack_alignment_bytes))?,
                    0,
                    ReturnAddressFrameCustody::LiveLinkRegister { view: link },
                )
            }
        }
    };

    if frame_size_bytes > MAX_FRAME_BYTES {
        return Err(TargetFrameLayoutError::oversized_frame(
            machine.get(),
            frame_size_bytes,
            outgoing_extent,
            &local_storage_slots,
        ));
    }

    let preservation_offset = match unwind.continuation {
        FrameContinuationCustody::CallerActivationStack { .. } if low_preservation.is_none() => {
            top_aligned_preservation_offset(
                base_preservation_offset,
                used_area_bytes,
                frame_size_bytes,
                preservation_alignment,
                !callee_save_slots.is_empty(),
            )
        }
        FrameContinuationCustody::CallerActivationStack { .. }
        | FrameContinuationCustody::LinkRegister { .. } => base_preservation_offset,
    };
    for slot in &mut callee_save_slots {
        slot.frame_offset_bytes = slot
            .frame_offset_bytes
            .checked_add(preservation_offset)
            .ok_or(TargetFrameLayoutError::GeometryOverflow)?;
    }

    let slot_intervals: Vec<(selected_instructions::LocalStorageSlotId, u64, u64)> =
        local_storage_slots
            .iter()
            .enumerate()
            .filter(|(i, _)| local_overlays.get(*i).copied().flatten().is_none())
            .map(|(_, slot)| {
                (
                    slot.id,
                    slot.frame_offset_bytes,
                    slot.reserved_size_bytes(call_site.stack_alignment_bytes),
                )
            })
            .collect();
    crate::allocation::verify_frame_layout_disjointness(machine, frame_size_bytes, &slot_intervals)
        .map_err(|_| TargetFrameLayoutError::NonCanonicalLayout)?;

    let committed_bytes = frame_size_bytes - red_zone_resident_bytes;
    let stack_probe = probe_plan(environment.target(), committed_bytes)?;
    let restores = unwind_restores(return_address, &callee_save_slots);

    Ok(FunctionTargetFrameLayout {
        machine,
        contains_call,
        stack_pointer,
        pre_call_stack_alignment: call_site.stack_alignment_bytes,
        frame_size_bytes,
        red_zone_resident_bytes,
        abi_stack_alignment_bytes: call_site.stack_alignment_bytes,
        outgoing_abi_area,
        local_storage_slots,
        stable_address_loans,
        callee_save_slots,
        return_address,
        stack_probe,
        unwind: FrameUnwindPlan {
            restores,
            released_bytes: committed_bytes,
            return_address,
        },
    })
}

#[derive(Debug, Clone, Copy)]
struct LowPreservationArea {
    preservation_offset: u64,
    link_offset: Option<u64>,
    locals_offset: u64,
}

/// Place preserved registers, then the saved link register, directly above
/// the outgoing-argument area; local storage starts after them.
fn low_preservation_area(
    outgoing_extent: u64,
    preservation_alignment: u64,
    no_preserved_registers: bool,
    callee_save_area_bytes: u64,
    saved_link_bytes: Option<u64>,
) -> Result<LowPreservationArea, TargetFrameLayoutError> {
    let preservation_offset = if no_preserved_registers {
        outgoing_extent
    } else {
        align_up_frame(outgoing_extent, preservation_alignment)?
    };
    let preservation_end = preservation_offset
        .checked_add(callee_save_area_bytes)
        .ok_or(TargetFrameLayoutError::GeometryOverflow)?;
    let (link_offset, locals_offset) = match saved_link_bytes {
        Some(size) => {
            let link = align_up_frame(preservation_end, size)?;
            (
                Some(link),
                link.checked_add(size)
                    .ok_or(TargetFrameLayoutError::GeometryOverflow)?,
            )
        }
        None => (None, preservation_end),
    };
    Ok(LowPreservationArea {
        preservation_offset,
        link_offset,
        locals_offset,
    })
}

fn probe_plan(
    target: NativeTarget,
    frame_size_bytes: u64,
) -> Result<StackProbePlan, TargetFrameLayoutError> {
    let interval_bytes =
        stack_commit_granule_bytes(target).ok_or(TargetFrameLayoutError::UnsupportedTarget)?;
    let touches = if frame_size_bytes > interval_bytes {
        u32::try_from(frame_size_bytes.div_ceil(interval_bytes))
            .map_err(|_| TargetFrameLayoutError::GeometryOverflow)?
    } else {
        0
    };
    Ok(StackProbePlan {
        interval_bytes,
        touches,
    })
}

fn align_up_frame(value: u64, alignment: u64) -> Result<u64, TargetFrameLayoutError> {
    let remainder = value % alignment;
    if remainder == 0 {
        return Ok(value);
    }
    value
        .checked_add(alignment - remainder)
        .ok_or(TargetFrameLayoutError::GeometryOverflow)
}

fn align_to_residue(
    value: u64,
    alignment: u64,
    residue: u64,
) -> Result<u64, TargetFrameLayoutError> {
    let current = value % alignment;
    let padding = (residue + alignment - current) % alignment;
    value
        .checked_add(padding)
        .ok_or(TargetFrameLayoutError::GeometryOverflow)
}

#[cfg(test)]
mod tests;
