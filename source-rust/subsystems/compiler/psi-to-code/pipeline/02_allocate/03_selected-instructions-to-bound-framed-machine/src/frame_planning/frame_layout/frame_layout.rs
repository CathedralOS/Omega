// Streaming allocation calls function_layout for each frame. It validates ABI
// slots, places local and spill storage, aligns callee saves and plans stack probes.

// Scope boundary: this module owns stack coordinates and unwind metadata only.
// Choosing prologue/epilogue machine instructions and recording their state
// effects belongs to `frame_protocol`; emitting bytes belongs to `native-encoding`.

// Provenance: word-sized scalar and RISC-V LP64D frame planners live alongside
// this module in `scalar.rs`, shared low-to-high area packing lives in
// `storage.rs`, callee-save slot derivation lives in `callee_save_storage.rs`,
// and contract tests live in `tests.rs`.

use frame_admission::frame_layout::*;
use register_environment::{ValidatedTargetRegisterEnvironment, selected_abi_preservation};
use register_homes::FunctionAllocatedCalleeSavedRequirements;
use register_model::{RegisterUnitId, ValidatedPreservationStorageCatalog};
use target::NativeTarget;

mod allocated_facts;
mod callee_save_storage;
mod scalar;
mod storage;

pub(crate) use allocated_facts::{
    StreamedAllocatedFactsAcc, bind_allocated_facts, verify_allocated_facts,
};
pub(crate) use callee_save_storage::derive_storage_function;
pub use scalar::{Riscv64Frame, ScalarFrame, plan_riscv64_frame_extended, plan_scalar_frame};
use storage::{FrameArea, place_storage};

#[derive(Clone, Copy)]
pub(crate) struct TargetFrameConstants {
    target: target::NativeTarget,
    call_site: CallSiteStackContract,
    unwind: FrameUnwindPolicy,
    stack_pointer: register_model::RegisterViewId,
    link_register: Option<register_model::RegisterViewId>,
    red_zone_capacity: u64,
}

impl TargetFrameConstants {
    pub(crate) const fn stack_pointer(self) -> register_model::RegisterViewId {
        self.stack_pointer
    }
}

pub(crate) fn resolve_target_frame_constants(
    environment: &ValidatedTargetRegisterEnvironment,
    abi: FrameAbiPreservationConvention,
) -> Result<TargetFrameConstants, TargetFrameLayoutError> {
    let target = environment.target();
    let call_site = call_site_stack_contract(environment, abi)
        .ok_or(TargetFrameLayoutError::UnsupportedTarget)?;
    let unwind = frame_unwind_policy(target).ok_or(TargetFrameLayoutError::UnsupportedTarget)?;
    if unwind.abi != abi {
        return Err(TargetFrameLayoutError::UnsupportedTarget);
    }
    let stack_pointer = environment
        .physical()
        .model()
        .view_named(unwind.stack_pointer_view)
        .ok_or(TargetFrameLayoutError::MissingStackPointerView)?
        .id;
    let (link_register, red_zone_capacity) = match unwind.continuation {
        FrameContinuationCustody::CallerActivationStack { .. } => (
            None,
            u64::from(
                selected_abi_preservation(environment)
                    .map_err(|_| TargetFrameLayoutError::UnsupportedTarget)?
                    .convention
                    .red_zone_bytes,
            ),
        ),
        FrameContinuationCustody::LinkRegister { view, .. } => (
            Some(
                environment
                    .physical()
                    .model()
                    .view_named(view)
                    .ok_or(TargetFrameLayoutError::MissingLinkRegisterView)?
                    .id,
            ),
            0,
        ),
    };
    Ok(TargetFrameConstants {
        target,
        call_site,
        unwind,
        stack_pointer,
        link_register,
        red_zone_capacity,
    })
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn function_layout(
    constants: TargetFrameConstants,
    policy: TargetFrameLayoutPolicy,
    machine: semantic_vocabulary::MachineId,
    call_shadow_bytes: Option<u16>,
    writes_link_register: bool,
    uses_uncommitted_stack: bool,
    outgoing_arguments: &[selected_instructions::SelectedOutgoingArgumentSlot],
    local_storage: &[selected_instructions::SelectedLocalStorageSlot],
    local_overlays: &[u32],
    stable_address_loans: Vec<selected_instructions::LocalStorageSlotId>,
    callee_save_area_bytes: u64,
    callee_save_slots: impl AsMut<[CalleeSaveFrameSlot]>,
) -> Result<FunctionTargetFrameLayout, TargetFrameLayoutError> {
    function_layout_with_aarch64_dit(
        constants,
        policy,
        machine,
        call_shadow_bytes,
        writes_link_register,
        uses_uncommitted_stack,
        outgoing_arguments,
        local_storage,
        local_overlays,
        stable_address_loans,
        callee_save_area_bytes,
        callee_save_slots,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn function_layout_with_aarch64_dit(
    constants: TargetFrameConstants,
    policy: TargetFrameLayoutPolicy,
    machine: semantic_vocabulary::MachineId,
    call_shadow_bytes: Option<u16>,
    writes_link_register: bool,
    uses_uncommitted_stack: bool,
    outgoing_arguments: &[selected_instructions::SelectedOutgoingArgumentSlot],
    local_storage: &[selected_instructions::SelectedLocalStorageSlot],
    local_overlays: &[u32],
    stable_address_loans: Vec<selected_instructions::LocalStorageSlotId>,
    callee_save_area_bytes: u64,
    mut callee_save_slots: impl AsMut<[CalleeSaveFrameSlot]>,
    aarch64_dit_protection: bool,
) -> Result<FunctionTargetFrameLayout, TargetFrameLayoutError> {
    let TargetFrameConstants {
        target,
        call_site,
        unwind,
        stack_pointer,
        link_register,
        red_zone_capacity,
    } = constants;
    let contains_call = call_shadow_bytes.is_some();
    let shadow_bytes = call_shadow_bytes.unwrap_or(0);
    let mut outgoing_extent = u64::from(shadow_bytes);
    let check_outgoing_pairwise = outgoing_arguments.len() <= 8;
    for (index, slot) in outgoing_arguments.iter().enumerate() {
        // Each call's own calling policy validates its stack offsets against its
        // own `shadow_bytes`; an authored policy on Windows x86-64 may use
        // `shadow_bytes = 0` and place an outgoing argument below 32 while
        // `outgoing_extent` still reserves the maximum shadow space of all calls.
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
        if check_outgoing_pairwise {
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
        }
        outgoing_extent = outgoing_extent.max(u64::from(end));
    }
    if !check_outgoing_pairwise {
        let mut by_id: Vec<_> = outgoing_arguments.iter().map(|slot| slot.id).collect();
        by_id.sort_unstable();
        if by_id.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(TargetFrameLayoutError::NonCanonicalLayout);
        }
        let mut spans: Vec<_> = outgoing_arguments
            .iter()
            .map(|slot| {
                let start = u64::from(slot.abi_stack_byte_offset);
                let end = start
                    + u64::from(
                        slot.reserved_byte_size(call_site.stack_alignment_bytes)
                            .unwrap_or(u32::MAX),
                    );
                (slot.id.invocation_site, start, end)
            })
            .collect();
        spans.sort_unstable();
        if spans
            .windows(2)
            .any(|pair| pair[0].0 == pair[1].0 && pair[1].1 < pair[0].2)
        {
            return Err(TargetFrameLayoutError::NonCanonicalLayout);
        }
    }
    let outgoing_abi_area = machine_code::OutgoingAbiFrameArea {
        byte_size: outgoing_extent,
        shadow_bytes,
    };
    let callee_save_slots = callee_save_slots.as_mut();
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
        FrameContinuationCustody::CallerActivationStack { .. }
        | FrameContinuationCustody::LinkRegister { .. } => None,
    };
    let (storage, mut local_storage_slots) = place_storage(
        outgoing_extent,
        unwind.preservation,
        FrameArea {
            bytes: callee_save_area_bytes,
            alignment: preservation_alignment,
        },
        saved_link_bytes,
        |area| {
            place_local_slots(
                area,
                call_site.stack_alignment_bytes,
                local_storage,
                local_overlays,
            )
        },
    )?;
    let used_area_bytes = storage.used_bytes;
    let locals_need_aligned_activation = local_storage.iter().any(|slot| {
        let required_alignment = u64::from(slot.alignment).max(local_slot_placement_alignment(
            slot.byte_size,
            slot.alignment,
            call_site.stack_alignment_bytes,
        ));
        !call_site
            .entry_residue_bytes
            .is_multiple_of(required_alignment)
    });
    let (frame_size_bytes, red_zone_resident_bytes, return_address, aarch64_dit_save_offset_bytes) =
        match unwind.continuation {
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
                // System V AMD64 lets a leaf function with no callee-saves, no
                // instructions writing below `rsp` (such as temporary stack bytes
                // or stack-modifying privilege exits), and only ABI-aligned
                // compiler spill slots reside in the 128-byte red zone below `rsp`,
                // avoiding any prologue stack adjustment or stack probes.
                let red_zone_resident = if unwind.abi
                    == FrameAbiPreservationConvention::SystemVAMD64
                    && !contains_call
                    && !uses_uncommitted_stack
                    && callee_save_slots.is_empty()
                    && frame_size != 0
                    && frame_size <= red_zone_capacity
                    && local_storage.iter().all(|slot| {
                        matches!(
                            slot.id,
                            selected_instructions::LocalStorageSlotId::Spill { .. }
                        ) && slot.alignment <= call_site.stack_alignment_bytes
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
                    None,
                )
            }
            FrameContinuationCustody::LinkRegister {
                saved_size_bytes, ..
            } => {
                let link = link_register.ok_or(TargetFrameLayoutError::MissingLinkRegisterView)?;
                let return_address = match storage.link_offset {
                    Some(offset) => ReturnAddressFrameCustody::SavedLinkRegister {
                        view: link,
                        frame_offset_bytes: offset,
                        size_bytes: saved_size_bytes,
                    },
                    None => ReturnAddressFrameCustody::LiveLinkRegister { view: link },
                };
                let (final_used_bytes, dit_save_offset) = if aarch64_dit_protection {
                    let offset = align_up_frame(used_area_bytes, 8)?;
                    let end = offset
                        .checked_add(8)
                        .ok_or(TargetFrameLayoutError::GeometryOverflow)?;
                    (end, Some(offset))
                } else {
                    (used_area_bytes, None)
                };
                (
                    align_up_frame(final_used_bytes, u64::from(call_site.stack_alignment_bytes))?,
                    0,
                    return_address,
                    dit_save_offset,
                )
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
        FrameContinuationCustody::CallerActivationStack { .. }
            if unwind.preservation == FramePreservationPlacement::AboveLocals =>
        {
            top_aligned_preservation_offset(
                storage.preservation_offset,
                used_area_bytes,
                frame_size_bytes,
                preservation_alignment,
                !callee_save_slots.is_empty(),
            )
        }
        FrameContinuationCustody::CallerActivationStack { .. }
        | FrameContinuationCustody::LinkRegister { .. } => storage.preservation_offset,
    };
    for slot in callee_save_slots.iter_mut() {
        slot.frame_offset_bytes = slot
            .frame_offset_bytes
            .checked_add(preservation_offset)
            .ok_or(TargetFrameLayoutError::GeometryOverflow)?;
    }

    let slot_intervals: Vec<(selected_instructions::LocalStorageSlotId, u64, u64)> =
        local_storage_slots
            .iter()
            .enumerate()
            .filter(|(slot_index, _)| {
                local_overlays
                    .get(*slot_index)
                    .copied()
                    .unwrap_or(machine_code::frame_demands::NO_LOCAL_OVERLAY)
                    == machine_code::frame_demands::NO_LOCAL_OVERLAY
            })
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

    // Overlay indices refer to placement order. Publish by ID only after
    // every offset and interval has been resolved.
    local_storage_slots.sort_unstable_by_key(|slot| slot.id);
    if local_storage_slots
        .windows(2)
        .any(|pair| pair[0].id == pair[1].id)
        || stable_address_loans.iter().any(|loan| {
            local_storage_slots
                .binary_search_by_key(loan, |slot| slot.id)
                .is_err()
        })
    {
        return Err(TargetFrameLayoutError::NonCanonicalLayout);
    }

    let committed_bytes = frame_size_bytes - red_zone_resident_bytes;
    let stack_probe = probe_plan(target, committed_bytes)?;
    let restores = unwind_restores(return_address, callee_save_slots);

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
        allocated_facts: Default::default(),
        callee_save_slots: callee_save_slots.to_vec(),
        return_address,
        stack_probe,
        unwind: FrameUnwindPlan {
            restores,
            released_bytes: committed_bytes,
            return_address,
        },
        use_vex_xmm_saves: false,
        aarch64_dit_save_offset_bytes,
    })
}

fn place_local_slots(
    area: &mut FrameArea,
    stack_alignment: u16,
    local_storage: &[selected_instructions::SelectedLocalStorageSlot],
    local_overlays: &[u32],
) -> Result<Vec<machine_code::LocalStorageFrameSlot>, TargetFrameLayoutError> {
    let mut padding = LocalFramePadding::default();
    let mut local_storage_slots: Vec<machine_code::LocalStorageFrameSlot> =
        Vec::with_capacity(local_storage.len());
    // Two-pass local placement: first assign offsets to non-overlay owners
    // (reusing alignment gaps recorded in `padding`), then copy each owner's
    // offset to its overlaid members since an owner may appear later in the roster.
    for (index, slot) in local_storage.iter().enumerate() {
        if slot.byte_size == 0 || !slot.alignment.is_power_of_two() {
            return Err(TargetFrameLayoutError::NonCanonicalLayout);
        }
        let mut placed = machine_code::LocalStorageFrameSlot {
            id: slot.id,
            // Overlay owners may occur later in the logical roster.
            frame_offset_bytes: 0,
            size_bytes: slot.byte_size,
            alignment_bytes: slot.alignment,
        };
        if local_overlays
            .get(index)
            .copied()
            .unwrap_or(machine_code::frame_demands::NO_LOCAL_OVERLAY)
            == machine_code::frame_demands::NO_LOCAL_OVERLAY
        {
            if let Some(offset) = padding.take(&placed, stack_alignment) {
                placed.frame_offset_bytes = offset;
            } else {
                let extent = area.bytes;
                let offset = area.reserve(
                    placed.reserved_size_bytes(stack_alignment),
                    local_slot_placement_alignment(slot.byte_size, slot.alignment, stack_alignment),
                )?;
                padding.record(extent, offset);
                placed.frame_offset_bytes = offset;
            }
        }
        local_storage_slots.push(placed);
    }
    for (slot_index, &owner) in local_overlays.iter().enumerate() {
        if owner == machine_code::frame_demands::NO_LOCAL_OVERLAY {
            continue;
        }
        let owner = owner as usize;
        let home = local_storage_slots
            .get(owner)
            .ok_or(TargetFrameLayoutError::NonCanonicalLayout)?;
        let member = local_storage
            .get(slot_index)
            .ok_or(TargetFrameLayoutError::NonCanonicalLayout)?;
        if local_overlays
            .get(owner)
            .copied()
            .is_some_and(|backing| backing != machine_code::frame_demands::NO_LOCAL_OVERLAY)
            || home.size_bytes < member.byte_size
            || home.alignment_bytes < member.alignment
        {
            return Err(TargetFrameLayoutError::NonCanonicalLayout);
        }
        local_storage_slots[slot_index].frame_offset_bytes = home.frame_offset_bytes;
    }
    Ok(local_storage_slots)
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

// Round `value` up to the smallest extent congruent to `residue (mod alignment)`.
// On x86-64, `call` pushes an 8-byte return address so entry `rsp` is 8 (mod 16);
// subtracting a frame size congruent to 8 (mod 16) restores 16-byte alignment
// before outgoing calls.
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
