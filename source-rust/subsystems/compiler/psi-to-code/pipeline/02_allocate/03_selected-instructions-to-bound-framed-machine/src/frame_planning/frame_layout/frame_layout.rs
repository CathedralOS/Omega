// We assign concrete stack-frame geometry, callee-save coordinates, return-address
// custody, and stack-probe plans for every function after register allocation and
// before frame-protocol or body encoding.
//
// `stage_target_frame_layout` drives three steps:
//   1. `prepare_frame_demands` collects per-function call presence, link-register
//      writes, local overlay groups, and stable-address loans from the
//      post-allocation machine plan.
//   2. `derive_frame_layout` verifies root and function-roster identity across
//      the machine plan, callee-saved requirements, and abstract callee-save
//      storage, then runs `function_layout` per function (in parallel when the
//      worker budget allows).
//   3. Inside `function_layout`, we validate outgoing ABI slots (plus the maximum
//      shadow area required by any call in the function), place locals/spills with
//      padding reuse and overlay sharing via `place_storage`, align the total
//      frame to the ABI stack residue (or keep leaf spill-only System V frames
//      inside the 128-byte red zone), top-align x86-64 callee-save slots above
//      locals, verify non-overlay local disjointness, and compute the OS stack-
//      commit probe cadence.
//   4. On default builds we seal the derived layout directly; only `audit` builds
//      replay the derivation through `frame_admission::frame_layout`.

// Scope boundary: this module owns stack coordinates and unwind metadata only.
// Choosing prologue/epilogue machine instructions and recording their state
// effects belongs to `frame_protocol`; emitting bytes belongs to `native-encoding`.

// Provenance: word-sized scalar and RISC-V LP64D frame planners live alongside
// this module in `scalar.rs`, shared low-to-high area packing lives in
// `storage.rs`, callee-save slot derivation lives in `callee_save_storage.rs`,
// and contract tests live in `tests.rs`.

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

mod allocated_facts;
mod callee_save_storage;
mod scalar;
mod storage;

pub(crate) use allocated_facts::{
    StreamedAllocatedFactsAcc, bind_allocated_facts, verify_allocated_facts,
};
pub(crate) use callee_save_storage::{
    derive_storage_function, stage_non_authoritative_callee_save_storage,
};
pub use scalar::{Riscv64Frame, ScalarFrame, plan_riscv64_frame_extended, plan_scalar_frame};
use storage::{FrameArea, place_storage};

/// Derive the frame layout. `function_layout` enforces the slot, alignment,
/// overflow and frame-size rules while it places each function, so only a body
/// that retains its stage inputs (`audit`) replays them through frame admission.
pub(crate) fn stage_target_frame_layout(
    machine: &Arc<PostAllocationMachinePlan>,
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    selected_functions: &selected_instructions::SelectedFunctions,
    requirements: &AllocatedCalleeSavedRequirements,
    storage: &ValidatedNonAuthoritativeCalleeSaveStorage,
    environment: &ValidatedTargetRegisterEnvironment,
    policy: TargetFrameLayoutPolicy,
    audit: bool,
) -> Result<ValidatedTargetFrameLayout, TargetFrameLayoutError> {
    let prove_vex_xmm_saves = || {
        if environment.target().architecture == target::Architecture::X86_64 {
            let vec256_class = environment
                .physical()
                .model()
                .view_named("ymm0")
                .map(|view| view.class);
            selected_instruction_analyses::feature_availability::frame_avx_entries(
                selected_functions,
                contracts,
                vec256_class,
            )
        } else {
            vec![false; machine.functions().len()]
        }
    };
    let demands = Arc::new(prepare_frame_demands(machine, environment)?);
    let use_vex_xmm_saves = prove_vex_xmm_saves();
    let plan = derive_frame_layout(
        machine,
        &demands,
        &use_vex_xmm_saves,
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
    use_vex_xmm_saves: &[bool],
    requirements: &AllocatedCalleeSavedRequirements,
    storage: &ValidatedNonAuthoritativeCalleeSaveStorage,
    environment: &ValidatedTargetRegisterEnvironment,
    policy: TargetFrameLayoutPolicy,
) -> Result<TargetFrameLayoutPlan, TargetFrameLayoutError> {
    fn eq_arc<T: PartialEq>(left: &Arc<T>, right: &Arc<T>) -> bool {
        Arc::ptr_eq(left, right) || **left == **right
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

    if machine_plan.functions().len() != requirement_plan.functions.len()
        || machine_plan.functions().len() != storage_plan.functions.len()
    {
        return Err(TargetFrameLayoutError::FunctionRosterMismatch);
    }

    let machines = machine_plan.functions();
    let functions = if machines.is_empty() {
        Vec::new()
    } else {
        let constants = resolve_target_frame_constants(environment, requirement_plan.abi)?;
        let layout_one =
            |(index, ((machine_function, requirement_function), storage_function)): (
                usize,
                (
                    (
                        post_allocation_machine::PostAllocationMachineFunction,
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
                let mut layout = function_layout(
                    constants,
                    policy,
                    machine_function.machine,
                    demand.call_shadow_bytes,
                    demand.writes_link_register,
                    demand.uses_uncommitted_stack,
                    machine_function.outgoing_arguments,
                    machine_function.local_storage_slots,
                    &demand.local_overlays,
                    demand.stable_address_loans.clone(),
                    storage_function.abstract_area_bytes,
                    callee_save_slots,
                )?;
                layout.use_vex_xmm_saves = use_vex_xmm_saves.get(index).copied().unwrap_or(false);
                let selected = machine_plan
                    .selected
                    .functions
                    .get(index)
                    .ok_or(TargetFrameLayoutError::FunctionRosterMismatch)?;
                bind_allocated_facts(&mut layout, selected, machine_function, environment)?;
                Ok(layout)
            };
        use worker_budget::prelude::*;
        (0..machines.len())
            .into_par_iter()
            .map(|index| {
                let function = machines
                    .get(index)
                    .ok_or(TargetFrameLayoutError::FunctionRosterMismatch)?;
                layout_one((
                    index,
                    (
                        (function, &requirement_plan.functions[index]),
                        &storage_plan.functions[index],
                    ),
                ))
            })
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
    mut callee_save_slots: Vec<CalleeSaveFrameSlot>,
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
    let (storage, local_storage_slots) = place_storage(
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
                &stable_address_loans,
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
            // System V AMD64 lets a leaf function with no callee-saves, no
            // instructions writing below `rsp` (such as temporary stack bytes
            // or stack-modifying privilege exits), and only ABI-aligned
            // compiler spill slots reside in the 128-byte red zone below `rsp`,
            // avoiding any prologue stack adjustment or stack probes.
            let red_zone_resident = if unwind.abi == FrameAbiPreservationConvention::SystemVAMD64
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
            (
                align_up_frame(used_area_bytes, u64::from(call_site.stack_alignment_bytes))?,
                0,
                return_address,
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

    let committed_bytes = frame_size_bytes - red_zone_resident_bytes;
    let stack_probe = probe_plan(target, committed_bytes)?;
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
        allocated_facts: Default::default(),
        callee_save_slots,
        return_address,
        stack_probe,
        unwind: FrameUnwindPlan {
            restores,
            released_bytes: committed_bytes,
            return_address,
        },
        use_vex_xmm_saves: false,
    })
}

fn place_local_slots(
    area: &mut FrameArea,
    stack_alignment: u16,
    local_storage: &[selected_instructions::SelectedLocalStorageSlot],
    local_overlays: &[u32],
    stable_address_loans: &[selected_instructions::LocalStorageSlotId],
) -> Result<Vec<machine_code::LocalStorageFrameSlot>, TargetFrameLayoutError> {
    let mut padding = LocalFramePadding::default();
    let mut local_storage_slots: Vec<machine_code::LocalStorageFrameSlot> =
        Vec::with_capacity(local_storage.len());
    // Fast O(L log L) duplicate check for functions with many local/spill slots.
    if local_storage.len() > 8 {
        let mut ids: Vec<selected_instructions::LocalStorageSlotId> =
            local_storage.iter().map(|slot| slot.id).collect();
        if !ids.is_sorted() {
            ids.sort_unstable();
        }
        if ids.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(TargetFrameLayoutError::NonCanonicalLayout);
        }
    }
    // Two-pass local placement: first assign offsets to non-overlay owners
    // (reusing alignment gaps recorded in `padding`), then copy each owner's
    // offset to its overlaid members since an owner may appear later in the roster.
    for (index, slot) in local_storage.iter().enumerate() {
        if slot.byte_size == 0
            || !slot.alignment.is_power_of_two()
            || (local_storage.len() <= 8
                && local_storage[..index]
                    .iter()
                    .any(|earlier| earlier.id == slot.id))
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
    if stable_address_loans
        .iter()
        .any(|loan| !local_storage_slots.iter().any(|slot| slot.id == *loan))
    {
        return Err(TargetFrameLayoutError::NonCanonicalLayout);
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
