// Support module resolving symbolic frame/pointer addresses against `TargetFrameLayoutPlan` and checking submitted `ResolvedPhysicalAddress` equations during replay.

use crate::OptimizedSelectedFormEncodingError as Error;
use machine_code::{FunctionTargetFrameLayout, ResolvedPhysicalAddress, TargetFrameLayoutPlan};
use post_allocation_machine::{
    PhysicalAddressOperation as Address, PostAllocationMachineFunction,
    PostAllocationMachineInstruction, PostAllocationMachinePlan,
};
use selected_instructions::{
    FrameSlotAccess, FrameSlotAccessKind, FrameStorageSlotId, LocalStorageSlotId,
    SelectedLocalStorageSlot,
};

fn local_slot_region<'function, 'frame>(
    function: &'function PostAllocationMachineFunction,
    geometry: Option<&'frame FunctionTargetFrameLayout>,
    slot: LocalStorageSlotId,
) -> Result<
    (
        &'frame FunctionTargetFrameLayout,
        u64,
        u32,
        u64,
        &'function SelectedLocalStorageSlot,
    ),
    Error,
> {
    let geometry = require_geometry(function, geometry)?;
    let source = unique(function.local_storage_slots, |entry| entry.id == slot)?;
    let position = unique(&geometry.local_storage_slots, |entry| entry.id == slot)?;
    if source.byte_size != position.size_bytes
        || source.alignment != position.alignment_bytes
        || position.frame_offset_bytes < geometry.outgoing_abi_area.byte_size
    {
        return Err(Error::ArtifactMismatch);
    }
    Ok((
        geometry,
        position.frame_offset_bytes,
        source.byte_size,
        geometry.frame_size_bytes,
        source,
    ))
}

// Independently check the submitted reservation against the unconsumed
// suffix boundary of the last alignment gap. A later slot cannot claim the
// same bytes again, even if its alignment is weaker.
fn check_padding_use(
    gap: &mut std::ops::Range<u64>,
    offset: u64,
    size: u64,
    alignment: u64,
) -> Result<bool, Error> {
    if size > gap.end - gap.start || !(gap.end - size).is_multiple_of(alignment) {
        return Ok(false);
    }
    if offset < gap.start || offset.checked_add(size) != Some(gap.end) {
        return Err(Error::ArtifactMismatch);
    }
    gap.end = offset;
    Ok(true)
}

pub fn validate_frame_root(
    machine: &std::sync::Arc<PostAllocationMachinePlan>,
    frame: Option<&TargetFrameLayoutPlan>,
) -> Result<(), Error> {
    validate_frame_root_with_demands(machine, frame, None)
}

/// Validates the frame root against `machine` and `frame`. When `demands` is
/// supplied by the producer (non-audit builds), reuses its already-computed
/// `local_overlays` after checking root and roster identity instead of
/// recomputing CFG local-lifetime liveness a second time. When `demands` is
/// `None` (audit / independent replay), recomputes overlays from scratch with
/// one hoisted scratch workspace.
pub fn validate_frame_root_with_demands(
    machine: &std::sync::Arc<PostAllocationMachinePlan>,
    frame: Option<&TargetFrameLayoutPlan>,
    demands: Option<&machine_code::frame_demands::MachineFrameDemands>,
) -> Result<(), Error> {
    let Some(frame) = frame else {
        return if machine.functions().iter().all(|function| {
            function.outgoing_arguments.is_empty() && function.local_storage_slots.is_empty()
        }) {
            Ok(())
        } else {
            Err(Error::ArtifactMismatch)
        };
    };
    if !frame.post_allocation_machine.names(machine)
        || frame.target != machine.target
        || frame.register_environment != machine.register_environment
        || frame.physical_register_model != machine.physical_register_model
        || frame.functions.len() != machine.functions().len()
    {
        return Err(Error::ArtifactMismatch);
    }
    if let Some(demands) = demands
        && (!demands.plan.names(machine)
            || demands.target != frame.target
            || demands.register_environment != frame.register_environment
            || demands.physical_register_model != frame.physical_register_model
            || demands.functions.len() != frame.functions.len())
    {
        return Err(Error::ArtifactMismatch);
    }
    // Windows ARM64 keeps preserved registers and the saved link register
    // between the outgoing area and the locals; elsewhere they sit above.
    let low_preservation = frame_admission::frame_layout::frame_unwind_policy(frame.target)
        .is_some_and(|policy| {
            policy.preservation
                == frame_admission::frame_layout::FramePreservationPlacement::BelowLocals
        });
    let mut overlay_scratch = frame_admission::frame_layout::LocalOverlayScratch::default();
    for (index, (row, source)) in frame.functions.iter().zip(&machine.functions()).enumerate() {
        let reused_overlays = match demands {
            Some(demands) => {
                let demand = &demands.functions[index];
                if demand.machine != source.machine {
                    return Err(Error::ArtifactMismatch);
                }
                Some(demand.local_overlays.as_slice())
            }
            None => None,
        };
        validate_function_frame_root(
            row,
            &source,
            machine,
            low_preservation,
            reused_overlays,
            &mut overlay_scratch,
        )?;
    }
    Ok(())
}

fn validate_function_frame_root(
    row: &FunctionTargetFrameLayout,
    source: &PostAllocationMachineFunction,
    machine: &PostAllocationMachinePlan,
    low_preservation: bool,
    reused_overlays: Option<&[u32]>,
    overlay_scratch: &mut frame_admission::frame_layout::LocalOverlayScratch,
) -> Result<(), Error> {
    if row.machine != source.machine
        || row.abi_stack_alignment_bytes == 0
        || !row.abi_stack_alignment_bytes.is_power_of_two()
        || row.outgoing_abi_area.byte_size > row.frame_size_bytes
        || row.red_zone_resident_bytes > row.frame_size_bytes
        || u64::from(row.outgoing_abi_area.shadow_bytes) > row.outgoing_abi_area.byte_size
        || row.local_storage_slots.len() != source.local_storage_slots.len()
    {
        return Err(Error::ArtifactMismatch);
    }
    let saved_link_end = match row.return_address {
        machine_code::ReturnAddressFrameCustody::SavedLinkRegister {
            frame_offset_bytes,
            size_bytes,
            ..
        } => frame_offset_bytes.checked_add(u64::from(size_bytes)),
        machine_code::ReturnAddressFrameCustody::CallerActivationStack { .. }
        | machine_code::ReturnAddressFrameCustody::LiveLinkRegister { .. } => Some(0),
    };
    let saved_end = row
        .callee_save_slots
        .iter()
        .map(|slot| slot.frame_offset_bytes.checked_add(slot.size_bytes))
        .chain([saved_link_end])
        .try_fold(0, |end, slot| slot.map(|slot: u64| end.max(slot)))
        .ok_or(Error::ArtifactMismatch)?;
    let mut local_end = if low_preservation {
        row.outgoing_abi_area.byte_size.max(saved_end)
    } else {
        row.outgoing_abi_area.byte_size
    };
    if row.local_storage_slots.is_empty() {
        if !row.stable_address_loans.is_empty() {
            return Err(Error::ArtifactMismatch);
        }
    } else {
        let computed_overlays;
        let overlays: &[u32] = match reused_overlays {
            Some(overlays) => overlays,
            None => {
                computed_overlays =
                    frame_admission::frame_layout::local_storage_overlays_with_scratch(
                        source,
                        machine.selected.function(source.machine),
                        overlay_scratch,
                    );
                &computed_overlays
            }
        };
        let mut strictly_increasing = true;
        let mut gap = 0..0;
        for (index, (placed, local)) in row
            .local_storage_slots
            .iter()
            .zip(source.local_storage_slots)
            .enumerate()
        {
            let eff_align = frame_admission::frame_layout::local_slot_placement_alignment(
                local.byte_size,
                local.alignment,
                row.abi_stack_alignment_bytes,
            );
            if placed.id != local.id
                || placed.size_bytes != local.byte_size
                || placed.alignment_bytes != local.alignment
                || local.byte_size == 0
                || !local.alignment.is_power_of_two()
                || !placed.frame_offset_bytes.is_multiple_of(eff_align)
            {
                return Err(Error::ArtifactMismatch);
            }
            if index > 0 && row.local_storage_slots[index - 1].id >= local.id {
                strictly_increasing = false;
            }
            if let Some(&backing) = overlays.get(index)
                && backing != machine_code::frame_demands::NO_LOCAL_OVERLAY
            {
                let Some(backing_slot) = row.local_storage_slots.get(backing as usize) else {
                    return Err(Error::ArtifactMismatch);
                };
                if backing_slot.frame_offset_bytes != placed.frame_offset_bytes {
                    return Err(Error::ArtifactMismatch);
                }
                continue;
            }
            let reserved = placed.reserved_size_bytes(row.abi_stack_alignment_bytes);
            if check_padding_use(&mut gap, placed.frame_offset_bytes, reserved, eff_align)? {
                continue;
            }
            if placed
                .frame_offset_bytes
                .checked_sub(local_end)
                .is_none_or(|padding| padding >= eff_align)
            {
                return Err(Error::ArtifactMismatch);
            }
            if placed.frame_offset_bytes > local_end {
                gap = local_end..placed.frame_offset_bytes;
            }
            local_end = placed
                .frame_offset_bytes
                .checked_add(reserved)
                .filter(|end| *end <= row.frame_size_bytes)
                .ok_or(Error::ArtifactMismatch)?;
        }
        if row
            .stable_address_loans
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
        {
            return Err(Error::ArtifactMismatch);
        }
        if strictly_increasing {
            let mut id_cursor = 0usize;
            for loan in &row.stable_address_loans {
                while id_cursor < row.local_storage_slots.len()
                    && row.local_storage_slots[id_cursor].id < *loan
                {
                    id_cursor += 1;
                }
                if id_cursor >= row.local_storage_slots.len()
                    || row.local_storage_slots[id_cursor].id != *loan
                {
                    return Err(Error::ArtifactMismatch);
                }
                id_cursor += 1;
            }
        } else {
            let mut local_ids: Vec<LocalStorageSlotId> = row
                .local_storage_slots
                .iter()
                .map(|placed| placed.id)
                .collect();
            local_ids.sort_unstable();
            if local_ids.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(Error::ArtifactMismatch);
            }
            let mut id_cursor = 0usize;
            for loan in &row.stable_address_loans {
                while id_cursor < local_ids.len() && local_ids[id_cursor] < *loan {
                    id_cursor += 1;
                }
                if id_cursor >= local_ids.len() || local_ids[id_cursor] != *loan {
                    return Err(Error::ArtifactMismatch);
                }
                id_cursor += 1;
            }
        }
    }
    let save_floor = if low_preservation {
        row.outgoing_abi_area.byte_size
    } else {
        local_end
    };
    if matches!(
        row.return_address,
        machine_code::ReturnAddressFrameCustody::SavedLinkRegister {
            frame_offset_bytes,
            size_bytes,
            ..
        } if size_bytes == 0
            || frame_offset_bytes < save_floor
            || frame_offset_bytes
                .checked_add(u64::from(size_bytes))
                .is_none_or(|end| end > row.frame_size_bytes)
    ) {
        return Err(Error::ArtifactMismatch);
    }
    if row.callee_save_slots.iter().any(|slot| {
        slot.frame_offset_bytes < save_floor
            || slot
                .frame_offset_bytes
                .checked_add(slot.size_bytes)
                .is_none_or(|end| end > row.frame_size_bytes)
    }) {
        return Err(Error::ArtifactMismatch);
    }
    Ok(())
}

fn unique<T>(entries: &[T], admits: impl Fn(&T) -> bool) -> Result<&T, Error> {
    let mut found = entries.iter().filter(|entry| admits(entry));
    let only = found.next().ok_or(Error::ArtifactMismatch)?;
    if found.next().is_some() {
        return Err(Error::ArtifactMismatch);
    }
    Ok(only)
}

/// Precomputed monotonicity flags for one function's outgoing/local slot tables,
/// letting `slot_region_ordered` binary-search directly without rescanning
/// `is_sorted_by_key` on every frame instruction.
#[derive(Debug, Clone, Copy, Default)]
pub struct FunctionSlotOrder {
    pub outgoing_sorted: bool,
    pub local_sorted: bool,
    pub frame_local_sorted: bool,
}

impl FunctionSlotOrder {
    pub fn of(
        function: &PostAllocationMachineFunction,
        geometry: Option<&FunctionTargetFrameLayout>,
    ) -> Self {
        Self {
            outgoing_sorted: function
                .outgoing_arguments
                .is_sorted_by_key(|entry| entry.id),
            local_sorted: function
                .local_storage_slots
                .is_sorted_by_key(|entry| entry.id),
            frame_local_sorted: geometry
                .is_some_and(|row| row.local_storage_slots.is_sorted_by_key(|entry| entry.id)),
        }
    }
}

#[inline]
fn unique_by_id<T, K: Ord + Copy>(
    rows: &[T],
    key: K,
    known_sorted: Option<bool>,
    get_key: impl Fn(&T) -> K,
) -> Result<&T, Error> {
    let is_sorted = rows.len() > 4
        && match known_sorted {
            Some(sorted) => sorted,
            None => rows.is_sorted_by_key(&get_key),
        };
    if is_sorted {
        let index = rows
            .binary_search_by_key(&key, &get_key)
            .map_err(|_| Error::ArtifactMismatch)?;
        let duplicate = (index > 0 && get_key(&rows[index - 1]) == key)
            || (index + 1 < rows.len() && get_key(&rows[index + 1]) == key);
        if duplicate {
            return Err(Error::ArtifactMismatch);
        }
        return Ok(&rows[index]);
    }
    unique(rows, |entry| get_key(entry) == key)
}

fn slot_region(
    function: &PostAllocationMachineFunction,
    geometry: &FunctionTargetFrameLayout,
    slot: FrameStorageSlotId,
) -> Result<(u64, u32, u64, bool), Error> {
    slot_region_ordered(function, geometry, slot, None)
}

fn slot_region_ordered(
    function: &PostAllocationMachineFunction,
    geometry: &FunctionTargetFrameLayout,
    slot: FrameStorageSlotId,
    order: Option<FunctionSlotOrder>,
) -> Result<(u64, u32, u64, bool), Error> {
    match slot {
        FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Incoming { .. } => {
            Err(Error::ArtifactMismatch)
        }
        FrameStorageSlotId::Outgoing(id) => {
            let entry = unique_by_id(
                function.outgoing_arguments,
                id,
                order.map(|item| item.outgoing_sorted),
                |entry| entry.id,
            )?;
            Ok((
                u64::from(entry.abi_stack_byte_offset),
                entry.byte_size,
                geometry.outgoing_abi_area.byte_size,
                false,
            ))
        }
        FrameStorageSlotId::Local(id) => {
            let entry = unique_by_id(
                function.local_storage_slots,
                id,
                order.map(|item| item.local_sorted),
                |entry| entry.id,
            )?;
            let position = unique_by_id(
                &geometry.local_storage_slots,
                id,
                order.map(|item| item.frame_local_sorted),
                |entry| entry.id,
            )?;
            if entry.byte_size != position.size_bytes
                || entry.alignment != position.alignment_bytes
                || position.frame_offset_bytes < geometry.outgoing_abi_area.byte_size
            {
                return Err(Error::ArtifactMismatch);
            }
            Ok((
                position.frame_offset_bytes,
                entry.byte_size,
                geometry.frame_size_bytes,
                true,
            ))
        }
    }
}

fn require_geometry<'frame>(
    function: &PostAllocationMachineFunction,
    geometry: Option<&'frame FunctionTargetFrameLayout>,
) -> Result<&'frame FunctionTargetFrameLayout, Error> {
    geometry
        .filter(|row| row.machine == function.machine)
        .ok_or(Error::ArtifactMismatch)
}

fn function_geometry<'frame>(
    function: &PostAllocationMachineFunction,
    frame: Option<&'frame TargetFrameLayoutPlan>,
) -> Result<&'frame FunctionTargetFrameLayout, Error> {
    let rows = &frame.ok_or(Error::ArtifactMismatch)?.functions;
    unique(rows, |row| row.machine == function.machine)
}

fn frame_address_alignment(
    function: &PostAllocationMachineFunction,
    geometry: Option<&FunctionTargetFrameLayout>,
    symbolic: Address,
) -> Result<u16, Error> {
    let Address::Frame(FrameSlotAccess { slot, .. }) = symbolic else {
        return Ok(1);
    };
    let geometry = require_geometry(function, geometry)?;
    let (alignment, start) = match slot {
        FrameStorageSlotId::Local(slot) => {
            let placed = geometry
                .local_storage_slot(slot)
                .ok_or(Error::ArtifactMismatch)?;
            (placed.alignment_bytes, placed.frame_offset_bytes)
        }
        FrameStorageSlotId::Outgoing(slot)
            if slot.role == selected_instructions::OutgoingArgumentSlotRole::ValueCopy =>
        {
            let placed = if function.outgoing_arguments.len() > 4
                && function
                    .outgoing_arguments
                    .is_sorted_by_key(|entry| entry.id)
            {
                function
                    .outgoing_arguments
                    .binary_search_by_key(&slot, |entry| entry.id)
                    .ok()
                    .map(|argument_position| &function.outgoing_arguments[argument_position])
            } else {
                function
                    .outgoing_arguments
                    .iter()
                    .find(|entry| entry.id == slot)
            }
            .ok_or(Error::ArtifactMismatch)?;
            (placed.alignment, u64::from(placed.abi_stack_byte_offset))
        }
        FrameStorageSlotId::ActivationBase
        | FrameStorageSlotId::Incoming { .. }
        | FrameStorageSlotId::Outgoing(_) => return Ok(1),
    };
    if alignment <= geometry.abi_stack_alignment_bytes {
        return Ok(1);
    }
    if geometry.abi_stack_alignment_bytes != 16
        || geometry.red_zone_resident_bytes != 0
        || !alignment.is_power_of_two()
        || !start.is_multiple_of(16)
    {
        return Err(Error::ArtifactMismatch);
    }
    Ok(alignment)
}

fn committed_extent(geometry: &FunctionTargetFrameLayout) -> Result<u64, Error> {
    geometry
        .frame_size_bytes
        .checked_sub(geometry.red_zone_resident_bytes)
        .ok_or(Error::ArtifactMismatch)
}

// Subtract `red_zone_resident_bytes` so slots living in the red zone surface as negative
// displacements below the unadjusted stack pointer.
fn frame_displacement(
    geometry: &FunctionTargetFrameLayout,
    frame_offset_bytes: u64,
) -> Result<i64, Error> {
    i64::try_from(frame_offset_bytes)
        .ok()
        .zip(i64::try_from(geometry.red_zone_resident_bytes).ok())
        .and_then(|(offset, resident)| offset.checked_sub(resident))
        .ok_or(Error::ArtifactMismatch)
}

fn hosted_window_displacement(
    function: &PostAllocationMachineFunction,
    geometry: Option<&FunctionTargetFrameLayout>,
    symbolic: Address,
) -> Result<i64, Error> {
    let (slot, width, alignment) = match symbolic {
        Address::SaveFloatingControl { slot } | Address::RestoreFloatingControl { slot } => {
            (slot, 8_u32, 8_u16)
        }
        Address::HostedWriteByteI32 { slot } => (slot, 1, 1),
        Address::AccessorScalarAccess { .. }
        | Address::LoadPacked { .. }
        | Address::StorePacked { .. }
        | Address::Store { .. }
        | Address::AddressOffset { .. }
        | Address::LoadIndexed { .. }
        | Address::StoreIndexed { .. }
        | Address::CompareMemI64 { .. }
        | Address::CompareMemI64Immediate { .. }
        | Address::AddMemI64 { .. }
        | Address::Load { .. }
        | Address::Frame(_) => return Err(Error::ArtifactMismatch),
    };
    if !matches!(slot, LocalStorageSlotId::Boundary { .. }) {
        return Err(Error::ArtifactMismatch);
    }
    let (geometry, start, size, limit, source) = local_slot_region(function, geometry, slot)?;
    let displacement = frame_displacement(geometry, start)?;
    if size != width
        || source.alignment != alignment
        || !start.is_multiple_of(u64::from(alignment))
        || start
            .checked_add(u64::from(width))
            .is_none_or(|end| end > limit)
        || !(0..=i64::from(i32::MAX)).contains(&displacement)
    {
        return Err(Error::ArtifactMismatch);
    }
    Ok(displacement)
}

fn validate_hosted_window(
    candidate: &ResolvedPhysicalAddress,
    function: &PostAllocationMachineFunction,
    geometry: Option<&FunctionTargetFrameLayout>,
    symbolic: Address,
) -> Result<(), Error> {
    if candidate.displacement != hosted_window_displacement(function, geometry, symbolic)? {
        return Err(Error::ArtifactMismatch);
    }
    Ok(())
}

// Materializing a non-spill local address requires a recorded stable-address loan; private
// spill slots must stay absent from the loan roster.
fn check_address_loan(
    geometry: &FunctionTargetFrameLayout,
    slot: LocalStorageSlotId,
) -> Result<(), Error> {
    let spill = matches!(slot, LocalStorageSlotId::Spill { .. });
    if geometry.stable_address_loans.binary_search(&slot).is_ok() == spill {
        return Err(Error::ArtifactMismatch);
    }
    Ok(())
}

pub fn resolve(
    function: &PostAllocationMachineFunction,
    frame: Option<&TargetFrameLayoutPlan>,
    instruction: &PostAllocationMachineInstruction,
) -> Result<Option<ResolvedPhysicalAddress>, Error> {
    let Some(symbolic) = instruction.address() else {
        return Ok(None);
    };
    let geometry = if needs_frame_geometry(symbolic) {
        Some(function_geometry(function, frame)?)
    } else {
        None
    };
    resolve_with_geometry(function, geometry, instruction)
}

#[inline]
fn needs_frame_geometry(symbolic: Address) -> bool {
    matches!(
        symbolic,
        Address::Frame(_)
            | Address::SaveFloatingControl { .. }
            | Address::RestoreFloatingControl { .. }
            | Address::HostedWriteByteI32 { .. }
    )
}

pub fn resolve_with_geometry(
    function: &PostAllocationMachineFunction,
    geometry: Option<&FunctionTargetFrameLayout>,
    instruction: &PostAllocationMachineInstruction,
) -> Result<Option<ResolvedPhysicalAddress>, Error> {
    resolve_with_geometry_ordered(function, geometry, instruction, None)
}

fn resolve_with_geometry_ordered(
    function: &PostAllocationMachineFunction,
    geometry: Option<&FunctionTargetFrameLayout>,
    instruction: &PostAllocationMachineInstruction,
    order: Option<FunctionSlotOrder>,
) -> Result<Option<ResolvedPhysicalAddress>, Error> {
    let Some(symbolic) = instruction.address() else {
        return Ok(None);
    };
    let frame_alignment_bytes = frame_address_alignment(function, geometry, symbolic)?;
    let displacement = match symbolic {
        Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Address,
            slot: FrameStorageSlotId::ActivationBase,
            byte_offset: 0,
        }) => {
            require_geometry(function, geometry)?;
            0
        }
        Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Address,
            slot:
                FrameStorageSlotId::Incoming {
                    abi_stack_byte_offset,
                    ..
                },
            byte_offset: 0,
        }) => {
            let base_bytes = incoming_frame_base_bytes(function, geometry)?;
            let displacement = base_bytes
                .checked_add(u64::from(abi_stack_byte_offset))
                .filter(|offset| *offset <= i32::MAX as u64)
                .ok_or(Error::ArtifactMismatch)?;
            i64::try_from(displacement).map_err(|_| Error::ArtifactMismatch)?
        }
        Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Load {
                byte_width: byte_size,
            },
            slot:
                FrameStorageSlotId::Incoming {
                    abi_stack_byte_offset,
                    ..
                },
            byte_offset,
        }) if matches!(byte_size, 1 | 2 | 4 | 8 | 16) => {
            let base_bytes = incoming_frame_base_bytes(function, geometry)?;
            let displacement = base_bytes
                .checked_add(u64::from(abi_stack_byte_offset))
                .and_then(|offset| offset.checked_add(u64::from(byte_offset)))
                .filter(|offset| {
                    offset
                        .checked_add(u64::from(byte_size))
                        .is_some_and(|end| end <= i32::MAX as u64)
                })
                .ok_or(Error::ArtifactMismatch)?;
            i64::try_from(displacement).map_err(|_| Error::ArtifactMismatch)?
        }
        Address::SaveFloatingControl { .. }
        | Address::RestoreFloatingControl { .. }
        | Address::HostedWriteByteI32 { .. } => {
            hosted_window_displacement(function, geometry, symbolic)?
        }
        Address::LoadIndexed { byte_offset, .. }
        | Address::StoreIndexed { byte_offset, .. }
        | Address::CompareMemI64 { byte_offset, .. }
        | Address::CompareMemI64Immediate { byte_offset, .. }
        | Address::AddMemI64 { byte_offset, .. } => i64::from(byte_offset),
        Address::AccessorScalarAccess { byte_offset, .. }
        | Address::LoadPacked { byte_offset, .. }
        | Address::StorePacked { byte_offset, .. }
        | Address::AddressOffset { byte_offset, .. } => i64::from(byte_offset),
        Address::Load {
            byte_offset,
            byte_size,
            ..
        }
        | Address::Store {
            byte_offset,
            byte_size,
            ..
        } => {
            if !matches!(byte_size, 1 | 2 | 4 | 8) {
                return Err(Error::ArtifactMismatch);
            }
            i64::from(byte_offset)
        }
        Address::Frame(FrameSlotAccess {
            slot,
            byte_offset,
            access,
        }) => {
            let geometry = require_geometry(function, geometry)?;
            if let (FrameSlotAccessKind::Address, FrameStorageSlotId::Local(id)) = (access, slot) {
                check_address_loan(geometry, id)?;
            }
            let (start, size, limit, local) = slot_region_ordered(function, geometry, slot, order)?;
            let width = u32::from(access.direct_byte_width().unwrap_or(0));
            if (!local && byte_offset >= size)
                || byte_offset.checked_add(width).is_none_or(|end| end > size)
            {
                return Err(Error::ArtifactMismatch);
            }
            let frame_offset = start
                .checked_add(if frame_alignment_bytes == 1 {
                    u64::from(byte_offset)
                } else {
                    0
                })
                .ok_or(Error::ArtifactMismatch)?;
            if frame_offset
                .checked_add(u64::from(width))
                .is_none_or(|end| end > limit)
            {
                return Err(Error::ArtifactMismatch);
            }
            let displacement = frame_displacement(geometry, frame_offset)?;
            if i32::try_from(displacement).is_err() {
                return Err(Error::ArtifactMismatch);
            }
            displacement
        }
    };
    Ok(Some(ResolvedPhysicalAddress {
        symbolic,
        displacement,
        frame_alignment_bytes,
    }))
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct LocalSlotKey(LocalStorageSlotId);

impl arena::FnvKey for LocalSlotKey {
    #[inline]
    fn fnv1a_hash(self) -> u64 {
        const BASIS: u64 = 0xcbf2_9ce4_8422_2325;
        match self.0 {
            LocalStorageSlotId::InvocationResult { edge } => {
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 0), edge.get())
            }
            LocalStorageSlotId::InvocationArgument {
                edge,
                argument_index,
            } => arena::fnv1a_mix_u32(
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 1), edge.get()),
                argument_index,
            ),
            LocalStorageSlotId::StructuralParameter { place } => {
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 2), place.get())
            }
            LocalStorageSlotId::StructuralBlockParameter { block, place } => arena::fnv1a_mix_u64(
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 3), block.get()),
                place.get(),
            ),
            LocalStorageSlotId::Spill { register } => {
                arena::fnv1a_mix_u32(arena::fnv1a_mix_u32(BASIS, 4), register.0)
            }
            LocalStorageSlotId::Structural { operation, place } => arena::fnv1a_mix_u64(
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 5), operation.get()),
                place.get(),
            ),
            LocalStorageSlotId::StructuralCallArgument {
                operation,
                argument_index,
            } => arena::fnv1a_mix_u32(
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 6), operation.get()),
                argument_index,
            ),
            LocalStorageSlotId::EdgeSnapshot {
                edge,
                binding_index,
            } => arena::fnv1a_mix_u32(
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 7), edge.get()),
                binding_index,
            ),
            LocalStorageSlotId::Boundary { operation } => {
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 8), operation.get())
            }
            LocalStorageSlotId::BoundaryResult { operation } => {
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 9), operation.get())
            }
            LocalStorageSlotId::Inlined {
                call_site,
                slot_index,
            } => arena::fnv1a_mix_u32(
                arena::fnv1a_mix_u32(arena::fnv1a_mix_u32(BASIS, 10), call_site),
                slot_index,
            ),
            LocalStorageSlotId::WideScalar { value } => {
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 11), value.get())
            }
            LocalStorageSlotId::WideScratch { operation, slot } => arena::fnv1a_mix_u32(
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 12), operation.get()),
                slot,
            ),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct OutgoingSlotKey(selected_instructions::OutgoingArgumentSlotId);

impl arena::FnvKey for OutgoingSlotKey {
    #[inline]
    fn fnv1a_hash(self) -> u64 {
        const BASIS: u64 = 0xcbf2_9ce4_8422_2325;
        let hash = match self.0.invocation_site {
            semantic_vocabulary::InvocationSite::Operation(operation) => {
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 0), operation.get())
            }
            semantic_vocabulary::InvocationSite::ExternalCompletion(edge) => {
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 1), edge.get())
            }
            semantic_vocabulary::InvocationSite::InvokeNoNormal(edge) => {
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 2), edge.get())
            }
            semantic_vocabulary::InvocationSite::Cleanup {
                edge,
                action_ordinal,
            } => arena::fnv1a_mix_u32(
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(BASIS, 3), edge.get()),
                action_ordinal,
            ),
        };
        let role_tag = match self.0.role {
            selected_instructions::OutgoingArgumentSlotRole::Argument => 0u32,
            selected_instructions::OutgoingArgumentSlotRole::ValueCopy => 1u32,
        };
        arena::fnv1a_mix_u32(arena::fnv1a_mix_u32(hash, self.0.argument_index), role_tag)
    }
}

#[derive(Clone, Copy)]
struct LocalSlotInfo {
    frame_offset_bytes: u64,
    size_bytes: u32,
    frame_alignment_bytes: u16,
    has_address_loan: bool,
}

#[derive(Clone, Copy)]
struct OutgoingSlotInfo {
    abi_stack_byte_offset: u64,
    byte_size: u32,
    frame_alignment_bytes: u16,
}

/// Recycled per-function slot lookup table built once before encoding a function's
/// instructions so every frame instruction resolves offset, size, alignment, and
/// loan checks in a single lookup instead of scanning slot tables 3-4 times per row.
#[derive(Default)]
pub struct FunctionSlotTable {
    locals: arena::FlatFnvMap<LocalSlotKey, LocalSlotInfo>,
    outgoing: arena::FlatFnvMap<OutgoingSlotKey, OutgoingSlotInfo>,
    frame_size_bytes: u64,
    outgoing_area_bytes: u64,
    outgoing_shadow_bytes: u64,
    red_zone_resident_bytes: u64,
    has_geometry: bool,
    order: FunctionSlotOrder,
}

impl FunctionSlotTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn prepare(
        &mut self,
        function: &PostAllocationMachineFunction,
        geometry: Option<&FunctionTargetFrameLayout>,
    ) {
        self.locals.clear();
        self.outgoing.clear();
        self.has_geometry = false;
        self.order = FunctionSlotOrder::of(function, geometry);
        let Some(geometry) = geometry.filter(|row| row.machine == function.machine) else {
            return;
        };
        self.has_geometry = true;
        self.frame_size_bytes = geometry.frame_size_bytes;
        self.outgoing_area_bytes = geometry.outgoing_abi_area.byte_size;
        self.outgoing_shadow_bytes = u64::from(geometry.outgoing_abi_area.shadow_bytes);
        self.red_zone_resident_bytes = geometry.red_zone_resident_bytes;

        let abi_align = geometry.abi_stack_alignment_bytes;
        let red_zone = geometry.red_zone_resident_bytes;
        for entry in function.local_storage_slots {
            let Ok(position) = unique_by_id(
                &geometry.local_storage_slots,
                entry.id,
                Some(self.order.frame_local_sorted),
                |row| row.id,
            ) else {
                continue;
            };
            if entry.byte_size != position.size_bytes
                || entry.alignment != position.alignment_bytes
                || position.frame_offset_bytes < geometry.outgoing_abi_area.byte_size
            {
                continue;
            }
            let frame_alignment_bytes = if position.alignment_bytes <= abi_align {
                1
            } else if abi_align == 16
                && red_zone == 0
                && position.alignment_bytes.is_power_of_two()
                && position.frame_offset_bytes.is_multiple_of(16)
            {
                position.alignment_bytes
            } else {
                continue;
            };
            let has_address_loan = check_address_loan(geometry, entry.id).is_ok();
            let key = LocalSlotKey(entry.id);
            if !self.locals.contains_key(key) {
                self.locals.insert(
                    key,
                    LocalSlotInfo {
                        frame_offset_bytes: position.frame_offset_bytes,
                        size_bytes: entry.byte_size,
                        frame_alignment_bytes,
                        has_address_loan,
                    },
                );
            }
        }

        for entry in function.outgoing_arguments {
            let frame_alignment_bytes = if entry.id.role
                == selected_instructions::OutgoingArgumentSlotRole::ValueCopy
                && entry.alignment > abi_align
            {
                if abi_align == 16
                    && red_zone == 0
                    && entry.alignment.is_power_of_two()
                    && u64::from(entry.abi_stack_byte_offset).is_multiple_of(16)
                {
                    entry.alignment
                } else {
                    continue;
                }
            } else {
                1
            };
            let key = OutgoingSlotKey(entry.id);
            if !self.outgoing.contains_key(key) {
                self.outgoing.insert(
                    key,
                    OutgoingSlotInfo {
                        abi_stack_byte_offset: u64::from(entry.abi_stack_byte_offset),
                        byte_size: entry.byte_size,
                        frame_alignment_bytes,
                    },
                );
            }
        }
    }

    #[inline]
    fn find_local(&self, id: LocalStorageSlotId) -> Option<&LocalSlotInfo> {
        self.locals.get(LocalSlotKey(id))
    }

    #[inline]
    fn find_outgoing(
        &self,
        id: selected_instructions::OutgoingArgumentSlotId,
    ) -> Option<&OutgoingSlotInfo> {
        self.outgoing.get(OutgoingSlotKey(id))
    }
}

/// Resolve a symbolic instruction address and enforce every frame-address
/// invariant in a single pass using the prebuilt `table` fast path, falling
/// back to ordered geometry validation for non-fast-path address shapes.
#[inline]
pub fn resolve_and_validate(
    function: &PostAllocationMachineFunction,
    geometry: Option<&FunctionTargetFrameLayout>,
    instruction: &PostAllocationMachineInstruction,
    table: &FunctionSlotTable,
) -> Result<Option<ResolvedPhysicalAddress>, Error> {
    let Some(symbolic) = instruction.address() else {
        return Ok(None);
    };
    if table.has_geometry {
        match symbolic {
            Address::Frame(FrameSlotAccess {
                slot: FrameStorageSlotId::Local(id),
                byte_offset,
                access,
            }) => {
                if let Some(info) = table.find_local(id) {
                    let width = u32::from(access.direct_byte_width().unwrap_or(0));
                    let is_address = matches!(access, FrameSlotAccessKind::Address);
                    if info.frame_alignment_bytes == 1
                        && (!is_address || info.has_address_loan)
                        && byte_offset
                            .checked_add(width)
                            .is_some_and(|end| end <= info.size_bytes)
                    {
                        let frame_offset_bytes = info.frame_offset_bytes + u64::from(byte_offset);
                        if frame_offset_bytes >= table.outgoing_shadow_bytes
                            && frame_offset_bytes <= table.frame_size_bytes
                            && u64::from(width)
                                <= table.frame_size_bytes.saturating_sub(frame_offset_bytes)
                            && let (Ok(offset_i64), Ok(res_i64)) = (
                                i64::try_from(frame_offset_bytes),
                                i64::try_from(table.red_zone_resident_bytes),
                            )
                            && let Some(displacement) = offset_i64.checked_sub(res_i64)
                            && i32::try_from(displacement).is_ok()
                        {
                            return Ok(Some(ResolvedPhysicalAddress {
                                symbolic,
                                displacement,
                                frame_alignment_bytes: info.frame_alignment_bytes,
                            }));
                        }
                    }
                }
            }
            Address::Frame(FrameSlotAccess {
                slot: FrameStorageSlotId::Outgoing(id),
                byte_offset,
                access,
            }) => {
                if let Some(info) = table.find_outgoing(id) {
                    let width = u32::from(access.direct_byte_width().unwrap_or(0));
                    if info.frame_alignment_bytes == 1
                        && byte_offset < info.byte_size
                        && byte_offset
                            .checked_add(width)
                            .is_some_and(|end| end <= info.byte_size)
                    {
                        let frame_offset_bytes =
                            info.abi_stack_byte_offset + u64::from(byte_offset);
                        if frame_offset_bytes <= table.outgoing_area_bytes
                            && let (Ok(offset_i64), Ok(res_i64)) = (
                                i64::try_from(frame_offset_bytes),
                                i64::try_from(table.red_zone_resident_bytes),
                            )
                            && let Some(displacement) = offset_i64.checked_sub(res_i64)
                            && i32::try_from(displacement).is_ok()
                        {
                            return Ok(Some(ResolvedPhysicalAddress {
                                symbolic,
                                displacement,
                                frame_alignment_bytes: info.frame_alignment_bytes,
                            }));
                        }
                    }
                }
            }
            Address::Load {
                base_operand: 0,
                byte_offset,
                byte_size: 1 | 2 | 4 | 8,
                ..
            }
            | Address::Store {
                base_operand: 0,
                byte_offset,
                byte_size: 1 | 2 | 4 | 8,
                ..
            }
            | Address::LoadPacked {
                base_operand: 0,
                byte_offset,
                ..
            }
            | Address::StorePacked {
                base_operand: 0,
                byte_offset,
                ..
            }
            | Address::AddressOffset {
                base_operand: 0,
                byte_offset,
                ..
            } => {
                return Ok(Some(ResolvedPhysicalAddress {
                    symbolic,
                    displacement: i64::from(byte_offset),
                    frame_alignment_bytes: 1,
                }));
            }
            Address::LoadIndexed {
                base_operand: 0,
                index_operand: 1,
                byte_offset,
                byte_size: 1 | 2 | 4 | 8,
                scale: 1 | 2 | 4 | 8,
                ..
            }
            | Address::StoreIndexed {
                base_operand: 0,
                index_operand: 1,
                byte_offset,
                byte_size: 1 | 2 | 4 | 8,
                scale: 1 | 2 | 4 | 8,
                ..
            }
            | Address::CompareMemI64 {
                base_operand: 1,
                byte_offset,
                ..
            }
            | Address::AddMemI64 {
                base_operand: 1,
                byte_offset,
                ..
            }
            | Address::CompareMemI64Immediate {
                base_operand: 0,
                byte_offset,
                byte_size: 1 | 8,
                ..
            } => {
                return Ok(Some(ResolvedPhysicalAddress {
                    symbolic,
                    displacement: i64::from(byte_offset),
                    frame_alignment_bytes: 1,
                }));
            }
            Address::Frame(FrameSlotAccess {
                slot: FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Incoming { .. },
                ..
            })
            | Address::SaveFloatingControl { .. }
            | Address::RestoreFloatingControl { .. }
            | Address::HostedWriteByteI32 { .. }
            | Address::Load { .. }
            | Address::Store { .. }
            | Address::AddressOffset { .. }
            | Address::LoadIndexed { .. }
            | Address::StoreIndexed { .. }
            | Address::CompareMemI64 { .. }
            | Address::AddMemI64 { .. }
            | Address::CompareMemI64Immediate { .. }
            | Address::LoadPacked { .. }
            | Address::StorePacked { .. }
            | Address::AccessorScalarAccess { .. } => {}
        }
    }
    resolve_and_validate_ordered_fallback(function, geometry, instruction, table.order)
}

fn resolve_and_validate_ordered_fallback(
    function: &PostAllocationMachineFunction,
    geometry: Option<&FunctionTargetFrameLayout>,
    instruction: &PostAllocationMachineInstruction,
    order: FunctionSlotOrder,
) -> Result<Option<ResolvedPhysicalAddress>, Error> {
    let Some(symbolic) = instruction.address() else {
        return Ok(None);
    };
    let candidate = resolve_with_geometry_ordered(function, geometry, instruction, Some(order))?;
    let Some(resolved) = candidate else {
        return Err(Error::ArtifactMismatch);
    };
    // Verify the non-frame address-shape constraints that `validate_address_with_geometry`
    // enforces without repeating geometry, loan, or slot-region lookups.
    match symbolic {
        Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Address,
            slot: FrameStorageSlotId::ActivationBase,
            byte_offset: 0,
        }) => {
            if resolved.displacement != 0 || resolved.frame_alignment_bytes != 1 {
                return Err(Error::ArtifactMismatch);
            }
        }
        Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Address,
            slot: FrameStorageSlotId::Incoming { .. },
            byte_offset: 0,
        })
        | Address::Frame(FrameSlotAccess {
            access:
                FrameSlotAccessKind::Load {
                    byte_width: 1 | 2 | 4 | 8 | 16,
                },
            slot: FrameStorageSlotId::Incoming { .. },
            ..
        })
        | Address::SaveFloatingControl { .. }
        | Address::RestoreFloatingControl { .. }
        | Address::HostedWriteByteI32 { .. } => {}
        Address::AccessorScalarAccess {
            base_operand: 0,
            form,
            ..
        } if form.ordinary_semantic().is_some() => {}
        Address::Load {
            base_operand: 0,
            byte_size: 1 | 2 | 4 | 8,
            ..
        }
        | Address::Store {
            base_operand: 0,
            byte_size: 1 | 2 | 4 | 8,
            ..
        }
        | Address::AddressOffset {
            base_operand: 0, ..
        }
        | Address::LoadIndexed {
            base_operand: 0,
            index_operand: 1,
            byte_size: 1 | 2 | 4 | 8,
            scale: 1 | 2 | 4 | 8,
            ..
        }
        | Address::StoreIndexed {
            base_operand: 0,
            index_operand: 1,
            byte_size: 1 | 2 | 4 | 8,
            scale: 1 | 2 | 4 | 8,
            ..
        }
        | Address::CompareMemI64 {
            base_operand: 1, ..
        }
        | Address::AddMemI64 {
            base_operand: 1, ..
        }
        | Address::CompareMemI64Immediate {
            base_operand: 0,
            byte_size: 1 | 8,
            ..
        }
        | Address::LoadPacked {
            base_operand: 0, ..
        }
        | Address::StorePacked {
            base_operand: 0, ..
        } => {}
        Address::Frame(FrameSlotAccess {
            byte_offset,
            access,
            slot,
        }) => {
            let geometry = require_geometry(function, geometry)?;
            let local = matches!(slot, FrameStorageSlotId::Local(_));
            let width = u64::from(access.direct_byte_width().unwrap_or(0));
            let resident = i64::try_from(geometry.red_zone_resident_bytes)
                .map_err(|_| Error::ArtifactMismatch)?;
            let frame_offset = resolved
                .displacement
                .checked_add(resident)
                .and_then(|value| u64::try_from(value).ok())
                .ok_or(Error::ArtifactMismatch)?;
            let _ = byte_offset;
            if local && frame_offset < u64::from(geometry.outgoing_abi_area.shadow_bytes) {
                return Err(Error::ArtifactMismatch);
            }
            if width > geometry.frame_size_bytes.saturating_sub(frame_offset) && local {
                return Err(Error::ArtifactMismatch);
            }
        }
        Address::AccessorScalarAccess { .. }
        | Address::Load { .. }
        | Address::Store { .. }
        | Address::AddressOffset { .. }
        | Address::LoadIndexed { .. }
        | Address::StoreIndexed { .. }
        | Address::CompareMemI64 { .. }
        | Address::AddMemI64 { .. }
        | Address::CompareMemI64Immediate { .. }
        | Address::LoadPacked { .. }
        | Address::StorePacked { .. } => return Err(Error::ArtifactMismatch),
    }
    Ok(Some(resolved))
}

pub fn validate_address(
    function: &PostAllocationMachineFunction,
    frame: Option<&TargetFrameLayoutPlan>,
    instruction: &PostAllocationMachineInstruction,
    candidate: Option<ResolvedPhysicalAddress>,
) -> Result<(), Error> {
    let Some(symbolic) = instruction.address() else {
        return if candidate.is_none() {
            Ok(())
        } else {
            Err(Error::ArtifactMismatch)
        };
    };
    let geometry = if needs_frame_geometry(symbolic) {
        Some(function_geometry(function, frame)?)
    } else {
        None
    };
    validate_address_with_geometry(function, geometry, instruction, candidate)
}

pub fn validate_address_with_geometry(
    function: &PostAllocationMachineFunction,
    geometry: Option<&FunctionTargetFrameLayout>,
    instruction: &PostAllocationMachineInstruction,
    candidate: Option<ResolvedPhysicalAddress>,
) -> Result<(), Error> {
    let (Some(symbolic), Some(candidate)) = (instruction.address(), candidate) else {
        return if instruction.address.is_none() && candidate.is_none() {
            Ok(())
        } else {
            Err(Error::ArtifactMismatch)
        };
    };
    if candidate.symbolic != symbolic
        || candidate.frame_alignment_bytes != frame_address_alignment(function, geometry, symbolic)?
    {
        return Err(Error::ArtifactMismatch);
    }
    match symbolic {
        Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Address,
            slot: FrameStorageSlotId::ActivationBase,
            byte_offset: 0,
        }) => {
            require_geometry(function, geometry)?;
            if candidate.displacement != 0 || candidate.frame_alignment_bytes != 1 {
                return Err(Error::ArtifactMismatch);
            }
            Ok(())
        }
        Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Address,
            slot:
                FrameStorageSlotId::Incoming {
                    abi_stack_byte_offset,
                    ..
                },
            byte_offset: 0,
        }) => {
            let base_bytes = incoming_frame_base_bytes(function, geometry)?;
            let base = i64::try_from(base_bytes).map_err(|_| Error::ArtifactMismatch)?;
            let incoming_offset = candidate.displacement.checked_sub(base);
            if incoming_offset != Some(i64::from(abi_stack_byte_offset))
                || !(0..=i64::from(i32::MAX)).contains(&candidate.displacement)
            {
                return Err(Error::ArtifactMismatch);
            }
            Ok(())
        }
        Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Load {
                byte_width: byte_size,
            },
            slot:
                FrameStorageSlotId::Incoming {
                    abi_stack_byte_offset,
                    ..
                },
            byte_offset,
        }) if matches!(byte_size, 1 | 2 | 4 | 8 | 16) => {
            let base_bytes = incoming_frame_base_bytes(function, geometry)?;
            let expected = base_bytes
                .checked_add(u64::from(abi_stack_byte_offset))
                .and_then(|offset| offset.checked_add(u64::from(byte_offset)))
                .filter(|offset| {
                    offset
                        .checked_add(u64::from(byte_size))
                        .is_some_and(|end| end <= i32::MAX as u64)
                })
                .ok_or(Error::ArtifactMismatch)?;
            if i64::try_from(expected).ok() != Some(candidate.displacement) {
                return Err(Error::ArtifactMismatch);
            }
            Ok(())
        }
        Address::SaveFloatingControl { .. }
        | Address::RestoreFloatingControl { .. }
        | Address::HostedWriteByteI32 { .. } => {
            validate_hosted_window(&candidate, function, geometry, symbolic)
        }
        Address::AccessorScalarAccess {
            base_operand: 0,
            byte_offset,
            form,
            ..
        } if form.ordinary_semantic().is_some()
            && candidate.displacement == i64::from(byte_offset) =>
        {
            Ok(())
        }
        Address::Load {
            base_operand: 0,
            byte_offset,
            byte_size,
        }
        | Address::Store {
            base_operand: 0,
            byte_offset,
            byte_size,
        } if matches!(byte_size, 1 | 2 | 4 | 8)
            && candidate.displacement == i64::from(byte_offset) =>
        {
            Ok(())
        }
        Address::AddressOffset {
            base_operand: 0,
            byte_offset,
        } if candidate.displacement == i64::from(byte_offset) => Ok(()),
        Address::LoadIndexed {
            base_operand: 0,
            index_operand: 1,
            byte_offset,
            byte_size: 1 | 2 | 4 | 8,
            scale: 1 | 2 | 4 | 8,
        }
        | Address::StoreIndexed {
            base_operand: 0,
            index_operand: 1,
            byte_offset,
            byte_size: 1 | 2 | 4 | 8,
            scale: 1 | 2 | 4 | 8,
        } if candidate.displacement == i64::from(byte_offset) => Ok(()),
        Address::CompareMemI64 {
            base_operand: 1,
            byte_offset,
            ..
        }
        | Address::AddMemI64 {
            base_operand: 1,
            byte_offset,
        }
        | Address::CompareMemI64Immediate {
            base_operand: 0,
            byte_offset,
            byte_size: 1 | 8,
        } if candidate.displacement == i64::from(byte_offset) => Ok(()),
        Address::LoadPacked {
            base_operand: 0,
            byte_offset,
            ..
        }
        | Address::StorePacked {
            base_operand: 0,
            byte_offset,
            ..
        } if candidate.displacement == i64::from(byte_offset) => Ok(()),
        Address::Frame(FrameSlotAccess {
            slot,
            byte_offset,
            access,
        }) => {
            let geometry = require_geometry(function, geometry)?;
            if let (FrameSlotAccessKind::Address, FrameStorageSlotId::Local(id)) = (access, slot) {
                check_address_loan(geometry, id)?;
            }
            let (start, size, limit, local) = slot_region(function, geometry, slot)?;
            let width = u64::from(access.direct_byte_width().unwrap_or(0));
            let resident = i64::try_from(geometry.red_zone_resident_bytes)
                .map_err(|_| Error::ArtifactMismatch)?;
            let frame_offset = candidate
                .displacement
                .checked_add(resident)
                .and_then(|value| u64::try_from(value).ok());
            if frame_offset.and_then(|offset| offset.checked_sub(start))
                != Some(if candidate.frame_alignment_bytes == 1 {
                    u64::from(byte_offset)
                } else {
                    0
                })
                || (!local && byte_offset >= size)
                || u64::from(byte_offset) + width > u64::from(size)
                || frame_offset.is_none_or(|offset| {
                    (local && offset < u64::from(geometry.outgoing_abi_area.shadow_bytes))
                        || offset + width > limit
                })
                || i32::try_from(candidate.displacement).is_err()
            {
                return Err(Error::ArtifactMismatch);
            }
            Ok(())
        }
        Address::AccessorScalarAccess { .. }
        | Address::LoadPacked { .. }
        | Address::StorePacked { .. }
        | Address::Store { .. }
        | Address::AddressOffset { .. }
        | Address::LoadIndexed { .. }
        | Address::StoreIndexed { .. }
        | Address::CompareMemI64 { .. }
        | Address::CompareMemI64Immediate { .. }
        | Address::AddMemI64 { .. }
        | Address::Load { .. } => Err(Error::ArtifactMismatch),
    }
}

fn incoming_frame_base_bytes(
    function: &PostAllocationMachineFunction,
    geometry: Option<&FunctionTargetFrameLayout>,
) -> Result<u64, Error> {
    let geometry = require_geometry(function, geometry)?;
    let committed = committed_extent(geometry)?;
    let return_address_bytes = match geometry.return_address {
        machine_code::ReturnAddressFrameCustody::CallerActivationStack { size_bytes, .. } => {
            u64::from(size_bytes)
        }
        machine_code::ReturnAddressFrameCustody::SavedLinkRegister { .. }
        | machine_code::ReturnAddressFrameCustody::LiveLinkRegister { .. } => 0,
    };
    committed
        .checked_add(return_address_bytes)
        .ok_or(Error::ArtifactMismatch)
}

#[cfg(test)]
mod tests {
    #[test]
    fn padding_requires_an_exact_aligned_reservation() {
        let mut gap = 8..16;
        assert!(!super::check_padding_use(&mut gap, 32, 4, 8).unwrap());
        assert!(super::check_padding_use(&mut gap, 8, 4, 4).is_err());
        assert!(super::check_padding_use(&mut gap, 32, 4, 4).is_err());
        assert!(super::check_padding_use(&mut gap, 12, 4, 4).unwrap());
        assert!(super::check_padding_use(&mut gap, 12, 4, 4).is_err());
        assert!(super::check_padding_use(&mut gap, 8, 4, 4).unwrap());
        assert!(!super::check_padding_use(&mut gap, 32, 4, 4).unwrap());
    }

    use selected_instructions::{
        LocalStorageSlotId, MachineAlternative, MachineAlternativeApplicability,
        MachineAlternativeFamily, MachineAlternativeKey, MachineEncodedEffects,
        MachineLatencyKnowledge, MachineSizeKnowledge, SelectedInstructionId,
        SelectedLocalStorageSlot,
    };
    use semantic_vocabulary::{MachineId, OperationId, PlaceId};

    use super::{
        Address, FrameSlotAccess, FrameSlotAccessKind, FrameStorageSlotId,
        FunctionTargetFrameLayout, ResolvedPhysicalAddress, TargetFrameLayoutPlan,
    };
    use post_allocation_machine::MachineRows;
    use post_allocation_machine::editable::{EditableFunction, EditableInstruction};

    fn resolve(
        function: &EditableFunction,
        frame: Option<&TargetFrameLayoutPlan>,
        instruction: &EditableInstruction,
    ) -> Result<Option<ResolvedPhysicalAddress>, super::Error> {
        let rows = MachineRows::from_editable(std::slice::from_ref(function));
        super::resolve(&rows.functions().at(0), frame, &instruction.view())
    }

    fn validate_address(
        function: &EditableFunction,
        frame: Option<&TargetFrameLayoutPlan>,
        instruction: &EditableInstruction,
        candidate: Option<ResolvedPhysicalAddress>,
    ) -> Result<(), super::Error> {
        let rows = MachineRows::from_editable(std::slice::from_ref(function));
        super::validate_address(
            &rows.functions().at(0),
            frame,
            &instruction.view(),
            candidate,
        )
    }

    fn fixture() -> (EditableFunction, TargetFrameLayoutPlan, EditableInstruction) {
        let id = LocalStorageSlotId::Structural {
            operation: OperationId::new(3).unwrap(),
            place: PlaceId::new(5).unwrap(),
        };
        let machine = MachineId::new(1).unwrap();
        let function = EditableFunction {
            machine,
            outgoing_arguments: Vec::new(),
            local_storage_slots: vec![SelectedLocalStorageSlot {
                id,
                byte_size: 16,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(id),
            }],
            blocks: Vec::new(),
        };
        let frame =
            machine_code::test_support::placeholder_frame_plan(vec![FunctionTargetFrameLayout {
                machine,
                contains_call: false,
                stack_pointer: register_model::RegisterViewId(0),
                pre_call_stack_alignment: 16,
                frame_size_bytes: 16,
                red_zone_resident_bytes: 0,
                abi_stack_alignment_bytes: 16,
                outgoing_abi_area: machine_code::OutgoingAbiFrameArea {
                    byte_size: 0,
                    shadow_bytes: 0,
                },
                local_storage_slots: vec![machine_code::LocalStorageFrameSlot {
                    id,
                    frame_offset_bytes: 0,
                    size_bytes: 16,
                    alignment_bytes: 8,
                }],
                stable_address_loans: vec![id],
                callee_save_slots: Vec::new(),
                return_address: machine_code::ReturnAddressFrameCustody::CallerActivationStack {
                    post_prologue_offset_bytes: 16,
                    size_bytes: 8,
                },
                stack_probe: machine_code::StackProbePlan {
                    interval_bytes: 4_096,
                    touches: 0,
                },
                unwind: machine_code::FrameUnwindPlan {
                    restores: Vec::new(),
                    released_bytes: 16,
                    return_address:
                        machine_code::ReturnAddressFrameCustody::CallerActivationStack {
                            post_prologue_offset_bytes: 16,
                            size_bytes: 8,
                        },
                },
                use_vex_xmm_saves: false,
            }]);
        let instruction = EditableInstruction {
            instruction: SelectedInstructionId(1),
            alternative: std::sync::Arc::new(MachineAlternative {
                key: MachineAlternativeKey {
                    family: MachineAlternativeFamily::FrameAddress,
                    variant: 0,
                },
                applicability: MachineAlternativeApplicability::Always,
                size: MachineSizeKnowledge::ExactBytes(8),
                latency: MachineLatencyKnowledge::StableBaselineUnavailable,
                encoded: MachineEncodedEffects::fallthrough_v1(Vec::new(), vec![0]),
            }),
            address: Some(Address::Frame(FrameSlotAccess {
                access: FrameSlotAccessKind::Address,
                slot: FrameStorageSlotId::Local(id),
                byte_offset: 16,
            })),
            operands: Vec::new(),
            implicit_unit_uses: register_model::RegisterUnitList::new(),
            implicit_unit_defs: register_model::RegisterUnitList::new(),
            implicit_unit_clobbers: register_model::RegisterUnitList::new(),
            unit_uses: register_model::RegisterUnitList::new(),
            unit_defs: register_model::RegisterUnitList::new(),
            unit_clobbers: register_model::RegisterUnitList::new(),
        };
        (function, frame, instruction)
    }

    fn place_local_slot(
        function: &mut EditableFunction,
        frame: &mut TargetFrameLayoutPlan,
        slot: LocalStorageSlotId,
        (offset, size, alignment): (u64, u32, u16),
    ) {
        function.local_storage_slots[0] = SelectedLocalStorageSlot {
            id: slot,
            byte_size: size,
            alignment,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        };
        frame.functions[0].local_storage_slots[0] = machine_code::LocalStorageFrameSlot {
            id: slot,
            frame_offset_bytes: offset,
            size_bytes: size,
            alignment_bytes: alignment,
        };
    }

    fn assert_rejected(
        function: &EditableFunction,
        frame: Option<&TargetFrameLayoutPlan>,
        instruction: &EditableInstruction,
        candidate: ResolvedPhysicalAddress,
    ) {
        assert!(validate_address(function, frame, instruction, Some(candidate)).is_err());
    }

    #[test]
    fn incoming_pointer_slots_bind_entry_bias_frame_size_and_parameter_identity() {
        let (function, mut frame, mut instruction) = fixture();
        let slot = FrameStorageSlotId::Incoming {
            parameter_index: 8,
            abi_stack_byte_offset: 32,
        };
        instruction.address = Some(Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Address,
            slot,
            byte_offset: 0,
        }));
        for return_address in [
            machine_code::ReturnAddressFrameCustody::CallerActivationStack {
                post_prologue_offset_bytes: 16,
                size_bytes: 8,
            },
            machine_code::ReturnAddressFrameCustody::LiveLinkRegister {
                view: register_model::RegisterViewId(30),
            },
            machine_code::ReturnAddressFrameCustody::SavedLinkRegister {
                view: register_model::RegisterViewId(30),
                frame_offset_bytes: 8,
                size_bytes: 8,
            },
        ] {
            frame.functions[0].return_address = return_address;
            let bias = if matches!(
                return_address,
                machine_code::ReturnAddressFrameCustody::CallerActivationStack { .. }
            ) {
                8
            } else {
                0
            };
            let resolved = resolve(&function, Some(&frame), &instruction)
                .unwrap()
                .unwrap();
            assert_eq!(resolved.displacement, 16 + bias + 32);
            validate_address(&function, Some(&frame), &instruction, Some(resolved)).unwrap();
            for displacement in [resolved.displacement - 8, resolved.displacement + 8] {
                assert_rejected(
                    &function,
                    Some(&frame),
                    &instruction,
                    ResolvedPhysicalAddress {
                        displacement,
                        ..resolved
                    },
                );
            }
            let changed = ResolvedPhysicalAddress {
                symbolic: Address::Frame(FrameSlotAccess {
                    access: FrameSlotAccessKind::Address,
                    slot: FrameStorageSlotId::Incoming {
                        parameter_index: 9,
                        abi_stack_byte_offset: 32,
                    },
                    byte_offset: 0,
                }),
                ..resolved
            };
            assert!(
                validate_address(&function, Some(&frame), &instruction, Some(changed)).is_err()
            );
        }
        assert!(resolve(&function, None, &instruction).is_err());
        for address in [
            Address::Frame(FrameSlotAccess {
                access: FrameSlotAccessKind::Store { byte_width: 8 },
                slot,
                byte_offset: 0,
            }),
            Address::Frame(FrameSlotAccess {
                access: FrameSlotAccessKind::Address,
                slot,
                byte_offset: 8,
            }),
        ] {
            instruction.address = Some(address);
            assert!(resolve(&function, Some(&frame), &instruction).is_err());
            assert_rejected(
                &function,
                Some(&frame),
                &instruction,
                ResolvedPhysicalAddress {
                    symbolic: address,
                    frame_alignment_bytes: 1,
                    displacement: 48,
                },
            );
        }
    }

    #[test]
    fn floating_control_frame_custody_rejects_slot_geometry_and_address_substitution() {
        for restore in [false, true] {
            let (mut function, mut frame, mut instruction) = fixture();
            let slot = LocalStorageSlotId::Boundary {
                operation: OperationId::new(3).unwrap(),
            };
            place_local_slot(&mut function, &mut frame, slot, (8, 8, 8));
            frame.functions[0].outgoing_abi_area.byte_size = 8;
            frame.functions[0].stable_address_loans.clear();
            instruction.address = Some(if restore {
                Address::RestoreFloatingControl { slot }
            } else {
                Address::SaveFloatingControl { slot }
            });
            let resolved = resolve(&function, Some(&frame), &instruction)
                .unwrap()
                .unwrap();
            assert_eq!(resolved.displacement, 8);
            validate_address(&function, Some(&frame), &instruction, Some(resolved)).unwrap();
            for mutation in 0..9 {
                let mut changed_function = function.clone();
                let mut changed_frame = frame.clone();
                let mut changed_instruction = instruction.clone();
                let mut candidate = resolved;
                match mutation {
                    0 => candidate.displacement = 0,
                    1 => {
                        candidate.symbolic = if restore {
                            Address::SaveFloatingControl { slot }
                        } else {
                            Address::RestoreFloatingControl { slot }
                        }
                    }
                    2 => {
                        changed_function.local_storage_slots[0].byte_size = 4;
                        changed_frame.functions[0].local_storage_slots[0].size_bytes = 4;
                    }
                    3 => {
                        changed_function.local_storage_slots[0].alignment = 4;
                        changed_frame.functions[0].local_storage_slots[0].alignment_bytes = 4;
                    }
                    4 => changed_frame.functions[0].frame_size_bytes = 8,
                    5 => changed_frame.functions[0].local_storage_slots[0].frame_offset_bytes = 0,
                    6 => changed_frame.functions[0].local_storage_slots[0].frame_offset_bytes = 9,
                    7 => changed_function
                        .local_storage_slots
                        .push(changed_function.local_storage_slots[0].clone()),
                    _ => {
                        let wrong_slot = LocalStorageSlotId::Structural {
                            operation: OperationId::new(3).unwrap(),
                            place: PlaceId::new(5).unwrap(),
                        };
                        changed_function.local_storage_slots[0].id = wrong_slot;
                        changed_frame.functions[0].local_storage_slots[0].id = wrong_slot;
                        changed_instruction.address = Some(if restore {
                            Address::RestoreFloatingControl { slot: wrong_slot }
                        } else {
                            Address::SaveFloatingControl { slot: wrong_slot }
                        });
                        candidate.symbolic = changed_instruction.address.unwrap();
                    }
                }
                if mutation >= 2 {
                    assert!(
                        resolve(
                            &changed_function,
                            Some(&changed_frame),
                            &changed_instruction
                        )
                        .is_err(),
                        "mutation {mutation}"
                    );
                }
                assert!(
                    validate_address(
                        &changed_function,
                        Some(&changed_frame),
                        &changed_instruction,
                        Some(candidate)
                    )
                    .is_err(),
                    "mutation {mutation}"
                );
            }
            assert!(resolve(&function, None, &instruction).is_err());
        }
    }

    #[test]
    fn boundary_byte_scratch_requires_exact_origin_geometry_and_offset() {
        let (mut function, mut frame, mut instruction) = fixture();
        let slot = LocalStorageSlotId::Boundary {
            operation: OperationId::new(3).unwrap(),
        };
        place_local_slot(&mut function, &mut frame, slot, (0, 1, 1));
        instruction.address = Some(Address::HostedWriteByteI32 { slot });
        let resolved = resolve(&function, Some(&frame), &instruction).unwrap();
        validate_address(&function, Some(&frame), &instruction, resolved).unwrap();
        for mutation in 0..6 {
            let mut changed_function = function.clone();
            let mut changed_frame = frame.clone();
            let mut changed_instruction = instruction.clone();
            let mut candidate = resolved.unwrap();
            match mutation {
                0 => candidate.displacement = 1,
                1 => {
                    changed_instruction.address = Some(Address::HostedWriteByteI32 {
                        slot: LocalStorageSlotId::Structural {
                            operation: slot.operation().expect("source-backed local slot"),
                            place: PlaceId::new(5).unwrap(),
                        },
                    })
                }
                2 => {
                    changed_frame.functions[0].local_storage_slots[0].id =
                        LocalStorageSlotId::Boundary {
                            operation: OperationId::new(7).unwrap(),
                        }
                }
                3 => {
                    changed_function.local_storage_slots[0].byte_size = 2;
                    changed_frame.functions[0].local_storage_slots[0].size_bytes = 2;
                }
                4 => {
                    changed_function.local_storage_slots[0].alignment = 2;
                    changed_frame.functions[0].local_storage_slots[0].alignment_bytes = 2;
                }
                _ => changed_frame.functions[0].frame_size_bytes = 0,
            }
            if mutation != 0 {
                assert!(
                    resolve(
                        &changed_function,
                        Some(&changed_frame),
                        &changed_instruction
                    )
                    .is_err()
                );
            }
            assert_rejected(
                &changed_function,
                Some(&changed_frame),
                &changed_instruction,
                candidate,
            );
        }
    }

    #[test]
    fn empty_local_backing_allows_address_but_not_one_past_store() {
        let (function, frame, mut instruction) = fixture();
        let resolved = resolve(&function, Some(&frame), &instruction).unwrap();
        assert_eq!(resolved.unwrap().displacement, 16);
        validate_address(&function, Some(&frame), &instruction, resolved).unwrap();
        let Address::Frame(FrameSlotAccess {
            slot,
            access: FrameSlotAccessKind::Address,
            ..
        }) = instruction.address.unwrap()
        else {
            unreachable!()
        };
        instruction.address = Some(Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Store { byte_width: 8 },
            slot,
            byte_offset: 16,
        }));
        assert!(resolve(&function, Some(&frame), &instruction).is_err());
        assert_rejected(
            &function,
            Some(&frame),
            &instruction,
            ResolvedPhysicalAddress {
                symbolic: instruction.address.unwrap(),
                frame_alignment_bytes: 1,
                displacement: 16,
            },
        );
        instruction.address = Some(Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Store { byte_width: 8 },
            slot,
            byte_offset: 8,
        }));
        let resolved = resolve(&function, Some(&frame), &instruction).unwrap();
        validate_address(&function, Some(&frame), &instruction, resolved).unwrap();
    }

    #[test]
    fn local_address_replay_rejects_displacement_source_and_extent_substitution() {
        let (function, frame, instruction) = fixture();
        let resolved = resolve(&function, Some(&frame), &instruction).unwrap();
        let mut shifted = resolved.unwrap();
        shifted.displacement -= 8;
        assert!(validate_address(&function, Some(&frame), &instruction, Some(shifted)).is_err());
        for mutation in 0..4 {
            let mut changed = frame.clone();
            let local = &mut changed.functions[0].local_storage_slots[0];
            match mutation {
                0 => {
                    local.id = LocalStorageSlotId::Structural {
                        operation: local.id.operation().expect("source-backed local slot"),
                        place: PlaceId::new(7).unwrap(),
                    }
                }
                1 => {
                    local.id = LocalStorageSlotId::Structural {
                        operation: OperationId::new(11).unwrap(),
                        place: local.id.structural_place().unwrap(),
                    }
                }
                2 => local.size_bytes += 8,
                _ => local.alignment_bytes = 4,
            }
            assert!(resolve(&function, Some(&changed), &instruction).is_err());
            assert!(validate_address(&function, Some(&changed), &instruction, resolved).is_err());
        }
        let mut duplicate = function.clone();
        duplicate
            .local_storage_slots
            .push(function.local_storage_slots[0].clone());
        assert!(resolve(&duplicate, Some(&frame), &instruction).is_err());
        assert!(validate_address(&duplicate, Some(&frame), &instruction, resolved).is_err());
    }

    #[test]
    fn pointer_address_replay_binds_base_offset_and_store_width_without_a_frame() {
        let (function, _, mut instruction) = fixture();
        for symbolic in [
            Address::Store {
                base_operand: 0,
                byte_offset: 2,
                byte_size: 2,
            },
            Address::AddressOffset {
                base_operand: 0,
                byte_offset: 2,
            },
        ] {
            instruction.address = Some(symbolic);
            let resolved = resolve(&function, None, &instruction).unwrap();
            validate_address(&function, None, &instruction, resolved).unwrap();
            let mut changed = resolved.unwrap();
            changed.displacement += 1;
            assert!(validate_address(&function, None, &instruction, Some(changed)).is_err());
            changed.displacement = 2;
            changed.symbolic = Address::Store {
                base_operand: 1,
                byte_offset: 2,
                byte_size: 2,
            };
            assert!(validate_address(&function, None, &instruction, Some(changed)).is_err());
        }
        instruction.address = Some(Address::Store {
            base_operand: 0,
            byte_offset: 2,
            byte_size: 3,
        });
        assert!(resolve(&function, None, &instruction).is_err());
        assert_rejected(
            &function,
            None,
            &instruction,
            ResolvedPhysicalAddress {
                symbolic: instruction.address.unwrap(),
                frame_alignment_bytes: 1,
                displacement: 2,
            },
        );
    }

    #[test]
    fn wide_spill_addresses_use_signed_byte_offsets_and_require_the_entire_slot() {
        for byte_size in [32, 64] {
            for start in [0, 48, 8128, 8192, 0x7fff_fff0, 0x8000_0000] {
                let (mut function, mut frame, mut instruction) = fixture();
                let local = LocalStorageSlotId::Spill {
                    register: selected_instructions::VirtualRegisterId(7),
                };
                let slot = FrameStorageSlotId::Local(local);
                let extent = u32::from(byte_size);
                place_local_slot(&mut function, &mut frame, local, (start, extent, 16));
                let layout = &mut frame.functions[0];
                layout.frame_size_bytes = start + u64::from(extent);
                if start == 0 {
                    layout.red_zone_resident_bytes = u64::from(extent);
                }
                layout.return_address =
                    machine_code::ReturnAddressFrameCustody::CallerActivationStack {
                        post_prologue_offset_bytes: layout.frame_size_bytes
                            - layout.red_zone_resident_bytes,
                        size_bytes: 8,
                    };
                for symbolic in [
                    Address::Frame(FrameSlotAccess {
                        access: FrameSlotAccessKind::Load {
                            byte_width: byte_size,
                        },
                        slot,
                        byte_offset: 0,
                    }),
                    Address::Frame(FrameSlotAccess {
                        access: FrameSlotAccessKind::Store {
                            byte_width: byte_size,
                        },
                        slot,
                        byte_offset: 0,
                    }),
                ] {
                    instruction.address = Some(symbolic);
                    let result = resolve(&function, Some(&frame), &instruction);
                    if start > i32::MAX as u64 {
                        assert!(result.is_err());
                    } else {
                        let resolved = result.unwrap().unwrap();
                        assert_eq!(resolved.frame_alignment_bytes, 1);
                        assert_eq!(
                            resolved.displacement,
                            if start == 0 {
                                -i64::from(extent)
                            } else {
                                start as i64
                            }
                        );
                        validate_address(&function, Some(&frame), &instruction, Some(resolved))
                            .unwrap();
                        assert_rejected(
                            &function,
                            Some(&frame),
                            &instruction,
                            ResolvedPhysicalAddress {
                                displacement: resolved.displacement + 1,
                                ..resolved
                            },
                        );
                    }
                }
                instruction.address = Some(Address::Frame(FrameSlotAccess {
                    access: FrameSlotAccessKind::Store {
                        byte_width: byte_size,
                    },
                    slot,
                    byte_offset: 1,
                }));
                assert!(resolve(&function, Some(&frame), &instruction).is_err());
            }
        }
    }

    #[test]
    fn red_zone_resident_slots_resolve_below_the_unadjusted_stack_pointer() {
        let (mut function, mut frame, mut instruction) = fixture();
        let slot = LocalStorageSlotId::Spill {
            register: selected_instructions::VirtualRegisterId(7),
        };
        place_local_slot(&mut function, &mut frame, slot, (0, 8, 8));
        frame.functions[0].frame_size_bytes = 8;
        frame.functions[0].red_zone_resident_bytes = 8;
        frame.functions[0].return_address =
            machine_code::ReturnAddressFrameCustody::CallerActivationStack {
                post_prologue_offset_bytes: 0,
                size_bytes: 8,
            };
        for (address, expected) in [
            (
                Address::Frame(FrameSlotAccess {
                    access: FrameSlotAccessKind::Store { byte_width: 8 },
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                }),
                -8,
            ),
            (
                Address::Frame(FrameSlotAccess {
                    access: FrameSlotAccessKind::Address,
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 4,
                }),
                -4,
            ),
            (
                Address::Frame(FrameSlotAccess {
                    access: FrameSlotAccessKind::Address,
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 8,
                }),
                0,
            ),
        ] {
            instruction.address = Some(address);
            let resolved = resolve(&function, Some(&frame), &instruction)
                .unwrap()
                .unwrap();
            assert_eq!(resolved.displacement, expected);
            validate_address(&function, Some(&frame), &instruction, Some(resolved)).unwrap();
            for displacement in [expected - 8, expected + 8] {
                assert_rejected(
                    &function,
                    Some(&frame),
                    &instruction,
                    ResolvedPhysicalAddress {
                        displacement,
                        ..resolved
                    },
                );
            }
        }
        let incoming = Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Address,
            slot: FrameStorageSlotId::Incoming {
                parameter_index: 8,
                abi_stack_byte_offset: 32,
            },
            byte_offset: 0,
        });
        instruction.address = Some(incoming);
        let resolved = resolve(&function, Some(&frame), &instruction)
            .unwrap()
            .unwrap();
        assert_eq!(resolved.displacement, 8 + 32);
        validate_address(&function, Some(&frame), &instruction, Some(resolved)).unwrap();
        let boundary = LocalStorageSlotId::Boundary {
            operation: OperationId::new(3).unwrap(),
        };
        place_local_slot(&mut function, &mut frame, boundary, (0, 1, 1));
        instruction.address = Some(Address::HostedWriteByteI32 { slot: boundary });
        assert!(resolve(&function, Some(&frame), &instruction).is_err());
        assert_rejected(
            &function,
            Some(&frame),
            &instruction,
            ResolvedPhysicalAddress {
                symbolic: instruction.address.unwrap(),
                frame_alignment_bytes: 1,
                displacement: -16,
            },
        );
        frame.functions[0].red_zone_resident_bytes = 24;
        assert!(resolve(&function, Some(&frame), &instruction).is_err());
    }

    #[test]
    fn compiler_spill_slot_addresses_bind_register_identity_and_exact_store_bounds() {
        let (mut function, mut frame, mut instruction) = fixture();
        let slot = LocalStorageSlotId::Spill {
            register: selected_instructions::VirtualRegisterId(7),
        };
        place_local_slot(&mut function, &mut frame, slot, (0, 8, 8));
        instruction.address = Some(Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Store { byte_width: 8 },
            slot: FrameStorageSlotId::Local(slot),
            byte_offset: 0,
        }));
        assert!(resolve(&function, Some(&frame), &instruction).is_ok());
        instruction.address = Some(Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Store { byte_width: 8 },
            slot: FrameStorageSlotId::Local(slot),
            byte_offset: 1,
        }));
        assert!(resolve(&function, Some(&frame), &instruction).is_err());
        instruction.address = Some(Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Store { byte_width: 8 },
            slot: FrameStorageSlotId::Local(slot),
            byte_offset: 0,
        }));
        let original = frame.clone();
        frame.functions[0].local_storage_slots[0].id = LocalStorageSlotId::Spill {
            register: selected_instructions::VirtualRegisterId(8),
        };
        assert_ne!(frame, original);
        assert!(resolve(&function, Some(&frame), &instruction).is_err());
        frame.functions[0].local_storage_slots[0].id = slot;
        frame.functions[0].frame_size_bytes = 7;
        assert!(resolve(&function, Some(&frame), &instruction).is_err());
    }

    #[test]
    fn materialized_local_addresses_resolve_only_through_the_stable_address_loan_roster() {
        let (mut function, mut frame, mut instruction) = fixture();
        let slot = function.local_storage_slots[0].id;
        let resolved = resolve(&function, Some(&frame), &instruction).unwrap();
        validate_address(&function, Some(&frame), &instruction, resolved).unwrap();
        for mutation in 0..3 {
            let mut changed = frame.clone();
            match mutation {
                0 => changed.functions[0].stable_address_loans.clear(),
                1 => {
                    changed.functions[0].stable_address_loans = vec![LocalStorageSlotId::Boundary {
                        operation: OperationId::new(3).unwrap(),
                    }]
                }
                _ => {
                    changed.functions[0].stable_address_loans =
                        vec![LocalStorageSlotId::Structural {
                            operation: slot.operation().unwrap(),
                            place: PlaceId::new(7).unwrap(),
                        }]
                }
            }
            assert!(resolve(&function, Some(&changed), &instruction).is_err());
            assert!(validate_address(&function, Some(&changed), &instruction, resolved).is_err());
        }
        let spill = LocalStorageSlotId::Spill {
            register: selected_instructions::VirtualRegisterId(9),
        };
        function.local_storage_slots[0].id = spill;
        frame.functions[0].local_storage_slots[0].id = spill;
        instruction.address = Some(Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Address,
            slot: FrameStorageSlotId::Local(spill),
            byte_offset: 0,
        }));
        let resolved = resolve(&function, Some(&frame), &instruction).unwrap();
        validate_address(&function, Some(&frame), &instruction, resolved).unwrap();
        frame.functions[0].stable_address_loans = vec![spill];
        assert!(resolve(&function, Some(&frame), &instruction).is_err());
        assert!(validate_address(&function, Some(&frame), &instruction, resolved).is_err());
    }

    #[test]
    fn incoming_load_frame_binds_entry_bias_frame_size_and_width() {
        let (function, mut frame, mut instruction) = fixture();
        let incoming_slot = FrameStorageSlotId::Incoming {
            parameter_index: 8,
            abi_stack_byte_offset: 32,
        };
        instruction.address = Some(Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Load { byte_width: 8 },
            slot: incoming_slot,
            byte_offset: 8,
        }));
        let resolved = resolve(&function, Some(&frame), &instruction)
            .unwrap()
            .unwrap();
        // frame_size_bytes (16) + caller return address (8) + abi_stack_byte_offset (32) + byte_offset (8)
        assert_eq!(resolved.displacement, 64);
        assert_eq!(resolved.frame_alignment_bytes, 1);
        validate_address(&function, Some(&frame), &instruction, Some(resolved)).unwrap();

        // Wrong displacement and non-unit frame alignment must be rejected.
        assert_rejected(
            &function,
            Some(&frame),
            &instruction,
            ResolvedPhysicalAddress {
                displacement: 65,
                ..resolved
            },
        );
        assert_rejected(
            &function,
            Some(&frame),
            &instruction,
            ResolvedPhysicalAddress {
                frame_alignment_bytes: 16,
                ..resolved
            },
        );

        // SavedLinkRegister (AArch64) has zero caller-stack return address bias.
        frame.functions[0].return_address =
            machine_code::ReturnAddressFrameCustody::SavedLinkRegister {
                view: register_model::RegisterViewId(30),
                frame_offset_bytes: 8,
                size_bytes: 8,
            };
        let arm_resolved = resolve(&function, Some(&frame), &instruction)
            .unwrap()
            .unwrap();
        assert_eq!(arm_resolved.displacement, 56);
        validate_address(&function, Some(&frame), &instruction, Some(arm_resolved)).unwrap();

        // Unsupported load width and any store to an incoming slot must be rejected.
        instruction.address = Some(Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Load { byte_width: 3 },
            slot: incoming_slot,
            byte_offset: 0,
        }));
        assert!(resolve(&function, Some(&frame), &instruction).is_err());

        instruction.address = Some(Address::Frame(FrameSlotAccess {
            access: FrameSlotAccessKind::Store { byte_width: 8 },
            slot: incoming_slot,
            byte_offset: 0,
        }));
        assert!(resolve(&function, Some(&frame), &instruction).is_err());
    }

    #[test]
    fn frame_root_rejects_invalid_alignment_and_out_of_bounds_saved_link_register() {
        let machine_id = MachineId::new(1).unwrap();
        let mut plan = (**machine_code::test_support::placeholder_machine()).clone();
        plan.rows.edit(|functions| {
            functions.push(EditableFunction {
                machine: machine_id,
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                blocks: Vec::new(),
            });
        });
        let machine = std::sync::Arc::new(plan);
        let mut frame =
            machine_code::test_support::placeholder_frame_plan(vec![FunctionTargetFrameLayout {
                machine: machine_id,
                contains_call: true,
                stack_pointer: register_model::RegisterViewId(31),
                pre_call_stack_alignment: 16,
                frame_size_bytes: 32,
                red_zone_resident_bytes: 0,
                abi_stack_alignment_bytes: 16,
                outgoing_abi_area: machine_code::OutgoingAbiFrameArea {
                    byte_size: 16,
                    shadow_bytes: 0,
                },
                local_storage_slots: Vec::new(),
                stable_address_loans: Vec::new(),
                callee_save_slots: Vec::new(),
                return_address: machine_code::ReturnAddressFrameCustody::SavedLinkRegister {
                    view: register_model::RegisterViewId(30),
                    frame_offset_bytes: 16,
                    size_bytes: 8,
                },
                stack_probe: machine_code::StackProbePlan {
                    interval_bytes: 4_096,
                    touches: 0,
                },
                unwind: machine_code::FrameUnwindPlan {
                    restores: Vec::new(),
                    released_bytes: 32,
                    return_address: machine_code::ReturnAddressFrameCustody::SavedLinkRegister {
                        view: register_model::RegisterViewId(30),
                        frame_offset_bytes: 16,
                        size_bytes: 8,
                    },
                },
                use_vex_xmm_saves: false,
            }]);
        frame.post_allocation_machine =
            post_allocation_machine::PostAllocationMachinePlanHandle::of(&machine);
        frame.target = machine.target;
        frame.register_environment = machine.register_environment;
        frame.physical_register_model = machine.physical_register_model;

        super::validate_frame_root(&machine, Some(&frame)).unwrap();

        // Zero or non-power-of-two ABI stack alignment must be rejected.
        for bad_align in [0_u16, 12] {
            let mut changed = frame.clone();
            changed.functions[0].abi_stack_alignment_bytes = bad_align;
            assert!(super::validate_frame_root(&machine, Some(&changed)).is_err());
        }

        // SavedLinkRegister overlapping outgoing area, exceeding frame_size_bytes, or zero-sized must be rejected.
        for (offset, size) in [(8_u64, 8_u16), (28, 8), (16, 0)] {
            let mut changed = frame.clone();
            changed.functions[0].return_address =
                machine_code::ReturnAddressFrameCustody::SavedLinkRegister {
                    view: register_model::RegisterViewId(30),
                    frame_offset_bytes: offset,
                    size_bytes: size,
                };
            assert!(
                super::validate_frame_root(&machine, Some(&changed)).is_err(),
                "SavedLinkRegister at offset {offset} size {size} must fail"
            );
        }
    }
}
