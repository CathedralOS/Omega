//! Same-block forwarding for private, directly addressed frame storage.

use super::{
    ForwardingIndex, ForwardingWork, StoredLoadForwardingError as Error, admission::Admission,
    synthesis,
};
use crate::selected_rewrites::rewrites::block_edges::edge_surface;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterOperandAccess::{Def, Use};
use selected_instruction_analyses::machine_effects::machine_semantic_kind;
use selected_instruction_analyses::rewriting::selected_operands::selected_operand;
use selected_instructions::{
    FrameStorageSlotId::Local, InstructionSlotRef, LocalStorageSlotId, MemoryEffect,
    SelectedAddressBase, SelectedCaseDispatchSource, SelectedFunction, SelectedInstruction,
    SelectedInstructionKind as Kind, SelectedInstructionPlan, SelectedMemoryAccess,
    SelectedMemoryAccessRole as Role, SelectedStructuralTransport, StackSlotReason,
    VirtualRegisterId, VirtualRegisterOrigin, compaction::successor_registers,
    terminator_successors,
};

/// Only structural homes with an explicit non-escaping allocation reason.
/// A frame address can survive folding, but it must only be used as the base
/// of direct memory accesses. Unknown derivations and edge transports escape.
#[derive(Default)]
pub(super) struct FrameIndex {
    epoch: u32,
    slots: Box<[Option<Home>]>,
    bases: Box<[Option<(u32, LocalStorageSlotId)>]>,
    live: usize,
    has_bases: bool,
}

#[derive(Clone, Copy)]
struct Home {
    epoch: u32,
    slot: LocalStorageSlotId,
    bytes: Option<u32>,
}

impl FrameIndex {
    fn reset(&mut self) {
        self.live = 0;
        self.has_bases = false;
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.slots.fill(None);
            self.bases.fill(None);
        }
    }

    // Place and producer are sparse source IDs. Keep at least half the flat
    // table vacant and compare both IDs, including after a home escapes.
    fn position(&self, slot: LocalStorageSlotId) -> Option<usize> {
        let LocalStorageSlotId::Structural { operation, place } = slot else {
            return None;
        };
        let mask = self.slots.len().checked_sub(1)?;
        let key = operation.get().wrapping_mul(0x9e3779b97f4a7c15) ^ place.get().rotate_left(32);
        let mut position = ((key ^ (key >> 32)) as usize) & mask;
        while let Some(home) = self.slots[position] {
            if home.epoch != self.epoch || home.slot == slot {
                break;
            }
            position = (position + 1) & mask;
        }
        Some(position)
    }

    fn bytes(&self, slot: LocalStorageSlotId) -> Option<u32> {
        let home = self.slots[self.position(slot)?]?;
        (home.epoch == self.epoch).then_some(home.bytes).flatten()
    }

    fn escape(&mut self, slot: LocalStorageSlotId) {
        if let Some(position) = self.position(slot)
            && let Some(home) = &mut self.slots[position]
            && home.epoch == self.epoch
            && home.bytes.take().is_some()
        {
            self.live -= 1;
        }
    }

    fn base(&self, register: VirtualRegisterId) -> Option<LocalStorageSlotId> {
        let (epoch, slot) = (*self.bases.get(register.0 as usize)?)?;
        (epoch == self.epoch).then_some(slot)
    }

    pub(super) fn build(
        mut frames: Self,
        function: &SelectedFunction,
        index: &ForwardingIndex,
        work: &mut ForwardingWork,
    ) -> Result<Self, Error> {
        frames.reset();
        work.scan(function.local_storage_slots.len())?;
        for slot in &function.local_storage_slots {
            if let LocalStorageSlotId::Structural { place, .. } = slot.id
                && slot.reason == StackSlotReason::NonRegisterAggregate(place)
            {
                if frames.slots.len() < function.local_storage_slots.len() * 2 {
                    frames.slots =
                        vec![None; (function.local_storage_slots.len() * 2).next_power_of_two()]
                            .into_boxed_slice();
                }
                let position = frames.position(slot.id).ok_or(Error::SourceMismatch)?;
                frames.live += usize::from(
                    frames.slots[position].is_none_or(|home| home.epoch != frames.epoch),
                );
                frames.slots[position] = Some(Home {
                    epoch: frames.epoch,
                    slot: slot.id,
                    bytes: Some(slot.byte_size),
                });
            }
        }
        if frames.live == 0 {
            return Ok(frames);
        }
        let mut addresses = 0usize;
        work.scan(function.memory_accesses.len())?;
        for row in &function.memory_accesses {
            if let Role::AddressLocal { slot } = row.role
                && frames.bytes(slot).is_some()
            {
                addresses += 1;
            }
        }
        for instruction in function.instructions_and_terminators() {
            work.scan(1)?;
            if let Some(InstructionSlotRef::DedicatedLocal { slot, .. }) =
                instruction.kind.slot_ref()
            {
                frames.escape(slot);
            }
            let Kind::FrameAddress {
                slot: packed_slot,
                byte_offset,
            } = instruction.kind
            else {
                continue;
            };
            let Local(slot) = packed_slot.expand() else {
                continue;
            };
            if frames.bytes(slot).is_none() {
                continue;
            }
            let rows = index.rows_for(instruction.id);
            if let &[(_, position)] = rows {
                let row = &function.memory_accesses[position];
                if row.role == (Role::AddressLocal { slot })
                    && !index.is_inlined_origin(row.origin)
                    && Some(row.place) == slot.structural_place()
                    && row.byte_offset == 0
                {
                    addresses = addresses.checked_sub(1).ok_or(Error::SourceMismatch)?;
                } else {
                    frames.escape(slot);
                    continue;
                }
            } else if !rows.is_empty() {
                frames.escape(slot);
                continue;
            }
            let [base] = instruction.operands.as_slice() else {
                frames.escape(slot);
                continue;
            };
            if byte_offset != 0
                || base.access != Def
                || base.operand != 0
                || function
                    .virtual_register(base.virtual_register)
                    .is_none_or(|register| {
                        register.entry_fixed_view.is_some()
                            || register.origin.origin_instruction() != Some(instruction.id)
                    })
            {
                frames.escape(slot);
                continue;
            }
            if frames.bases.len() < function.virtual_registers.len() {
                frames.bases = vec![None; function.virtual_registers.len().next_power_of_two()]
                    .into_boxed_slice();
            }
            let previous = frames.base(base.virtual_register);
            frames.bases[base.virtual_register.0 as usize] = Some((frames.epoch, slot));
            frames.has_bases = true;
            if let Some(previous) = previous {
                frames.escape(previous);
                frames.escape(slot);
            }
        }
        // An unaccounted address row can denote a transport outside the body.
        if addresses != 0 {
            frames.reset();
            return Ok(frames);
        }
        for block in &function.blocks {
            if frames.has_bases {
                for instruction in
                    crate::selected_rewrites::rewrites::block_edges::block_instructions(block)
                {
                    work.scan(1 + instruction.operands.len())?;
                    for operand in &instruction.operands {
                        let Some(slot) = frames.base(operand.virtual_register) else {
                            continue;
                        };
                        let defines_base = operand.access == Def
                            && matches!(instruction.kind,
                            Kind::FrameAddress {slot: packed, ..} if packed.expand() == Local(slot));
                        let direct_use = operand.access == Use
                            && operand.operand == 0
                            && instruction.kind.pointer_access().is_some();
                        if !defines_base && !direct_use {
                            frames.escape(slot);
                        }
                    }
                }
            }
            for edge in terminator_successors(&block.terminator) {
                work.scan(1 + edge_surface(edge))?;
                successor_registers(edge, |_, register| {
                    if let Some(slot) = frames.base(register) {
                        frames.escape(slot);
                    }
                });
                for binding in &edge.structural_bindings {
                    if let SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Local(slot),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Local(slot),
                        ..
                    } = binding.transport
                    {
                        frames.escape(slot);
                    }
                }
                if let Some(case) = &edge.structural_case
                    && let SelectedCaseDispatchSource::Local { slot } = case.source
                {
                    frames.escape(slot);
                }
            }
        }
        Ok(frames)
    }

    pub(super) fn local(&self, instruction: &SelectedInstruction) -> Option<LocalStorageSlotId> {
        if self.live == 0 {
            return None;
        }
        let slot = if let Some(InstructionSlotRef::Frame(frame)) = instruction.kind.slot_ref() {
            let Local(slot) = frame.slot else { return None };
            slot
        } else {
            instruction.kind.pointer_access()?;
            self.base(instruction.operands.first()?.virtual_register)?
        };
        self.bytes(slot).map(|_| slot)
    }
}

pub(super) struct FrameLoad<'a> {
    pub plan: &'a SelectedInstructionPlan,
    pub function_index: usize,
    pub block_index: usize,
    pub position: usize,
    pub load_access: usize,
    pub slot: LocalStorageSlotId,
    pub environment: &'a ValidatedTargetRegisterEnvironment,
}

impl FrameLoad<'_> {
    pub(super) fn function(&self) -> &SelectedFunction {
        &self.plan.functions[self.function_index]
    }

    pub(super) fn result(&self) -> Result<&selected_instructions::SelectedOperand, Error> {
        // Frame accesses put the data first, with an optional address
        // scratch after it. Pointer accesses put the base before the data.
        let load = &self.function().blocks[self.block_index].instructions[self.position];
        let position = usize::from(load.kind.pointer_access().is_some());
        load.operands.get(position).ok_or(Error::SourceMismatch)
    }

    // Match both the physical location and its single semantic memory row.
    // Address folding can retain ReadPlace/WritePlace on a frame instruction.
    fn operand(
        &self,
        instruction: &SelectedInstruction,
        row: &SelectedMemoryAccess,
        write: bool,
        index: &ForwardingIndex,
    ) -> Option<VirtualRegisterId> {
        let keys = self.environment.selected_keys_ref();
        let expected = keys.for_semantic(machine_semantic_kind(instruction.kind))?;
        if instruction.constraint != expected
            || index.frames.local(instruction) != Some(self.slot)
            || Some(row.place) != self.slot.structural_place()
            || index.is_inlined_origin(row.origin)
            || row.byte_offset.checked_add(row.byte_count)? > index.frames.bytes(self.slot)?
        {
            return None;
        }
        let role_ok = if write {
            row.role == Role::WritePlace || row.role == (Role::WriteLocal { slot: self.slot })
        } else {
            row.role == Role::ReadPlace || row.role == (Role::ReadLocal { slot: self.slot })
        };
        if !role_ok {
            return None;
        }
        let (offset, width, data_position) =
            if let Some(InstructionSlotRef::Frame(frame)) = instruction.kind.slot_ref() {
                (
                    frame.byte_offset,
                    u32::from(frame.access.direct_byte_width()?),
                    0,
                )
            } else {
                let (_, offset, width) = instruction.kind.pointer_access()?;
                (offset, u32::try_from(width).ok()?, 1)
            };
        if row.byte_offset != offset || row.byte_count != width {
            return None;
        }
        let constraint = self.environment.constraint(expected)?;
        if constraint.operands.len() != instruction.operands.len() {
            return None;
        }
        for (operand, required) in instruction.operands.iter().zip(&constraint.operands) {
            if *operand != selected_operand(required, operand.virtual_register)
                || self
                    .function()
                    .virtual_register(operand.virtual_register)?
                    .class
                    != operand.class
            {
                return None;
            }
        }
        let data = instruction.operands.get(data_position)?;
        let access = if write { Use } else { Def };
        (data.access == access
            && data.fixed_view.is_none()
            && data.tied_to.is_none()
            && !data.early_clobber)
            .then_some(data.virtual_register)
    }

    pub(super) fn forward(
        &self,
        index: &ForwardingIndex,
        work: &mut ForwardingWork,
    ) -> Result<Option<Admission>, Error> {
        let function = self.function();
        let body = &function.blocks[self.block_index].instructions;
        let load = &body[self.position];
        let read = &function.memory_accesses[self.load_access];
        // These native targets use little-endian scalar words and vector lanes.
        if !matches!(
            self.plan.target.architecture,
            target::Architecture::X86_64 | target::Architecture::Aarch64
        ) || self
            .plan
            .contracts
            .profile()
            .and_then(|profile| profile.layout_target_facts())
            .is_none_or(|layout| !layout.little_endian)
            || load.provenance.has_any_obligations()
            || !matches!(
                load.kind,
                Kind::Load8 { .. }
                    | Kind::Load16 { .. }
                    | Kind::Load32 { .. }
                    | Kind::Load64 { .. }
                    | Kind::Load8Frame { .. }
                    | Kind::Load16Frame { .. }
                    | Kind::Load32Frame { .. }
                    | Kind::Load64Frame { .. }
                    | Kind::PackedLoad128 { .. }
                    | Kind::PackedLoad128Frame { .. }
            )
        {
            return Ok(None);
        }
        let Some(output) = self.operand(load, read, false, index) else {
            return Ok(None);
        };
        let result = function
            .virtual_register(output)
            .ok_or(Error::SourceMismatch)?;
        if !matches!(result.origin, VirtualRegisterOrigin::InstructionResult {instruction, ..}
            | VirtualRegisterOrigin::InstructionScratch {instruction, ..} if instruction == load.id)
        {
            return Ok(None);
        }
        let mut lanes = [None; 4];
        let mut lane_width = None;
        let mut covered = 0;
        for (position, instruction) in body[..self.position].iter().enumerate().rev() {
            work.scan(1 + instruction.operands.len())?;
            if instruction.kind.is_call_or_barrier()
                || instruction.kind.is_control_flow_terminator()
            {
                return Ok(None);
            }
            let rows = index.rows_for(instruction.id);
            work.scan(rows.len())?;
            if instruction.kind.memory_effect() != MemoryEffect::Write {
                if rows.iter().any(|&(_, row)| {
                    !matches!(
                        function.memory_accesses[row].role,
                        Role::ReadLocal { .. } | Role::ReadPlace | Role::AddressLocal { .. }
                    )
                }) {
                    return Ok(None);
                }
                continue;
            }
            let &[(_, access)] = rows else {
                return Ok(None);
            };
            let store = &function.memory_accesses[access];
            if !matches!(
                instruction.kind,
                Kind::Store { .. }
                    | Kind::Store8Frame { .. }
                    | Kind::Store16Frame { .. }
                    | Kind::Store32Frame { .. }
                    | Kind::Store64 { .. }
            ) {
                return Ok(None);
            }
            let Some(value) = self.operand(instruction, store, true, index) else {
                return Ok(None);
            };
            if !crate::selected_rewrites::rewrites::place_storage::extent_intersects(
                read.byte_offset,
                read.byte_count,
                false,
                store,
            ) {
                continue;
            }
            if value == output {
                return Ok(None);
            }
            // A later definition invalidates this store's source, even if an
            // intervening instruction reuses the very same virtual register.
            for later in &body[position + 1..self.position] {
                work.scan(1 + later.operands.len())?;
                if later.operands.iter().any(|operand| {
                    operand.access != Use
                        && (operand.virtual_register == value || operand.virtual_register == output)
                }) {
                    return Ok(None);
                }
            }
            let width = store.byte_count;
            if width == 8 && read.byte_count < 8 && covered == 0 {
                let Some(offset) = read.byte_offset.checked_sub(store.byte_offset) else {
                    return Ok(None);
                };
                if offset + read.byte_count > 8 {
                    return Ok(None);
                }
                return synthesis::extract(self, value, offset, work).map(Some);
            }
            if !matches!(
                (width, read.byte_count),
                (1, 2 | 4) | (2, 4 | 8) | (4, 8) | (8, 16)
            ) || *lane_width.get_or_insert(width) != width
            {
                return Ok(None);
            }
            let Some(offset) = store.byte_offset.checked_sub(read.byte_offset) else {
                return Ok(None);
            };
            if offset >= read.byte_count
                || !offset.is_multiple_of(width)
                || lanes[(offset / width) as usize].replace(value).is_some()
            {
                return Ok(None);
            }
            covered += width;
            if covered == read.byte_count {
                let inputs = &lanes[..(covered / width) as usize];
                return synthesis::combine(self, inputs, width, work).map(Some);
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
#[test]
fn colliding_homes_escape_independently_and_expire_with_their_bases() {
    use crate::selected_rewrites::test_support::caller_and_callee;
    use optimization_core::OptimizationWorkBudget;
    use selected_instructions::SelectedLocalStorageSlot;
    use semantic_vocabulary::{OperationId, PlaceId};
    let environment = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let mut function = caller_and_callee(&environment).caller;
    let operation = OperationId::new(7).unwrap();
    let home = |id| {
        let place = PlaceId::new(id).unwrap();
        SelectedLocalStorageSlot {
            id: LocalStorageSlotId::Structural { operation, place },
            byte_size: 8,
            alignment: 8,
            reason: StackSlotReason::NonRegisterAggregate(place),
        }
    };
    function.local_storage_slots = vec![home(1), home(5)];
    let first = home(1).id;
    let second = home(5).id;
    let mut work =
        ForwardingWork::new(OptimizationWorkBudget::new(1, 1, 64_000_000, 1, 1).unwrap());
    let mut index = ForwardingIndex::default();
    index.rebuild(&function, &[], &[], &mut work).unwrap();
    assert_eq!(index.frames.bytes(first), Some(8));
    index.frames.escape(first);
    assert_eq!(index.frames.bytes(first), None);
    assert_eq!(index.frames.bytes(second), Some(8));
    index.frames.bases = Box::new([Some((index.frames.epoch, second))]);
    function.local_storage_slots = vec![home(1)];
    index.rebuild(&function, &[], &[], &mut work).unwrap();
    assert_eq!(index.frames.bytes(first), Some(8));
    assert_eq!(index.frames.bytes(second), None);
    assert_eq!(index.frames.base(VirtualRegisterId(0)), None);
    index.frames.epoch = u32::MAX;
    index.frames.reset();
    assert_eq!(index.frames.bytes(first), None);
}
