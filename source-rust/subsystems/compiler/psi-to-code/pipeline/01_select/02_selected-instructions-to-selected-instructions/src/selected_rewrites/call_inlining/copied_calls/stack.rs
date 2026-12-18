// Support module for `copied_calls`: verifies private `LocalStorageSlotId::Inlined`
// geometry, rewritten caller outgoing stack accesses, and cloned callee
// local/incoming frame accesses without consulting the inliner's slot maps.

use super::{CallSiteOwner, SelectedFunction, SelectedInstruction, Source, VirtualRegisterId};
use selected_instructions::{
    FrameStorageSlotId as Frame, LocalStorageSlotId as Local, OutgoingArgumentSlotRole,
    SelectedLocalStorageSlot, SelectedOutgoingArgumentSlot,
};
use semantic_vocabulary::{InvocationSite, OperationId};

pub(super) struct Stack {
    locals: Vec<SelectedLocalStorageSlot>, // Caller `local_storage_slots` snapshot before expansion.
    outgoing: Vec<SelectedOutgoingArgumentSlot>, // Caller outgoing slots belonging to the inlined call site.
    accesses: Vec<(usize, SelectedInstruction)>, // `(prefix_instruction_index, instruction)` for caller outgoing stack accesses.
}

impl Stack {
    pub(super) fn capture(
        caller: &SelectedFunction,
        owner: CallSiteOwner,
        block: usize,
        position: usize,
    ) -> Result<Self, &'static str> {
        let CallSiteOwner::Operation(operation) = owner else {
            return Err("missing stack call owner");
        };
        let site = InvocationSite::Operation(operation);
        let outgoing = caller
            .outgoing_arguments
            .iter()
            .filter(|slot| slot.id.invocation_site == site)
            .cloned()
            .collect::<Vec<_>>();
        let mut accesses = Vec::new();
        for instruction in caller.instructions_and_terminators() {
            if let Some(access) = instruction.kind.frame_slot_access()
                && let Frame::Outgoing(id) = access.slot
                && id.invocation_site == site
            {
                if outgoing.iter().filter(|slot| slot.id == id).count() != 1 {
                    return Err("ambiguous outgoing stack slot");
                }
                let ordinal = caller.blocks[block].instructions[..position]
                    .iter()
                    .position(|row| row.id == instruction.id)
                    .ok_or("stack argument outside call prefix")?;
                accesses.push((ordinal, instruction.clone()));
            }
        }
        Ok(Self {
            locals: caller.local_storage_slots.clone(),
            outgoing,
            accesses,
        })
    }

    pub(super) fn check(
        &self,
        source: &Source,
        caller: &SelectedFunction,
        callee: &SelectedFunction,
        operation: OperationId,
    ) -> Result<(), &'static str> {
        let added = caller
            .local_storage_slots
            .strip_prefix(self.locals.as_slice())
            .ok_or("changed prior caller storage")?;
        let count = callee.local_storage_slots.len() + self.outgoing.len();
        let slots = added.get(..count).ok_or("missing private stack slots")?;
        let geometry = callee
            .local_storage_slots
            .iter()
            .map(|slot| (slot.byte_size, slot.alignment))
            .chain(
                self.outgoing
                    .iter()
                    .map(|slot| (slot.byte_size, slot.alignment)),
            );
        for (slot, expected) in slots.iter().zip(geometry) {
            if !matches!(slot.id, Local::Inlined { .. })
                || (slot.byte_size, slot.alignment) != expected
                || caller
                    .local_storage_slots
                    .iter()
                    .filter(|item| item.id == slot.id)
                    .count()
                    != 1
            {
                return Err("changed or aliased private stack slot");
            }
        }
        let (locals, arguments) = slots.split_at(callee.local_storage_slots.len());
        let mut checked = 0;
        for (ordinal, prior) in &self.accesses {
            let mut expected = prior.clone();
            let (frame, offset, access) = expected.kind.frame_slot_mut().unwrap();
            let Frame::Outgoing(id) = *frame else {
                unreachable!()
            };
            let position = self.outgoing.iter().position(|slot| slot.id == id).unwrap();
            let private = &arguments[position];
            check_extent(private, *offset, access.direct_byte_width())?;
            *frame = Frame::Local(private.id);
            let mut matches = caller
                .instructions_and_terminators()
                .filter(|row| row.id == prior.id);
            if caller.blocks[source.block].instructions.get(*ordinal) != Some(&expected)
                || matches.next() != Some(&expected)
                || matches.next().is_some()
            {
                return Err("changed outgoing stack access");
            }
            checked += 1;
        }

        let mut incoming = 0;
        for (block_index, block) in callee.blocks.iter().enumerate() {
            let copy = caller
                .blocks
                .get(source.first_block + block_index)
                .ok_or("missing stack copy block")?;
            for (position, instruction) in block.instructions.iter().enumerate() {
                let Some(access) = instruction.kind.frame_slot_access() else {
                    continue;
                };
                let (private, offset) = match access.slot {
                    Frame::Incoming {
                        parameter_index,
                        abi_stack_byte_offset,
                    } => {
                        if access.access.writes() {
                            return Err("incoming argument write");
                        }
                        let mut matches =
                            self.outgoing.iter().zip(arguments).filter(|(slot, _)| {
                                slot.id.role == OutgoingArgumentSlotRole::Argument
                                    && slot.id.argument_index == parameter_index
                                    && abi_stack_byte_offset
                                        .checked_sub(slot.abi_stack_byte_offset)
                                        .is_some_and(|relative| relative < slot.byte_size)
                            });
                        let (slot, private) =
                            matches.next().ok_or("missing matching stack argument")?;
                        if matches.next().is_some() {
                            return Err("ambiguous stack argument");
                        }
                        let offset = (abi_stack_byte_offset - slot.abi_stack_byte_offset)
                            .checked_add(access.byte_offset)
                            .ok_or("stack offset overflow")?;
                        check_extent(private, offset, access.access.direct_byte_width())?;
                        if let Some(width) = access.access.direct_byte_width() {
                            let mut stores = self
                                .accesses
                                .iter()
                                .filter_map(|(_, row)| row.kind.frame_slot_access())
                                .filter(|writer| {
                                    writer.slot == Frame::Outgoing(slot.id)
                                        && writer.access.writes()
                                        && writer.byte_offset < offset + u32::from(width)
                                        && writer.byte_offset
                                            + u32::from(writer.access.direct_byte_width().unwrap())
                                            > offset
                                });
                            let writer =
                                stores.next().ok_or("incoming load without stack store")?;
                            if stores.next().is_some()
                                || writer.byte_offset != offset
                                || writer.access.direct_byte_width() != Some(width)
                            {
                                return Err("ambiguous or partial stack argument store");
                            }
                        }
                        incoming += 1;
                        (private, offset)
                    }
                    Frame::Local(id) => {
                        let index = callee
                            .local_storage_slots
                            .iter()
                            .position(|slot| slot.id == id)
                            .ok_or("missing callee slot")?;
                        check_extent(
                            &locals[index],
                            access.byte_offset,
                            access.access.direct_byte_width(),
                        )?;
                        (&locals[index], access.byte_offset)
                    }
                    Frame::ActivationBase | Frame::Outgoing(_) => continue,
                };
                let actual = copy
                    .instructions
                    .get(position)
                    .ok_or("missing cloned stack instruction")?;
                let mut expected = instruction.clone();
                let (frame, displacement, _) = expected.kind.frame_slot_mut().unwrap();
                *frame = Frame::Local(private.id);
                *displacement = offset;
                for operand in &mut expected.operands {
                    let index = callee
                        .virtual_registers
                        .iter()
                        .position(|row| row.id == operand.virtual_register)
                        .ok_or("missing source stack register")?;
                    let mapped = source.first_register + index;
                    let original = &callee.virtual_registers[index];
                    let register = caller
                        .virtual_registers
                        .get(mapped)
                        .ok_or("missing copied stack register")?;
                    operand.virtual_register = VirtualRegisterId(
                        mapped.try_into().map_err(|_| "stack register overflow")?,
                    );
                    if register.id != operand.virtual_register
                        || register.class != original.class
                        || register.scalar_type != original.scalar_type
                        || register.entry_fixed_view.is_some()
                    {
                        return Err("changed copied stack register");
                    }
                }
                expected.id = actual.id;
                expected.provenance = actual.provenance.clone();
                if actual != &expected || !actual.provenance.operations.contains(&operation) {
                    return Err("changed cloned stack access");
                }
                checked += 1;
            }
        }
        let observed = caller
            .instructions_and_terminators()
            .filter_map(|row| row.kind.frame_slot_access())
            .filter(|access| match access.slot {
                Frame::Local(id) => slots.iter().any(|slot| slot.id == id),
                Frame::ActivationBase | Frame::Incoming { .. } | Frame::Outgoing(_) => false,
            })
            .count();
        if observed != checked {
            return Err("unaccounted private stack access");
        }
        if checked > 0 && !cfg!(test) && std::env::var_os("OMEGA_DAG_CALLS").is_some() {
            eprintln!(
                "DAGFRAME1 {} {} {} {} {} {} {}",
                caller.machine.get(),
                operation.get(),
                callee.machine.get(),
                self.outgoing.len(),
                incoming,
                locals.len(),
                checked
            );
        }
        Ok(())
    }
}

fn check_extent(
    slot: &SelectedLocalStorageSlot,
    offset: u32,
    width: Option<u8>,
) -> Result<(), &'static str> {
    if offset
        .checked_add(u32::from(width.unwrap_or(0)))
        .is_none_or(|end| end > slot.byte_size)
    {
        return Err("stack access outside private slot");
    }
    Ok(())
}
