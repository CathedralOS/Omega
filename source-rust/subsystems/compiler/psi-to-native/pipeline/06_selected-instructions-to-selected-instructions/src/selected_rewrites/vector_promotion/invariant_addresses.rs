use super::*;
use selected_instructions::{SelectedAddressBase, SelectedStructuralTransport};

/// Each edge writes the incoming address to a private one-word home, and the
/// destination reads that word on entry. Follow these assignments through joins:
/// a cycle with one incoming register carries that register on every iteration.
struct AddressHome {
    block: usize,
    slot: LocalStorageSlotId,
    address: VirtualRegisterId,
    result: VirtualRegisterId,
    load: SelectedInstructionId,
    inputs: Vec<VirtualRegisterId>,
    stores: Vec<SelectedInstructionId>,
}

fn address_home(
    function: &SelectedFunction,
    cfg: &CfgInfo,
    block: usize,
    pair: &[SelectedInstruction],
    multiple_defs: &HashSet<VirtualRegisterId>,
) -> Option<AddressHome> {
    let [address, load] = pair else { return None };
    let SelectedInstructionKind::FrameAddress {
        slot: FrameStorageSlotId::Local(slot @ LocalStorageSlotId::StructuralBlockParameter { .. }),
        byte_offset: 0,
    } = address.kind
    else {
        return None;
    };
    let [ptr] = address.operands.as_slice() else {
        return None;
    };
    let [base, result] = load.operands.as_slice() else {
        return None;
    };
    if !matches!(
        load.kind,
        SelectedInstructionKind::Load64 { byte_offset: 0 }
    ) || base.virtual_register != ptr.virtual_register
        || multiple_defs.contains(&ptr.virtual_register)
        || multiple_defs.contains(&result.virtual_register)
        || !is_pure_provenance(&load.provenance)
        || !cfg.reachable[block]
        || function.blocks[block].id == function.entry_block
        || cfg.incoming_edges[block].is_empty()
    {
        return None;
    }

    let mut home = AddressHome {
        block,
        slot,
        address: ptr.virtual_register,
        result: result.virtual_register,
        load: load.id,
        inputs: Vec::new(),
        stores: Vec::new(),
    };
    for &(pred, _) in &cfg.incoming_edges[block] {
        let bridge = &function.blocks[pred];
        let SelectedTerminator::Jump { successor, .. } = &bridge.terminator else {
            return None;
        };
        if !matches!(bridge.origin, SelectedBlockOrigin::EdgeTransfer { .. })
            || successor.role != SelectedSuccessorRole::EdgeTransferContinuation
        {
            return None;
        }
        let binding = successor.structural_bindings.iter().find(|b| {
            matches!(b.transport,
            SelectedStructuralTransport::Address { destination, .. } if destination == slot)
        })?;
        let mut stores = bridge.instructions.iter().filter(|i| matches!(i.kind,
            SelectedInstructionKind::Store64 { slot: FrameStorageSlotId::Local(s), byte_offset: 0 } if s == slot));
        let store = stores.next()?;
        if stores.next().is_some()
            || !store.provenance.work.is_empty()
            || !store.provenance.obligations.is_empty()
        {
            return None;
        }
        let value = store
            .operands
            .iter()
            .find(|op| op.access == RegisterOperandAccess::Use)?
            .virtual_register;
        if multiple_defs.contains(&value) {
            return None;
        }
        if let SelectedStructuralTransport::Address {
            base: SelectedAddressBase::Register(r),
            byte_offset: 0,
            ..
        } = binding.transport
            && value != r
        {
            return None;
        }
        home.inputs.push(value);
        home.stores.push(store.id);
    }
    Some(home)
}

pub(super) fn forward(
    function: &mut SelectedFunction,
    cfg: &CfgInfo,
    row: &RegisterInstructionConstraint,
) {
    if !function.boundary_settlements.is_empty() {
        return;
    }
    let multiple_defs = collect_multi_def_vregs(function);
    let mut homes = Vec::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        for pair in block.instructions.windows(2) {
            if let Some(home) = address_home(function, cfg, block_index, pair, &multiple_defs) {
                homes.push(home);
            }
        }
    }
    if homes.is_empty() {
        return;
    }

    // Only the matched reads and writes may observe the word. In particular the
    // pointer to the word itself must never be passed to a call or successor.
    homes.retain(|home| {
        let mut addresses = 0;
        for block in &function.blocks {
            for inst in block_instructions(block) {
                match inst.kind {
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(s),
                        ..
                    } if s == home.slot => {
                        addresses += 1;
                    }
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(s),
                        ..
                    } if s == home.slot && !home.stores.contains(&inst.id) => return false,
                    SelectedInstructionKind::HostedReadByte { slot }
                    | SelectedInstructionKind::HostedWriteByteI32 { slot }
                    | SelectedInstructionKind::SaveFloatingControl { slot }
                    | SelectedInstructionKind::RestoreFloatingControl { slot }
                        if slot == home.slot =>
                    {
                        return false;
                    }
                    _ => {}
                }
                if inst.id != home.load
                    && inst.operands.iter().any(|op| {
                        op.access != RegisterOperandAccess::Def
                            && op.virtual_register == home.address
                    })
                {
                    return false;
                }
            }
            for edge in terminator_successors(&block.terminator) {
                let mut escaped = false;
                successor_registers(edge, |_, r| escaped |= r == home.address);
                if escaped
                    || edge
                        .structural_case
                        .as_ref()
                        .and_then(|case| case.source.local_slot())
                        == Some(home.slot)
                {
                    return false;
                }
                if edge.structural_bindings.iter().any(|b| match b.transport {
                    SelectedStructuralTransport::Address {
                        base, destination, ..
                    } => {
                        base == SelectedAddressBase::Local(home.slot)
                            || (destination == home.slot
                                && edge.block != function.blocks[home.block].id)
                    }
                    SelectedStructuralTransport::ScalarReference {
                        base, destination, ..
                    } => base == SelectedAddressBase::Local(home.slot) || destination == home.slot,
                    SelectedStructuralTransport::WholeValue { destination, .. } => {
                        destination == home.slot
                    }
                    SelectedStructuralTransport::Unused => false,
                }) {
                    return false;
                }
            }
        }
        addresses == 1
    });

    // One visit in reverse postorder marks only blocks whose every incoming
    // path is already known to run once. Backedges leave cyclic roots unset.
    let mut once = vec![false; function.blocks.len()];
    for &block in &cfg.rpo {
        once[block] = cfg.incoming_edges[block]
            .iter()
            .all(|&(pred, _)| once[pred]);
    }
    let mut elided_slots = Vec::new();
    let mut remove = Vec::new();
    let mut copies = Vec::new();
    for (i, home) in homes.iter().enumerate() {
        let mut visited = vec![false; homes.len()];
        let mut pending = vec![i];
        let mut seed = None;
        let mut conflict = false;
        let mut loop_carried = false;
        while let Some(current) = pending.pop() {
            if std::mem::replace(&mut visited[current], true) {
                continue;
            }
            for &input in &homes[current].inputs {
                if let Some(index) = homes.iter().position(|h| h.result == input) {
                    loop_carried |= index == i;
                    pending.push(index);
                } else if seed.replace(input).is_some_and(|prev| prev != input) {
                    conflict = true;
                }
            }
        }
        let Some(root) = seed.filter(|_| !conflict && loop_carried) else {
            continue;
        };
        // A root read in the cycle could itself change each time round. The
        // stable definition must dominate every incoming assignment.
        let Some(reg) = function.virtual_register(root) else {
            continue;
        };
        let def = function.blocks.iter().position(|block| {
            block_instructions(block).any(|inst| {
                inst.operands.iter().any(|op| {
                    op.access == RegisterOperandAccess::Def && op.virtual_register == root
                })
            })
        });
        let dominates = match def {
            Some(d) => {
                once[d]
                    && homes
                        .iter()
                        .zip(&visited)
                        .all(|(h, &seen)| !seen || d != h.block && cfg.dom[h.block][d])
            }
            None => matches!(
                reg.origin,
                VirtualRegisterOrigin::EntryParameter { .. }
                    | VirtualRegisterOrigin::StructuralParameter { .. }
            ),
        };
        if dominates {
            elided_slots.push(home.slot);
            copies.push((home.load, root, home.result));
            remove.extend_from_slice(&home.stores);
        }
    }

    if copies.is_empty() {
        return;
    }
    remove.sort_unstable();
    copies.sort_unstable_by_key(|copy| copy.0);
    elided_slots.sort_unstable();
    for block in &mut function.blocks {
        for edge in selected_instructions::terminator_successors_mut(&mut block.terminator) {
            for binding in &mut edge.structural_bindings {
                if matches!(binding.transport, SelectedStructuralTransport::Address {destination, ..}
                    if elided_slots.binary_search(&destination).is_ok())
                {
                    binding.transport = SelectedStructuralTransport::Unused;
                }
            }
        }
        block.instructions.retain_mut(|inst| {
            if remove.binary_search(&inst.id).is_ok() {
                return false;
            }
            if let Ok(index) = copies.binary_search_by_key(&inst.id, |copy| copy.0) {
                let (_, root, result) = copies[index];
                let mut copy = selected_instruction_analyses::rewriting::instruction(
                    inst.id,
                    SelectedInstructionKind::CopyI64,
                    row,
                    &[root, result],
                );
                copy.provenance = inst.provenance.clone();
                *inst = copy;
            }
            true
        });
    }
    function.memory_accesses.retain(|a| {
        remove.binary_search(&a.instruction).is_err()
            && copies
                .binary_search_by_key(&a.instruction, |copy| copy.0)
                .is_err()
    });
}
