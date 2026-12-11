//! Backward byte-range liveness for directly accessed physical frame homes.
use post_allocation_machine::{PhysicalAddressOperation as Op, PostAllocationMachineFunction};
use selected_instructions::{
    FrameStorageSlotId::Local, LocalStorageSlotId, SelectedLocalStorageSlot,
};

#[derive(Clone, Copy)]
struct Access {
    block: usize,
    point: usize,
    start: u32,
    end: u32,
    write: bool,
}

#[derive(Default)]
struct Lifetime {
    accesses: Vec<Access>,
    // Inclusive instruction ranges in block order. A store occupies its
    // instruction even if nobody reads the value.
    occupied: Vec<(usize, usize)>,
    pinned: bool,
}

impl Lifetime {
    fn disjoint(&self, other: &Self) -> bool {
        let mut right = other.occupied.iter().peekable();
        for &(start, end) in &self.occupied {
            while right.peek().is_some_and(|range| range.1 < start) {
                right.next();
            }
            if right.peek().is_some_and(|range| range.0 <= end) {
                return false;
            }
        }
        true
    }

    fn solve(&mut self, predecessors: &[Vec<usize>], offsets: &[usize], entry: usize) {
        if self.pinned || self.accesses.is_empty() {
            return;
        }
        // Split at access boundaries. All bytes in one segment have the same
        // transfer function, including partially overlapping loads and stores.
        let mut boundaries: Vec<_> = self
            .accesses
            .iter()
            .flat_map(|a| [a.start, a.end])
            .collect();
        boundaries.sort_unstable();
        boundaries.dedup();
        // Bound compile-time scratch and work for unusually fragmented homes.
        // Retaining their original private storage preserves all semantics.
        if boundaries
            .len()
            .saturating_mul(self.accesses.len() + predecessors.len())
            > 1_000_000
        {
            self.pinned = true;
            return;
        }
        for &byte in &boundaries[..boundaries.len() - 1] {
            let mut first_write = vec![None; predecessors.len()];
            let mut live_in = vec![false; predecessors.len()];
            let mut pending = Vec::new();
            for a in self
                .accesses
                .iter()
                .filter(|a| a.start <= byte && byte < a.end)
            {
                if first_write[a.block].is_none() {
                    first_write[a.block] = Some(a.write);
                    if !a.write {
                        live_in[a.block] = true;
                        pending.push(a.block);
                    }
                }
            }
            let mut live_out = vec![false; predecessors.len()];
            while let Some(block) = pending.pop() {
                for &pred in &predecessors[block] {
                    live_out[pred] = true;
                    if !live_in[pred] && first_write[pred].is_none() {
                        live_in[pred] = true;
                        pending.push(pred);
                    }
                }
            }
            if live_in[entry] {
                // Incoming bytes may have been established by the ABI.
                self.pinned = true;
                return;
            }
            let mut end: Vec<_> = live_out
                .iter()
                .enumerate()
                .map(|(b, live)| live.then(|| offsets[b + 1] - 1))
                .collect();
            for a in self
                .accesses
                .iter()
                .rev()
                .filter(|a| a.start <= byte && byte < a.end)
            {
                let point = offsets[a.block] + a.point;
                if a.write {
                    self.occupied
                        .push((point, end[a.block].take().unwrap_or(point)));
                } else {
                    end[a.block].get_or_insert(point);
                }
            }
            for (b, end) in end.into_iter().enumerate() {
                if let Some(end) = end {
                    self.occupied.push((offsets[b], end));
                }
            }
        }
        self.occupied.sort_unstable();
        let mut merged: Vec<(usize, usize)> = Vec::new();
        for (start, end) in self.occupied.drain(..) {
            if let Some(last) = merged.last_mut()
                && start <= last.1.saturating_add(1)
            {
                last.1 = last.1.max(end);
            } else {
                merged.push((start, end));
            }
        }
        self.occupied = merged;
    }
}

/// Follow a freshly materialized address only while it stays in its original
/// physical view. Copies, stores of the pointer, calls, and outgoing edges
/// require alias facts beyond this proof. A full explicit write ends the loan.
fn confined_address_end(
    body: &post_allocation_machine::PostAllocationMachineBlock,
    start: usize,
) -> Option<usize> {
    use register_model::RegisterWriteSemantics;
    let [pointer] = body.instructions[start].operands.as_ref() else {
        return None;
    };
    let units = pointer.storage_units.as_slice();
    if units.is_empty() || pointer.write_units.as_slice() != units {
        return None;
    }
    for (point, instruction) in body.instructions.iter().enumerate().skip(start + 1) {
        if units
            .iter()
            .any(|u| instruction.implicit_unit_uses.contains(u))
        {
            return None;
        }
        if units.iter().any(|u| instruction.unit_uses.contains(u)) {
            let base = match instruction.address() {
                Some(
                    Op::Load8 { base_operand, .. }
                    | Op::Load16 { base_operand, .. }
                    | Op::Load32 { base_operand, .. }
                    | Op::Load64 { base_operand, .. }
                    | Op::LoadIndexed { base_operand, .. }
                    | Op::Load8Indexed { base_operand, .. }
                    | Op::LoadScaledIndex { base_operand, .. },
                ) => base_operand,
                _ => return None,
            };
            let operand = instruction.operand_footprint(base)?;
            if operand.view != pointer.view
                || operand.virtual_register != pointer.virtual_register
                || instruction.operands.iter().any(|other| {
                    other.operand != base && units.iter().any(|u| other.read_units.contains(u))
                })
            {
                return None;
            }
        }
        if instruction.operands.iter().any(|op| {
            op.view == pointer.view
                && op.write_units.as_slice() == units
                && matches!(
                    op.write_semantics,
                    Some(
                        RegisterWriteSemantics::ExactView
                            | RegisterWriteSemantics::ZeroExtendsParent
                    )
                )
        }) {
            return Some(point);
        }
        if units
            .iter()
            .any(|u| instruction.unit_defs.contains(u) || instruction.unit_clobbers.contains(u))
        {
            return None;
        }
    }
    None
}

/// Return an earlier compatible backing row per overlay. Empty means all
/// homes are private. Structural and ABI homes can be accessed by plans
/// assembled after allocation, independently of symbolic frame operations.
pub fn local_storage_overlays(
    function: &PostAllocationMachineFunction,
    selected: Option<&selected_instructions::SelectedFunction>,
) -> Vec<Option<usize>> {
    let slots = &function.local_storage_slots;
    if slots.len() < 2 {
        return Vec::new();
    }
    let Some(selected) = selected else {
        return Vec::new();
    };
    // Edge transports may refer to a home outside the instruction roster.
    if selected.blocks.iter().any(|block| {
        selected_instructions::terminator_successors(&block.terminator)
            .iter()
            .any(|edge| !edge.structural_bindings.is_empty() || edge.structural_case.is_some())
    }) {
        return Vec::new();
    }
    let direct_structurals = selected.calls.is_empty()
        && selected.normalized_foreign_calls.is_empty()
        && selected.boundary_settlements.is_empty()
        && !super::contains_call(function)
        && selected
            .structural
            .as_ref()
            .is_none_or(|contract| contract.result.is_none());
    let mut order: Vec<_> = slots
        .iter()
        .enumerate()
        .filter_map(|(i, slot)| {
            (matches!(
                slot.id,
                LocalStorageSlotId::Spill { .. }
                    | LocalStorageSlotId::WideScratch { .. }
                    | LocalStorageSlotId::WideScalar { .. }
            ) || (direct_structurals && matches!(slot.id, LocalStorageSlotId::Structural { .. })))
            .then_some((slot.id, i))
        })
        .collect();
    if order.len() < 2 {
        return Vec::new();
    }
    if selected.blocks.len() != function.blocks.len() {
        return Vec::new();
    }
    let mut predecessors = vec![Vec::new(); function.blocks.len()];
    let mut offsets = vec![0usize];
    for (b, (block, physical)) in selected.blocks.iter().zip(&function.blocks).enumerate() {
        if block.id != physical.block
            || block.id.0 as usize != b
            || physical.instructions.is_empty()
        {
            return Vec::new();
        }
        offsets.push(offsets[b] + physical.instructions.len());
        for edge in selected_instructions::terminator_successors(&block.terminator) {
            let Some(preds) = predecessors.get_mut(edge.block.0 as usize) else {
                return Vec::new();
            };
            preds.push(b);
        }
    }
    let Some(entry) = selected.block_index(selected.entry_block) else {
        return Vec::new();
    };
    order.sort_unstable();
    let mut spans: Vec<_> = slots.iter().map(|_| Lifetime::default()).collect();
    use selected_instructions::{FrameSlotAccessKind as Kind, InstructionSlotRef};
    for (block, (body, selected_block)) in function.blocks.iter().zip(&selected.blocks).enumerate()
    {
        if body.instructions.len() != selected_block.instructions.len() + 1 {
            return Vec::new();
        }
        let instructions = selected_block.instructions.iter().chain(std::iter::once(
            selected_instructions::terminator_instruction(&selected_block.terminator),
        ));
        for (point, (inst, selected_inst)) in body.instructions.iter().zip(instructions).enumerate()
        {
            if inst.instruction != selected_inst.id {
                return Vec::new();
            }
            let (slot, offset, width, write) = match selected_inst.kind.slot_ref() {
                None => continue,
                Some(InstructionSlotRef::DedicatedLocal { slot, .. }) => (slot, 0, 0, false),
                Some(InstructionSlotRef::Frame(access)) => {
                    let Local(slot) = access.slot else {
                        if access.slot == selected_instructions::FrameStorageSlotId::ActivationBase
                        {
                            return Vec::new();
                        }
                        continue;
                    };
                    match access.access {
                        Kind::Load { byte_width } => (slot, access.byte_offset, byte_width, false),
                        Kind::Store { byte_width } => (slot, access.byte_offset, byte_width, true),
                        Kind::Address => {
                            if direct_structurals
                                && let Ok(key) = order.binary_search_by_key(&slot, |row| row.0)
                                && let Some(last) = confined_address_end(body, point)
                            {
                                let i = order[key].1;
                                spans[i]
                                    .occupied
                                    .push((offsets[block] + point, offsets[block] + last));
                                spans[i].accesses.push(Access {
                                    block,
                                    point,
                                    start: 0,
                                    end: slots[i].byte_size,
                                    write: false,
                                });
                                continue;
                            }
                            (slot, 0, 0, false)
                        }
                    }
                }
            };
            let Ok(key) = order.binary_search_by_key(&slot, |row| row.0) else {
                continue;
            };
            let i = order[key].1;
            if let Some(end) = offset.checked_add(u32::from(width))
                && width != 0
                && end <= slots[i].byte_size
            {
                spans[i].accesses.push(Access {
                    block,
                    point,
                    start: offset,
                    end,
                    write,
                });
            } else {
                spans[i].pinned = true;
            }
        }
    }
    for span in &mut spans {
        span.solve(&predecessors, &offsets, entry);
    }
    color(slots, &spans)
}

fn color(slots: &[SelectedLocalStorageSlot], spans: &[Lifetime]) -> Vec<Option<usize>> {
    let mut backing = vec![None; slots.len()];
    let mut groups: Vec<Vec<usize>> = Vec::new();
    for (i, span) in spans.iter().enumerate() {
        if span.pinned || span.occupied.is_empty() {
            continue;
        }
        if let Some(group) = groups.iter_mut().find(|members| {
            let home = &slots[members[0]];
            home.byte_size >= slots[i].byte_size
                && home.alignment >= slots[i].alignment
                && members.iter().all(|&j| span.disjoint(&spans[j]))
        }) {
            backing[i] = Some(group[0]);
            group.push(i);
        } else {
            groups.push(vec![i]);
        }
    }
    if groups.iter().all(|group| group.len() == 1) {
        Vec::new()
    } else {
        backing
    }
}

#[cfg(test)]
mod tests {
    use super::{Access, Lifetime};

    fn span(accesses: &[(usize, usize, u32, u32, bool)], predecessors: &[Vec<usize>]) -> Lifetime {
        let mut life = Lifetime::default();
        for &(block, point, start, end, write) in accesses {
            life.accesses.push(Access {
                block,
                point,
                start,
                end,
                write,
            });
        }
        let offsets: Vec<_> = (0..=predecessors.len()).map(|b| b * 8).collect();
        life.solve(predecessors, &offsets, 0);
        life
    }

    #[test]
    fn exclusive_arms_and_dead_writes() {
        let cfg = [vec![], vec![0], vec![0]];
        let a = span(&[(1, 0, 0, 8, true), (1, 5, 0, 8, false)], &cfg);
        let b = span(&[(2, 0, 0, 8, true), (2, 5, 0, 8, false)], &cfg);
        let clobber = span(&[(1, 3, 0, 8, true)], &cfg);
        assert!(!a.pinned && !b.pinned);
        assert!(a.disjoint(&b));
        assert!(!a.disjoint(&clobber));
    }

    #[test]
    fn loop_carried_partial_value_survives_intervening_stores() {
        let cfg = [vec![], vec![0, 2], vec![1]];
        let a = span(
            &[(0, 2, 0, 8, true), (1, 1, 0, 4, true), (1, 3, 0, 8, false)],
            &cfg,
        );
        let b = span(&[(2, 4, 0, 8, true)], &cfg);
        assert!(!a.pinned);
        assert!(!a.disjoint(&b));
    }

    #[test]
    fn shared_storage_checks_all_members_geometry_and_pinned_homes() {
        use selected_instructions::{
            LocalStorageSlotId, SelectedLocalStorageSlot, VirtualRegisterId,
        };
        let slots: Vec<_> = [(384, 16), (16, 8), (32, 8), (512, 16), (8, 32), (8, 8)]
            .into_iter()
            .enumerate()
            .map(|(i, (byte_size, alignment))| SelectedLocalStorageSlot {
                id: LocalStorageSlotId::Spill {
                    register: VirtualRegisterId(i as u32),
                },
                byte_size,
                alignment,
            })
            .collect();
        let mut lives: Vec<_> = [(0, 1), (3, 5), (4, 6), (7, 8), (9, 10), (11, 12)]
            .into_iter()
            .map(|range| Lifetime {
                occupied: vec![range],
                ..Default::default()
            })
            .collect();
        lives[5].pinned = true;
        assert_eq!(
            super::color(&slots, &lives),
            vec![None, Some(0), None, None, None, None]
        );
    }

    #[test]
    fn read_of_unestablished_bytes_pins_home() {
        let cfg = [vec![]];
        let a = span(&[(0, 1, 0, 4, true), (0, 2, 0, 8, false)], &cfg);
        assert!(a.pinned);
    }
}
