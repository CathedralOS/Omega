//! Observe only the admitted allocation. Retries never enter these counters.
//! See wiki/drafts/designs/allocation_traffic.md for the projection and limits.

#[path = "traffic/schedule.rs"]
mod schedule;

use register_homes::PostAllocationSelectedTransformation as Rewrite;
use schedule::{Request, Traffic};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind as Kind, SelectedInstructionPlan,
    terminator_instruction,
};

const HEADER: &str = "machine,spill_slots,slot_bytes,stores,reloads,spill_bytes,frame_bytes,unresolved_addresses,preserved_units,copies,coalesced,inserted_copies,windows,unsupported_windows,model_stores,model_reloads,opt_stores,opt_reloads";

fn is_copy(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::CopyI64
            | Kind::CopyFloat64
            | Kind::PackedCopy128Reg
            | Kind::PackedCopy256Reg
            | Kind::PackedCopy512Reg
    )
}

pub(crate) fn initial_copies(plan: &SelectedInstructionPlan) -> Vec<Vec<SelectedInstructionId>> {
    plan.functions
        .iter()
        .map(|function| {
            let mut ids = function
                .instructions_and_terminators()
                .filter(|instruction| is_copy(instruction.kind))
                .map(|instruction| instruction.id)
                .collect::<Vec<_>>();
            ids.sort_unstable();
            ids
        })
        .collect()
}

pub(crate) fn capture(
    retained: &crate::RetainedAllocation,
    initial: &[Vec<SelectedInstructionId>],
) {
    let program = retained.program();
    let functions = &program.selected.functions;
    let preservation = retained.preservation().plan();
    let recovery = &preservation
        .post_allocation_manifest
        .selected_transformations[retained.current().history().transformations.len()..];
    let count = |kind: Rewrite| recovery.iter().filter(|&&item| item == kind).count();
    crate::record(
        "recovery.csv",
        "functions,spills,splits,remats,fixed_copies,fixed_occurrences",
        &format!(
            "{},{},{},{},{},{}",
            functions.len(),
            count(Rewrite::RuntimeSpill),
            count(Rewrite::RuntimeSplit),
            count(Rewrite::RuntimeRematerialization) + count(Rewrite::PressureRematerialization),
            count(Rewrite::FixedViewCopy),
            count(Rewrite::FixedOccurrences)
        ),
    );
    let mut views = selected_instructions::scratch::StampMap::new();
    for (index, function) in functions.iter().enumerate() {
        let homes = &program.homes.functions[index];
        views.clear();
        views.prepare_len(function.virtual_registers.len());
        for home in &homes.assignments {
            views.insert(home.virtual_register.0, home.view);
        }
        let mut copies = 0;
        let mut coalesced = 0;
        let mut inserted = 0;
        for instruction in function
            .instructions_and_terminators()
            .filter(|item| is_copy(item.kind))
        {
            copies += 1;
            inserted += usize::from(initial[index].binary_search(&instruction.id).is_err());
            if let (Some(source), Some(destination)) = (
                instruction.vreg_uses().next(),
                instruction.vreg_defs().next(),
            ) && let Some(view) = views.get(source.0)
                && Some(view) == views.get(destination.0)
            {
                coalesced += 1;
            }
        }
        let mut slots = 0;
        let mut slot_bytes = 0_u64;
        for slot in &function.local_storage_slots {
            if matches!(slot.id, LocalStorageSlotId::Spill { .. }) {
                slots += 1;
                slot_bytes += u64::from(slot.byte_size);
            }
        }
        let totals = measure(function);
        crate::record(
            "traffic.csv",
            HEADER,
            &format!(
                "{},{slots},{slot_bytes},{},{},{},{},{},{},{copies},{coalesced},{inserted},{},{},{},{},{},{}",
                function.machine.get(),
                totals.spills.stores,
                totals.spills.reloads,
                totals.spill_bytes,
                totals.frame_bytes,
                totals.unresolved,
                preservation.functions[index].modified_units.len(),
                totals.windows,
                totals.unsupported,
                totals.model.stores,
                totals.model.reloads,
                totals.optimum.stores,
                totals.optimum.reloads
            ),
        );
    }
}

#[derive(Default)]
struct Totals {
    speculative: bool,
    spills: Traffic,
    spill_bytes: usize,
    frame_bytes: usize,
    unresolved: usize,
    windows: usize,
    unsupported: usize,
    model: Traffic,
    optimum: Traffic,
}

impl Totals {
    fn count_spill(&mut self, writes: bool, bytes: usize) {
        self.spills.stores += usize::from(writes);
        self.spills.reloads += usize::from(!writes);
        self.spill_bytes += bytes;
    }

    fn finish(&mut self, requests: &mut Vec<Request>, machine: u64, block: u32) {
        if self.speculative {
            requests.clear();
            return;
        }
        if requests.is_empty() {
            return;
        }
        self.windows += 1;
        if let Some(optimum) = schedule::minimum(requests) {
            let stores = requests.iter().filter(|request| request.writes).count();
            let reloads = requests.len() - stores;
            self.model.add(Traffic { stores, reloads });
            self.optimum.add(optimum);
            if optimum != (Traffic { stores, reloads }) {
                let trace = requests
                    .iter()
                    .map(|request| {
                        let operation = if request.writes { 'W' } else { 'R' };
                        format!("{operation}{}", request.slot)
                    })
                    .collect::<Vec<_>>()
                    .join(" ");
                crate::record(
                    "gaps.csv",
                    "machine,block,window,stores,reloads,opt_stores,opt_reloads,requests",
                    &format!(
                        "{machine},{block},{},{stores},{reloads},{},{},{trace}",
                        self.windows, optimum.stores, optimum.reloads
                    ),
                );
            }
        } else {
            self.unsupported += 1;
        }
        requests.clear();
    }
}

fn measure(function: &SelectedFunction) -> Totals {
    measure_function(function, false)
}

/// A speculative candidate must never contribute to the admitted traffic log.
pub(crate) fn candidate_bytes(function: &SelectedFunction) -> Option<usize> {
    let totals = measure_function(function, true);
    (totals.unresolved == 0).then_some(totals.spill_bytes)
}

fn measure_function(function: &SelectedFunction, speculative: bool) -> Totals {
    let mut totals = Totals {
        speculative,
        ..Totals::default()
    };
    for block in &function.blocks {
        let stream = block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)));
        measure_block(&mut totals, function.machine.get(), block.id.0, stream);
    }
    totals
}

fn measure_block<'program>(
    totals: &mut Totals,
    machine: u64,
    block: u32,
    instructions: impl Iterator<Item = &'program SelectedInstruction>,
) {
    let mut requests = Vec::new();
    let mut calls = 0usize;
    let mut stream = instructions.peekable();
    while let Some(instruction) = stream.next() {
        let kind = instruction.kind;
        let speculative = totals.speculative;
        let record = |access: &SelectedInstruction,
                      slot: u32,
                      writes: bool,
                      bytes: usize,
                      indirect: bool| {
            if speculative {
                return;
            }
            let operation = if writes { "store" } else { "reload" };
            crate::record(
                "transfers.csv",
                "machine,block,instruction,preceding_calls,slot,operation,bytes,indirect",
                &format!(
                    "{machine},{block},{},{calls},{slot},{operation},{bytes},{indirect}",
                    access.id.0
                ),
            );
        };
        if let Some((slot, writes, offset, bytes)) = kind.direct_frame_access() {
            totals.frame_bytes += bytes;
            if let FrameStorageSlotId::Local(LocalStorageSlotId::Spill { register }) = slot {
                record(instruction, register.0, writes, bytes, false);
                totals.count_spill(writes, bytes);
                if offset == 0 && matches!(kind, Kind::Store64 { .. } | Kind::Load64Frame { .. }) {
                    requests.push(Request {
                        slot: register.0,
                        writes,
                    });
                } else {
                    totals.finish(&mut requests, machine, block);
                }
            }
        } else if let Kind::FrameAddress {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { register }),
            byte_offset,
        } = kind
        {
            totals.finish(&mut requests, machine, block);
            if byte_offset == 0
                && let Some(&next) = stream.peek()
                && let Some((writes, bytes)) = indirect_transfer(instruction, next)
            {
                record(next, register.0, writes, bytes, true);
                totals.count_spill(writes, bytes);
                totals.frame_bytes += bytes;
            } else {
                totals.unresolved += 1;
            }
        } else if kind.call_target().is_some() || matches!(kind, Kind::NormalizedForeignCall { .. })
        {
            calls += 1;
            totals.finish(&mut requests, machine, block);
        }
    }
    totals.finish(&mut requests, machine, block);
}

// Match only the address + access sequence emitted by runtime spill admission.
fn indirect_transfer(
    address: &SelectedInstruction,
    next: &SelectedInstruction,
) -> Option<(bool, usize)> {
    if address.vreg_defs().next()? != next.vreg_uses().next()? {
        return None;
    }
    Some(match next.kind {
        Kind::Load64 { byte_offset: 0 } => (false, 8),
        Kind::PackedLoad128 { byte_offset: 0 } => (false, 16),
        Kind::PackedLoad256 { byte_offset: 0 } => (false, 32),
        Kind::PackedLoad512 { byte_offset: 0 } => (false, 64),
        Kind::PackedStore128 { byte_offset: 0 } => (true, 16),
        Kind::PackedStore256 { byte_offset: 0 } => (true, 32),
        Kind::PackedStore512 { byte_offset: 0 } => (true, 64),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{SelectedCallTarget, SelectedOperand, VirtualRegisterId};

    fn instruction(kind: Kind) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: Default::default(),
        }
    }

    #[test]
    fn calls_break_carry_and_nonspill_slots_only_contribute_frame_bytes() {
        let slot = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
            register: VirtualRegisterId(4),
        });
        let instructions = [
            instruction(Kind::Store64 {
                slot,
                byte_offset: 0,
            }),
            instruction(Kind::CallUnit {
                target: SelectedCallTarget::Machine(
                    semantic_vocabulary::MachineId::new(1).unwrap(),
                ),
            }),
            instruction(Kind::Load64Frame {
                slot,
                byte_offset: 0,
            }),
            instruction(Kind::Load32Frame {
                slot: FrameStorageSlotId::ActivationBase,
                byte_offset: 0,
            }),
        ];
        let mut totals = Totals::default();
        measure_block(&mut totals, 1, 0, instructions.iter());
        assert_eq!(totals.spill_bytes, 16);
        assert_eq!(totals.frame_bytes, 20);
        assert_eq!(totals.windows, 2);
        assert_eq!(
            totals.model,
            Traffic {
                stores: 1,
                reloads: 1
            }
        );
        assert_eq!(totals.optimum, totals.model);
    }

    #[test]
    fn indirect_spill_requires_matching_address_operand() {
        let operand = |id, access| SelectedOperand {
            operand: 0,
            virtual_register: VirtualRegisterId(id),
            access,
            class: RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let slot = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
            register: VirtualRegisterId(3),
        });
        let mut address = instruction(Kind::FrameAddress {
            slot,
            byte_offset: 0,
        });
        address
            .operands
            .push(operand(1, RegisterOperandAccess::Def));
        let mut packed = instruction(Kind::PackedLoad256 { byte_offset: 0 });
        packed.operands.push(operand(1, RegisterOperandAccess::Use));
        let mut unrelated = packed.clone();
        unrelated.operands[0].virtual_register = VirtualRegisterId(2);
        let mut totals = Totals::default();
        measure_block(
            &mut totals,
            1,
            0,
            [address.clone(), packed, address, unrelated].iter(),
        );
        assert_eq!(totals.unresolved, 1);
        assert_eq!(totals.spill_bytes, 32);
        assert_eq!(totals.spills.reloads, 1);
        assert_eq!(totals.windows, 0);
    }
}
