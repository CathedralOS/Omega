// We measure spill, frame, and copy traffic on the final admitted allocation
// and write CSV rows (`recovery.csv`, `traffic.csv`, `transfers.csv`, `gaps.csv`)
// through the stage's telemetry sink. Retries never enter these counters: we
// snapshot pre-allocation copies once via `initial_copies`, then walk each
// admitted function to count coalesced/inserted copies, spill slots, direct and
// indirect spill transfers, and per-window gaps against the offline one-register
// write-back lower bound in `traffic/schedule.rs`.
//
// Only direct 64-bit integer spill loads and stores at zero offset feed the
// carry-register window solver; calls, indirect spill addresses, and other
// widths flush the current window because calls and block boundaries require
// every spill slot to be up to date in memory.

// See `wiki/drafts/designs/allocation_traffic.md` for the projection schema
// and limits.

#[path = "traffic/schedule.rs"]
mod schedule;

use register_homes::PostAllocationSelectedTransformation as Rewrite;
use schedule::{Request, ScheduleScratch, Traffic};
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

// Flat CSR of pre-allocation copy instruction IDs, sorted per function for
// binary search so we can distinguish newly inserted copies from originals.
pub(crate) struct InitialCopies {
    offsets: Vec<u32>, // Start index in `ids` per function (len = functions + 1).
    ids: Vec<SelectedInstructionId>, // Sorted per-function copy instruction IDs.
}

impl InitialCopies {
    pub(crate) fn contains(&self, function_index: usize, id: SelectedInstructionId) -> bool {
        let Some(&start) = self.offsets.get(function_index) else {
            return false;
        };
        let Some(&end) = self.offsets.get(function_index + 1) else {
            return false;
        };
        self.ids[start as usize..end as usize]
            .binary_search(&id)
            .is_ok()
    }
}

pub(crate) fn initial_copies(plan: &SelectedInstructionPlan) -> InitialCopies {
    let mut offsets = Vec::with_capacity(plan.functions.len() + 1);
    let mut ids = Vec::new();
    offsets.push(0);
    for function in &plan.functions {
        let start = ids.len();
        ids.extend(
            function
                .instructions_and_terminators()
                .filter(|instruction| is_copy(instruction.kind))
                .map(|instruction| instruction.id),
        );
        let slice = &mut ids[start..];
        if !slice.is_sorted() {
            slice.sort_unstable();
        }
        offsets.push(u32::try_from(ids.len()).expect("initial copy count fits in u32"));
    }
    InitialCopies { offsets, ids }
}

pub(crate) fn capture(retained: &crate::RetainedAllocation, initial: &InitialCopies) {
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
    let mut requests = Vec::new();
    let mut scratch = ScheduleScratch::default();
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
            inserted += usize::from(!initial.contains(index, instruction.id));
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
        let totals = measure(function, &mut requests, &mut scratch);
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
    spills: Traffic,    // Direct + indirect spill store/reload counts.
    spill_bytes: usize, // Total bytes transferred for spill slots only.
    frame_bytes: usize, // Total bytes transferred across all frame slots (spills + locals).
    unresolved: usize,  // Spill `FrameAddress` ops not immediately followed by a matched access.
    windows: usize,     // Non-empty straight-line direct-spill windows flushed.
    unsupported: usize, // Windows exceeding the offline solver's length cap.
    model: Traffic,     // Observed direct-spill traffic inside solved windows.
    optimum: Traffic,   // Offline one-register write-back lower bound across solved windows.
}

impl Totals {
    fn count_spill(&mut self, writes: bool, bytes: usize) {
        self.spills.stores += usize::from(writes);
        self.spills.reloads += usize::from(!writes);
        self.spill_bytes += bytes;
    }

    fn finish(
        &mut self,
        requests: &mut Vec<Request>,
        scratch: &mut ScheduleScratch,
        machine: u64,
        block: u32,
    ) {
        if requests.is_empty() {
            return;
        }
        self.windows += 1;
        if let Some(optimum) = schedule::minimum_with_scratch(requests, scratch) {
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

fn measure(
    function: &SelectedFunction,
    requests: &mut Vec<Request>,
    scratch: &mut ScheduleScratch,
) -> Totals {
    let mut totals = Totals::default();
    for block in &function.blocks {
        let stream = block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)));
        measure_block_with_scratch(
            &mut totals,
            requests,
            scratch,
            function.machine.get(),
            block.id.0,
            stream,
        );
    }
    totals
}

#[cfg(test)]
fn measure_block<'program>(
    totals: &mut Totals,
    machine: u64,
    block: u32,
    instructions: impl Iterator<Item = &'program SelectedInstruction>,
) {
    let mut requests = Vec::new();
    let mut scratch = ScheduleScratch::default();
    measure_block_with_scratch(
        totals,
        &mut requests,
        &mut scratch,
        machine,
        block,
        instructions,
    );
}

fn measure_block_with_scratch<'program>(
    totals: &mut Totals,
    requests: &mut Vec<Request>,
    scratch: &mut ScheduleScratch,
    machine: u64,
    block: u32,
    instructions: impl Iterator<Item = &'program SelectedInstruction>,
) {
    requests.clear();
    let mut calls = 0usize;
    let mut stream = instructions.peekable();
    while let Some(instruction) = stream.next() {
        let kind = instruction.kind;
        let record = |access: &SelectedInstruction,
                      slot: u32,
                      writes: bool,
                      bytes: usize,
                      indirect: bool| {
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
                    totals.finish(requests, scratch, machine, block);
                }
            }
        } else if let Kind::FrameAddress {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { register }),
            byte_offset,
        } = kind
        {
            totals.finish(requests, scratch, machine, block);
            if byte_offset == 0
                && let Some(&next) = stream.peek()
                && let Some((writes, bytes)) =
                    crate::spill_cost::indirect_transfer(instruction, next)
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
            totals.finish(requests, scratch, machine, block);
        }
    }
    totals.finish(requests, scratch, machine, block);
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
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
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

    #[test]
    fn initial_copies_csr_isolates_functions_and_handles_oob() {
        let copies = InitialCopies {
            offsets: vec![0, 2, 2, 3],
            ids: vec![
                SelectedInstructionId(3),
                SelectedInstructionId(9),
                SelectedInstructionId(5),
            ],
        };
        assert!(copies.contains(0, SelectedInstructionId(3)));
        assert!(copies.contains(0, SelectedInstructionId(9)));
        assert!(!copies.contains(0, SelectedInstructionId(5)));
        assert!(!copies.contains(1, SelectedInstructionId(3)));
        assert!(copies.contains(2, SelectedInstructionId(5)));
        assert!(!copies.contains(2, SelectedInstructionId(9)));
        assert!(!copies.contains(3, SelectedInstructionId(5)));
    }
}
